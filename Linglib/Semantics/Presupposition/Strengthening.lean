/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Minimal

/-!
# Maximize Presupposition

*Maximize Presupposition* is a condition on the use of a sentence in a context, the set of worlds
compatible with what the speakers take for granted. The presupposition of the sentence must hold
throughout the context, and no alternative that is assertively equivalent to it there may have a
strictly stronger presupposition that also holds throughout. *John believes that it is raining* is
not used where it is taken for granted that it is raining, since *John knows that it is raining* is
then preferred.

A hearer infers that the stronger presupposition is not taken for granted, which is Percus's
*anti-presupposition* and Sauerland's *implicated presupposition*. The inference is not that the
presupposition is false. *Tom's children* does not exclude that Tom has one child if the number of
his children is unknown. Only in a context that settles the presuppositions of the alternatives does
the use of a sentence imply that the stronger ones fail. The *strengthening* of a presupposition is
the set of worlds at which the sentence could be used if everything were known.

## Main definitions

* `Presupposition.MaximizesPresupposition`: Maximize Presupposition for a sentence in a context.
* `Presupposition.strengthen`: the strengthening of a presupposition by its alternatives.

## Main results

* `Presupposition.maximizesPresupposition_iff_minimalFor`: if every alternative agrees with the
  sentence where it is defined, then Maximize Presupposition says that the presupposition of the
  sentence is minimal among those that hold throughout the context.
* `Presupposition.subset_strengthen_iff`: in a context that settles the presuppositions of the
  alternatives, the strengthened presupposition holds throughout if and only if Maximize
  Presupposition does.
* `Presupposition.strengthen_eq_sdiff`: with one strictly stronger alternative above the others,
  strengthening removes its presupposition.
* `Presupposition.strengthen_preimage_Ici`: for a map `π` into a partial order, strengthening the
  presupposition that `π` is at least `a` gives the presupposition that `π` is equal to `a`.

## Implementation notes

The statement is Schlenker's, on which whole sentences are compared. Percus compares lexical items,
so that *all* is ruled out by *both* even where the presupposition of *both* is filtered. Sauerland
requires the speaker to believe the alternative, in place of assertive equivalence.

## References

* [heim-1991]
* [percus-2006]
* [sauerland-2008a]
* [chemla-2008]
* [schlenker-2012]
-/

@[expose] public section

namespace Presupposition

variable {S W : Type*} {alts : S → Set S} {content assertion : S → Set W} {φ ψ : S} {c : Set W}
  {w : W}

/-! ### The principle -/

/-- **Maximize Presupposition** holds of a sentence `φ` in a context `c`, given the alternatives,
the presupposition, and the assertion of each sentence. -/
@[mk_iff]
structure MaximizesPresupposition (alts : S → Set S) (content assertion : S → Set W) (c : Set W)
    (φ : S) : Prop where
  /-- The presupposition of `φ` holds throughout the context. -/
  subset : c ⊆ content φ
  /-- An alternative whose strictly stronger presupposition holds throughout the context differs
  from `φ` in assertion there. -/
  assertion_ne : ∀ ψ ∈ alts φ, content ψ ⊂ content φ → c ⊆ content ψ →
    c ∩ assertion ψ ≠ c ∩ assertion φ

/-- If every alternative agrees with `φ` where it is defined, then Maximize Presupposition holds of
`φ` in a context if and only if `φ` is defined throughout it and no strictly stronger alternative
is. -/
theorem maximizesPresupposition_iff_of_eqOn
    (h : ∀ ψ ∈ alts φ, content ψ ∩ assertion ψ = content ψ ∩ assertion φ) :
    MaximizesPresupposition alts content assertion c φ ↔
      c ⊆ content φ ∧ ∀ ψ ∈ alts φ, content ψ ⊂ content φ → ¬ c ⊆ content ψ := by
  refine (maximizesPresupposition_iff ..).trans (and_congr_right fun _ ↦
    forall₃_congr fun ψ hψ _ ↦ ⟨fun H hc ↦ H hc ?_, fun H hc ↦ (H hc).elim⟩)
  rw [← Set.inter_eq_left.2 hc, Set.inter_assoc, h ψ hψ, Set.inter_assoc]

theorem minimalFor_preimage_Ici_iff :
    MinimalFor (· ∈ insert φ (alts φ) ∩ content ⁻¹' Set.Ici c) content φ ↔
      c ⊆ content φ ∧ ∀ ψ ∈ alts φ, content ψ ⊂ content φ → ¬ c ⊆ content ψ := by
  constructor
  · rintro ⟨⟨-, hc⟩, h⟩
    exact ⟨hc, fun ψ hψ hss hcψ ↦ hss.not_subset (h ⟨.inr hψ, hcψ⟩ hss.subset)⟩
  · rintro ⟨hc, h⟩
    refine ⟨⟨.inl rfl, hc⟩, ?_⟩
    rintro ψ ⟨rfl | hψ, hcψ⟩ hle
    · exact le_rfl
    · by_contra hn
      exact h ψ hψ ⟨hle, hn⟩ hcψ

/-- If every alternative agrees with `φ` where it is defined, then Maximize Presupposition holds of
`φ` in a context if and only if the presupposition of `φ` is minimal among those of `φ` and its
alternatives that hold throughout the context. -/
theorem maximizesPresupposition_iff_minimalFor
    (h : ∀ ψ ∈ alts φ, content ψ ∩ assertion ψ = content ψ ∩ assertion φ) :
    MaximizesPresupposition alts content assertion c φ ↔
      MinimalFor (· ∈ insert φ (alts φ) ∩ content ⁻¹' Set.Ici c) content φ :=
  (maximizesPresupposition_iff_of_eqOn h).trans minimalFor_preimage_Ici_iff.symm

/-! ### Strengthened presuppositions -/

/-- The **strengthening** of the presupposition of `φ` by its alternatives, which are taken to agree
in assertion, consists of the worlds `w` such that Maximize Presupposition holds of `φ` in the
context `{w}`. -/
def strengthen (alts : S → Set S) (content : S → Set W) (φ : S) : Set W :=
  {w | MaximizesPresupposition alts content (fun _ ↦ Set.univ) {w} φ}

theorem mem_strengthen_iff :
    w ∈ strengthen alts content φ ↔
      w ∈ content φ ∧ ∀ ψ ∈ alts φ, w ∈ content ψ → ¬ content ψ ⊂ content φ := by
  refine (maximizesPresupposition_iff_of_eqOn fun _ _ ↦ rfl).trans ?_
  simp only [Set.singleton_subset_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ imp_not_comm

theorem strengthen_subset (alts : S → Set S) (content : S → Set W) (φ : S) :
    strengthen alts content φ ⊆ content φ :=
  fun _ hw ↦ (mem_strengthen_iff.1 hw).1

/-- In a nonempty context that settles the presuppositions of the alternatives, the strengthened
presupposition of `φ` holds throughout if and only if Maximize Presupposition holds of `φ`. -/
theorem subset_strengthen_iff (hc : c.Nonempty)
    (h : ∀ ψ ∈ alts φ, c ⊆ content ψ ∨ Disjoint c (content ψ)) :
    c ⊆ strengthen alts content φ ↔
      MaximizesPresupposition alts content (fun _ ↦ Set.univ) c φ := by
  rw [maximizesPresupposition_iff_of_eqOn fun _ _ ↦ rfl]
  refine ⟨fun H ↦ ⟨H.trans (strengthen_subset ..), fun ψ hψ hss hcψ ↦ ?_⟩, fun H w hw ↦
    mem_strengthen_iff.2 ⟨H.1 hw, fun ψ hψ hwψ hss ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := hc
    exact (mem_strengthen_iff.1 (H hw)).2 ψ hψ (hcψ hw) hss
  · exact (h ψ hψ).elim (H.2 ψ hψ hss) fun hd ↦ Set.disjoint_left.1 hd hw hwψ

theorem strengthen_anti {alts' : S → Set S} (h : alts φ ⊆ alts' φ) :
    strengthen alts' content φ ⊆ strengthen alts content φ := fun _ hw ↦
  let ⟨hφ, hψ⟩ := mem_strengthen_iff.1 hw
  mem_strengthen_iff.2 ⟨hφ, fun ψ h' ↦ hψ ψ (h h')⟩

theorem strengthen_eq_self (h : ∀ ψ ∈ alts φ, ¬ content ψ ⊂ content φ) :
    strengthen alts content φ = content φ :=
  Set.ext fun _ ↦ mem_strengthen_iff.trans ⟨And.left, fun hw ↦ ⟨hw, fun ψ hψ _ ↦ h ψ hψ⟩⟩

/-- If one strictly stronger alternative contains the others, strengthening removes its
presupposition. -/
theorem strengthen_eq_sdiff (hψ : ψ ∈ alts φ) (hss : content ψ ⊂ content φ)
    (hother : ∀ χ ∈ alts φ, content χ ⊂ content φ → content χ ⊆ content ψ) :
    strengthen alts content φ = content φ \ content ψ :=
  Set.ext fun _ ↦ mem_strengthen_iff.trans <| and_congr_right fun _ ↦
    ⟨fun h hw ↦ h ψ hψ hw hss, fun h χ hχ hw hlt ↦ h (hother χ hχ hlt hw)⟩

theorem disjoint_strengthen_of_ssubset (hψ : ψ ∈ alts φ) (h : content ψ ⊂ content φ) :
    Disjoint (content ψ) (strengthen alts content φ) :=
  Set.disjoint_left.2 fun _ hw hs ↦ (mem_strengthen_iff.1 hs).2 ψ hψ hw h

/-! ### Presuppositions of a lower bound

The expressions presuppose that a map `π : W → α` into a partial order is at least a value, as a
bundle of features presupposes that its referent has at least those features. -/

section PreimageIci

variable {α : Type*} [PartialOrder α] {π : W → α} {β : S → α}

/-- If `π` takes the value of `φ` and every greater value it takes is that of an alternative, then
strengthening the presupposition that `π` is at least the value of `φ` gives the presupposition that
`π` is equal to it. -/
theorem strengthen_preimage_Ici (hφ : β φ ∈ Set.range π)
    (h : ∀ w, β φ < π w → ∃ ψ ∈ alts φ, β ψ = π w) :
    strengthen alts (fun ψ ↦ π ⁻¹' Set.Ici (β ψ)) φ = π ⁻¹' {β φ} := by
  obtain ⟨y, hy⟩ := hφ
  ext w
  simp only [mem_strengthen_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_singleton_iff]
  refine ⟨fun ⟨hw, H⟩ ↦ ?_, fun hw ↦ ⟨hw.ge, fun ψ _ hψ hss ↦ hss.not_subset fun x hx ↦
    (hψ.trans hw.le).trans hx⟩⟩
  by_contra hne
  have hlt := lt_of_le_of_ne hw (Ne.symm hne)
  obtain ⟨ψ, hψ, e⟩ := h w hlt
  exact H ψ hψ e.le ⟨fun x hx ↦ (hlt.le.trans e.ge).trans hx,
    fun hsub ↦ hlt.not_ge (e ▸ hy ▸ hsub (show β φ ≤ π y from hy.ge))⟩

end PreimageIci

end Presupposition
