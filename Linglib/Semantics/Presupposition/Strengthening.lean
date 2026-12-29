/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Exhaustification.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Minimal

/-!
# Presuppositional strengthening

An expression that competes with alternatives of stronger presupposition is strengthened by the
inference that those presuppositions do not hold. These inferences are Percus's
*anti-presuppositions* and Sauerland's *implicated presuppositions*. The strengthening of an
expression is the exhaustification of its presupposition against the strictly stronger
presuppositions of its alternatives.

*Maximize Presupposition*, as Schlenker states it, compares the presuppositions satisfied throughout
a context and requires an expression to be a strongest alternative defined there.

## Main definitions

* `Presupposition.strengthen`: the strengthening of a presupposition by its alternatives.

## Main results

* `Presupposition.minimalFor_preimage_Ici_iff`: a characterization of Maximize Presupposition in a
  context.
* `Presupposition.mem_strengthen_iff_minimalFor_singleton`: strengthening is Maximize
  Presupposition at one-point contexts.
* `Presupposition.strengthen_eq_sdiff`: with one strictly stronger alternative above the others,
  strengthening removes its presupposition.
* `Presupposition.strengthen_preimage_Ici`: for a map `π` into a partial order, strengthening the
  presupposition that `π` is at least `a` gives the presupposition that `π` is equal to `a`.

## References

* [heim-1991]
* [percus-2006]
* [sauerland-2008a]
* [chemla-2008]
* [schlenker-2012]
-/

@[expose] public section

namespace Presupposition

variable {S W : Type*} {alts : S → Set S} {content : S → Set W} {φ ψ : S} {c : Set W} {w : W}

/-- The **strengthening** of the presupposition of `φ` by its alternatives is its exhaustification
against the strictly stronger presuppositions among them. -/
def strengthen (alts : S → Set S) (content : S → Set W) (φ : S) : Set W :=
  Exhaustification.exh (content '' alts φ ∩ Set.Iio (content φ)) (content φ)

theorem mem_strengthen_iff :
    w ∈ strengthen alts content φ ↔
      w ∈ content φ ∧ ∀ ψ ∈ alts φ, w ∈ content ψ → ¬ content ψ ⊂ content φ := by
  refine Exhaustification.mem_exh_inter_Iio.trans (and_congr_right fun _ ↦ ?_)
  simp only [Set.forall_mem_image]
  exact forall₂_congr fun _ _ ↦ ⟨fun h hw hss ↦ h hss hw, fun h hss hw ↦ h hw hss⟩

theorem strengthen_subset (alts : S → Set S) (content : S → Set W) (φ : S) :
    strengthen alts content φ ⊆ content φ :=
  Exhaustification.exh_subset _ _

/-- Maximize Presupposition holds of `φ` in a context `c` iff `φ` is defined throughout `c` and no
strictly stronger alternative is. -/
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

/-- Strengthening is Maximize Presupposition at one-point contexts. -/
theorem mem_strengthen_iff_minimalFor_singleton :
    w ∈ strengthen alts content φ ↔
      MinimalFor (· ∈ insert φ (alts φ) ∩ content ⁻¹' Set.Ici {w}) content φ := by
  rw [minimalFor_preimage_Ici_iff, mem_strengthen_iff, Set.singleton_subset_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h ψ hψ hss hw ↦ h ψ hψ (Set.singleton_subset_iff.1 hw) hss,
      fun h ψ hψ hw hss ↦ h ψ hψ hss (Set.singleton_subset_iff.2 hw)⟩

/-- Under a knowledge operator, whose presupposition holds of the information states that support
it, strengthening is Maximize Presupposition in a context. -/
theorem mem_strengthen_Iic_iff :
    c ∈ strengthen alts (fun ψ ↦ Set.Iic (content ψ)) φ ↔
      c ⊆ content φ ∧ ∀ ψ ∈ alts φ, content ψ ⊂ content φ → ¬ c ⊆ content ψ := by
  rw [mem_strengthen_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ψ hψ hss hc ↦ h ψ hψ hc (Set.Iic_ssubset_Iic.2 hss),
    fun h ψ hψ hc hss ↦ h ψ hψ (Set.Iic_ssubset_Iic.1 hss) hc⟩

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
  Exhaustification.exh_eq_sdiff_of_forall ⟨Set.mem_image_of_mem _ hψ, hss⟩ hss.not_subset <| by
    rintro _ ⟨⟨χ, hχ, rfl⟩, hlt⟩
    exact .inr (hother χ hχ hlt)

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
  refine Exhaustification.exh_preimage_Ici hφ ?_ fun w hlt ↦ ?_
  · rintro _ ⟨⟨ψ, -, rfl⟩, -⟩
    exact ⟨β ψ, rfl⟩
  · obtain ⟨ψ, hψ, e⟩ := h w hlt
    obtain ⟨y, hy⟩ := hφ
    exact ⟨⟨ψ, hψ, congrArg (π ⁻¹' Set.Ici ·) e⟩, fun x hx ↦ hlt.le.trans hx,
      fun hsub ↦ hlt.not_ge (hy ▸ hsub (Set.mem_preimage.2 (Set.mem_Ici.2 hy.ge)))⟩

end PreimageIci

end Presupposition
