module

public import Linglib.Semantics.Conditionals.Basic
public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Polarity.Strawson

/-!
# The modal-horizon counterfactual

A *modal horizon* is a set of worlds accessible from each evaluation point, which the context widens
as needed. On von Fintel's dynamic strict analysis *if p, would q* presupposes that the horizon
contains a `p`-world and asserts that every `p`-world of the horizon is a `q`-world.

## Main definitions

* `Conditional.horizonCounterfactual`: the counterfactual over a modal horizon.

## Main results

* `Conditional.strawsonAntiAdditive_horizonCounterfactual`: the counterfactual is Strawson
  anti-additive in its antecedent.
* `Conditional.antitone_posExt_horizonCounterfactual_iff`: strengthening the antecedent is
  classically valid only where no horizon meets the consequent.

## Implementation notes

The admissibility of the horizon with respect to an ordering source, a condition on the context
that does not mention the antecedent, is left to the caller. The
consequent is evaluated at the horizon-world.

## References

* [von-fintel-1999]
* [von-fintel-2000]
-/

@[expose] public section

namespace Conditional

variable {I W : Type*} (horizon : I → Set W) (p q : Set W)

open Classical in
/-- The **modal-horizon counterfactual** *if p, would q* presupposes that the horizon admits `p` and
asserts the strict conditional over the horizon ([von-fintel-1999]'s (82) and (83)). -/
noncomputable def horizonCounterfactual : I → Trivalent :=
  Trivalent.condEvent (fun i ↦ (horizon i ∩ p).Nonempty) (· ∈ strictImp horizon p q)

variable {horizon p q} {i : I}

@[simp] theorem horizonCounterfactual_eq_undefined_iff :
    horizonCounterfactual horizon p q i = .undefined ↔ ¬ (horizon i ∩ p).Nonempty := by
  simp [horizonCounterfactual]

@[simp] theorem horizonCounterfactual_eq_true_iff :
    horizonCounterfactual horizon p q i = .true ↔ (horizon i ∩ p).Nonempty ∧ horizon i ∩ p ⊆ q := by
  simp [horizonCounterfactual]

@[simp] theorem horizonCounterfactual_eq_false_iff :
    horizonCounterfactual horizon p q i = .false ↔
      (horizon i ∩ p).Nonempty ∧ ¬ horizon i ∩ p ⊆ q := by
  simp [horizonCounterfactual]

theorem exists_mem_of_horizonCounterfactual_eq_true
    (h : horizonCounterfactual horizon p q i = .true) :
    ∃ w ∈ horizon i, w ∈ p ∧ w ∈ q :=
  let ⟨⟨w, hw⟩, hs⟩ := horizonCounterfactual_eq_true_iff.1 h
  ⟨w, hw.1, hw.2, hs hw⟩

end Conditional

/-! ### Conditional antecedents -/

namespace Conditional

open Presupposition Trivalent

variable {I W : Type*} (horizon : I → Set W) (q : Set W)

open Classical in
/-- The modal-horizon counterfactual is Strawson anti-additive in its antecedent ([gajewski-2011],
Appendix 1). -/
theorem strawsonAntiAdditive_horizonCounterfactual :
    StrawsonAntiAdditive (horizonCounterfactual horizon · q) :=
  .condEvent (a := fun p i ↦ i ∈ strictImp horizon p q)
    fun p p' ↦ funext fun i ↦ propext <| by
      show i ∈ strictImp horizon (p ∪ p') q ↔ i ∈ strictImp horizon p q ∧ i ∈ strictImp horizon p' q
      rw [strictImp_union_left]
      exact Iff.rfl

variable {horizon q} {i : I}

/-- Strengthening the antecedent is not classically valid, since a strengthened antecedent can
fall outside the horizon ([von-fintel-1999], §4.3). -/
theorem not_antitone_posExt_horizonCounterfactual (h : (horizon i ∩ q).Nonempty) :
    ¬ Antitone fun p ↦ Trivalent.posExt (horizonCounterfactual horizon p q) :=
  let ⟨w, hw⟩ := h
  not_antitone_posExt (p := ∅) (q := {w}) (w := i) (Set.empty_subset _)
    (by simpa [Set.inter_singleton_nonempty, hw.1] using hw.2) (by simp)

/-- Strengthening the antecedent is classically valid if and only if no horizon meets the
consequent. -/
theorem antitone_posExt_horizonCounterfactual_iff :
    (Antitone fun p ↦ Trivalent.posExt (horizonCounterfactual horizon p q)) ↔
      ∀ i, Disjoint (horizon i) q := by
  refine ⟨fun h i ↦ Set.disjoint_iff_inter_eq_empty.2 <| Set.not_nonempty_iff_eq_empty.1 fun hn ↦
    not_antitone_posExt_horizonCounterfactual hn h, fun h p p' _ i hi ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, hs⟩ := horizonCounterfactual_eq_true_iff.1 hi
  exact ((h i).notMem_of_mem_left hw.1 (hs hw)).elim

theorem not_strawsonMonotone_horizonCounterfactual (h : (horizon i ∩ q).Nonempty)
    (h' : ¬ horizon i ⊆ q) : ¬ StrawsonMonotone (horizonCounterfactual horizon · q) :=
  let ⟨w, hw⟩ := h
  let ⟨w', hw', hq'⟩ := Set.not_subset.1 h'
  not_strawsonMonotone (p := {w}) (q := {w, w'}) (w := i) (by simp)
    (by simpa [Set.inter_singleton_nonempty, hw.1] using hw.2)
    (horizonCounterfactual_eq_false_iff.2
      ⟨⟨w, hw.1, by simp⟩, fun hs ↦ hq' (hs ⟨hw', by simp⟩)⟩)

/-- The counterfactual is Strawson upward entailing in its antecedent only where each horizon
lies within the consequent or misses it. -/
theorem strawsonMonotone_horizonCounterfactual_iff :
    StrawsonMonotone (horizonCounterfactual horizon · q) ↔
      ∀ i, horizon i ⊆ q ∨ Disjoint (horizon i) q := by
  refine ⟨fun h i ↦ or_iff_not_imp_left.2 fun hs ↦ Set.disjoint_iff_inter_eq_empty.2 <|
    Set.not_nonempty_iff_eq_empty.1 fun hn ↦ not_strawsonMonotone_horizonCounterfactual hn hs h,
    fun h ↦ strawsonMonotone_iff_strawsonEntails.2 fun p p' hpp' i hi _ ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, hs⟩ := horizonCounterfactual_eq_true_iff.1 hi
  have hsub := (h i).resolve_right fun hd ↦ hd.notMem_of_mem_left hw.1 (hs hw)
  exact horizonCounterfactual_eq_true_iff.2
    ⟨⟨w, hw.1, hpp' hw.2⟩, Set.inter_subset_left.trans hsub⟩

/-! ### Strength of negation -/

open Negation

/-- The modal horizon and the consequent of a counterfactual. -/
structure Horizon where
  /-- The evaluation indices. -/
  I : Type
  /-- The worlds. -/
  W : Type
  /-- The modal horizon. -/
  horizon : I → Set W
  /-- The consequent. -/
  q : Set W

/-- A conditional, as a function of its antecedent. -/
noncomputable abbrev antecedent (p : Horizon) : Set p.W → p.I → Trivalent :=
  fun P ↦ horizonCounterfactual p.horizon P p.q

theorem not_strawsonMonotone_antecedent :
    ¬ ∀ p, StrawsonMonotone (antecedent p) :=
  not_forall.2 ⟨⟨Unit, Bool, fun _ ↦ .univ, {Bool.true}⟩,
    not_strawsonMonotone_horizonCounterfactual (i := ()) ⟨Bool.true, by simp⟩ (by simp)⟩

/-- The antecedent of a conditional is anti-additive if its presupposition is granted. -/
theorem strawsonAntiAdditive_antecedent :
    ∀ p, StrawsonAntiAdditive (antecedent p) :=
  fun p ↦ strawsonAntiAdditive_horizonCounterfactual p.horizon p.q

theorem strawsonAntitone_antecedent : ∀ p, StrawsonAntitone (antecedent p) :=
  fun p ↦ (strawsonAntiAdditive_antecedent p).strawsonAntitone

/-- The antecedent of a conditional is not monotone decreasing if its presupposition is counted. -/
theorem not_hasStrength_antecedent :
    ¬ ∀ p, HasStrength (fun x ↦ Trivalent.posExt (antecedent p x))
      .monotoneDecreasing := fun h ↦
  not_antitone_posExt_horizonCounterfactual (i := ()) ⟨(), by simp⟩
    (h ⟨Unit, Unit, fun _ ↦ .univ, .univ⟩)

end Conditional
