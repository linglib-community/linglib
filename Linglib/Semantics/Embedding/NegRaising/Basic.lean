/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Modal.Defs
public import Linglib.Logic.Modal.Square
public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Negation.Strength.Hom
public import Linglib.Semantics.Polarity.Strawson

/-!
# Neg-raising predicates

A *neg-raising predicate* such as *think* or *want* quantifies universally over a modal base, and
its negation is understood as the predicate applied to the negated complement. *Ann doesn't think it
is raining* is understood as *Ann thinks it isn't raining*.

The *excluded middle* of a modal base about a proposition says that the proposition holds throughout
the base or fails throughout it. Together with the negated universal it gives the lowered reading.
On the presuppositional account the predicate presupposes the excluded middle, and on the scalar
account the excluded middle is an alternative to the predicate.

The predicate and its negations are the corners of a modal square of opposition, and the excluded
middle says that one of the two universal corners holds. That a denied universal then amounts to the
opposite universal is a property of every classical square of opposition.

## Main definitions

* `NegRaising.excludedMiddle`: the excluded middle of a modal base about a proposition.
* `NegRaising.box`: the presuppositional neg-raising predicate.
* `NegRaising.negation`: its negation.

## Main results

* `NegRaising.compl_excludedMiddle`: the excluded middle fails in the middle of the modal square.
* `NegRaising.compl_core_inter_excludedMiddle`: a failed universal, with the excluded middle, is the
  universal of the negation.
* `NegRaising.posExt_negation_sup`: a negated neg-raising predicate is anti-additive in its
  complement.
* `NegRaising.hasStrength_superordinateNegation_iff`: it is no stronger than anti-additive.

## Implementation notes

* `NegRaising.box` takes a second relation besides the modal base, giving the worlds at which
  the complement's own presupposition must hold. For *think* and for *want* these are the
  subject's belief worlds: the complement's presupposition is inherited as a belief of the subject.
* The excluded middle of `NegRaising.box` is taken about the truth set of the complement, so a
  complement's own presupposition is cancelled inside it and projects only through the second
  relation.

## References

* [bartsch-1973]
* [horn-2001]
* [karttunen-peters-1979]
* [gajewski-2007]
* [romoli-2013b]
-/

@[expose] public section

namespace NegRaising

open ModalLogic SetRel

variable {W : Type*} {R H : SetRel W W} {φ : W → Trivalent} {p : Set W} {w : W}

/-! ### The excluded middle -/

/-- The **excluded middle** of a modal base about a proposition says that the proposition holds
throughout the modal base or fails throughout it. -/
def excludedMiddle (R : SetRel W W) (p : Set W) : Set W := R.core p ∪ R.core pᶜ

@[simp] theorem mem_excludedMiddle : w ∈ excludedMiddle R p ↔ w ∈ R.core p ∨ w ∈ R.core pᶜ :=
  .rfl

theorem core_subset_excludedMiddle (R : SetRel W W) (p : Set W) :
    R.core p ⊆ excludedMiddle R p :=
  Set.subset_union_left

/-- The excluded middle fails where the proposition and its negation are both possible, which is the
middle of the modal square of opposition. -/
theorem compl_excludedMiddle (R : SetRel W W) (p : Set W) :
    (excludedMiddle R p)ᶜ = (square R p).I ∩ (square R p).O := by
  rw [excludedMiddle, Set.compl_union, compl_core, compl_core_compl, Set.inter_comm]
  rfl

/-- A universal that fails, with the excluded middle, is the universal of the negation over a
nonempty modal base. -/
theorem compl_core_inter_excludedMiddle (R : SetRel W W) (p : Set W) :
    (R.core p)ᶜ ∩ excludedMiddle R p = R.dom ∩ R.core pᶜ := by
  grind [excludedMiddle]

/-- If no modal base is empty, then a universal that fails, with the excluded middle, is the
universal of the negation. The inference is Bartsch's, and it holds in every square of
opposition with the classical relations ([bartsch-1973], [horn-2001]). -/
theorem compl_core_inter_excludedMiddle_of_leftTotal (hR : Relator.LeftTotal (· ~[R] ·))
    (p : Set W) : (R.core p)ᶜ ∩ excludedMiddle R p = R.core pᶜ :=
  compl_core R p ▸ (squareRelations_square_iff.2 hR).inf_O_sup_AE

/-! ### The presuppositional account -/

open Classical in
/-- The **presuppositional neg-raising predicate** over the modal base `R` asserts the complement
throughout `R`. It presupposes the excluded middle of `R` about the complement's truth set, and that
the complement's presupposition holds throughout `H` ([gajewski-2007]). -/
noncomputable def box (R H : SetRel W W) (φ : W → Trivalent) : W → Trivalent :=
  Trivalent.condEvent
    (fun w ↦ □[H] (φ · ≠ .undefined) w ∧ (□[R] (φ · = .true) w ∨ □[R] (φ · ≠ .true) w))
    (□[R] (φ · = .true))

open Classical in
theorem box_ne_undefined_iff :
    box R H φ w ≠ .undefined ↔
      w ∈ H.core (Trivalent.dom φ) ∧ w ∈ excludedMiddle R (Trivalent.posExt φ) :=
  (not_congr Trivalent.condEvent_eq_undefined_iff).trans not_not

theorem box_eq_false_iff :
    box R H φ w = .false ↔
      □[H] (φ · ≠ .undefined) w ∧ (∃ u, w ~[R] u) ∧ □[R] (φ · ≠ .true) w := by
  simp only [box, Trivalent.condEvent_eq_false_iff]
  refine ⟨fun ⟨⟨hH, hEM⟩, hna⟩ ↦ ⟨hH, ?_, hEM.resolve_left hna⟩,
    fun ⟨hH, ⟨u, hu⟩, hbox⟩ ↦ ⟨⟨hH, .inr hbox⟩, fun hall ↦ hbox u hu (hall u hu)⟩⟩
  by_contra hne
  push Not at hne
  exact hna fun u hu ↦ absurd hu (hne u)

theorem box_self_eq_false_iff :
    box R R φ w = .false ↔ (∃ u, w ~[R] u) ∧ □[R] (φ · = .false) w := by
  rw [box_eq_false_iff]
  refine ⟨fun ⟨hH, hne, hb⟩ ↦ ⟨hne, fun u hu ↦ ?_⟩,
    fun ⟨hne, hb⟩ ↦ ⟨fun u hu ↦ by simp [hb u hu], hne, fun u hu ↦ by simp [hb u hu]⟩⟩
  have := hH u hu
  have := hb u hu
  cases h : φ u <;> simp_all

open Classical in
/-- The **negation** of the presuppositional predicate, with a complement that presupposes
nothing. -/
noncomputable def negation (R H : SetRel W W) (p : Set W) : W → Trivalent :=
  (box R H fun u ↦ Trivalent.ofProp (u ∈ p))ᶜ

/-- A negated neg-raising predicate is true exactly where the modal base is nonempty and lies
outside the complement. -/
theorem posExt_negation (R H : SetRel W W) (p : Set W) :
    Trivalent.posExt (negation R H p) = R.dom ∩ R.core pᶜ := by
  ext w
  simp [negation, box_eq_false_iff, Box]

theorem posExt_negation_univ (R H : SetRel W W) :
    Trivalent.posExt (negation R H Set.univ) = ∅ := by
  rw [posExt_negation, Set.compl_univ]
  exact Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, hu⟩, h⟩ ↦ h hu

/-- A negated neg-raising predicate is anti-additive in its complement. -/
theorem posExt_negation_sup (R H : SetRel W W) (p q : Set W) :
    Trivalent.posExt (negation R H (p ⊔ q)) =
      Trivalent.posExt (negation R H p) ⊓ Trivalent.posExt (negation R H q) := by
  simp only [posExt_negation, Set.compl_union, core_inter]
  exact Set.inter_inter_distrib_left ..

/-! ### Strength of negation -/

open Negation Presupposition

/-- The modal base of a neg-raising attitude and the alternatives into which the presupposition
of its complement projects. -/
structure Bases where
  /-- The worlds. -/
  W : Type
  /-- The modal base. -/
  R : SetRel W W
  /-- The alternatives into which the presupposition of the complement projects. -/
  H : SetRel W W

/-- Negation over a neg-raising attitude, as a function of the complement. -/
noncomputable abbrev superordinateNegation (p : Bases) : Set p.W → p.W → Trivalent :=
  negation p.R p.H

/-- Negation over a neg-raising attitude is anti-additive and no stronger, since it is false of
every complement where the modal base is empty. -/
theorem hasStrength_superordinateNegation_iff {s : Negation.Strength} :
    (∀ p, HasStrength (fun x ↦ Trivalent.posExt (superordinateNegation p x)) s)
      ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le (fun p ↦ posExt_negation_sup p.R p.H) fun s hs h ↦ by
    obtain rfl : s = .antimorphic := by revert hs; cases s <;> decide
    have := (h ⟨Unit, ∅, ∅⟩).map_bot
    simpa [posExt_negation] using congrArg (() ∈ ·) this

theorem not_strawsonMonotone_superordinateNegation :
    ¬ ∀ p, StrawsonMonotone (superordinateNegation p) :=
  not_forall.2 ⟨⟨Unit, .univ, .univ⟩, Presupposition.not_strawsonMonotone (w := ())
    (Set.empty_subset Set.univ)
    (by simp [negation, box_eq_false_iff, ModalLogic.Box])
    (by simp [negation, box, ModalLogic.Box])⟩

end NegRaising
