/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Modal.Defs
public import Linglib.Logic.Trivalent.Proposition

/-!
# Repetitive *again*

The presupposition trigger *again* takes a predicate `P` of eventualities. It asserts `P` of an
eventuality and presupposes that `P` holds of an earlier one. The eventualities may be events,
states or times, so the relation of an eventuality to the earlier ones is a parameter `R`. Over
times, with `R` the relation to earlier times, the presupposition is the past of tense logic.

*Again* is *repetitive* when it modifies a change-of-state predicate and *restitutive* when it
modifies the result state inside that predicate.

## Main definitions

* `Presupposition.again`: the trivalent proposition that asserts `P` and presupposes an earlier
  eventuality of which `P` holds.

## Implementation notes

Von Stechow's entry requires the earlier eventuality to be a maximal one of which `P` holds. There
is no such condition here, so the earlier eventuality may be an earlier part of one unbroken
stretch.

## References

* [von-stechow-1996]
* [beavers-koontz-garboden-2020]
-/

@[expose] public section

namespace Presupposition

open ModalLogic

variable {ι : Type*} {R : SetRel ι ι} {P : ι → Prop}

open Classical in
/-- The meaning of *again* asserts `P` of an eventuality and presupposes that `P` holds of some
eventuality that `R` relates it to. -/
noncomputable def again (R : SetRel ι ι) (P : ι → Prop) : ι → Trivalent :=
  Trivalent.condEvent (◇[R] P) P

variable {i : ι}

@[simp] theorem again_eq_undefined_iff :
    again R P i = .undefined ↔ ¬ ◇[R] P i := by simp [again, Trivalent.condEvent_eq_undefined_iff]

theorem again_ne_undefined_iff :
    again R P i ≠ .undefined ↔ ◇[R] P i := again_eq_undefined_iff.not_left

@[simp] theorem again_eq_true_iff :
    again R P i = .true ↔ ◇[R] P i ∧ P i := by simp [again, Trivalent.condEvent_eq_true_iff]

open Classical Bilattice in
theorem again_kLE : again R P i ≤ₖ Trivalent.ofProp (P i) := Trivalent.condEvent_kLE

end Presupposition
