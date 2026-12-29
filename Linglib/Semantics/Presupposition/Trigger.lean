/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Modal.Defs
public import Linglib.Logic.Trivalent.Part
public import Linglib.Logic.Trivalent.Proposition

/-!
# Presupposition triggers

A *presupposition trigger* is an expression that gives a sentence a presupposition. A sentence with
a presupposition denotes a trivalent proposition `p : W → Trivalent`, defined where its
presupposition holds. The presupposition of `p` is `Trivalent.dom p`, and the sentence that
presupposes `A` and asserts `B` denotes the conditional event `Trivalent.condEvent A B`. We define
the denotations of sentences with definite descriptions, with factive predicates and with *again*,
and two classifications of triggers.

A trigger is *hard* or *soft* according to whether a context can suspend its presupposition, and a
factive predicate is a *true factive* or a *semi-factive*.

The trigger *again* takes a predicate `P` of eventualities. It asserts `P` of an eventuality and
presupposes that `P` holds of an earlier one. The eventualities may be events, states or times, so
the relation of an eventuality to the earlier ones is a parameter `R`. Over times, with `R` the
relation to earlier times, the presupposition is the past of tense logic. *Again* is *repetitive*
when it modifies a change-of-state predicate and *restitutive* when it modifies the result state
inside that predicate.

A compound sentence need not inherit the presuppositions of its parts.

Examples [heim-1983]: (1); (2); (3)

Negation preserves a presupposition.

Examples [beaver-2001]: E168; E169

## Main definitions

* `Hardness`: hard and soft triggers.
* `Factivity`: true factives and semi-factives.
* `presupOfReferent`: the sentence that asserts `scope` of the partial `referent`.
* `factive`: the sentence that presupposes `p` and asserts the attitude `att` toward it.
* `again`: the trivalent proposition that asserts `P` and presupposes an earlier eventuality of
  which `P` holds.

## Implementation notes

There is no class for non-factive predicates. A lexical entry carries an `Option Factivity`, and
`none` means that no class is recorded.

Von Stechow's entry for *again* requires the earlier eventuality to be a maximal one of which `P`
holds. There is no such condition here, so the earlier eventuality may be an earlier part of one
unbroken stretch.

## References

* [abusch-2002]
* [abusch-2010]
* [beaver-2001]
* [beavers-koontz-garboden-2020]
* [heim-1983]
* [karttunen-1971b]
* [kiparsky-kiparsky-1970]
* [von-stechow-1996]
-/

@[expose] public section

namespace Presupposition

/-! ### Classes of triggers -/

/-- A presupposition trigger is hard or soft ([abusch-2002], [abusch-2010]). -/
inductive Hardness where
  /-- A hard trigger, such as *too*, *again* or a cleft, keeps its presupposition in a context that
  leaves it open. -/
  | hard
  /-- The presupposition of a soft trigger, such as *stop*, *know* or *win*, can be suspended in
  context. -/
  | soft
  deriving DecidableEq, Repr

/-- A factive predicate is a true factive or a semi-factive ([karttunen-1971b]). -/
inductive Factivity where
  /-- The complement of a true factive, such as *regret* or *forget*, follows even from the
  possibility of the sentence. -/
  | full
  /-- The complement of a semi-factive, such as *realize* or *discover*, follows only from the
  sentence and its negation. -/
  | semi
  deriving DecidableEq, Repr

/-! ### Definite descriptions -/

section Referent

open Classical Trivalent

variable {W : Type*}

/-- The sentence that asserts `scope` of a partial `referent` has the value of the scope at the
referent, and is undefined where there is no referent. The referent of a definite description is
given by the iota operator over its restrictor. -/
noncomputable def presupOfReferent {E : Type*} (referent : W → Part E) (scope : E → W → Prop) :
    W → Trivalent :=
  fun w ↦ Trivalent.ofPart ((referent w).map (scope · w))

section PresupOfReferent

variable {E : Type*} {referent : W → Part E} {scope : E → W → Prop} {w : W}

@[simp] theorem presupOfReferent_eq_undefined_iff :
    presupOfReferent referent scope w = .undefined ↔ ¬ (referent w).Dom := by
  simp [presupOfReferent]

@[simp] theorem presupOfReferent_eq_true_iff :
    presupOfReferent referent scope w = .true ↔ ∃ e ∈ referent w, scope e w := by
  simp only [presupOfReferent, Trivalent.ofPart_eq_true_iff, Part.mem_map_iff, eq_iff_iff]
  exact ⟨fun ⟨_, ⟨e, he, h⟩, ha⟩ ↦ ⟨e, he, h.2 ha⟩, fun ⟨e, he, h⟩ ↦ ⟨_, ⟨e, he, .rfl⟩, h⟩⟩

@[simp] theorem presupOfReferent_eq_false_iff :
    presupOfReferent referent scope w = .false ↔ ∃ e ∈ referent w, ¬ scope e w := by
  simp only [presupOfReferent, Trivalent.ofPart_eq_false_iff, Part.mem_map_iff, eq_iff_iff]
  exact ⟨fun ⟨_, ⟨e, he, h⟩, ha⟩ ↦ ⟨e, he, fun hs ↦ ha (h.1 hs)⟩,
    fun ⟨e, he, h⟩ ↦ ⟨_, ⟨e, he, .rfl⟩, h⟩⟩

/-- Negating the scope of a definite negates the sentence and leaves its presupposition. -/
theorem presupOfReferent_not :
    presupOfReferent referent (fun e w ↦ ¬ scope e w) w = (presupOfReferent referent scope w)ᶜ :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp) (by simp)

theorem presupOfReferent_of_mem {e : E} (h : e ∈ referent w) :
    presupOfReferent referent scope w = Trivalent.ofProp (scope e w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff
    (by simpa using Part.dom_iff_mem.2 ⟨e, h⟩)
    (by simpa using ⟨fun ⟨_, he', hs⟩ ↦ Part.mem_unique he' h ▸ hs, fun hs ↦ ⟨e, h, hs⟩⟩)

theorem presupOfReferent_of_not_dom (h : ¬ (referent w).Dom) :
    presupOfReferent referent scope w = .undefined :=
  presupOfReferent_eq_undefined_iff.2 h

end PresupOfReferent

end Referent

/-! ### Factive predicates

A factive predicate, such as *know* or *regret*, presupposes its complement and asserts an attitude
toward it. The attitude is arbitrary. -/

section Factive

open Classical Trivalent

variable {W : Type*}

/-- The sentence of a factive predicate presupposes the complement `p` and asserts the attitude
`att` toward it ([kiparsky-kiparsky-1970]). -/
noncomputable def factive (att : (W → Prop) → W → Prop) (p : W → Prop) : W → Trivalent :=
  condEvent p (att p)

variable {att : (W → Prop) → W → Prop} {p : W → Prop} {w : W}

@[simp] theorem factive_eq_true_iff : factive att p w = .true ↔ p w ∧ att p w := by
  simp [factive]

@[simp] theorem factive_eq_false_iff : factive att p w = .false ↔ p w ∧ ¬ att p w := by
  simp [factive]

@[simp] theorem factive_eq_undefined_iff : factive att p w = .undefined ↔ ¬ p w := by
  simp [factive]

theorem posExt_factive (att : (W → Prop) → W → Prop) (p : W → Prop) :
    posExt (factive att p) = {w | (att ⊓ id) p w} := by
  ext w
  simp [and_comm]

end Factive

/-! ### Repetitive *again* -/

section Again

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

end Again

end Presupposition
