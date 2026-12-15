module

public import Linglib.Semantics.Aspect.Viewpoint.Basic

/-!
# Actuality entailments

In French *Jane a pu prendre le train* 'Jane could take the train', with a perfective modal,
entails that Jane took the train. The entailment depends on the scope of the modal and aspect.
Aspect binds the event and places it in the world of evaluation. If the modal is in the scope of
aspect, the sentence says of an event that occurs in that world that it is a train-taking in some
accessible world. If the modal has scope over aspect, the event is only placed in an accessible
world.

Let `O` relate events to the worlds they occur in and let `P v e` say that `e` is a `P`-event in
`v`. The description `P` is *preserved* along `O` when an event that is a `P`-event in one of the
worlds it occurs in is a `P`-event in all of them. We show that a modal in the scope of aspect then
has an actuality entailment, for every accessibility relation `R` from events to worlds, and that
preservation is necessary for this. If the world of evaluation is accessible, then possibility adds
nothing to the sentence without the modal, and necessity adds that the event occurs in every
accessible world.

## Main definitions

* `Actuality.Preserved`: an event described by `P` in one world it occurs in is so described in all.

## Main results

* `Actuality.preserved_iff`: a description is preserved iff every event that is possibly described
  by it is actually described by it.
* `Actuality.Preserved.diamond_iff`, `Actuality.Preserved.box_iff`: possibility and necessity of a
  preserved description, where the world of evaluation is accessible.
* `Actuality.Preserved.viewpoint_diamond_le`: the actuality entailment of a possibility modal in the
  scope of aspect.

## Implementation notes

An event can occur in several worlds. Where each event is part of one world and has counterparts in
others, `O` relates an event to the worlds that contain a counterpart of it. The modal with scope
over aspect has no definition or theorem here, since it is the modal applied to the sentence
without it.

## References

* [hacquard-2009]
* [hacquard-2010]
* [bhatt-1999]
-/

@[expose] public section

namespace Actuality

open ModalLogic Aspect
open scoped SetRel

variable {E W T : Type*} {O R : SetRel E W} {P : W → E → Prop} {e : E} {w : W}

/-- The description `P` is preserved along `O` if an event that is a `P`-event in one of the worlds
it occurs in is a `P`-event in all of them. -/
def Preserved (O : SetRel E W) (P : W → E → Prop) : Prop :=
  ∀ ⦃e v w⦄, e ~[O] v → e ~[O] w → P v e → P w e

theorem Preserved.of_diamond (hP : Preserved O P) (hw : e ~[O] w)
    (h : ◇[R] (fun v ↦ e ~[O] v ∧ P v e) e) : P w e :=
  let ⟨_, _, hv, hp⟩ := h
  hP hv hw hp

/-- A description is preserved exactly when every event that is possibly described by it is so
described in each world it occurs in. -/
theorem preserved_iff : Preserved O P ↔ ∀ e w, e ~[O] w → ◇[O] (P · e) e → P w e :=
  ⟨fun hP _ _ hw ⟨_, hv, hp⟩ ↦ hP hv hw hp, fun h e _ w hv hw hp ↦ h e w hw ⟨_, hv, hp⟩⟩

/-- Possibility of a preserved description is the description itself. -/
theorem Preserved.diamond_iff (hP : Preserved O P) (hw : e ~[O] w) (hR : e ~[R] w) :
    ◇[R] (fun v ↦ e ~[O] v ∧ P v e) e ↔ P w e :=
  ⟨hP.of_diamond hw, fun hp ↦ ⟨w, hR, hw, hp⟩⟩

/-- Necessity of a preserved description is the description together with the occurrence of the
event in every accessible world. -/
theorem Preserved.box_iff (hP : Preserved O P) (hw : e ~[O] w) (hR : e ~[R] w) :
    □[R] (fun v ↦ e ~[O] v ∧ P v e) e ↔ P w e ∧ □[R] (e ~[O] ·) e :=
  ⟨fun h ↦ ⟨(h w hR).2, fun v hv ↦ (h v hv).1⟩, fun h v hv ↦ ⟨h.2 v hv, hP hw (h.2 v hv) h.1⟩⟩

variable [LinearOrder T] {τ : E → NonemptyInterval T} {A : IntervalAlgebra}

/-- A possibility modal in the scope of aspect entails the sentence without it, if the description
is preserved. -/
theorem Preserved.viewpoint_diamond_le (hP : Preserved O P) :
    viewpoint A τ (fun e ↦ e ~[O] w ∧ ◇[R] (fun v ↦ e ~[O] v ∧ P v e) e) ≤
      viewpoint A τ fun e ↦ e ~[O] w ∧ P w e :=
  fun _ h ↦ let ⟨e, hA, hw, hd⟩ := viewpoint_iff.1 h
    viewpoint_iff.2 ⟨e, hA, hw, hP.of_diamond hw hd⟩

/-- A necessity modal in the scope of aspect entails the sentence without it, if the world of
evaluation is accessible from each event that occurs there. -/
theorem viewpoint_box_le (hR : ∀ e, e ~[O] w → e ~[R] w) :
    viewpoint A τ (fun e ↦ e ~[O] w ∧ □[R] (fun v ↦ e ~[O] v ∧ P v e) e) ≤
      viewpoint A τ fun e ↦ e ~[O] w ∧ P w e :=
  fun _ h ↦ let ⟨e, hA, hw, hb⟩ := viewpoint_iff.1 h
    viewpoint_iff.2 ⟨e, hA, hw, (hb w (hR e hw)).2⟩

end Actuality
