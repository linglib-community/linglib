/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.ArgumentFrame.Basic
public import Linglib.Syntax.Category.Complementizer.Basic

/-!
# Frames and complementizers

Which complementizers a clausal position takes. A clausal position and a complementizer each have
a selection, the complement types, sentence types, and subject realizations of a clause, and a
position takes a complementizer when the two selections are compatible: some clause is admitted by
both. If the position records what introduces its clause, the complementizer must be that marker.
A frame takes a complementizer when some complement does. A complement whose subject is
unpronounced takes no complementizer requiring a pronounced one, as *for* requires an overt
accusative subject. The selection of a valency is in `Syntax/Category/Verb/Takes.lean`.

Taking is monotone in the position and in the frame, so a predicate recorded more specifically
takes no more complementizers than before. That a position takes a complementizer says that no
recorded property of either rules the pair out, and that it does not says that one does.

Two complementizers with the same selection are taken by the same positions, unless a position
records its marker. Italian *di* and *a* both introduce an infinitive, and the verbs that take one
and not the other record which.

## Main definitions

* `ArgumentFrame.Position.Takes`: a position takes a complementizer.
* `ArgumentFrame.Takes`: a frame takes a complementizer.

## Main results

* `ArgumentFrame.Position.Takes.mono`, `ArgumentFrame.Takes.mono`: a position or a frame takes
  whatever a more specific one takes.
* `ArgumentFrame.Position.exists_takes_iff`: some position takes a complementizer exactly when its
  selection admits a clause.

## References

* [noonan-2007]
-/

@[expose] public section

namespace ArgumentFrame.Position

variable {p q : Position} {z : Complementizer}

/-- The position takes the complementizer `z` when it is clausal, some clause is admitted by both
its selection and `z`'s, and `z` is the marker it records, if it records one. -/
def Takes (p : Position) (z : Complementizer) : Prop :=
  p.IsClausal ∧ p.selection.Compatible z.toSelection ∧ ∀ m ∈ p.marker?, m = some z.toMarker

instance : Decidable (p.Takes z) := inferInstanceAs (Decidable (_ ∧ _))

/-- A position takes whatever a more specific position takes. -/
theorem Takes.mono (hpq : p ≤ q) (h : p.Takes z) : q.Takes z :=
  ⟨(kind_eq_of_le hpq).symm.trans h.1, h.2.1.mono (selection_mono hpq) le_rfl,
    fun m hm ↦ h.2.2 m (hpq.2.2.2.2.1 m hm)⟩

/-- Some position takes a complementizer exactly when its selection admits a clause. -/
theorem exists_takes_iff : (∃ p : Position, p.Takes z) ↔ z.toSelection.admits.Nonempty := by
  rw [← Clause.Selection.top_compatible_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.2.1.mono le_top le_rfl,
    fun h ↦ ⟨.clausal, rfl, h, by simp [marker?]⟩⟩

end ArgumentFrame.Position

namespace ArgumentFrame

variable {fr fr' : ArgumentFrame} {z : Complementizer}

/-- The frame takes `z` when some complement does. -/
def Takes (fr : ArgumentFrame) (z : Complementizer) : Prop :=
  ∃ p ∈ fr.complements, p.Takes z

instance : Decidable (fr.Takes z) := inferInstanceAs (Decidable (∃ p ∈ fr.complements, _))

/-- A frame takes whatever a more specific frame takes. -/
theorem Takes.mono (hle : fr ≤ fr') (h : fr.Takes z) : fr'.Takes z := by
  obtain ⟨p, hp, ht⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hl := hle.2.length_eq
  exact ⟨_, List.getElem_mem (hl ▸ hi), ht.mono (hle.2.get hi (hl ▸ hi))⟩

/-- A frame taking a complementizer has a clausal complement. -/
theorem Takes.hasClausal (h : fr.Takes z) : fr.HasClausal :=
  h.imp fun _ ⟨hp, ht⟩ ↦ ⟨hp, ht.1⟩

end ArgumentFrame
