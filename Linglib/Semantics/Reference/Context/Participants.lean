module

public import Linglib.Semantics.Reference.Context.Basic
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Basic.Rel
public import Linglib.Semantics.Mereology.Atomic

/-!
# The participants of a referent

At a context of utterance the *participants* of a referent are the discourse roles whose holders are
part of it. The participants of Ann and Bo, when Ann speaks to Bo, are the speaker and the
addressee, and a referent is of the first person if the speaker is part of it.

Forming a group from two referents is their sum. If each holder is an individual, the participants
of a sum are those of its summands, so the person of a coordination is a function of the persons of
its conjuncts.

Harbour's spatial head locates a referent in the vicinity of another. It relates a set of
participants to the referents near one with those participants.

## Main definitions

* `SpeechAct.Context.participants`: the participants of a referent.
* `SpeechAct.Context.participantsHom`: the participants as a map that preserves sums.
* `SpeechAct.Context.near`: the relation locating a referent at a participant set when it is in the
  vicinity of a referent with those participants.

## Main results

* `SpeechAct.Context.participants_sup_iff`: the participants of a sum are those of its summands if
  and only if a holder is part of a sum only by being part of a summand.

## Implementation notes

Harbour leaves the referent that anchors a vicinity free. `SpeechAct.Context.near` closes it
existentially, his reading of English *here* as the vicinity of any group containing the speaker.

## References

* [dalrymple-kaplan-2000]
* [harbour-2016]
-/

@[expose] public section

namespace SpeechAct.Context

variable {W E P T : Type*} [PartialOrder E] (c : Context W E P T) (x : E)

open Classical in
/-- The **participants** of a referent at a context are the discourse roles whose holders are part
of it. -/
noncomputable def participants : Finset SpeechAct.Role :=
  Finset.univ.filter fun r ↦ c.holder r ≤ x

variable {c x} in
theorem mem_participants {r : SpeechAct.Role} : r ∈ c.participants x ↔ c.holder r ≤ x := by
  simp [participants]

@[simp] theorem speaker_mem_participants : .speaker ∈ c.participants x ↔ c.agent ≤ x :=
  mem_participants

@[simp] theorem addressee_mem_participants :
    .addressee ∈ c.participants x ↔ c.addressee ≤ x :=
  mem_participants

/-! ### Group formation -/

section SemilatticeSup

variable {W E P T : Type*} [SemilatticeSup E] (c : Context W E P T)

theorem monotone_participants : Monotone c.participants :=
  fun _ _ h _ hr ↦ mem_participants.2 ((mem_participants.1 hr).trans h)

/-- The participants of every sum are those of its summands if and only if each role's holder is
part of a sum only by being part of a summand. -/
theorem participants_sup_iff :
    (∀ x y, c.participants (x ⊔ y) = c.participants x ∪ c.participants y) ↔
      ∀ r ⦃x y⦄, c.holder r ≤ x ⊔ y → c.holder r ≤ x ∨ c.holder r ≤ y := by
  refine ⟨fun h r x y hr ↦ ?_, fun h x y ↦ ?_⟩
  · have := mem_participants.2 hr
    rw [h, Finset.mem_union] at this
    exact this.imp mem_participants.1 mem_participants.1
  · ext r
    simp only [mem_participants, Finset.mem_union]
    exact ⟨fun hr ↦ h r hr, fun hr ↦ hr.elim le_sup_of_le_left le_sup_of_le_right⟩

variable (h : ∀ r ⦃x y⦄, c.holder r ≤ x ⊔ y → c.holder r ≤ x ∨ c.holder r ≤ y)

/-- The participants of a referent as a map that preserves sums. -/
noncomputable def participantsHom : SupHom E (Finset SpeechAct.Role) where
  toFun := c.participants
  map_sup' := c.participants_sup_iff.2 h

@[simp] theorem participantsHom_apply (x : E) : c.participantsHom h x = c.participants x := rfl

end SemilatticeSup

/-! ### Vicinity -/

section Vicinity

open scoped SetRel

/-- The referents whose participants form one of the sets `S` are the image of `S` under the
relation of a referent to its participants. -/
theorem image_inv_graph_participants (S : Set (Finset SpeechAct.Role)) :
    (Function.graph c.participants).inv.image S = c.participants ⁻¹' S := by
  rw [SetRel.image_inv, Set.preimage_eq]

/-- At a context, a referent is near a participant set when it is in the vicinity `χ` of a
referent with those participants: Harbour's spatial head applied to a person. -/
noncomputable def near (χ : SetRel E E) : SetRel (Finset SpeechAct.Role) E :=
  (Function.graph c.participants).inv ○ χ

@[simp] theorem image_near (χ : SetRel E E) (S : Set (Finset SpeechAct.Role)) :
    (c.near χ).image S = χ.image (c.participants ⁻¹' S) := by
  rw [SpeechAct.Context.near, SetRel.image_comp, c.image_inv_graph_participants]

end Vicinity

end SpeechAct.Context
