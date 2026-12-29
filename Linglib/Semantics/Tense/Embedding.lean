module

public import Linglib.Semantics.Tense.Defs

/-!
# Embedded tense

A tense embedded under an attitude verb is evaluated from the attitude holder's now. Abusch's *Upper
Limit Constraint* makes that local evaluation time an upper limit for the denotation of tenses, so
the reference time of a tense stands to its local evaluation time in an ordering of the *nonfuture*.
Forward shifting needs an operator such as *woll*, which moves the evaluation time.

In *John said that Mary was ill* the illness may precede the saying or coincide with it. A past
under a past attitude places its reference time before the attitude's now. In a language with the
*Sequence of Tense* rule the embedded past may instead be deleted and read as a zero tense bound to
the now.

## Main definitions

* `Tense.pastUnderPast`: the orderings of an embedded past, which are the past, joined with the
  present where the rule applies.

## Main results

* `Tense.prod_le_nonfuture`: no chain of tenses that each obey the constraint reaches a later time.
* `Tense.pastUnderPast_le_nonfuture`: an embedded past obeys the constraint.
* `Tense.pastUnderPast_eq_nonfuture_iff`: its orderings exhaust the nonfuture if and only if the
  rule applies.
* `Tense.past_mul_pastUnderPast`: on either reading the embedded time precedes the utterance time.

## Implementation notes

The constraint is stated as a presupposition of every tense node, a construal of Heim's that Abusch
accepts. Abusch motivates it by the branching of the future across epistemic alternatives, and
Klecha derives the nonfuture from a doxastic modal base.

## References

* [abusch-1997]
* [heim-1994-comments]
* [ogihara-1996]
-/

@[expose] public section

namespace Tense

open PointAlgebra
open scoped Denotes

/-- No chain of tenses that each obey the Upper Limit Constraint reaches a time after the one
above the chain. -/
theorem prod_le_nonfuture {cs : List PointAlgebra} (h : ∀ C ∈ cs, C ≤ nonfuture) :
    cs.prod ≤ nonfuture := by
  induction cs with
  | nil => exact one_le_nonfuture
  | cons C cs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.prod_cons]
    exact (mul_le_mul' h.1 (ih h.2)).trans nonfuture_mul_nonfuture.le

/-- `pastUnderPast sot` is the orderings an embedded past's reference time may take
against the attitude's now, where `sot` says whether the Sequence of Tense rule can delete it. A
genuine past precedes the now, and a deleted past is a zero tense bound to it. -/
def pastUnderPast (sot : Prop) [Decidable sot] : PointAlgebra :=
  ⟦past⟧ ⊔ if sot then ⟦present⟧ else ⊥

variable {sot : Prop} [Decidable sot]

theorem mem_pastUnderPast {o : Ordering} : o ∈ pastUnderPast sot ↔ o = .lt ∨ sot ∧ o = .eq := by
  by_cases h : sot <;> simp [pastUnderPast, h, mem_past, mem_present]

/-- A time is a reading of a past under a past attitude exactly when it precedes the attitude's
now or, where the Sequence of Tense rule applies, is that now. -/
@[simp] theorem compare_mem_pastUnderPast {T : Type*} [LinearOrder T] (r p : T) :
    compare r p ∈ pastUnderPast sot ↔ r < p ∨ sot ∧ r = p := by
  rw [mem_pastUnderPast, compare_lt_iff_lt, compare_eq_iff_eq]

theorem lt_mem_pastUnderPast : .lt ∈ pastUnderPast sot :=
  mem_pastUnderPast.2 (.inl rfl)

/-- The simultaneous reading of a past under a past is available exactly where the Sequence of
Tense rule applies. -/
@[simp] theorem eq_mem_pastUnderPast_iff : .eq ∈ pastUnderPast sot ↔ sot := by
  simp [mem_pastUnderPast]

theorem pastUnderPast_pos (h : sot) : pastUnderPast sot = nonfuture := by
  simp [pastUnderPast, h, nonfuture_eq_past_sup_present]

theorem pastUnderPast_neg (h : ¬ sot) : pastUnderPast sot = ⟦past⟧ := by
  simp [pastUnderPast, h]

/-- Every reading of a past under a past obeys the Upper Limit Constraint. -/
theorem pastUnderPast_le_nonfuture : pastUnderPast sot ≤ nonfuture := by
  by_cases h : sot
  · exact (pastUnderPast_pos h).le
  · rw [pastUnderPast_neg h, nonfuture_eq_past_sup_present]
    exact le_sup_left

/-- The readings of a past under a past exhaust the Upper Limit Constraint exactly where the
Sequence of Tense rule applies. -/
theorem pastUnderPast_eq_nonfuture_iff :
    pastUnderPast sot = nonfuture ↔ sot :=
  ⟨fun h ↦ eq_mem_pastUnderPast_iff.1 (h ▸ (by decide : Ordering.eq ∈ nonfuture)),
    pastUnderPast_pos⟩

/-- On either reading a past under a past attitude leaves its reference time before the utterance
time, the simultaneous reading through the attitude's own past. -/
@[simp] theorem past_mul_pastUnderPast : ⟦past⟧ * pastUnderPast sot = ⟦past⟧ := by
  by_cases h : sot
  · rw [pastUnderPast_pos h]
    decide
  · rw [pastUnderPast_neg h]
    decide

end Tense
