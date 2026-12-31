/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Temporal.IntervalProperty
public import Linglib.Semantics.Negation.Strength.Hom
public import Mathlib.Order.UpperLower.Closure

/-!
# Before ever

One clause is *before ever* another if some time of the first precedes every time of the second.
This is Anscombe's universal rendering of *before*. *Ann left before Ben arrived* is true on this
rendering if Ann left at a time earlier than every time at which Ben arrived.

A clause holds at some intervals of time. A stative clause that holds throughout `i` has the
property of being a subinterval of `i`, and an accomplishment over `i` the property of being `i`.

## Main definitions

* `Tense.beforeEver`: a time of the first clause precedes every time of the second.

## Main results

* `Tense.beforeEver_iff_not_subset_upperClosure`: *before* is *not yet*.
* `Tense.beforeEver_sup`: *before ever* is anti-additive in its temporal clause.
* `Tense.hasStrength_beforeClause_iff`: it is no stronger than anti-additive.

## References

* [krifka-1989]
* [anscombe-1964]
-/

@[expose] public section

namespace Tense

open Temporal

section Preorder

variable {T : Type*} [Preorder T] {A B : NonemptyInterval T → Prop}

/-- *p* **before ever** *q* holds if a time of `p` precedes every time of `q` ([anscombe-1964]
§IV–V). -/
def beforeEver (A B : NonemptyInterval T → Prop) : Prop :=
  ∃ t ∈ timeTrace A, ∀ t' ∈ timeTrace B, t < t'

theorem beforeEver.exists_notMem (h : beforeEver A B) : ∃ t ∈ timeTrace A, t ∉ timeTrace B :=
  let ⟨t, hA, ht⟩ := h
  ⟨t, hA, fun hB ↦ lt_irrefl t (ht t hB)⟩

theorem beforeEver.anti_right {B' : NonemptyInterval T → Prop} (h : beforeEver A B)
    (hB : timeTrace B' ⊆ timeTrace B) : beforeEver A B' :=
  let ⟨t, ht, hall⟩ := h
  ⟨t, ht, fun t' ht' ↦ hall t' (hB ht')⟩

theorem not_beforeEver_top : ¬ beforeEver A ⊤ := fun h ↦
  let ⟨_, _, ht⟩ := h.exists_notMem
  ht (timeTrace_top (T := T) ▸ trivial)

theorem beforeEver_iff_of_isLeast {m : T} (h : IsLeast (timeTrace B) m) :
    beforeEver A B ↔ ∃ t ∈ timeTrace A, t < m :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ h.lt_iff.symm

theorem beforeEver_eq_right {i : NonemptyInterval T} :
    beforeEver A (· = i) ↔ ∃ j, A j ∧ j.fst < i.fst := by
  rw [beforeEver_iff_of_isLeast (isLeast_timeTrace_eq i)]
  exact ⟨fun ⟨_, ⟨j, hj, ht⟩, hlt⟩ ↦ ⟨j, hj, ht.1.trans_lt hlt⟩,
    fun ⟨j, hj, hlt⟩ ↦ ⟨j.fst, ⟨j, hj, le_rfl, j.fst_le_snd⟩, hlt⟩⟩

end Preorder

variable {T : Type*} [LinearOrder T] {A B C : NonemptyInterval T → Prop}

/-- `A` is before ever `B` if and only if some time of `A` is one at which `B` neither holds nor has
held. -/
theorem beforeEver_iff_not_subset_upperClosure :
    beforeEver A B ↔ ¬ timeTrace A ⊆ upperClosure (timeTrace B) := by
  simp [beforeEver, Set.not_subset]

theorem beforeEver_sup_right : beforeEver A (B ⊔ C) ↔ beforeEver A B ∧ beforeEver A C := by
  refine ⟨fun h ↦ ⟨h.anti_right ?_, h.anti_right ?_⟩, fun ⟨⟨t, ht, hB⟩, u, hu, hC⟩ ↦ ?_⟩
  · simp [timeTrace_sup]
  · simp [timeTrace_sup]
  · refine ⟨min t u, by rcases min_choice t u with h | h <;> rwa [h], fun v hv ↦ ?_⟩
    rw [timeTrace_sup] at hv
    exact hv.elim (fun h ↦ min_lt_of_left_lt (hB v h)) fun h ↦ min_lt_of_right_lt (hC v h)

/-- *Before ever* is anti-additive in its temporal clause. -/
theorem beforeEver_sup (A : NonemptyInterval T → Prop) (p q) :
    beforeEver A (p ⊔ q) = (beforeEver A p ⊓ beforeEver A q) :=
  propext beforeEver_sup_right

/-! ### Strength of negation -/

open Negation

/-- A time line and the run times of a main clause. -/
structure MainClause where
  /-- The times. -/
  T : Type
  /-- The times are linearly ordered. -/
  [ord : LinearOrder T]
  /-- The run times of the main clause. -/
  A : NonemptyInterval T → Prop

attribute [instance] MainClause.ord

/-- A *before*-clause, as a function of the clause. -/
abbrev beforeClause (p : MainClause) : (NonemptyInterval p.T → Prop) → Prop :=
  beforeEver p.A

/-- A *before*-clause is anti-additive and no stronger. -/
theorem hasStrength_beforeClause_iff {s : Negation.Strength} :
    (∀ p, HasStrength (beforeClause p) s) ↔ s ≤ .antiAdditive := by
  refine forall_hasStrength_iff_le (fun p ↦ beforeEver_sup p.A) fun s hs h ↦ ?_
  obtain rfl : s = .antimorphic := by revert hs; cases s <;> decide
  have := (h ⟨ℕ, ⊥⟩).map_bot
  simp [beforeEver] at this

theorem not_monotone_beforeClause : ¬ ∀ p, Monotone (beforeClause p) :=
  not_forall.2 ⟨⟨ℕ, (· = NonemptyInterval.pure 0)⟩, fun h ↦
    let ⟨t, _, ht⟩ := h (bot_le (a := ⊤))
      ⟨0, ⟨_, rfl, by simp⟩, fun _ ⟨_, hi, _⟩ ↦ hi.elim⟩
    lt_irrefl t (ht t ⟨NonemptyInterval.pure t, trivial, by simp⟩)⟩

end Tense
