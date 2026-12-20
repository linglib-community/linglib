module

public import Mathlib.Order.Interval.Basic

/-!
# Nonempty intervals: membership, strict containment and minimal intervals

This file supplements mathlib's `NonemptyInterval` with decidability of membership and of strict
containment, the endpoint forms of strict containment and of non-membership in a linear order,
and the minimal intervals: a point interval `pure a` has no proper subinterval, and in a partial
order the intervals without a proper subinterval are those whose endpoints coincide.

## Main results

* `NonemptyInterval.isMin_iff`: an interval of a partial order is minimal exactly when its
  endpoints coincide.
* `NonemptyInterval.lt_def`: strict containment in a linear order, by endpoints.

## Implementation notes

`[UPSTREAM]` candidates for `Mathlib/Order/Interval/Basic.lean`.
-/

@[expose] public section

namespace NonemptyInterval

/-- The ends of a nonempty interval are ordered, so `Set.Icc i.fst i.snd` is a bounded order. -/
instance {α : Type*} [LE α] (i : NonemptyInterval α) : Fact (i.fst ≤ i.snd) := ⟨i.fst_le_snd⟩

section Preorder

variable {α : Type*} [Preorder α] {s t : NonemptyInterval α} {a : α}

instance [DecidableLE α] : Decidable (a ∈ s) :=
  decidable_of_iff' _ mem_def

instance [DecidableLE α] : Decidable (s < t) :=
  decidable_of_iff' _ lt_iff_le_not_ge

theorem pure_le_iff : pure a ≤ s ↔ a ∈ s :=
  .rfl

theorem fst_mem (s : NonemptyInterval α) : s.fst ∈ s :=
  ⟨le_rfl, s.fst_le_snd⟩

theorem snd_mem (s : NonemptyInterval α) : s.snd ∈ s :=
  ⟨s.fst_le_snd, le_rfl⟩

theorem lt_of_fst_le_of_snd_lt (h₁ : t.fst ≤ s.fst) (h₂ : s.snd < t.snd) : s < t :=
  lt_of_le_not_ge (le_def.2 ⟨h₁, h₂.le⟩) fun h ↦ (le_def.1 h).2.not_gt h₂

/-- A point interval has no proper subinterval. -/
theorem isMin_pure (a : α) : IsMin (pure a) := fun s hle ↦
  le_def.2 ⟨s.fst_le_snd.trans (le_def.1 hle).2, (le_def.1 hle).1.trans s.fst_le_snd⟩

end Preorder

section PartialOrder

variable {α : Type*} [PartialOrder α] {s : NonemptyInterval α}

/-- The intervals without a proper subinterval are those whose endpoints coincide. -/
theorem isMin_iff : IsMin s ↔ s.fst = s.snd :=
  ⟨fun h ↦ s.fst_le_snd.antisymm (le_def.1 (h (pure_le_iff.2 s.fst_mem))).2, fun h ↦
    (NonemptyInterval.ext (Prod.ext rfl h) : pure s.fst = s) ▸ isMin_pure s.fst⟩

instance [DecidableEq α] : Decidable (IsMin s) :=
  decidable_of_iff' _ isMin_iff

end PartialOrder

section LinearOrder

variable {α : Type*} [LinearOrder α] {s t : NonemptyInterval α} {a : α}

theorem lt_def : s < t ↔ s ≤ t ∧ (t.fst < s.fst ∨ s.snd < t.snd) := by
  rw [lt_iff_le_not_ge]
  exact and_congr_right' (by rw [le_def, not_and_or, not_le, not_le])

theorem notMem_iff : a ∉ s ↔ a < s.fst ∨ s.snd < a := by
  rw [mem_def, not_and_or, not_le, not_le]

end LinearOrder

end NonemptyInterval
