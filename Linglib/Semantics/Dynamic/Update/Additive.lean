module

public import Mathlib.Data.Set.Piecewise
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Order.BoundedOrder.Lattice
public import Mathlib.Order.UpperLower.Basic

/-!
# Additive updates

An update `f` of information states is *additive* when it meets its input with a fixed content,
`f σ = σ ⊓ f ⊤`: the content is the update of the minimal state, and it determines the update.

Veltman states four constraints on an update system. Strengthening says that an update never adds
possibilities, `f ≤ id`. Monotony says that `f` is monotone. Idempotence says that the outcome of
an update accepts it, where a state accepts an update of which it is a fixed point. Persistence
says that the states accepting an update are closed downward. An update is additive exactly when it
satisfies all four.

## Main definitions

* `DynamicSemantics.IsAdditive`: the update meets its input with the update of the minimal state.

## Main results

* `DynamicSemantics.isAdditive_iff_exists`: the additive updates are the meets with a fixed
  content.
* `DynamicSemantics.isAdditive_iff`: additivity is the conjunction of Veltman's four constraints.
* `DynamicSemantics.IsAdditive.comp`, `DynamicSemantics.IsAdditive.commute`: additive updates are
  closed under sequencing and commute.

## Implementation notes

States are ordered by inclusion: a more informed state lies lower and the minimal state is `⊤`.
Veltman orients the order the other way.

## References

* [F. Veltman, *Defaults in Update Semantics*][veltman-1996]
-/

@[expose] public section

namespace DynamicSemantics

open Function

variable {α : Type*}

variable [SemilatticeInf α] [OrderTop α] {f : α → α} {σ : α}

/-- An update is *additive* when it meets its input with the update of the minimal state, so that
a static content determines it. -/
def IsAdditive (f : α → α) : Prop := ∀ σ, f σ = σ ⊓ f ⊤

theorem isAdditive_inf_right (a : α) : IsAdditive (· ⊓ a) := fun _ ↦ by simp

theorem isAdditive_id : IsAdditive (id : α → α) := fun _ ↦ (inf_top_eq _).symm

/-- The additive updates are the meets with a fixed content. -/
theorem isAdditive_iff_exists : IsAdditive f ↔ ∃ a, f = (· ⊓ a) :=
  ⟨fun h ↦ ⟨f ⊤, funext h⟩, by rintro ⟨a, rfl⟩; exact isAdditive_inf_right a⟩

namespace IsAdditive

variable {g : α → α}

theorem le (hf : IsAdditive f) : f ≤ id := fun σ ↦ (hf σ).trans_le inf_le_left

theorem monotone (hf : IsAdditive f) : Monotone f := fun σ τ h ↦ by
  rw [hf σ, hf τ]
  exact inf_le_inf_right _ h

theorem isFixedPt_iff (hf : IsAdditive f) : IsFixedPt f σ ↔ σ ≤ f ⊤ := by
  rw [IsFixedPt, hf σ, inf_eq_left]

theorem isFixedPt_apply (hf : IsAdditive f) (σ : α) : IsFixedPt f (f σ) :=
  hf.isFixedPt_iff.2 ((hf σ).trans_le inf_le_right)

theorem isLowerSet_fixedPoints (hf : IsAdditive f) : IsLowerSet (fixedPoints f) :=
  fun _ _ hτσ hσ ↦ hf.isFixedPt_iff.2 (hτσ.trans (hf.isFixedPt_iff.1 hσ))

/-- The content of a sequence of two additive updates is the meet of their contents. -/
theorem comp (hf : IsAdditive f) (hg : IsAdditive g) : IsAdditive (f ∘ g) := by
  obtain ⟨a, rfl⟩ := isAdditive_iff_exists.1 hf
  obtain ⟨b, rfl⟩ := isAdditive_iff_exists.1 hg
  exact isAdditive_iff_exists.2 ⟨b ⊓ a, funext fun σ ↦ inf_assoc σ b a⟩

/-- Additive updates commute, so a text of them is insensitive to the order of its sentences. -/
theorem commute (hf : IsAdditive f) (hg : IsAdditive g) : Function.Commute f g := by
  obtain ⟨a, rfl⟩ := isAdditive_iff_exists.1 hf
  obtain ⟨b, rfl⟩ := isAdditive_iff_exists.1 hg
  exact fun σ ↦ inf_right_comm σ b a

/-- Applying an additive update to the members of a family indexed by `s` and leaving the other
members alone is an additive update of the family. -/
theorem piecewise {ι : Type*} (hf : IsAdditive f) (s : Set ι) [∀ i, Decidable (i ∈ s)] :
    IsAdditive fun d : ι → α ↦ s.piecewise (fun i ↦ f (d i)) d := fun d ↦ funext fun i ↦ by
  by_cases hi : i ∈ s
  · simpa [Set.piecewise_eq_of_mem _ _ _ hi] using hf (d i)
  · simp [Set.piecewise_eq_of_notMem _ _ _ hi]

end IsAdditive

/-- An update is additive exactly when it satisfies Strengthening, never adding possibilities,
Monotony, Idempotence, and Persistence, the states that accept it being closed downward. -/
theorem isAdditive_iff : IsAdditive f ↔
    f ≤ id ∧ Monotone f ∧ (∀ σ, IsFixedPt f (f σ)) ∧ IsLowerSet (fixedPoints f) :=
  ⟨fun h ↦ ⟨h.le, h.monotone, h.isFixedPt_apply, h.isLowerSet_fixedPoints⟩,
    fun ⟨hle, hmono, hidem, hpers⟩ σ ↦ le_antisymm (le_inf (hle σ) (hmono le_top)) <|
      (hpers inf_le_right (hidem ⊤)).symm.le.trans (hmono inf_le_left)⟩

end DynamicSemantics
