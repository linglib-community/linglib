module

public import Mathlib.Data.Set.Piecewise
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Order.BoundedOrder.Lattice
public import Mathlib.Order.UpperLower.Basic

/-!
# Additive updates

An update of information states is *additive* if it meets its input with a fixed content. The
content is then the update of the minimal state. The update by *It is raining* is additive, since it
keeps the worlds of the input where it is raining.

Veltman states four constraints on an update system.

* *Strengthening*: an update never adds possibilities.
* *Monotony*: an update is monotone.
* *Idempotence*: the outcome of an update accepts it, where a state *accepts* an update that leaves
  it unchanged.
* *Persistence*: the states that accept an update are closed downward.

## Main definitions

* `DynamicSemantics.IsAdditive`: the update meets its input with the update of the minimal state.

## Main results

* `DynamicSemantics.isAdditive_iff_exists`: the additive updates are the meets with a fixed
  content.
* `DynamicSemantics.isAdditive_iff`: additivity is the conjunction of Veltman's four constraints.
* `DynamicSemantics.IsAdditive.comp`, `DynamicSemantics.IsAdditive.commute`: additive updates are
  closed under sequencing and commute.

## Implementation notes

States are ordered by inclusion, so a more informed state lies lower and the minimal state is `⊤`.
Veltman orients the order the other way.

## References

* [F. Veltman, *Defaults in Update Semantics*][veltman-1996]
-/

@[expose] public section

namespace DynamicSemantics

open Function

variable {α : Type*}

variable [SemilatticeInf α] [OrderTop α] {f : α → α} {σ : α}

/-- An update is **additive** if it meets its input with the update of the minimal state. -/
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

/-- A sequence of additive updates is additive. -/
theorem comp (hf : IsAdditive f) (hg : IsAdditive g) : IsAdditive (f ∘ g) := by
  obtain ⟨a, rfl⟩ := isAdditive_iff_exists.1 hf
  obtain ⟨b, rfl⟩ := isAdditive_iff_exists.1 hg
  exact isAdditive_iff_exists.2 ⟨b ⊓ a, funext fun σ ↦ inf_assoc σ b a⟩

/-- Additive updates commute. -/
theorem commute (hf : IsAdditive f) (hg : IsAdditive g) : Function.Commute f g := by
  obtain ⟨a, rfl⟩ := isAdditive_iff_exists.1 hf
  obtain ⟨b, rfl⟩ := isAdditive_iff_exists.1 hg
  exact fun σ ↦ inf_right_comm σ b a

theorem piecewise {ι : Type*} (hf : IsAdditive f) (s : Set ι) [∀ i, Decidable (i ∈ s)] :
    IsAdditive fun d : ι → α ↦ s.piecewise (fun i ↦ f (d i)) d := fun d ↦ funext fun i ↦ by
  by_cases hi : i ∈ s
  · simpa [Set.piecewise_eq_of_mem _ _ _ hi] using hf (d i)
  · simp [Set.piecewise_eq_of_notMem _ _ _ hi]

end IsAdditive

/-- An update is additive if and only if it satisfies Strengthening, Monotony, Idempotence, and
Persistence. -/
theorem isAdditive_iff : IsAdditive f ↔
    f ≤ id ∧ Monotone f ∧ (∀ σ, IsFixedPt f (f σ)) ∧ IsLowerSet (fixedPoints f) :=
  ⟨fun h ↦ ⟨h.le, h.monotone, h.isFixedPt_apply, h.isLowerSet_fixedPoints⟩,
    fun ⟨hle, hmono, hidem, hpers⟩ σ ↦ le_antisymm (le_inf (hle σ) (hmono le_top)) <|
      (hpers inf_le_right (hidem ⊤)).symm.le.trans (hmono inf_le_left)⟩

end DynamicSemantics
