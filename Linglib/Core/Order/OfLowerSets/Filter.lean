module

public import Linglib.Core.Order.Filter.AtBotOn
public import Linglib.Core.Order.OfLowerSets.Defs

/-!
# The bottom filter of the ordering a family of sets induces

Under the ordering `≤[A]` that a family `A` of sets induces, a set `t` holds toward the bottom of
`s` when every subfamily of `A` with a common point in `s` extends to one whose common points in `s`
all lie in `t`. The subfamilies with a common point in `s` stand in for the points of `s`, and
inclusion among them for the ordering.

## Main results

* `Filter.mem_atBotOn_ofLowerSets_iff`: the bottom filter of `≤[A]` in terms of subfamilies of `A`.

## References

* [lewis-1981]
-/

@[expose] public section

open scoped Preorder

namespace Filter

variable {W : Type*} {s t : Set W} {A : Set (Set W)}

/-- Under the ordering of `A`, a set `t` holds toward the bottom of `s` exactly when every subfamily
of `A` with a common point in `s` extends to one with a common point in `s` whose common points in
`s` all lie in `t`. -/
theorem mem_atBotOn_ofLowerSets_iff :
    t ∈ atBotOn[≤[A]] s ↔ ∀ B ⊆ A, (s ∩ ⋂₀ B).Nonempty →
      ∃ D ⊆ A, (s ∩ ⋂₀ D).Nonempty ∧ B ⊆ D ∧ s ∩ ⋂₀ D ⊆ t := by
  refine ⟨fun h B hB ⟨u, hu, huB⟩ ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨v, hv, hvu, hvt⟩ := h u hu
    exact ⟨{p ∈ A | v ∈ p}, Set.sep_subset _ _, ⟨v, hv, fun _ hp ↦ hp.2⟩,
      fun p hp ↦ hvu ⟨hB hp, huB p hp⟩,
      fun w ⟨hw, hwD⟩ ↦ hvt w hw fun p hp ↦ ⟨hp.1, hwD p hp⟩⟩
  · obtain ⟨D, hD, ⟨v, hv, hvD⟩, hBD, hDt⟩ :=
      h {p ∈ A | u ∈ p} (Set.sep_subset _ _) ⟨u, hu, fun _ hp ↦ hp.2⟩
    exact ⟨v, hv, fun p hp ↦ ⟨hp.1, hvD p (hBD hp)⟩,
      fun w hw hwv ↦ hDt ⟨hw, fun p hp ↦ (hwv ⟨hD hp, hvD p hp⟩).2⟩⟩

end Filter
