module

public import Linglib.Logic.ComparativePossibility
public import Linglib.Logic.ComparativeProbability.Induced
public import Mathlib.Data.Set.Finite.Basic

/-!
# Kratzer's revised comparative possibility as comparative likelihood

Kratzer's revised comparative possibility compares two propositions by the worlds in exactly one of
them. Read as a likelihood order, it is monotone and qualitatively additive. On a finite linear
order some measures compare propositions exactly as it does, and they are the superincreasing ones,
in which each world outweighs all worse worlds together.

## Main definitions

* `ComparativeProbability.Superincreasing`: a measure in which each world outweighs all worse worlds
  together.

## Main statements

* `ComparativeProbability.kratzer_iff_measure_le_iff`: on a finite linear order a measure represents
  Kratzer's revised notion exactly when it is superincreasing.

## References

* [kratzer-2012]
-/

@[expose] public section

namespace ComparativeProbability

open ComparativePossibility MeasureTheory

variable {α : Type*} {r : α → α → Prop}

/-! ### Kratzer's revised comparative possibility as likelihood -/

instance : IsLikelihoodMono (Kratzer r) := ⟨fun _ _ h ↦ kratzer_of_subset h⟩

instance : IsQualitativeAdditive (Kratzer r) := ⟨fun _ _ ↦ kratzer_sdiff_sdiff_iff.symm⟩

instance [Nonempty α] : IsNontrivial (Kratzer r) :=
  ⟨fun h ↦ Set.univ_nonempty.ne_empty (kratzer_univ_iff.1 h).symm⟩

/-! ### Measures that represent Kratzer's revised comparative possibility -/

section Measures

variable [MeasurableSpace α] {μ : Measure α}

/-- A measure is superincreasing along a ranking when each world outweighs all worse worlds
together, `μ (Set.Iio a) < μ {a}`. -/
def Superincreasing [Preorder α] (μ : Measure α) : Prop := ∀ a, μ (Set.Iio a) < μ {a}

theorem Superincreasing.measure_lt_iff [LinearOrder α] [Finite α] (hμ : Superincreasing μ)
    {D E : Set α} (hDE : Disjoint D E) : μ D < μ E ↔ ∃ b ∈ E, ∀ a ∈ D, a < b := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, hD⟩ ↦ ?_⟩
  · by_contra hn
    push Not at hn
    obtain ⟨b₀, hb₀⟩ := E.eq_empty_or_nonempty.resolve_left fun hE ↦ by simp [hE] at h
    obtain ⟨a₀, ha₀, -⟩ := hn b₀ hb₀
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image D id (Set.toFinite D) ⟨a₀, ha₀⟩
    have hE : E ⊆ Set.Iio m := fun b hb ↦
      let ⟨a, ha, hba⟩ := hn b hb
      (hba.trans (hmax a ha)).lt_of_ne fun hbm ↦ Set.disjoint_left.mp hDE (hbm ▸ hm) hb
    exact lt_asymm h ((measure_mono hE).trans_lt
      ((hμ m).trans_le (measure_mono (Set.singleton_subset_iff.2 hm))))
  · exact (measure_mono fun a ha ↦ hD a ha).trans_lt
      ((hμ b).trans_le (measure_mono (Set.singleton_subset_iff.2 hb)))

variable [MeasurableSingletonClass α] [IsFiniteMeasure μ] [Finite α]

/-- A finite measure on a finite linear order compares propositions as Kratzer's revised notion
does exactly when it is superincreasing. -/
theorem kratzer_iff_measure_le_iff [LinearOrder α] :
    (∀ A B : Set α, Kratzer (· ≥ ·) A B ↔ μ B ≤ μ A) ↔ Superincreasing μ := by
  refine ⟨fun h a ↦ not_le.1 fun hle ↦
    (h _ _).2 hle ⟨a, ⟨rfl, lt_irrefl a⟩, fun x hx ↦ ⟨hx.1.le, not_le.2 hx.1⟩⟩, fun hμ A B ↦ ?_⟩
  have key : ∀ a b : α, AsymmRel (· ≥ ·) b a ↔ a < b := fun _ _ ↦ lt_iff_le_not_ge.symm
  rw [μ.measure_le_iff_sdiff_le (Set.toFinite B).measurableSet (Set.toFinite A).measurableSet,
    ← not_lt, hμ.measure_lt_iff disjoint_sdiff_sdiff, Kratzer]
  simp only [key]

end Measures

end ComparativeProbability
