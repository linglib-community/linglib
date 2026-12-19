/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.Basic

/-!
# The uncertainty coefficient

The uncertainty coefficient of a random variable `X` given another `Y` is `I[X : Y] / H[X]`, the
share of the entropy of `X` that knowing `Y` removes. On finite types it lies between `0` and `1`.
For `X` with entropy it is `0` exactly when the two variables are independent and `1` exactly when
`Y` leaves `X` no entropy, which under a measure of full support means that `X` is a function of
`Y`.

## References

* [theil-1970]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory

namespace InformationTheory

variable {S T Ω : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
  {X : Ω → S} {Y : Ω → T}

/-- The uncertainty coefficient of `X` given `Y` is the share `I[X : Y] / H[X]` of the entropy of
`X` that knowing `Y` removes ([theil-1970]). It is `0` when `X` has no entropy. -/
noncomputable def uncertaintyCoeff (X : Ω → S) (Y : Ω → T) (μ : Measure Ω) : ℝ :=
  I[X : Y ; μ] / H[X ; μ]

variable [Fintype S] [Fintype T] [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem uncertaintyCoeff_nonneg (hX : Measurable X) (hY : Measurable Y) :
    0 ≤ uncertaintyCoeff X Y μ :=
  div_nonneg (mutualInfo_nonneg μ hX hY) (entropy_nonneg X μ)

theorem uncertaintyCoeff_le_one (hX : Measurable X) (hY : Measurable Y) :
    uncertaintyCoeff X Y μ ≤ 1 :=
  div_le_one_of_le₀ (by
    rw [mutualInfo_eq_entropy_sub_condEntropy μ hX hY]
    exact sub_le_self _ (condEntropy_nonneg _ _ _)) (entropy_nonneg X μ)

omit [Fintype S] [Fintype T] [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  [IsProbabilityMeasure μ] in
/-- The uncertainty coefficient under a pushforward measure is that of the composites with the
map. -/
theorem uncertaintyCoeff_map {Ω' : Type*} [MeasurableSpace Ω'] {X : Ω' → S} {Y : Ω' → T}
    {f : Ω → Ω'} (hX : Measurable X) (hY : Measurable Y) (hf : Measurable f) :
    uncertaintyCoeff X Y (μ.map f) = uncertaintyCoeff (X ∘ f) (Y ∘ f) μ := by
  rw [uncertaintyCoeff, uncertaintyCoeff, mutualInfo_map hX hY hf, entropy_map hX hf]

theorem uncertaintyCoeff_eq_one_sub (hX : Measurable X) (hY : Measurable Y)
    (h : H[X ; μ] ≠ 0) : uncertaintyCoeff X Y μ = 1 - H[X | Y ; μ] / H[X ; μ] := by
  rw [uncertaintyCoeff, mutualInfo_eq_entropy_sub_condEntropy μ hX hY, sub_div, div_self h]

/-- A variable with entropy has uncertainty coefficient `1` given another exactly when the other
leaves it no entropy. -/
theorem uncertaintyCoeff_eq_one_iff (hX : Measurable X) (hY : Measurable Y) (h : H[X ; μ] ≠ 0) :
    uncertaintyCoeff X Y μ = 1 ↔ H[X | Y ; μ] = 0 := by
  rw [uncertaintyCoeff_eq_one_sub μ hX hY h, sub_eq_self, div_eq_zero_iff, or_iff_left h]

/-- A variable with entropy has uncertainty coefficient `0` given another exactly when the two
are independent. -/
theorem uncertaintyCoeff_eq_zero_iff (hX : Measurable X) (hY : Measurable Y) (h : H[X ; μ] ≠ 0) :
    uncertaintyCoeff X Y μ = 0 ↔ X ⟂ᵢ[μ] Y := by
  rw [uncertaintyCoeff, div_eq_zero_iff, or_iff_left h, mutualInfo_eq_zero_iff μ hX hY]

theorem uncertaintyCoeff_const (hX : Measurable X) (c : T) :
    uncertaintyCoeff X (fun _ ↦ c) μ = 0 := by
  rw [uncertaintyCoeff, mutualInfo_const μ hX, zero_div]

section fullSupport

variable {μ}

/-- Under a measure of full support, a random variable with entropy has uncertainty coefficient
`1` given another exactly when it is a function of the other. -/
theorem uncertaintyCoeff_eq_one_iff_factorsThrough (hμ : ∀ ω, μ {ω} ≠ 0) (hX : Measurable X)
    (hY : Measurable Y) (h : H[X ; μ] ≠ 0) :
    uncertaintyCoeff X Y μ = 1 ↔ X.FactorsThrough Y := by
  rw [uncertaintyCoeff_eq_one_iff μ hX hY h, condEntropy_eq_zero_iff_factorsThrough hμ hX hY]

/-- Under a measure of full support, an event that is neither empty nor everything has
uncertainty coefficient `1` given a larger event exactly when the two coincide. -/
theorem uncertaintyCoeff_mem_mem_eq_one_iff_of_subset {s t : Set Ω} (hμ : ∀ ω, μ {ω} ≠ 0)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) (hne : s.Nonempty)
    (hne' : s ≠ Set.univ) : uncertaintyCoeff (· ∈ s) (· ∈ t) μ = 1 ↔ s = t := by
  rw [uncertaintyCoeff_eq_one_iff μ (measurable_mem.2 hs) (measurable_mem.2 ht)
    (entropy_mem_ne_zero hμ hs hne hne'), condEntropy_mem_mem_eq_zero_iff_of_subset hμ hs ht hst,
    or_iff_right hne.ne_empty]

/-- Under a measure of full support, an event that is neither empty nor everything has
uncertainty coefficient `0` given a larger event exactly when the larger one is everything. -/
theorem uncertaintyCoeff_mem_mem_eq_zero_iff_of_subset {s t : Set Ω} (hμ : ∀ ω, μ {ω} ≠ 0)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) (hne : s.Nonempty)
    (hne' : s ≠ Set.univ) : uncertaintyCoeff (· ∈ s) (· ∈ t) μ = 0 ↔ t = Set.univ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [uncertaintyCoeff_eq_zero_iff μ (measurable_mem.2 hs) (measurable_mem.2 ht)
      (entropy_mem_ne_zero hμ hs hne hne')] at h
    have key := h.measure_inter_preimage_eq_mul {True} {True} (.singleton _) (.singleton _)
    rw [Set.preimage_singleton_true, Set.preimage_singleton_true] at key
    change μ (s ∩ t) = μ s * μ t at key
    rw [Set.inter_eq_left.2 hst] at key
    obtain ⟨a, ha⟩ := hne
    have h0 : μ s ≠ 0 := fun h0 ↦ hμ a (measure_mono_null (Set.singleton_subset_iff.2 ha) h0)
    have h1 : μ t = 1 := (ENNReal.mul_right_inj h0 (measure_ne_top μ _)).1 (by rw [← key, mul_one])
    refine Set.eq_univ_of_forall fun ω ↦ by_contra fun hω ↦ ?_
    exact hμ ω (measure_mono_null (Set.singleton_subset_iff.2 hω)
      ((prob_compl_eq_zero_iff ht).2 h1))
  · rw [show (· ∈ t) = fun _ : Ω ↦ True from funext fun ω ↦ eq_true (h ▸ Set.mem_univ ω),
      uncertaintyCoeff_const μ (measurable_mem.2 hs)]

end fullSupport

end InformationTheory
