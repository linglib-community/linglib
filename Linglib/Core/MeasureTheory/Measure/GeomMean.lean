/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.EReal.BigOperators

/-!
# Geometric means under a measure

The geometric mean of a function `f` into `ℝ≥0∞` under a measure `μ` is the exponential of the
integral of `log f`. The integral is taken in the extended reals, as the lower integral of the
positive part of `log f` less that of the negative part. The mean is therefore defined for every
function and every measure. It is `0` when the negative part has infinite integral, and `∞` when
only the positive part does. Under a point mass it is evaluation, under a probability measure the
mean of a constant is the constant, and the mean of `exp (-f)` is the exponential of minus the
lower integral of `f`.

Under a finite measure on a finite type it is the product of the values of `f`, each to the power
of the mass of its atom, `∏ a, f a ^ μ.real {a}`. There it is multiplicative in `f`, its logarithm
is the expected logarithm of `f`, means under two measures commute, and under a probability
measure it is the value itself when `f` is constant on the atoms of positive mass.

## Main definitions

* `MeasureTheory.Measure.geomMean`: the geometric mean of a function under a measure.

## Main results

* `MeasureTheory.Measure.geomMean_dirac`: under a point mass the mean is evaluation.
* `MeasureTheory.Measure.geomMean_exp_neg`: the mean of the exponential of minus a function is the
  exponential of minus its integral, for any measure and any function.
* `MeasureTheory.Measure.geomMean_eq_prod`: under a finite measure on a finite type the mean is
  the product of the values to the power of the masses.
* `MeasureTheory.Measure.geomMean_prod`: under a product measure the mean is the iterated mean.
* `MeasureTheory.Measure.geomMean_of_forall_eq`: the mean of a function constant on the atoms of
  positive mass is that constant.
* `MeasureTheory.Measure.geomMean_eq_zero_iff`: the mean vanishes exactly when the negative part
  of the logarithm has infinite integral.
* `MeasureTheory.Measure.geomMean_eq_zero_iff_exists`: on a finite type the mean vanishes exactly
  when the function vanishes at an atom of positive mass.
* `MeasureTheory.Measure.log_geomMean`: its logarithm is the expected logarithm, in `EReal`, for any
  function.

## Implementation notes

The integral of `log f` is the difference in `EReal` of two lower integrals, where `⊤ - ⊤ = ⊥`.
The mean is therefore `0` whenever the negative part of `log f` has infinite integral, which on a
finite type agrees with `0 * ∞ = 0` in the product: a value of `0` at an atom of positive mass
makes the mean `0` whatever the other values. No measurability or integrability is assumed in
the definition. On a finite type hypotheses on `f` are stated at the atoms of positive mass,
`∀ a, μ {a} ≠ 0 → …`, which on a countable type is `∀ᵐ a ∂μ, …`.
-/

@[expose] public section

open scoped ENNReal

namespace EReal

private theorem coe_toENNReal_sub_coe_toENNReal_neg (x : EReal) :
    (x.toENNReal : EReal) - ((-x).toENNReal : EReal) = x := by
  rcases le_total 0 x with h | h
  · rw [coe_toENNReal h, toENNReal_of_nonpos (by simpa using h)]
    simp
  · rw [toENNReal_of_nonpos h, coe_toENNReal (by simpa using h)]
    simp

private theorem sum_coe_ennreal_sub {ι : Type*} (s : Finset ι) (p n : ι → ℝ≥0∞) :
    ∑ i ∈ s, ((p i : EReal) - n i) =
      ((∑ i ∈ s, p i : ℝ≥0∞) : EReal) - ((∑ i ∈ s, n i : ℝ≥0∞) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, coe_ennreal_add,
      coe_ennreal_add, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
      neg_add (.inl (coe_ennreal_ne_bot _)) (.inr (coe_ennreal_ne_bot _)), sub_eq_add_neg,
      add_add_add_comm]

private theorem coe_toReal_mul (m : ℝ≥0∞) (hm : m ≠ ∞) (x : EReal) :
    (m.toReal : EReal) * x =
      ((x.toENNReal * m : ℝ≥0∞) : EReal) - (((-x).toENNReal * m : ℝ≥0∞) : EReal) := by
  rw [coe_ennreal_mul, coe_ennreal_mul, ← coe_ennreal_toReal hm]
  rcases le_total 0 x with h | h
  · rw [coe_toENNReal h, toENNReal_of_nonpos (by simpa using h)]
    simp [mul_comm]
  · rw [toENNReal_of_nonpos h, coe_toENNReal (by simpa using h)]
    simp [mul_comm]

private theorem coe_ennreal_sub_eq_bot_iff (p n : ℝ≥0∞) : (p : EReal) - n = ⊥ ↔ n = ∞ := by
  rw [sub_eq_add_neg, add_eq_bot_iff, neg_eq_bot_iff, coe_ennreal_eq_top_iff,
    or_iff_right (coe_ennreal_ne_bot p)]

private theorem coe_ennreal_sub_eq_top_iff (p n : ℝ≥0∞) :
    (p : EReal) - n = ⊤ ↔ p = ∞ ∧ n ≠ ∞ := by
  simp [sub_eq_add_neg, add_eq_top_iff, neg_eq_top_iff, neg_eq_bot_iff]

end EReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞} {c : ℝ≥0∞}

/-- The geometric mean of a function under a measure is the exponential of the integral of its
logarithm, the integral of the positive part less that of the negative part. -/
noncomputable def geomMean (μ : Measure α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  EReal.exp (((∫⁻ a, (ENNReal.log (f a)).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ a, (-ENNReal.log (f a)).toENNReal ∂μ : ℝ≥0∞) : EReal))

theorem geomMean_congr_ae (h : f =ᵐ[μ] g) : μ.geomMean f = μ.geomMean g := by
  have h₁ : (fun a ↦ (ENNReal.log (f a)).toENNReal) =ᵐ[μ] fun a ↦ (ENNReal.log (g a)).toENNReal :=
    h.mono fun a ha ↦ by simp only [ha]
  have h₂ : (fun a ↦ (-ENNReal.log (f a)).toENNReal) =ᵐ[μ]
      fun a ↦ (-ENNReal.log (g a)).toENNReal := h.mono fun a ha ↦ by simp only [ha]
  rw [geomMean, geomMean, lintegral_congr_ae h₁, lintegral_congr_ae h₂]

/-- The geometric mean vanishes exactly when the negative part of the logarithm has infinite
integral. -/
theorem geomMean_eq_zero_iff :
    μ.geomMean f = 0 ↔ ∫⁻ a, (-ENNReal.log (f a)).toENNReal ∂μ = ∞ := by
  rw [geomMean, EReal.exp_eq_zero_iff, EReal.coe_ennreal_sub_eq_bot_iff]

/-- The geometric mean is infinite exactly when the positive part of the logarithm has infinite
integral and the negative part does not. -/
theorem geomMean_eq_top_iff :
    μ.geomMean f = ∞ ↔ ∫⁻ a, (ENNReal.log (f a)).toENNReal ∂μ = ∞ ∧
      ∫⁻ a, (-ENNReal.log (f a)).toENNReal ∂μ ≠ ∞ := by
  rw [geomMean, EReal.exp_eq_top_iff, EReal.coe_ennreal_sub_eq_top_iff]

@[gcongr]
theorem geomMean_mono (h : f ≤ᵐ[μ] g) : μ.geomMean f ≤ μ.geomMean g :=
  EReal.exp_monotone <| EReal.sub_le_sub
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 <| lintegral_mono_ae <| h.mono fun _ ha ↦
      EReal.toENNReal_le_toENNReal (ENNReal.log_monotone ha))
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 <| lintegral_mono_ae <| h.mono fun _ ha ↦
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone ha)))

/-- Under a finite measure the geometric mean of a function bounded by a finite constant is
finite. -/
theorem geomMean_ne_top_of_le [IsFiniteMeasure μ] (hc : c ≠ ∞) (h : ∀ᵐ a ∂μ, f a ≤ c) :
    μ.geomMean f ≠ ∞ := by
  rw [ne_eq, geomMean_eq_top_iff, not_and_or]
  refine .inl (ne_top_of_le_ne_top ?_ (lintegral_mono_ae (h.mono fun _ ha ↦
    EReal.toENNReal_le_toENNReal (ENNReal.log_monotone ha))))
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (EReal.toENNReal_ne_top_iff.2 (by simpa using hc)) (measure_ne_top _ _)

/-- The geometric mean vanishes when the function vanishes at an atom of positive mass. -/
theorem geomMean_eq_zero_of_apply_eq_zero [MeasurableSingletonClass α] {a : α} (hμ : μ {a} ≠ 0)
    (ha : f a = 0) : μ.geomMean f = 0 := by
  rw [geomMean_eq_zero_iff, ← top_le_iff]
  refine le_trans ?_ (setLIntegral_le_lintegral {a} _)
  rw [lintegral_singleton, ha]
  simp [ENNReal.top_mul hμ]

/-- The geometric mean of the exponential of minus a function is the exponential of minus its
integral. -/
theorem geomMean_exp_neg (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.geomMean fun a ↦ EReal.exp (-(f a : EReal))) =
      EReal.exp (-((∫⁻ a, f a ∂μ : ℝ≥0∞) : EReal)) := by
  have h (a : α) : -(f a : EReal) ≤ 0 := by simpa using EReal.coe_ennreal_nonneg (f a)
  simp only [geomMean, EReal.log_exp, EReal.toENNReal_of_nonpos (h _), neg_neg,
    EReal.toENNReal_coe, lintegral_zero, EReal.coe_ennreal_zero, zero_sub]

@[simp] theorem geomMean_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ≥0∞) :
    μ.geomMean (fun _ ↦ c) = c := by
  rw [geomMean, lintegral_const, lintegral_const, measure_univ, mul_one, mul_one,
    EReal.coe_toENNReal_sub_coe_toENNReal_neg, ENNReal.exp_log]

/-- Under a point mass the geometric mean is evaluation at the point. -/
@[simp] theorem geomMean_dirac [MeasurableSingletonClass α] (a : α) (f : α → ℝ≥0∞) :
    (dirac a).geomMean f = f a := by
  rw [geomMean, lintegral_dirac, lintegral_dirac, EReal.coe_toENNReal_sub_coe_toENNReal_neg]
  simp

section Fintype

variable [Fintype α] [MeasurableSingletonClass α]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private theorem log_prod_rpow (f : α → ℝ≥0∞) (r : α → ℝ) :
    ENNReal.log (∏ a, f a ^ r a) = ∑ a, (r a : EReal) * ENNReal.log (f a) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ENNReal.log_mul_add, ENNReal.log_rpow, ih]

/-- Under a finite measure on a finite type the geometric mean weights each value by the mass of
its atom. -/
theorem geomMean_eq_prod (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ≥0∞) :
    μ.geomMean f = ∏ a, f a ^ μ.real {a} := by
  rw [← ENNReal.log_eq_iff, log_prod_rpow, geomMean, EReal.log_exp, lintegral_fintype,
    lintegral_fintype, ← EReal.sum_coe_ennreal_sub]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [measureReal_def, EReal.coe_toReal_mul _ (measure_ne_top μ _)]

omit [MeasurableSingletonClass α] in
theorem geomMean_congr (h : ∀ a, μ {a} ≠ 0 → f a = g a) : μ.geomMean f = μ.geomMean g :=
  geomMean_congr_ae (ae_iff_of_countable.2 h)

variable [IsFiniteMeasure μ]

theorem geomMean_mul (μ : Measure α) [IsFiniteMeasure μ] (f g : α → ℝ≥0∞) :
    μ.geomMean (fun a ↦ f a * g a) = μ.geomMean f * μ.geomMean g := by
  simp only [geomMean_eq_prod, ENNReal.mul_rpow_of_nonneg _ _ measureReal_nonneg,
    Finset.prod_mul_distrib]

theorem geomMean_ne_top (h : ∀ a, μ {a} ≠ 0 → f a ≠ ∞) : μ.geomMean f ≠ ∞ := by
  rw [geomMean_eq_prod]
  refine ENNReal.prod_ne_top fun a _ hf ↦ ?_
  rcases ENNReal.rpow_eq_top_iff.1 hf with ⟨-, hneg⟩ | ⟨hf, hpos⟩
  · exact measureReal_nonneg.not_gt hneg
  · refine h a (fun h0 ↦ ?_) hf
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos

theorem geomMean_ne_zero (h : ∀ a, μ {a} ≠ 0 → f a ≠ 0) : μ.geomMean f ≠ 0 := fun h0 ↦ by
  rw [geomMean_eq_prod] at h0
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 h0
  rcases ENNReal.rpow_eq_zero_iff.1 ha with ⟨hf, hpos⟩ | ⟨-, hneg⟩
  · refine h a (fun hμ ↦ ?_) hf
    rw [measureReal_def, hμ, ENNReal.toReal_zero] at hpos
    exact lt_irrefl _ hpos
  · exact measureReal_nonneg.not_gt hneg

/-- The geometric mean vanishes exactly when the function vanishes at an atom of positive
mass. -/
theorem geomMean_eq_zero_iff_exists : μ.geomMean f = 0 ↔ ∃ a, μ {a} ≠ 0 ∧ f a = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ geomMean_ne_zero (fun a hμ hf ↦ hne ⟨a, hμ, hf⟩) h,
    fun ⟨_, hμ, ha⟩ ↦ geomMean_eq_zero_of_apply_eq_zero hμ ha⟩

/-- The geometric mean is the exponential of the expected logarithm, for a function that is
positive and finite at the atoms of positive mass. -/
theorem geomMean_eq_ofReal_exp_sum_log (h0 : ∀ a, μ {a} ≠ 0 → f a ≠ 0)
    (htop : ∀ a, μ {a} ≠ 0 → f a ≠ ∞) :
    μ.geomMean f = ENNReal.ofReal (Real.exp (∑ a, μ.real {a} * Real.log (f a).toReal)) := by
  rw [geomMean_eq_prod, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rcases eq_or_ne (μ.real {a}) 0 with h | h
  · simp [h]
  · have hμ : μ {a} ≠ 0 := fun h' ↦ h (by rw [measureReal_def, h', ENNReal.toReal_zero])
    have hpos : 0 < (f a).toReal := ENNReal.toReal_pos (h0 a hμ) (htop a hμ)
    rw [← ENNReal.ofReal_toReal (htop a hμ), ENNReal.ofReal_rpow_of_pos hpos,
      Real.rpow_def_of_pos hpos, ENNReal.toReal_ofReal hpos.le, mul_comm]

/-- The logarithm of the geometric mean is the expected logarithm, with `0 * ⊥ = 0` at an atom of
no mass and `⊥` at an atom of positive mass where the function vanishes. -/
theorem log_geomMean (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ≥0∞) :
    ENNReal.log (μ.geomMean f) = ∑ a, (μ.real {a} : EReal) * ENNReal.log (f a) := by
  rw [geomMean_eq_prod, log_prod_rpow]

/-- Under a product measure the geometric mean is the mean over the first factor of the means over
the second. -/
theorem geomMean_prod {β : Type*} [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν] (f : α × β → ℝ≥0∞) :
    (μ.prod ν).geomMean f = μ.geomMean fun a ↦ ν.geomMean fun b ↦ f (a, b) := by
  simp only [geomMean_eq_prod, Fintype.prod_prod_type, Measure.prod_real_singleton,
    ← ENNReal.prod_rpow_of_nonneg measureReal_nonneg, ← ENNReal.rpow_mul,
    mul_comm]

/-- Geometric means under two measures commute. -/
theorem geomMean_comm {β : Type*} [MeasurableSpace β] [Fintype β] [MeasurableSingletonClass β]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν] (f : α → β → ℝ≥0∞) :
    (μ.geomMean fun a ↦ ν.geomMean (f a)) = ν.geomMean fun b ↦ μ.geomMean fun a ↦ f a b := by
  simp only [geomMean_eq_prod, ← ENNReal.prod_rpow_of_nonneg measureReal_nonneg,
    ← ENNReal.rpow_mul]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [mul_comm]

omit [IsFiniteMeasure μ]

omit [MeasurableSingletonClass α] in
/-- The geometric mean under a probability measure of a function constant on the atoms of
positive mass is that constant. -/
theorem geomMean_of_forall_eq [IsProbabilityMeasure μ] (h : ∀ a, μ {a} ≠ 0 → f a = c) :
    μ.geomMean f = c :=
  (geomMean_congr h).trans (geomMean_const μ c)

/-- The geometric mean under a probability measure of the indicator of a set is `1` when the
measure concentrates on the set and `0` otherwise. -/
theorem geomMean_indicator_one [IsProbabilityMeasure μ] (s : Set α)
    [Decidable (∀ᵐ a ∂μ, a ∈ s)] :
    μ.geomMean (s.indicator 1) = if ∀ᵐ a ∂μ, a ∈ s then 1 else 0 := by
  split_ifs with h
  · exact geomMean_of_forall_eq fun a ha ↦ Set.indicator_of_mem (ae_iff_of_countable.1 h a ha) 1
  · obtain ⟨a, ha, has⟩ : ∃ a, μ {a} ≠ 0 ∧ a ∉ s := by
      simpa [ae_iff_of_countable] using h
    exact geomMean_eq_zero_iff_exists.2 ⟨a, ha, Set.indicator_of_notMem has 1⟩

end Fintype

end MeasureTheory.Measure
