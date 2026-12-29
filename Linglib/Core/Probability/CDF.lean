/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Integral.IntegralEqImproper
public import Linglib.Core.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Regularity of the cdf and the quantile function

The regularity properties of the cdf of a real probability measure `μ` correspond to properties of
`μ`. The cdf is continuous at the points that are not atoms, and it is strictly monotone if and only
if `μ` gives every nonempty open set positive mass.

The *quantile function* sends `p` to the least `x` at which the cdf reaches `p`. The quantile at
`1 / 2` is the median.

## Main definitions

* `ProbabilityTheory.quantile`: the quantile function.
* `ProbabilityTheory.cdfOrderIso`: the cdf as an order isomorphism from `ℝ` onto `(0, 1)`.

## Main results

* `ProbabilityTheory.continuousAt_cdf_iff`, `ProbabilityTheory.strictMono_cdf_iff`: continuity and
  strict monotonicity of the cdf.
* `ProbabilityTheory.isNegInvariant_iff_cdf_neg`: the reflection formula characterizes symmetry.
* `ProbabilityTheory.quantile_le_iff`: the quantile function is the lower adjoint of the cdf.
* `ProbabilityTheory.cdf_withDensity_of_hasDerivAt`: the cdf of a measure given by a density.

## Implementation notes

`quantile μ p` is `0` for `p ≤ 0`, where the set is everything, and for `1 ≤ p` if `μ` gives every
nonempty open set positive mass, where the set is empty. So `quantile_one_sub` holds for every real
`p`.

`[UPSTREAM]` candidate for `Mathlib/Probability/CDF.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace ProbabilityTheory

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {x : ℝ}

/-- The **quantile function** of a real probability measure sends `p` to the least `x` at which the
cdf reaches `p`. -/
noncomputable def quantile (p : ℝ) : ℝ :=
  sInf {x | p ≤ cdf μ x}

/-! ### Pushforwards -/

theorem cdf_map_orderIso (e : ℝ ≃o ℝ) (x : ℝ) : cdf (μ.map e) x = cdf μ (e.symm x) := by
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply e.continuous.measurable measurableSet_Iic,
    e.preimage_Iic]

theorem cdf_map_add_const (c x : ℝ) : cdf (μ.map (· + c)) x = cdf μ (x - c) := by
  rw [sub_eq_add_neg]
  exact cdf_map_orderIso μ (OrderIso.addRight c) x

theorem cdf_map_mul_add {c : ℝ} (hc : 0 < c) (a x : ℝ) :
    cdf (μ.map fun y ↦ y * c + a) x = cdf μ ((x - a) / c) :=
  cdf_map_orderIso μ ((OrderIso.mulRight₀ c hc).trans (OrderIso.addRight a)) x

/-! ### Densities -/

section Density

variable {F f : ℝ → ℝ}

theorem lintegral_ofReal_of_hasDerivAt (hF : ∀ x, HasDerivAt F (f x) x) (hf : 0 ≤ f)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) :
    ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_deriv_of_nonneg hF hf h0 h1)
    (ae_of_all _ hf), integral_of_hasDerivAt_of_nonneg hF hf h0 h1, sub_zero, ENNReal.ofReal_one]

theorem isProbabilityMeasure_withDensity_of_hasDerivAt (hF : ∀ x, HasDerivAt F (f x) x)
    (hf : 0 ≤ f) (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
  ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ,
    lintegral_ofReal_of_hasDerivAt hF hf h0 h1]⟩

/-- If a function `F` with limits `0` and `1` at the two infinities has a nonnegative derivative,
then the measure with that density has cdf `F`. -/
theorem cdf_withDensity_of_hasDerivAt (hF : ∀ x, HasDerivAt F (f x) x) (hf : 0 ≤ f)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    cdf (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) x = F x := by
  have := isProbabilityMeasure_withDensity_of_hasDerivAt hF hf h0 h1
  have hint := (integrable_deriv_of_nonneg hF hf h0 h1).integrableOn (s := Iic x)
  rw [cdf_eq_real, measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦ hf y),
    integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ ↦ hF y) hint h0, sub_zero]

end Density

/-! ### Continuity -/

/-- The cdf is continuous at `x` if and only if `x` is not an atom. -/
theorem continuousAt_cdf_iff : ContinuousAt (cdf μ) x ↔ μ {x} = 0 := by
  rw [StieltjesFunction.continuousAt_iff_measure_singleton_eq_zero, measure_cdf]

theorem continuous_cdf_iff : Continuous (cdf μ) ↔ NullSingletonClass μ := by
  rw [(cdf μ).continuous_iff_nullSingletonClass, measure_cdf]

theorem continuous_cdf [NullSingletonClass μ] : Continuous (cdf μ) :=
  (continuous_cdf_iff μ).2 inferInstance

/-! ### Reflection -/

theorem measureReal_Ioi_eq_cdf_neg [μ.IsNegInvariant] (hx : μ {x} = 0) :
    μ.real (Ioi x) = cdf μ (-x) := by
  rw [cdf_eq_real, ← neg_Ici, measureReal_congr (Ioi_ae_eq_Ici' hx), measureReal_def,
    measureReal_def, μ.measure_neg]

theorem measureReal_map_add_const_Ioi_eq_cdf [μ.IsNegInvariant] (a : ℝ) {k : ℝ}
    (hk : μ {k - a} = 0) : (μ.map (· + a)).real (Ioi k) = cdf μ (a - k) := by
  rw [map_measureReal_apply (measurable_add_const a) measurableSet_Ioi,
    show (· + a) ⁻¹' Ioi k = Ioi (k - a) by ext; simp [sub_lt_iff_lt_add],
    measureReal_Ioi_eq_cdf_neg μ hk, neg_sub]

/-- **Reflection formula** for the cdf of a measure invariant under negation. -/
theorem cdf_neg [μ.IsNegInvariant] (hx : μ {x} = 0) : cdf μ (-x) = 1 - cdf μ x := by
  rw [← measureReal_Ioi_eq_cdf_neg μ hx, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    cdf_eq_real]

theorem cdf_zero [μ.IsNegInvariant] (h : μ {0} = 0) : cdf μ 0 = 2⁻¹ := by
  linarith [cdf_neg μ h, congrArg (cdf μ) neg_zero]

/-- A measure without atoms is invariant under negation if and only if its cdf satisfies the
reflection formula. -/
theorem isNegInvariant_iff_cdf_neg [NullSingletonClass μ] :
    μ.IsNegInvariant ↔ ∀ x, cdf μ (-x) = 1 - cdf μ x := by
  refine ⟨fun _ x ↦ cdf_neg μ (measure_singleton x), fun h ↦ ⟨?_⟩⟩
  have : IsProbabilityMeasure μ.neg := inferInstanceAs (IsProbabilityMeasure (μ.map Neg.neg))
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, measureReal_def, Measure.neg_apply, neg_Iic, ← measureReal_def,
    ← measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton _)), ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, h, sub_sub_cancel]

/-! ### Strict monotonicity -/

/-- The cdf is strictly monotone if and only if the measure gives every nonempty open set positive
mass. -/
theorem strictMono_cdf_iff : StrictMono (cdf μ) ↔ μ.IsOpenPosMeasure := by
  rw [(cdf μ).strictMono_iff_isOpenPosMeasure, measure_cdf]

section IsOpenPosMeasure

variable [μ.IsOpenPosMeasure]

theorem strictMono_cdf : StrictMono (cdf μ) :=
  (strictMono_cdf_iff μ).2 inferInstance

theorem cdf_pos (x : ℝ) : 0 < cdf μ x :=
  (cdf_nonneg μ (x - 1)).trans_lt (strictMono_cdf μ (sub_one_lt x))

theorem cdf_lt_one (x : ℝ) : cdf μ x < 1 :=
  (strictMono_cdf μ (lt_add_one x)).trans_le (cdf_le_one μ _)

/-! ### The cdf as an order isomorphism -/

variable [NullSingletonClass μ]

/-- The cdf of a probability measure without atoms that gives every nonempty open set positive mass,
as an order isomorphism between `ℝ` and `(0, 1)`. Its inverse is the quantile function. -/
noncomputable def cdfOrderIso : ℝ ≃o Ioo (0 : ℝ) 1 :=
  StrictMono.orderIsoOfSurjective _
    ((strictMono_cdf μ).codRestrict fun x ↦ mem_Ioo.2 ⟨cdf_pos μ x, cdf_lt_one μ x⟩) <|
    ((continuous_cdf μ).subtype_mk _).surjective
      (by rw [tendsto_Ioo_atTop]
          exact tendsto_nhdsWithin_iff.2 ⟨tendsto_cdf_atTop μ, .of_forall (cdf_lt_one μ)⟩)
      (by rw [tendsto_Ioo_atBot]
          exact tendsto_nhdsWithin_iff.2 ⟨tendsto_cdf_atBot μ, .of_forall (cdf_pos μ)⟩)

@[simp]
theorem coe_cdfOrderIso_apply (x : ℝ) : (cdfOrderIso μ x : ℝ) = cdf μ x :=
  rfl

@[simp]
theorem coe_comp_cdfOrderIso : (↑) ∘ cdfOrderIso μ = cdf μ :=
  rfl

theorem range_cdf : range (cdf μ) = Ioo 0 1 := by
  rw [← coe_comp_cdfOrderIso μ, range_comp, (cdfOrderIso μ).range_eq, image_univ, Subtype.range_coe]

/-! ### The quantile function -/

omit [IsProbabilityMeasure μ] [NullSingletonClass μ] [μ.IsOpenPosMeasure] in
variable {μ} in
/-- On `(0, 1)` the quantile function is the lower adjoint of the cdf. -/
theorem quantile_le_iff {p : ℝ} (hp : p ∈ Ioo 0 1) : quantile μ p ≤ x ↔ p ≤ cdf μ x := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hp.1).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hp.2).exists
  have hbdd : BddBelow {y | p ≤ cdf μ y} :=
    ⟨a, fun y hy ↦ le_of_not_gt fun h ↦ (hy.trans (monotone_cdf μ h.le)).not_gt ha⟩
  refine ⟨fun h ↦ ?_, fun h ↦ csInf_le hbdd h⟩
  refine ge_of_tendsto (((cdf μ).right_continuous x).mono Ioi_subset_Ici_self) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt ⟨b, hb.le⟩ (h.trans_lt hy)
  exact hz.trans (monotone_cdf μ hzy.le)

omit [NullSingletonClass μ] in
@[simp]
theorem quantile_cdf (x : ℝ) : quantile μ (cdf μ x) = x := by
  simp only [quantile, (strictMono_cdf μ).le_iff_le]
  exact csInf_Ici

omit [NullSingletonClass μ] in
theorem quantile_of_notMem {p : ℝ} (hp : p ∉ Ioo 0 1) : quantile μ p = 0 := by
  rcases le_or_gt p 0 with h | h
  · have : {x | p ≤ cdf μ x} = univ := eq_univ_of_forall fun x ↦ h.trans (cdf_nonneg μ x)
    rw [quantile, this, Real.sInf_univ]
  · have : {x | p ≤ cdf μ x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hp ⟨h, hx.trans_lt (cdf_lt_one μ x)⟩
    rw [quantile, this, Real.sInf_empty]

variable {p q : ℝ}

theorem cdf_quantile (hp : p ∈ Ioo 0 1) : cdf μ (quantile μ p) = p := by
  obtain ⟨x, rfl⟩ : p ∈ range (cdf μ) := range_cdf μ ▸ hp
  rw [quantile_cdf]

@[simp]
theorem coe_cdfOrderIso_symm_apply (p : Ioo (0 : ℝ) 1) :
    ((cdfOrderIso μ).symm p : ℝ) = quantile μ p := by
  obtain ⟨x, rfl⟩ := (cdfOrderIso μ).surjective p
  rw [OrderIso.symm_apply_apply, coe_cdfOrderIso_apply, quantile_cdf]

theorem quantile_lt_quantile_iff (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    quantile μ p < quantile μ q ↔ p < q := by
  rw [← (strictMono_cdf μ).lt_iff_lt, cdf_quantile μ hp, cdf_quantile μ hq]

theorem quantile_le_quantile_iff (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    quantile μ p ≤ quantile μ q ↔ p ≤ q := by
  rw [← (strictMono_cdf μ).le_iff_le, cdf_quantile μ hp, cdf_quantile μ hq]

/-- The median of a symmetric measure is `0`. -/
@[simp]
theorem quantile_inv_two [μ.IsNegInvariant] : quantile μ 2⁻¹ = 0 := by
  rw [← cdf_zero μ (measure_singleton 0), quantile_cdf]

theorem quantile_one_sub [μ.IsNegInvariant] (p : ℝ) : quantile μ (1 - p) = -quantile μ p := by
  by_cases hp : p ∈ Ioo 0 1
  · obtain ⟨x, rfl⟩ : p ∈ range (cdf μ) := range_cdf μ ▸ hp
    rw [← cdf_neg μ (measure_singleton x), quantile_cdf, quantile_cdf]
  · have hp' : 1 - p ∉ Ioo 0 1 := fun h ↦ hp ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [quantile_of_notMem μ hp, quantile_of_notMem μ hp', neg_zero]

end IsOpenPosMeasure

end ProbabilityTheory
