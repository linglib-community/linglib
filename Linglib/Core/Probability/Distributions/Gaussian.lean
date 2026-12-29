/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Real Gaussian distributions: regularity, standardization, and tails

A real Gaussian of nonzero variance has no atoms and charges every nonempty open set, and a centred
one is invariant under negation. So its cdf is continuous and strictly monotone, the cdf `F` of a
centred one satisfies the reflection formula `F (-x) = 1 - F x`, and its quantile function inverts
its cdf on `(0, 1)`. Every real Gaussian is the image of the standard one, `gaussianReal 0 1`, under
`x ↦ x * √v + μ`, which reduces its cdf and its tails to the standard normal distribution function
`cdf (gaussianReal 0 1)`.

## Main results

* `gaussianReal_map_mul_sqrt_add`: `gaussianReal μ v` is the image of `gaussianReal 0 1` under
  `x ↦ x * √v + μ`.
* `cdf_gaussianReal_eq`: the cdf of `gaussianReal μ v` at `x` is the standard normal distribution
  function at the standard score `(x - μ) / √v`.
* `gaussianReal_real_Ioi`: the upper tail of `gaussianReal μ v` at `x` is the standard normal
  distribution function at `(μ - x) / √v`.
* `gaussianReal_sub_gaussianReal_of_indepFun`: the difference of two independent Gaussian random
  variables is Gaussian, with the difference of the means and the sum of the variances.
* `gaussianPDFReal_div_gaussianPDFReal`: the ratio of two Gaussian densities of a common variance
  is the exponential of an affine function.

## Implementation notes

The standard normal distribution function and its inverse, the probit, have no names of their own:
they are `cdf (gaussianReal 0 1)` and `quantile (gaussianReal 0 1)`, so that the lemmas about `cdf`
and `quantile` apply to them as stated.

Mathlib states the atomlessness of a Gaussian as a lemma with hypothesis `v ≠ 0`. The instances here
take `[NeZero v]` instead, so that they fire for the standard normal `gaussianReal 0 1`.
`[UPSTREAM]` candidates for `Mathlib/Probability/Distributions/Gaussian/Real.lean`.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {μ : ℝ} {v : ℝ≥0}

instance [NeZero v] : NullSingletonClass (gaussianReal μ v) :=
  nullSingletonClass_gaussianReal (NeZero.ne v)

lemma isOpenPosMeasure_gaussianReal (hv : v ≠ 0) : (gaussianReal μ v).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' μ hv).isOpenPosMeasure

instance [NeZero v] : (gaussianReal μ v).IsOpenPosMeasure :=
  isOpenPosMeasure_gaussianReal (NeZero.ne v)

instance : (gaussianReal 0 v).IsNegInvariant :=
  ⟨by simpa [Measure.neg_def] using gaussianReal_map_neg (μ := 0) (v := v)⟩

/-! ### Standardization -/

/-- Every real Gaussian is the image of the standard one under `x ↦ x * √v + μ`. -/
theorem gaussianReal_map_mul_sqrt_add (μ : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun x ↦ x * √(v : ℝ) + μ) = gaussianReal μ v := by
  rw [show (fun x : ℝ ↦ x * √(v : ℝ) + μ) = (· + μ) ∘ (· * √(v : ℝ)) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_mul_const,
    gaussianReal_map_add_const]
  congr
  · simp
  · ext
    simp [Real.sq_sqrt]

/-- The cdf of a nondegenerate Gaussian is the standard normal distribution function at the
standard score. -/
theorem cdf_gaussianReal_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal μ v) x = cdf (gaussianReal 0 1) ((x - μ) / √v) := by
  rw [← gaussianReal_map_mul_sqrt_add μ v,
    cdf_map_mul_add _ (Real.sqrt_pos.2 (NNReal.coe_pos.2 hv.bot_lt))]

/-- The upper tail of a nondegenerate Gaussian `X ~ N(μ, v)` is `P(X > x) = Φ ((μ - x) / √v)`, for
`Φ` the standard normal distribution function. -/
theorem gaussianReal_real_Ioi (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal μ v).real (Ioi x) = cdf (gaussianReal 0 1) ((μ - x) / √v) := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_gaussianReal_eq μ hv, ← cdf_neg _ (measure_singleton _), ← neg_div, neg_sub]

/-! ### Differences of independent Gaussians -/

/-- The difference of two independent real Gaussian variables with means `m₁, m₂` and variances
`v₁, v₂` is Gaussian with mean `m₁ - m₂` and variance `v₁ + v₂`. -/
lemma gaussianReal_sub_gaussianReal_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P) :
    P.map (X - Y) = gaussianReal (m₁ - m₂) (v₁ + v₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact gaussianReal_add_gaussianReal_of_indepFun (hXY.comp measurable_id measurable_neg) hX
    (gaussianReal_neg hY)

/-! ### Densities -/

/-- The ratio of two Gaussian densities of a common nonzero variance is the exponential of an affine
function that vanishes midway between the means. -/
theorem gaussianPDFReal_div_gaussianPDFReal (μ₁ μ₀ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal μ₁ v x / gaussianPDFReal μ₀ v x =
      Real.exp ((μ₁ - μ₀) * (x - (μ₀ + μ₁) / 2) / v) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [gaussianPDFReal, gaussianPDFReal, mul_div_mul_left _ _ (by positivity), ← Real.exp_sub]
  congr 1
  field_simp
  ring

end ProbabilityTheory
