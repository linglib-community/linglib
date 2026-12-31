/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.Kernel.Posterior
public import Linglib.Core.Analysis.Convex.Bregman
public import Linglib.Core.Analysis.Convex.Jensen

/-!
# The value of information of an experiment

An experiment is a Markov kernel `κ : Kernel Θ 𝓧`: for each value of a parameter, it gives the
distribution of an observation. Consider an agent with prior `π` who assigns the value `V μ` to
holding the belief `μ`. After observing, the agent holds the posterior `κ†π`. We define the value of
information `valueOfInformation V κ π` as the expected value of the posterior minus the value of the
prior.

The prior is the average of the posteriors, and each posterior of a garbled experiment is an
average of posteriors of the original one. If `V` is at most its average at these averages, which
is Jensen's inequality for `V`, then information cannot hurt and garbling cannot help. A function
convex on beliefs has this property when there are finitely many observations.

## Main definitions

* `valueOfInformation V κ π`: the expected value of the posterior less the value of the prior.

## Main statements

* `valueOfInformation_const`: an experiment whose law does not depend on the parameter is
  worth nothing.
* `valueOfInformation_id`: observing the parameter is worth the expected value of its point-mass
  beliefs, less the value of the prior.
* `valueOfInformation_comp_le`: garbling cannot raise the value of an experiment if the value
  function satisfies Jensen's inequality at the posteriors.
* `valueOfInformation_nonneg_of_convexOn`, `valueOfInformation_comp_le_of_convexOn`: information
  cannot hurt and garbling cannot help, for a value function convex on beliefs.
* `valueOfInformation_eq_integral_bregmanDiv`: the value of information is the expected Bregman
  divergence from the prior to the posterior.

## Implementation notes

The value function is an arbitrary real function of the belief, so the value of information can be
negative. The theorems about convex functions assume finitely many observations, since in general
Jensen's inequality needs a topology on beliefs.

## References

* [degroot-1962]
* [raiffa-schlaifer-1961]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Θ 𝓧 : Type*} {mΘ : MeasurableSpace Θ} {m𝓧 : MeasurableSpace 𝓧}

/-- The value of information of the experiment `κ` to an agent with prior `π` who values a
belief by `V` is the expected value of the posterior less the value of the prior. -/
noncomputable def valueOfInformation [StandardBorelSpace Θ] [Nonempty Θ] (V : Measure Θ → ℝ)
    (κ : Kernel Θ 𝓧) [IsFiniteKernel κ] (π : Measure Θ) [IsFiniteMeasure π] : ℝ :=
  ∫ x, V ((κ†π) x) ∂(κ ∘ₘ π) - V π

section Basic

variable [StandardBorelSpace Θ] [Nonempty Θ] (κ : Kernel Θ 𝓧) [IsFiniteKernel κ]
  (π : Measure Θ) [IsFiniteMeasure π]

theorem valueOfInformation_smul (V : Measure Θ → ℝ) (c : ℝ) :
    valueOfInformation (c • V) κ π = c * valueOfInformation V κ π := by
  simp only [valueOfInformation, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_sub]

omit [IsFiniteKernel κ] in
/-- An experiment whose law does not depend on the parameter is worth nothing. -/
theorem valueOfInformation_const (V : Measure Θ → ℝ) (ν : Measure 𝓧) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure π] : valueOfInformation V (Kernel.const Θ ν) π = 0 := by
  rw [valueOfInformation, Measure.const_comp, measure_univ, one_smul, sub_eq_zero,
    integral_congr_ae ((posterior_const ν π).mono fun x hx ↦ congrArg V hx)]
  simp

/-- Observing the parameter itself leaves a point-mass belief at each value. -/
theorem valueOfInformation_id (V : Measure Θ → ℝ) :
    valueOfInformation V Kernel.id π = ∫ θ, V (Measure.dirac θ) ∂π - V π := by
  rw [valueOfInformation, Measure.id_comp]
  congr 1
  exact integral_congr_ae
    ((posterior_id π).mono fun θ hθ ↦ congrArg V (hθ.trans (Kernel.id_apply θ)))

/-- An expectation is worth nothing to learn about: the posteriors average to the prior. -/
theorem valueOfInformation_integral {g : Θ → ℝ} (κ : Kernel Θ 𝓧) [IsMarkovKernel κ]
    (hg : Integrable g π) : valueOfInformation (fun ν ↦ ∫ θ, g θ ∂ν) κ π = 0 := by
  rw [valueOfInformation, sub_eq_zero, ← Measure.integral_comp (by rwa [posterior_comp_self]),
    posterior_comp_self]

end Basic

/-! ### Garbling -/

section Garbling

variable [StandardBorelSpace Θ] [Nonempty Θ] {𝓧' : Type*} {m𝓧' : MeasurableSpace 𝓧'}
  {V : Measure Θ → ℝ} (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] (π : Measure Θ) [IsFiniteMeasure π]
  (η : Kernel 𝓧 𝓧') [IsMarkovKernel η]

/-- Garbling an experiment cannot raise its value if, at almost every garbled observation, the
value of the average of the original posteriors is at most their average value. -/
theorem valueOfInformation_comp_le [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    (hi : Integrable (fun x ↦ V ((κ†π) x)) (κ ∘ₘ π))
    (hi' : Integrable (fun x' ↦ V (((η ∘ₖ κ)†π) x')) ((η ∘ₖ κ) ∘ₘ π))
    (hV : ∀ᵐ x' ∂((η ∘ₖ κ) ∘ₘ π),
      V (κ†π ∘ₘ (η†(κ ∘ₘ π)) x') ≤ ∫ x, V ((κ†π) x) ∂(η†(κ ∘ₘ π)) x') :
    valueOfInformation V (η ∘ₖ κ) π ≤ valueOfInformation V κ π := by
  rw [← Measure.comp_assoc] at hi' hV
  have hp : η†(κ ∘ₘ π) ∘ₘ (η ∘ₘ κ ∘ₘ π) = κ ∘ₘ π := posterior_comp_self
  rw [← hp] at hi
  refine sub_le_sub_right ?_ _
  rw [← Measure.comp_assoc]
  calc _ ≤ ∫ x', ∫ x, V ((κ†π) x) ∂(η†(κ ∘ₘ π)) x' ∂(η ∘ₘ κ ∘ₘ π) := by
        refine integral_mono_ae hi' (Measure.integrable_integral_comp hi) ?_
        filter_upwards [hV, posterior_comp (κ := κ) (μ := π) (η := η)] with x' h hx'
        rwa [hx', Kernel.comp_apply]
    _ = _ := by rw [← Measure.integral_comp hi, hp]

end Garbling

/-! ### Convex value functions -/

/-- A mixture of two probability measures is a probability measure. -/
theorem convex_setOf_isProbabilityMeasure :
    Convex ℝ≥0 {μ : Measure Θ | IsProbabilityMeasure μ} := by
  intro μ hμ ν hν a b _ _ hab
  have : IsProbabilityMeasure μ := hμ
  have : IsProbabilityMeasure ν := hν
  refine ⟨?_⟩
  simp only [FunLike.coe_add, Measure.coe_nnreal_smul_apply, Pi.add_apply, measure_univ, mul_one]
  exact_mod_cast hab

/-- Jensen's inequality for a function convex on beliefs, at an average of finitely many beliefs. -/
theorem _root_.ConvexOn.map_comp_le {V : Measure Θ → ℝ} [Finite 𝓧] [MeasurableSingletonClass 𝓧]
    (hV : ConvexOn ℝ≥0 {μ : Measure Θ | IsProbabilityMeasure μ} V) (μ : Measure 𝓧)
    [IsProbabilityMeasure μ] (κ : Kernel 𝓧 Θ) [IsMarkovKernel κ] :
    V (κ ∘ₘ μ) ≤ ∫ x, V (κ x) ∂μ := by
  cases nonempty_fintype 𝓧
  have hne (x : 𝓧) : μ {x} ≠ ∞ := measure_ne_top _ _
  have hw : ∑ x, (μ {x}).toNNReal = 1 := by
    apply ENNReal.coe_injective
    simp [ENNReal.coe_toNNReal (hne _)]
  have hp : ∑ x, (μ {x}).toNNReal • κ x = κ ∘ₘ μ :=
    (Finset.sum_congr rfl fun x _ ↦ by
      rw [ENNReal.smul_def, ENNReal.coe_toNNReal (hne x)]).trans <| by
      rw [← Measure.sum_fintype, ← Measure.comp_eq_sum_of_countable]
  have h := hV.map_sum_smul_le (t := Finset.univ) (w := fun x ↦ (μ {x}).toNNReal)
    (p := fun x ↦ κ x) (fun _ _ ↦ bot_le) hw
    fun x _ ↦ (inferInstance : IsProbabilityMeasure (κ x))
  rw [hp] at h
  rw [integral_fintype .of_finite]
  exact h.trans_eq (Finset.sum_congr rfl fun x _ ↦ by
    rw [NNReal.smul_def, measureReal_def, ENNReal.coe_toNNReal_eq_toReal])

section Convex

variable [StandardBorelSpace Θ] [Nonempty Θ] [Finite 𝓧] [MeasurableSingletonClass 𝓧]
  (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] (π : Measure Θ) [IsProbabilityMeasure π]

/-- Information has nonnegative value for a value function that is convex on beliefs, since the
prior is the average of the posteriors. -/
theorem valueOfInformation_nonneg_of_convexOn {V : Measure Θ → ℝ}
    (hV : ConvexOn ℝ≥0 {μ : Measure Θ | IsProbabilityMeasure μ} V) :
    0 ≤ valueOfInformation V κ π := by
  have h := hV.map_comp_le (κ ∘ₘ π) (κ†π)
  rw [posterior_comp_self] at h
  exact sub_nonneg.2 h

/-- Garbling an experiment cannot raise its value for a value function that is convex on
beliefs. -/
theorem valueOfInformation_comp_le_of_convexOn {𝓧' : Type*} {m𝓧' : MeasurableSpace 𝓧'} [Finite 𝓧']
    [MeasurableSingletonClass 𝓧'] {V : Measure Θ → ℝ}
    (hV : ConvexOn ℝ≥0 {μ : Measure Θ | IsProbabilityMeasure μ} V)
    (η : Kernel 𝓧 𝓧') [IsMarkovKernel η] :
    valueOfInformation V (η ∘ₖ κ) π ≤ valueOfInformation V κ π := by
  have : Nonempty 𝓧 := (κ ∘ₘ π).nonempty_of_neZero
  exact valueOfInformation_comp_le κ π η .of_finite .of_finite
    (ae_of_all _ fun _ ↦ hV.map_comp_le _ _)

/-- The value of information is the expected Bregman divergence of the value function from the
prior to the posterior, along any `g` whose expectation over the posteriors is its value at the
prior. -/
theorem valueOfInformation_eq_integral_bregmanDiv (V g : Measure Θ → ℝ)
    (hg : ∫ x, g ((κ†π) x) ∂(κ ∘ₘ π) = g π) :
    valueOfInformation V κ π = ∫ x, bregmanDiv V g π ((κ†π) x) ∂(κ ∘ₘ π) := by
  simp only [bregmanDiv, valueOfInformation]
  rw [integral_sub .of_finite .of_finite, integral_sub .of_finite .of_finite,
    integral_sub .of_finite .of_finite, hg]
  simp

/-- The value of information is the expected Bregman divergence of the value function from the
prior to the posterior, along the expectation of any function of the parameter. -/
theorem valueOfInformation_eq_integral_bregmanDiv_integral [Finite Θ] [MeasurableSingletonClass Θ]
    (V : Measure Θ → ℝ) (g : Θ → ℝ) :
    valueOfInformation V κ π =
      ∫ x, bregmanDiv V (fun μ ↦ ∫ θ, g θ ∂μ) π ((κ†π) x) ∂(κ ∘ₘ π) :=
  valueOfInformation_eq_integral_bregmanDiv κ π V _ <| by
    have h := valueOfInformation_integral π (g := g) κ .of_finite
    rwa [valueOfInformation, sub_eq_zero] at h

end Convex

end ProbabilityTheory
