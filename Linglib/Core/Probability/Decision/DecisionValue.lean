/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.ConditionalProbability
public import Linglib.Core.Probability.Decision.ValueOfInformation
public import Mathlib.Probability.Decision.BayesEstimator
public import Mathlib.Probability.Decision.Risk.Basic
public import Mathlib.Probability.Decision.Risk.RiskIncrease

/-!
# The decision value of a belief

Consider an agent who must choose an action `a` and receives the utility `U θ a` when the parameter
is `θ`. The decision value `decisionValue U μ` of a belief `μ` is the best expected utility
`⨆ a, ∫ θ, U θ a ∂μ` of an action. The value of an experiment to this agent is the value of
information of `decisionValue U`.

One action has to serve every belief in an average, so the decision value of an average of beliefs
is at most their average decision value. It follows that information cannot hurt, that garbling
cannot help, and that no experiment is worth more than observing the parameter itself. For utilities
bounded by `C`, the value of an experiment is its risk increase at the loss `C - U`.

An experiment that observes a function of the parameter is a deterministic kernel. Its value is a
sum over the fibres of the function, and a function `g` worth no more than `f` to an agent guessing
the value of `g` factors through `f`.

## Main definitions

* `decisionValue U μ`: the best expected utility of an action under the belief `μ`.

## Main statements

* `decisionValue_comp_le`: the decision value of an average of beliefs is at most the average
  of their decision values.
* `valueOfInformation_decisionValue_nonneg`, `valueOfInformation_decisionValue_comp_le`:
  information cannot hurt, and garbling cannot help.
* `valueOfInformation_decisionValue_le_id`: no experiment is worth more than observing the
  parameter.
* `valueOfInformation_decisionValue_eq_id_iff`: an experiment is worth that much exactly when,
  at each observation, one action is best at every parameter still possible.
* `riskIncrease_ofReal_sub`: at the loss `C - U`, the risk increase is the value of information
  of the decision value.
* `valueOfInformation_deterministic`: the value of observing a function of the parameter as a sum
  over its fibres.
* `factorsThrough_of_valueOfInformation_le`: a function worth no more than `f` to an agent guessing
  its value factors through `f`.

## Implementation notes

The decision value is a supremum over the action type, `0` when there is no action. Utilities are
real and may be unbounded, whereas the losses of `bayesRisk` and `riskIncrease` take values in
`ℝ≥0∞`, so the comparison with the risk increase needs a bound `C` on the utilities.

## References

* [blackwell-1953]
* [degroot-1962]
* [raiffa-schlaifer-1961]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Θ 𝓧 𝓨 : Type*} {mΘ : MeasurableSpace Θ} {m𝓧 : MeasurableSpace 𝓧}

/-- The decision value of a belief `μ` is the best expected utility of an action under `μ`. -/
noncomputable def decisionValue (U : Θ → 𝓨 → ℝ) (μ : Measure Θ) : ℝ := ⨆ a, ∫ θ, U θ a ∂μ

section DecisionValue

variable {U : Θ → 𝓨 → ℝ}

theorem decisionValue_smul {c : ℝ} (hc : 0 ≤ c) (μ : Measure Θ) :
    decisionValue (c • U) μ = c * decisionValue U μ := by
  simp only [decisionValue, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    Real.mul_iSup_of_nonneg hc]

@[simp]
theorem decisionValue_dirac [MeasurableSingletonClass Θ] (θ : Θ) :
    decisionValue U (Measure.dirac θ) = ⨆ a, U θ a := by
  simp [decisionValue]

variable [Finite 𝓨]

theorem integral_le_decisionValue (μ : Measure Θ) (a : 𝓨) : ∫ θ, U θ a ∂μ ≤ decisionValue U μ :=
  le_ciSup (f := fun a ↦ ∫ θ, U θ a ∂μ) (Set.finite_range _).bddAbove a

end DecisionValue

/-! ### Averages of beliefs -/

section Average

variable [Finite 𝓨] {U : Θ → 𝓨 → ℝ} {μ : Measure 𝓧} {κ : Kernel 𝓧 Θ}

theorem integrable_decisionValue_comp (hU : ∀ a, Integrable (U · a) (κ ∘ₘ μ)) :
    Integrable (fun x ↦ decisionValue U (κ x)) μ := by
  cases nonempty_fintype 𝓨
  have h a : Integrable (fun x ↦ ∫ θ, U θ a ∂κ x) μ := Measure.integrable_integral_comp (hU a)
  rcases isEmpty_or_nonempty 𝓨 with _ | _
  · simp [decisionValue]
  refine (integrable_finsetSum Finset.univ fun a _ ↦ (h a).norm).mono'
    (aestronglyMeasurable_iff_aemeasurable.2 (.iSup fun a ↦ (h a).aemeasurable))
    (ae_of_all _ fun x ↦ ?_)
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a ↦ ∫ θ, U θ a ∂κ x)
  rw [decisionValue, ← ha]
  exact Finset.single_le_sum (f := fun a ↦ ‖∫ θ, U θ a ∂κ x‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ a)

/-- The decision value of an average of beliefs is at most the average of their decision values,
since one action has to serve all of them. -/
theorem decisionValue_comp_le (hU : ∀ a, Integrable (U · a) (κ ∘ₘ μ)) :
    decisionValue U (κ ∘ₘ μ) ≤ ∫ x, decisionValue U (κ x) ∂μ := by
  rcases isEmpty_or_nonempty 𝓨 with _ | _
  · simp [decisionValue]
  exact ciSup_le fun a ↦ (Measure.integral_comp (hU a)).trans_le <|
    integral_mono (Measure.integrable_integral_comp (hU a)) (integrable_decisionValue_comp hU)
      fun x ↦ integral_le_decisionValue _ a

end Average

/-- The decision value is convex on beliefs: a mixture of beliefs is worth at most the mixture
of their values, since one action has to serve both. -/
theorem convexOn_decisionValue [Finite Θ] [MeasurableSingletonClass Θ] [Finite 𝓨]
    (U : Θ → 𝓨 → ℝ) : ConvexOn ℝ≥0 {μ : Measure Θ | IsProbabilityMeasure μ} (decisionValue U) := by
  refine ⟨convex_setOf_isProbabilityMeasure, fun μ hμ ν hν a b _ _ _ ↦ ?_⟩
  have : IsProbabilityMeasure μ := hμ
  have : IsProbabilityMeasure ν := hν
  rcases isEmpty_or_nonempty 𝓨 with h | h
  · simp [decisionValue]
  refine ciSup_le fun y ↦ ?_
  rw [integral_add_measure .of_finite .of_finite, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, NNReal.smul_def,
    NNReal.smul_def]
  exact add_le_add (mul_le_mul_of_nonneg_left (integral_le_decisionValue μ y) a.2)
    (mul_le_mul_of_nonneg_left (integral_le_decisionValue ν y) b.2)

/-- Along an action that is best at the prior, the Bregman divergence of the decision value to a
belief is what re-optimizing there gains over keeping that action. -/
theorem bregmanDiv_decisionValue {U : Θ → 𝓨 → ℝ} {a : 𝓨} {π : Measure Θ}
    (ha : ∫ θ, U θ a ∂π = decisionValue U π) (μ : Measure Θ) :
    bregmanDiv (decisionValue U) (fun ν ↦ ∫ θ, U θ a ∂ν) π μ =
      decisionValue U μ - ∫ θ, U θ a ∂μ := by
  rw [bregmanDiv, ha]
  ring

/-! ### Information and garbling -/

section Inequalities

variable [StandardBorelSpace Θ] [Nonempty Θ] [Finite 𝓨] {U : Θ → 𝓨 → ℝ} {π : Measure Θ}
  [IsFiniteMeasure π] (hU : ∀ a, Integrable (U · a) π) (κ : Kernel Θ 𝓧) [IsMarkovKernel κ]
include hU

theorem integrable_decisionValue_posterior :
    Integrable (fun x ↦ decisionValue U ((κ†π) x)) (κ ∘ₘ π) :=
  integrable_decisionValue_comp (by rwa [posterior_comp_self])

/-- Information has nonnegative value to an expected-utility maximizer. -/
theorem valueOfInformation_decisionValue_nonneg :
    0 ≤ valueOfInformation (decisionValue U) κ π := by
  have h := decisionValue_comp_le (U := U) (κ := κ†π) (μ := κ ∘ₘ π) (by rwa [posterior_comp_self])
  rw [posterior_comp_self] at h
  exact sub_nonneg.2 h

/-- Garbling an experiment cannot raise its value to an expected-utility maximizer. -/
theorem valueOfInformation_decisionValue_comp_le [StandardBorelSpace 𝓧] {𝓧' : Type*}
    {m𝓧' : MeasurableSpace 𝓧'} (η : Kernel 𝓧 𝓧') [IsMarkovKernel η] :
    valueOfInformation (decisionValue U) (η ∘ₖ κ) π ≤ valueOfInformation (decisionValue U) κ π := by
  have : Nonempty 𝓧 := (κ (Classical.arbitrary Θ)).nonempty_of_neZero
  refine valueOfInformation_comp_le κ π η (integrable_decisionValue_posterior hU κ)
    (integrable_decisionValue_posterior hU _) ?_
  have hc : (κ†π ∘ₖ η†(κ ∘ₘ π)) ∘ₘ ((η ∘ₖ κ) ∘ₘ π) = π := by
    rw [← Measure.comp_assoc, ← Measure.comp_assoc, posterior_comp_self, posterior_comp_self]
  have h a : ∀ᵐ x' ∂((η ∘ₖ κ) ∘ₘ π), Integrable (U · a) ((κ†π ∘ₖ η†(κ ∘ₘ π)) x') :=
    Measure.ae_integrable_of_integrable_comp (by rw [hc]; exact hU a)
  filter_upwards [ae_all_iff.2 h] with x' hx'
  exact decisionValue_comp_le (by simpa only [Kernel.comp_apply] using hx')

/-- No experiment is worth more than observing the parameter itself, the expected value of
perfect information. -/
theorem valueOfInformation_decisionValue_le_id :
    valueOfInformation (decisionValue U) κ π ≤
      valueOfInformation (decisionValue U) Kernel.id π := by
  simpa only [Kernel.comp_id] using valueOfInformation_decisionValue_comp_le hU Kernel.id κ

end Inequalities

/-! ### Perfect information -/

section Perfect

variable [Finite Θ] [MeasurableSingletonClass Θ] [Finite 𝓨] [Nonempty 𝓨] (U : Θ → 𝓨 → ℝ)
  (μ : Measure Θ) [IsFiniteMeasure μ]

/-- No belief is worth more than choosing the best action at each parameter. -/
theorem decisionValue_le_integral_iSup : decisionValue U μ ≤ ∫ θ, ⨆ a, U θ a ∂μ :=
  ciSup_le fun a ↦ integral_mono .of_finite .of_finite fun θ ↦
    le_ciSup (Set.finite_range (U θ)).bddAbove a

/-- A belief is worth as much as knowing the parameter exactly when one action is best at every
parameter it gives weight to. -/
theorem decisionValue_eq_integral_iSup_iff :
    decisionValue U μ = ∫ θ, ⨆ a, U θ a ∂μ ↔ ∃ a, ∀ θ, μ {θ} ≠ 0 → ∀ b, U θ b ≤ U θ a := by
  have hsup (θ : Θ) (a : 𝓨) : U θ a ≤ ⨆ b, U θ b := le_ciSup (Set.finite_range (U θ)).bddAbove a
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finite.exists_max fun a ↦ ∫ θ, U θ a ∂μ
    have hDV : decisionValue U μ = ∫ θ, U θ a ∂μ :=
      le_antisymm (ciSup_le ha) (integral_le_decisionValue μ a)
    have h0 : ∫ θ, ((⨆ b, U θ b) - U θ a) ∂μ = 0 := by
      rw [integral_sub .of_finite .of_finite, ← h, hDV, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg (fun θ ↦ sub_nonneg.2 (hsup θ a)) .of_finite).1 h0
    exact ⟨a, fun θ hθ b ↦ (hsup θ b).trans_eq (sub_eq_zero.1 (ae_iff_of_countable.1 hae θ hθ))⟩
  · rintro ⟨a, ha⟩
    refine le_antisymm (decisionValue_le_integral_iSup U μ)
      (le_trans (le_of_eq ?_) (integral_le_decisionValue μ a))
    exact integral_congr_ae (ae_iff_of_countable.2 fun θ hθ ↦
      le_antisymm (ciSup_le (ha θ hθ)) (hsup θ a))

end Perfect

section PerfectExperiment

variable [Finite Θ] [MeasurableSingletonClass Θ] [StandardBorelSpace Θ] [Nonempty Θ] [Finite 𝓧]
  [MeasurableSingletonClass 𝓧] [Finite 𝓨] (U : Θ → 𝓨 → ℝ) (κ : Kernel Θ 𝓧) [IsMarkovKernel κ]
  (π : Measure Θ) [IsProbabilityMeasure π]

/-- An experiment is worth the value of perfect information exactly when, at each observation,
one action is best at every parameter that the prior and the experiment leave possible. -/
theorem valueOfInformation_decisionValue_eq_id_iff [Nonempty 𝓨] :
    valueOfInformation (decisionValue U) κ π = valueOfInformation (decisionValue U) Kernel.id π ↔
      ∀ x, ∃ a, ∀ θ, π {θ} ≠ 0 → κ θ {x} ≠ 0 → ∀ b, U θ b ≤ U θ a := by
  have htot : ∫ x, ∫ θ, ⨆ a, U θ a ∂(κ†π) x ∂(κ ∘ₘ π) = ∫ θ, ⨆ a, U θ a ∂π := by
    conv_rhs => rw [← posterior_comp_self (κ := κ) (μ := π)]
    exact (Measure.integral_comp .of_finite).symm
  rw [valueOfInformation, valueOfInformation_id]
  simp only [decisionValue_dirac]
  rw [sub_left_inj, ← htot,
    integral_eq_iff_of_ae_le .of_finite .of_finite
      (ae_of_all _ fun x ↦ decisionValue_le_integral_iSup U ((κ†π) x)),
    Filter.EventuallyEq, ae_iff_of_countable]
  refine forall_congr' fun x ↦ ?_
  by_cases hx : (κ ∘ₘ π) {x} = 0
  · refine iff_of_true (fun h ↦ (h hx).elim) ⟨Classical.arbitrary 𝓨, fun θ hθ hκ ↦ ?_⟩
    rw [Measure.bind_apply (.singleton x) κ.aemeasurable,
      lintegral_eq_zero_iff (κ.measurable_coe (.singleton x))] at hx
    exact (hκ (ae_iff_of_countable.1 hx θ hθ)).elim
  · rw [imp_iff_right hx, decisionValue_eq_integral_iSup_iff]
    exact exists_congr fun a ↦ forall_congr' fun θ ↦ by
      rw [posterior_apply_singleton_ne_zero_iff κ π hx, and_imp]

end PerfectExperiment

section ArgminEstimator

variable {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace Θ] [Nonempty Θ] [Countable 𝓧]
  [MeasurableSingletonClass 𝓧] [Finite 𝓨] [Nonempty 𝓨]

/-- With countably many observations and finitely many estimates, choosing a minimizer of the
posterior expected loss at each observation gives an argmin estimator. -/
theorem hasArgminEstimator_of_finite (ℓ : Θ → 𝓨 → ℝ≥0∞) (P : Kernel Θ 𝓧) [IsFiniteKernel P]
    (π : Measure Θ) [IsFiniteMeasure π] : HasArgminEstimator ℓ P π := by
  choose f hf using fun x ↦ Finite.exists_min fun y ↦ ∫⁻ θ, ℓ θ y ∂(P†π) x
  exact ⟨f, ⟨measurable_of_countable f, ae_of_all _ fun x ↦
    le_antisymm (le_iInf (hf x)) (iInf_le _ _)⟩⟩

end ArgminEstimator

/-! ### The decision value and the risk increase -/

section Regret

variable [Finite Θ] [MeasurableSingletonClass Θ] [Finite 𝓨] [Nonempty 𝓨] {U : Θ → 𝓨 → ℝ}
  {C : ℝ} (hC : ∀ θ a, U θ a ≤ C)
include hC

omit [Finite 𝓨] in
theorem decisionValue_le (μ : Measure Θ) [IsProbabilityMeasure μ] : decisionValue U μ ≤ C :=
  ciSup_le fun a ↦ (integral_mono .of_finite (integrable_const C) (hC · a)).trans (by simp)

theorem iInf_lintegral_ofReal_sub (μ : Measure Θ) [IsProbabilityMeasure μ] :
    ⨅ a, ∫⁻ θ, ENNReal.ofReal (C - U θ a) ∂μ = ENNReal.ofReal (C - decisionValue U μ) := by
  have h a : ∫⁻ θ, ENNReal.ofReal (C - U θ a) ∂μ = ENNReal.ofReal (C - ∫ θ, U θ a ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal .of_finite
        (ae_of_all _ fun θ ↦ sub_nonneg.2 (hC θ a)),
      integral_sub (integrable_const C) .of_finite, integral_const, probReal_univ, one_smul]
  simp_rw [h]
  obtain ⟨a, ha⟩ := Finite.exists_max fun a ↦ ∫ θ, U θ a ∂μ
  have hv : decisionValue U μ = ∫ θ, U θ a ∂μ :=
    le_antisymm (ciSup_le ha) (integral_le_decisionValue μ a)
  rw [hv]
  exact le_antisymm (iInf_le _ a) (le_iInf fun b ↦ ENNReal.ofReal_le_ofReal (by linarith [ha b]))

variable [StandardBorelSpace Θ] [Nonempty Θ] [Finite 𝓧] [MeasurableSingletonClass 𝓧]
  (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] (π : Measure Θ) [IsProbabilityMeasure π]

omit [Finite 𝓨] in
private theorem integral_decisionValue_posterior_le :
    ∫ x, decisionValue U ((κ†π) x) ∂(κ ∘ₘ π) ≤ C :=
  (integral_mono .of_finite (integrable_const C) fun _ ↦ decisionValue_le hC _).trans (by simp)

variable [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]

theorem bayesRisk_ofReal_sub :
    bayesRisk (fun θ a ↦ ENNReal.ofReal (C - U θ a)) κ π =
      ENNReal.ofReal (C - ∫ x, decisionValue U ((κ†π) x) ∂(κ ∘ₘ π)) := by
  rw [(hasArgminEstimator_of_finite _ κ π).bayesRisk_eq (measurable_of_countable _)]
  simp_rw [iInf_lintegral_ofReal_sub hC]
  rw [← ofReal_integral_eq_lintegral_ofReal .of_finite
      (ae_of_all _ fun x ↦ sub_nonneg.2 (decisionValue_le hC _)),
    integral_sub (integrable_const C) .of_finite, integral_const, probReal_univ, one_smul]

/-- At the regret loss `C − U`, the risk increase of an experiment is the value of information
of the decision value. -/
theorem riskIncrease_ofReal_sub :
    riskIncrease (fun θ a ↦ ENNReal.ofReal (C - U θ a)) κ π =
      ENNReal.ofReal (valueOfInformation (decisionValue U) κ π) := by
  rw [riskIncrease_eq_iInf_sub (measurable_of_countable _), bayesRisk_ofReal_sub hC,
    iInf_lintegral_ofReal_sub hC,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 (integral_decisionValue_posterior_le hC κ π)),
    valueOfInformation]
  congr 1
  ring

end Regret

/-! ### Deterministic experiments -/

section Deterministic

variable [StandardBorelSpace Θ] [Nonempty Θ] [Fintype 𝓧] [MeasurableSingletonClass 𝓧]

/-- The value of information of observing `f` is the decision value of the prior conditioned on
each fibre of `f`, weighted by the fibre's probability, less the decision value of the prior. -/
theorem valueOfInformation_deterministic (V : Measure Θ → ℝ) {f : Θ → 𝓧} (hf : Measurable f)
    (π : Measure Θ) [IsFiniteMeasure π] :
    valueOfInformation V (Kernel.deterministic f hf) π =
      ∑ x, π.real (f ⁻¹' {x}) * V π[|f ⁻¹' {x}] - V π := by
  rw [valueOfInformation, integral_fintype .of_finite, Measure.deterministic_comp_eq_map]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, map_measureReal_apply hf (measurableSet_singleton x)]
  rcases eq_or_ne (π (f ⁻¹' {x})) 0 with h | h
  · simp [measureReal_def, h]
  · rw [posterior_deterministic_eq_cond _ hf h]

variable [Finite Θ] [MeasurableSingletonClass Θ]

theorem valueOfInformation_decisionValue_le_of_factorsThrough [Finite 𝓨] (U : Θ → 𝓨 → ℝ)
    {𝓧' : Type*} {m𝓧' : MeasurableSpace 𝓧'} [Finite 𝓧'] [MeasurableSingletonClass 𝓧']
    {f : Θ → 𝓧} {g : Θ → 𝓧'} (hf : Measurable f) (hg : Measurable g) (h : g.FactorsThrough f)
    (π : Measure Θ) [IsProbabilityMeasure π] :
    valueOfInformation (decisionValue U) (Kernel.deterministic g hg) π ≤
      valueOfInformation (decisionValue U) (Kernel.deterministic f hf) π := by
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have hψ := h.extend_comp (e' := fun _ ↦ g θ₀)
  have := valueOfInformation_decisionValue_comp_le (π := π) (U := U) (fun _ ↦ .of_finite)
    (Kernel.deterministic f hf)
    (Kernel.deterministic (Function.extend f g fun _ ↦ g θ₀) (measurable_of_countable _))
  simp only [Kernel.deterministic_comp_deterministic, hψ] at this
  exact this

/-- If, to an agent rewarded for guessing the value of `g`, observing `g` is worth no more than
observing `f`, then `g` factors through `f`. -/
theorem factorsThrough_of_valueOfInformation_le {𝓧' : Type*} [MeasurableSpace 𝓧'] [Finite 𝓧']
    [MeasurableSingletonClass 𝓧'] [DecidableEq 𝓧'] (f : Θ → 𝓧) (g : Θ → 𝓧') (π : Measure Θ)
    [IsProbabilityMeasure π] (hπ : ∀ θ, π {θ} ≠ 0)
    (h : valueOfInformation (decisionValue fun θ x' ↦ if x' = g θ then 1 else 0)
          (Kernel.deterministic g (measurable_of_countable g)) π ≤
        valueOfInformation (decisionValue fun θ x' ↦ if x' = g θ then 1 else 0)
          (Kernel.deterministic f (measurable_of_countable f)) π) :
    g.FactorsThrough f := by
  have : Nonempty 𝓧' := .map g inferInstance
  have hg := (valueOfInformation_decisionValue_eq_id_iff (fun θ x' ↦ if x' = g θ then 1 else 0)
    (Kernel.deterministic g (measurable_of_countable g)) π).2 fun x' ↦ ⟨x', fun θ _ hθ b ↦ by
      have : g θ = x' := by by_contra hne; simp [Kernel.deterministic_apply, hne] at hθ
      simp only [this, ite_true]; split_ifs <;> norm_num⟩
  have hf := (valueOfInformation_decisionValue_eq_id_iff _ _ π).1
    ((valueOfInformation_decisionValue_le_id (fun _ ↦ .of_finite) _).antisymm (hg.symm.trans_le h))
  intro θ θ' hθ
  obtain ⟨a, ha⟩ := hf (f θ)
  have key θ₁ (h₁ : f θ₁ = f θ) : a = g θ₁ := by
    have := ha θ₁ (hπ θ₁) (by simp [Kernel.deterministic_apply, h₁]) (g θ₁)
    by_contra hne
    simp [hne] at this
    linarith
  exact (key θ rfl).symm.trans (key θ' hθ.symm)

end Deterministic

end ProbabilityTheory
