/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.Basic
public import Linglib.Core.Probability.Decision.DecisionValue

/-!
# Mutual information as a value of information

Suppose an agent values a belief by its negative entropy, so that a belief is better the less
uncertain it is. The value of an experiment to this agent is the expected reduction in entropy from
the prior to the posterior, which Lindley proposed as the information the experiment provides. We
show that it is the mutual information of the parameter and the observation.

If only the uncertainty about a function `X` of the parameter matters, then the value of observing
another function `Y` is the mutual information `I[X : Y]`.

## Main results

* `InformationTheory.valueOfInformation_neg_measureEntropy`: the expected reduction in entropy is
  the mutual information of the joint law.
* `InformationTheory.valueOfInformation_neg_entropy`: the expected reduction in the entropy of `X`
  from observing `Y` is `I[X : Y]`.

## References

* [lindley-1956]
-/

public section

open MeasureTheory ProbabilityTheory

namespace InformationTheory

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧] [StandardBorelSpace Θ] [Nonempty Θ]
  [Fintype 𝓧] [MeasurableSingletonClass 𝓧] (π : Measure Θ) [IsProbabilityMeasure π]

/-- The value of an experiment to an agent who values a belief by its negative entropy is the mutual
information of the parameter and the observation. -/
theorem valueOfInformation_neg_measureEntropy [Fintype Θ] [MeasurableSingletonClass Θ]
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] :
    valueOfInformation (fun μ ↦ -Hm[μ]) κ π = Im[π ⊗ₘ κ] := by
  have h := condEntropy_snd_fst_compProd (κ†π) (κ ∘ₘ π)
  rw [condEntropy_snd_fst, Measure.snd_compProd, posterior_comp_self,
    compProd_posterior_eq_map_swap, measureMutualInfo_map_swap] at h
  rw [valueOfInformation, integral_neg, integral_fintype .of_finite]
  simp only [smul_eq_mul]
  linarith

/-- The value of observing `Y` to an agent who values a belief by the negative entropy of `X` is the
mutual information of `X` and `Y`. -/
theorem valueOfInformation_neg_entropy {S : Type*} [MeasurableSpace S] [Fintype S]
    [MeasurableSingletonClass S] {X : Θ → S} (hX : Measurable X) {Y : Θ → 𝓧} (hY : Measurable Y) :
    valueOfInformation (fun μ ↦ -H[X ; μ]) (Kernel.deterministic Y hY) π = I[X : Y ; π] := by
  rw [valueOfInformation_deterministic, mutualInfo_eq_entropy_sub_condEntropy π hX hY,
    condEntropy_eq_sum X hY]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

end InformationTheory
