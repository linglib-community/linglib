/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.Probability.Kernel.Posterior
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# The average divergence of the rows of a kernel

The divergence between the joint laws `μ ⊗ₘ κ` and `μ ⊗ₘ η` is the `μ`-average of the divergence of
the row `κ a` from the row `η a`. For a constant `η`, the chain rule applied in the other order of
the two coordinates gives the *compensation identity*
`∫⁻ a, klDiv (κ a) ν ∂μ = klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) + klDiv (κ ∘ₘ μ) ν`. Of all measures
`ν`, the average `κ ∘ₘ μ` of the rows is therefore the closest to them on average. For the posterior
`κ†μ`, the average divergence from the prior `μ` is the mutual information of `μ ⊗ₘ κ`.

## Main results

* `InformationTheory.klDiv_compProd_right`: the divergence of joint laws with the same first
  marginal.
* `InformationTheory.lintegral_klDiv_posterior`: the average divergence of the posterior from the
  prior.
* `InformationTheory.lintegral_klDiv_eq_add`: the compensation identity.

## Implementation notes

`[UPSTREAM]` candidate for `Mathlib/InformationTheory/KullbackLeibler/ChainRule.lean`.

## References

* [cover-thomas-2006]
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace.CountableOrCountablyGenerated A B]

/-- The divergence between two joint laws with the same first marginal is the average divergence
between the rows of their kernels. -/
theorem klDiv_compProd_right (μ : Measure A) [IsFiniteMeasure μ] (κ η : Kernel A B)
    [IsFiniteKernel κ] [IsFiniteKernel η] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫⁻ a, klDiv (κ a) (η a) ∂μ := by
  by_cases h : ∀ᵐ a ∂μ, κ a ≪ η a
  · rw [klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_compProd_right_iff.2 h),
      Measure.lintegral_compProd (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [h, Measure.ae_ae_of_ae_compProd (rnDeriv_measure_compProd_right μ κ η)]
      with a ha h'
    rw [klDiv_eq_lintegral_klFun_of_ac ha]
    refine lintegral_congr_ae ?_
    filter_upwards [h', Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := a)] with b h₁ h₂
    rw [h₁, h₂]
  · rw [klDiv_of_not_ac (mt Measure.absolutelyContinuous_compProd_right_iff.1 h), eq_comm,
      ← top_le_iff]
    calc ∞ = ∫⁻ _ in {a | κ a ≪ η a}ᶜ, ∞ ∂μ := by
          rw [setLIntegral_const, ENNReal.top_mul (mt mem_ae_iff.2 h)]
      _ = ∫⁻ a in {a | κ a ≪ η a}ᶜ, klDiv (κ a) (η a) ∂μ :=
          setLIntegral_congr_fun (Kernel.measurableSet_absolutelyContinuous κ η).compl
            fun a ha ↦ (klDiv_of_not_ac ha).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The average divergence of the posterior from the prior is the divergence of the joint law from
the product of its marginals. -/
theorem lintegral_klDiv_posterior [MeasurableSpace.CountableOrCountablyGenerated B A]
    [StandardBorelSpace A] [Nonempty A] (κ : Kernel A B) [IsFiniteKernel κ] (μ : Measure A)
    [IsFiniteMeasure μ] :
    ∫⁻ b, klDiv ((κ†μ) b) μ ∂(κ ∘ₘ μ) = klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) := by
  have h := klDiv_compProd_right (κ ∘ₘ μ) (κ†μ) (Kernel.const B μ)
  simp only [Kernel.const_apply] at h
  rw [← h, compProd_posterior_eq_map_swap, Measure.compProd_const, ← Measure.prod_swap (μ := μ)]
  exact klDiv_map_equiv (MeasurableEquiv.prodComm (α := A) (β := B)) _ _

/-- The **compensation identity**. The average divergence of the rows of a Markov kernel from a
measure `ν` is their average divergence from the output marginal, which is the mutual information of
the joint law, plus the divergence of the output marginal from `ν`. -/
theorem lintegral_klDiv_eq_add [StandardBorelSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A B) [IsMarkovKernel κ] (ν : Measure B) [IsFiniteMeasure ν] :
    ∫⁻ a, klDiv (κ a) ν ∂μ = klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) + klDiv (κ ∘ₘ μ) ν := by
  have := μ.nonempty_of_neZero
  have key (ν : Measure B) [IsFiniteMeasure ν] : klDiv (μ ⊗ₘ κ) (μ.prod ν) =
      klDiv ((κ ∘ₘ μ) ⊗ₘ (κ†μ)) ((κ ∘ₘ μ) ⊗ₘ Kernel.const B μ) + klDiv (κ ∘ₘ μ) ν := by
    rw [add_comm, ← klDiv_compProd_eq_add, compProd_posterior_eq_map_swap, Measure.compProd_const,
      ← Measure.prod_swap (μ := μ)]
    exact (klDiv_map_equiv (MeasurableEquiv.prodComm (α := A) (β := B)) _ _).symm
  have h := klDiv_compProd_right μ κ (Kernel.const A ν)
  simp only [Kernel.const_apply] at h
  rw [← h, Measure.compProd_const, key ν, key (κ ∘ₘ μ), klDiv_self, add_zero]

end InformationTheory
