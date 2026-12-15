/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.CompProd
public import Linglib.Core.Probability.Kernel.Softmax
import Linglib.Core.InformationTheory.Entropy.Softmax

/-!
# The rate–distortion tradeoff

Let `ν` be a distribution of inputs on a finite type, `q` a Markov kernel to a finite type of
outputs, and `score` an extended-real score of the pairs. The rate–distortion tradeoff of `q` is
`Im[ν ⊗ₘ q] - ∫ score ∂(ν ⊗ₘ q)`, the information the output carries about the input less the
expected score. For a distortion `d` and a multiplier `β`, the score is `-β * d`.

The Gibbs kernel over the output marginal `q ∘ₘ ν` gives an output `s` at the input `a` a mass
proportional to `(q ∘ₘ ν) {s} * exp (score a s)`. We show that its tradeoff is below that of `q` by
at least the average divergence of the rows of `q` from its own. So replacing `q` by this kernel,
the step of the Blahut–Arimoto algorithm for the rate–distortion function, never raises the
tradeoff, and a kernel that the step does not improve is equal to the Gibbs kernel over its own
marginal at every input of positive mass.

## Main results

* `InformationTheory.measureMutualInfo_sub_integral_gibbs_add_le`: the step lowers the tradeoff by
  at least the average divergence of the rows.
* `InformationTheory.eq_gibbs_of_measureMutualInfo_sub_integral_le`: a kernel that the step does not
  improve is a fixed point of it.

## Implementation notes

A score of `⊥` excludes an output at an input. The hypothesis `q a ≪ Kernel.gibbs (q ∘ₘ ν) score a`
says that `q` uses no excluded output, so that the integral of the real part of the score is the
expected score.

## References

* [blahut-1972]
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

variable {α S : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] {ν : Measure α}
  {score : α → S → EReal} {q : Kernel α S}

/-- A kernel that uses no output of score `⊥` is absolutely continuous with respect to the Gibbs
kernel over its own output marginal. -/
theorem ProbabilityTheory.Kernel.absolutelyContinuous_gibbs_comp [IsFiniteMeasure ν]
    [IsFiniteKernel q] {a : α} (ha : ν {a} ≠ 0) (htop : ∀ s, score a s ≠ ⊤)
    (hbot : ∀ s, q a {s} ≠ 0 → score a s ≠ ⊥) : q a ≪ Kernel.gibbs (q ∘ₘ ν) score a :=
  Measure.absolutelyContinuous_of_singleton fun s ↦ not_imp_not.1 fun hs ↦
    Kernel.gibbs_apply_singleton_ne_zero htop
      (Measure.comp_apply_singleton_ne_zero q ν ha hs) (hbot s hs)

namespace InformationTheory

variable [IsProbabilityMeasure ν] [IsMarkovKernel q]

/-- The tradeoff of `q` plus the divergence of its output marginal from `ρ` is the average over the
inputs of the divergence of its rows from those of the Gibbs kernel over `ρ`, less the logs of
their total weights. -/
theorem measureMutualInfo_sub_integral_add_toReal_klDiv (ρ : Measure S) [IsProbabilityMeasure ρ]
    (htop : ∀ a s, score a s ≠ ⊤) (hq : ∀ a, q a ≪ Kernel.gibbs ρ score a) :
    Im[ν ⊗ₘ q] - ∫ z, (score z.1 z.2).toReal ∂(ν ⊗ₘ q) + (klDiv (q ∘ₘ ν) ρ).toReal =
      ∑ a, ν.real {a} * ((klDiv (q a) (Kernel.gibbs ρ score a)).toReal -
        log (∑ s, (ρ {s} * EReal.exp (score a s)).toReal)) := by
  have h := sum_mul_toReal_klDiv q ν ρ fun a _ ↦
    (hq a).trans (Kernel.gibbs_absolutelyContinuous ρ score a)
  rw [sub_add_eq_add_sub, ← h, Measure.integral_compProd_eq_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [toReal_klDiv_gibbs_right (htop a) (hq a), smul_eq_mul]
  ring

/-- Replacing `q` by the Gibbs kernel over its output marginal lowers the tradeoff by at least the
average divergence of the rows of `q` from the rows of that kernel. -/
theorem measureMutualInfo_sub_integral_gibbs_add_le (htop : ∀ a s, score a s ≠ ⊤)
    (hq : ∀ a, q a ≪ Kernel.gibbs (q ∘ₘ ν) score a) :
    Im[ν ⊗ₘ Kernel.gibbs (q ∘ₘ ν) score] -
        ∫ z, (score z.1 z.2).toReal ∂(ν ⊗ₘ Kernel.gibbs (q ∘ₘ ν) score) +
        ∑ a, ν.real {a} * (klDiv (q a) (Kernel.gibbs (q ∘ₘ ν) score a)).toReal ≤
      Im[ν ⊗ₘ q] - ∫ z, (score z.1 z.2).toReal ∂(ν ⊗ₘ q) := by
  have : IsMarkovKernel (Kernel.gibbs (q ∘ₘ ν) score) :=
    ⟨fun a ↦ Kernel.isProbabilityMeasure_gibbs_of_absolutelyContinuous (htop a) (hq a)⟩
  have h₁ := measureMutualInfo_sub_integral_add_toReal_klDiv (ν := ν) (q ∘ₘ ν) htop hq
  have h₂ := measureMutualInfo_sub_integral_add_toReal_klDiv (ν := ν) (q ∘ₘ ν) htop
    fun a ↦ (.rfl : Kernel.gibbs (q ∘ₘ ν) score a ≪ _)
  simp only [klDiv_self, ENNReal.toReal_zero, add_zero, mul_sub, mul_zero,
    sum_sub_distrib, sum_const_zero] at h₁ h₂
  linarith [(klDiv (Kernel.gibbs (q ∘ₘ ν) score ∘ₘ ν) (q ∘ₘ ν)).toReal_nonneg]

/-- If the Gibbs kernel over the output marginal of `q` has no lower tradeoff than `q`, then `q`
agrees with it at every input of positive mass. -/
theorem eq_gibbs_of_measureMutualInfo_sub_integral_le (htop : ∀ a s, score a s ≠ ⊤)
    (hq : ∀ a, q a ≪ Kernel.gibbs (q ∘ₘ ν) score a)
    (h : Im[ν ⊗ₘ q] - ∫ z, (score z.1 z.2).toReal ∂(ν ⊗ₘ q) ≤
      Im[ν ⊗ₘ Kernel.gibbs (q ∘ₘ ν) score] -
        ∫ z, (score z.1 z.2).toReal ∂(ν ⊗ₘ Kernel.gibbs (q ∘ₘ ν) score))
    {a : α} (ha : ν {a} ≠ 0) : q a = Kernel.gibbs (q ∘ₘ ν) score a := by
  have h0 (a : α) (_ : a ∈ univ) :
      0 ≤ ν.real {a} * (klDiv (q a) (Kernel.gibbs (q ∘ₘ ν) score a)).toReal :=
    mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg
  have hs := (sum_eq_zero_iff_of_nonneg h0).1 <| (sum_nonneg h0).antisymm' <| by
    linarith [measureMutualInfo_sub_integral_gibbs_add_le (ν := ν) htop hq]
  have := (mul_eq_zero.1 (hs a (mem_univ a))).resolve_left
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 ha)
  exact klDiv_eq_zero_iff.1 (((ENNReal.toReal_eq_zero_iff _).1 this).resolve_right
    (klDiv_ne_top (hq a) .of_finite))

end InformationTheory
