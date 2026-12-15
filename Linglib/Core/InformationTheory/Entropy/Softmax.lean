/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.Basic
public import Linglib.Core.Probability.Kernel.Softmax
import Linglib.Core.InformationTheory.Entropy.Tilted

/-!
# Conditional entropy and the softmax kernel

Let `g : α → β → ℝ` be a score on finite types, `σ` the softmax kernel of `g`, and `ν` a
distribution of the inputs. For a Markov kernel `q`, write `H(q)` for the conditional entropy of
the output given the input under `ν ⊗ₘ q`. Averaging the Gibbs identity of each row gives
`∑ a, ν a * KL(q a ‖ σ a) + H(q) = ∑ a, ν a * log ∑ b, exp (g a b) - ∫ g ∂(ν ⊗ₘ q)`.
So `∫ g ∂(ν ⊗ₘ q) + H(q)` falls short of its value at `σ` by the average divergence of the rows of
`q` from those of `σ`. It follows that `σ` has the greatest conditional entropy among the kernels
under which the expected score is at least its value under `σ`, and that a kernel with that entropy
agrees with `σ` at every input of positive mass.

## Main results

* `InformationTheory.sum_toReal_klDiv_softmax_add_condEntropy`: the averaged Gibbs identity.
* `InformationTheory.integral_log_softmax_real_singleton`: the expected log-probability of a sample
  of pairs under the softmax kernel.
* `InformationTheory.isGreatest_condEntropy_softmax`: the maximum conditional entropy principle.
* `InformationTheory.eq_softmax_of_condEntropy_eq`: its equality case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β]
  [MeasurableSpace β] [MeasurableSingletonClass β] (g : α → β → ℝ) (ν : Measure α)
  [IsProbabilityMeasure ν]

instance [Nonempty β] : IsMarkovKernel (Kernel.softmax fun a b ↦ (g a b : EReal)) :=
  Kernel.isMarkovKernel_softmax (fun _ ↦ ⟨Classical.arbitrary β, EReal.coe_ne_bot _⟩)
    fun _ _ ↦ EReal.coe_ne_top _

/-- The expected log-probability, under the softmax kernel, of the outputs of pairs drawn from `p`
is the expected score minus the average log-normalizer. -/
theorem integral_log_softmax_real_singleton (p : Measure (α × β)) [IsProbabilityMeasure p] :
    ∫ z, log ((Kernel.softmax (fun a b ↦ (g a b : EReal)) z.1).real {z.2}) ∂p =
      ∫ z, g z.1 z.2 ∂p - ∑ a, p.fst.real {a} * log (∑ b, exp (g a b)) := by
  have : Nonempty β := (nonempty_of_isProbabilityMeasure p).map Prod.snd
  simp_rw [Kernel.softmax_coe_real_singleton, log_softmax]
  rw [integral_sub .of_finite .of_finite]
  congr 1
  simp only [integral_fintype (μ := p) .of_finite, Fintype.sum_prod_type, smul_eq_mul,
    Measure.fst_real_singleton_eq_sum, sum_mul]

/-- The average divergence of the rows of `q` from the rows of the softmax kernel, plus the
conditional entropy of `q`, is the average log-normalizer minus the expected score. -/
theorem sum_toReal_klDiv_softmax_add_condEntropy (q : Kernel α β) [IsMarkovKernel q] :
    ∑ a, ν.real {a} * (klDiv (q a) (Kernel.softmax (fun a b ↦ (g a b : EReal)) a)).toReal +
        H[Prod.snd | Prod.fst ; ν ⊗ₘ q] =
      ∑ a, ν.real {a} * log (∑ b, exp (g a b)) - ∫ z, g z.1 z.2 ∂(ν ⊗ₘ q) := by
  rw [condEntropy_snd_fst_compProd q ν, Measure.integral_compProd_eq_sum, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  have := nonempty_of_isProbabilityMeasure (q a)
  rw [Kernel.softmax_coe_eq_count_tilted, ← mul_add, toReal_klDiv_count_tilted_add_measureEntropy,
    smul_eq_mul, mul_sub]

variable [Nonempty β]

/-- The conditional entropy of the softmax kernel is the average log-normalizer minus the expected
score. -/
theorem condEntropy_softmax :
    H[Prod.snd | Prod.fst ; ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)] =
      ∑ a, ν.real {a} * log (∑ b, exp (g a b)) -
        ∫ z, g z.1 z.2 ∂(ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)) := by
  simpa using
    sum_toReal_klDiv_softmax_add_condEntropy g ν (Kernel.softmax fun a b ↦ (g a b : EReal))

/-- The expected score plus the conditional entropy falls short of its value at the softmax kernel
by the average divergence of the rows from those of the softmax kernel. -/
theorem integral_add_condEntropy_add_sum_toReal_klDiv_softmax (q : Kernel α β)
    [IsMarkovKernel q] :
    ∫ z, g z.1 z.2 ∂(ν ⊗ₘ q) + H[Prod.snd | Prod.fst ; ν ⊗ₘ q] +
        ∑ a, ν.real {a} * (klDiv (q a) (Kernel.softmax (fun a b ↦ (g a b : EReal)) a)).toReal =
      ∫ z, g z.1 z.2 ∂(ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)) +
        H[Prod.snd | Prod.fst ; ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)] := by
  linarith [sum_toReal_klDiv_softmax_add_condEntropy g ν q, condEntropy_softmax g ν]

variable {g ν} {q : Kernel α β} [IsMarkovKernel q]

/-- If the expected score under `ν ⊗ₘ q` is at least that under `ν ⊗ₘ σ`, then `q` has at most the
conditional entropy of `σ`. -/
theorem condEntropy_le_condEntropy_softmax
    (h : ∫ z, g z.1 z.2 ∂(ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)) ≤
      ∫ z, g z.1 z.2 ∂(ν ⊗ₘ q)) :
    H[Prod.snd | Prod.fst ; ν ⊗ₘ q] ≤
      H[Prod.snd | Prod.fst ; ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)] := by
  have := sum_nonneg fun a (_ : a ∈ univ) ↦ mul_nonneg (measureReal_nonneg (μ := ν) (s := {a}))
    (klDiv (q a) (Kernel.softmax (fun a b ↦ (g a b : EReal)) a)).toReal_nonneg
  linarith [integral_add_condEntropy_add_sum_toReal_klDiv_softmax g ν q]

/-- If the expected score under `ν ⊗ₘ q` is at least that under `ν ⊗ₘ σ` and `q` has the
conditional entropy of `σ`, then `q` agrees with `σ` at every input of positive mass. -/
theorem eq_softmax_of_condEntropy_eq
    (h : ∫ z, g z.1 z.2 ∂(ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)) ≤
      ∫ z, g z.1 z.2 ∂(ν ⊗ₘ q))
    (hH : H[Prod.snd | Prod.fst ; ν ⊗ₘ q] =
      H[Prod.snd | Prod.fst ; ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)])
    {a : α} (ha : ν {a} ≠ 0) : q a = Kernel.softmax (fun a b ↦ (g a b : EReal)) a := by
  have h0 (a : α) (_ : a ∈ univ) : 0 ≤ ν.real {a} *
      (klDiv (q a) (Kernel.softmax (fun a b ↦ (g a b : EReal)) a)).toReal :=
    mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg
  have hkl := (sum_eq_zero_iff_of_nonneg h0).1 <| (sum_nonneg h0).antisymm' <| by
    linarith [integral_add_condEntropy_add_sum_toReal_klDiv_softmax g ν q]
  have ha' := (mul_eq_zero.1 (hkl a (mem_univ a))).resolve_left
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 ha)
  rw [Kernel.softmax_coe_eq_count_tilted] at ha' ⊢
  exact klDiv_eq_zero_iff.1 (((ENNReal.toReal_eq_zero_iff _).1 ha').resolve_right
    (klDiv_ne_top ((Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by simp_all).trans
      (absolutelyContinuous_tilted .of_finite)) .of_finite))

variable (g ν) in
/-- **Maximum conditional entropy**: among the Markov kernels under which the expected score is at
least its value under the softmax kernel, the softmax kernel has the greatest conditional
entropy. -/
theorem isGreatest_condEntropy_softmax :
    IsGreatest ((fun q : Kernel α β ↦ H[Prod.snd | Prod.fst ; ν ⊗ₘ q]) ''
      {q | IsMarkovKernel q ∧ ∫ z, g z.1 z.2 ∂(ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)) ≤
        ∫ z, g z.1 z.2 ∂(ν ⊗ₘ q)})
      (H[Prod.snd | Prod.fst ; ν ⊗ₘ Kernel.softmax fun a b ↦ (g a b : EReal)]) :=
  ⟨⟨_, ⟨inferInstance, le_rfl⟩, rfl⟩, by
    rintro _ ⟨q, ⟨hq, h⟩, rfl⟩
    exact condEntropy_le_condEntropy_softmax h⟩

end InformationTheory
