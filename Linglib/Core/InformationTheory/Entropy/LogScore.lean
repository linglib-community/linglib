/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.ValueOfInformation
import Linglib.Core.Probability.UniformOn

/-!
# The logarithmic score

Suppose an agent announces a probability distribution `ν` for the value of a variable `X`, and is
paid `A * log (ν {x}) + B x` when the value turns out to be `x`. This is the logarithmic score. It
depends only on the probability that the announcement gave to the actual value, and by Gibbs'
inequality the agent does best to announce the distribution they believe.

The best expected score is therefore the negative entropy of `X`, up to the scale `A` and the
expected offset. The offset does not matter to the value of an experiment, which is the expected
reduction in the entropy of `X`.

## Main definitions

* `InformationTheory.logScore X A B`: the logarithmic score as a utility function on announcements.

## Main results

* `InformationTheory.sum_mul_log_le_neg_measureEntropy`: Gibbs' inequality.
* `InformationTheory.decisionValue_logScore`: the best expected score in terms of entropy.
* `InformationTheory.valueOfInformation_logScore`: the value of an experiment is the expected
  reduction in entropy.

## Implementation notes

The logarithm of a real number is `0` at `0`, so an announcement is required to give every value
positive probability. The best expected score is then a supremum, which is attained when the belief
itself gives every value positive probability.

## References

* [bernardo-1979]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace InformationTheory

variable {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S]

/-- The logarithmic score of announcing the distribution `ν` for the value of `X`, with scale `A`
and offset `B`. An announcement gives every value positive probability. -/
noncomputable def logScore (X : Θ → S) (A : ℝ) (B : S → ℝ) (θ : Θ)
    (ν : {ν : Measure S // IsProbabilityMeasure ν ∧ ∀ s, ν {s} ≠ 0}) : ℝ :=
  A * log (ν.1.real {X θ}) + B (X θ)

variable [Fintype S] [MeasurableSingletonClass S] {X : Θ → S} {A : ℝ} {B : S → ℝ}
  (μ : Measure Θ) [IsProbabilityMeasure μ]

private theorem integral_logScore (hX : Measurable X)
    (ν : {ν : Measure S // IsProbabilityMeasure ν ∧ ∀ s, ν {s} ≠ 0}) :
    ∫ θ, logScore X A B θ ν ∂μ =
      A * ∑ s, (μ.map X).real {s} * log (ν.1.real {s}) + ∫ θ, B (X θ) ∂μ := by
  have h (g : S → ℝ) : ∫ θ, g (X θ) ∂μ = ∑ s, (μ.map X).real {s} * g s := by
    rw [← integral_map (f := g) hX.aemeasurable Integrable.of_finite.aestronglyMeasurable,
      integral_fintype .of_finite]
    rfl
  rw [h B, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (h fun s ↦ A * log (ν.1.real {s}) + B s).trans (Finset.sum_congr rfl fun s _ ↦ by ring)

/-- **Gibbs' inequality.** No announcement has a higher expected log-probability than the negative
entropy. -/
theorem sum_mul_log_le_neg_measureEntropy (P ν : Measure S) [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] (hν : ∀ s, ν {s} ≠ 0) :
    ∑ s, P.real {s} * log (ν.real {s}) ≤ -Hm[P] := by
  have hac : P ≪ ν := fun t ht ↦ by
    have : t = ∅ := Set.eq_empty_of_forall_notMem fun s hs ↦
      hν s (measure_mono_null (Set.singleton_subset_iff.2 hs) ht)
    simp [this]
  linarith [toReal_klDiv_add_measureEntropy hac, ENNReal.toReal_nonneg (a := klDiv P ν)]

-- Mixing in a little of the uniform distribution makes every value possible at little cost.
private theorem exists_le_sum_mul_log (P : Measure S) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ : 0 < δ) : ∃ ν : Measure S, IsProbabilityMeasure ν ∧ (∀ s, ν {s} ≠ 0) ∧
      -Hm[P] - δ ≤ ∑ s, P.real {s} * log (ν.real {s}) := by
  have : Nonempty S := P.nonempty_of_neZero
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set S)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have h0 : 0 < rexp (-δ) := exp_pos _
  have h1 : 0 < 1 - rexp (-δ) := by linarith [exp_lt_one_iff.2 (neg_lt_zero.2 hδ)]
  let ν : Measure S := ENNReal.ofReal (rexp (-δ)) • P +
    ENNReal.ofReal (1 - rexp (-δ)) • uniformOn Set.univ
  have hν : IsProbabilityMeasure ν := ⟨by
    simp [ν, ← ENNReal.ofReal_add h0.le h1.le]⟩
  have hr s : ν.real {s} = rexp (-δ) * P.real {s} +
      (1 - rexp (-δ)) * (uniformOn (Set.univ : Set S)).real {s} := by
    simp [ν, measureReal_def, ENNReal.toReal_add, ENNReal.mul_ne_top, measure_ne_top, h0.le, h1.le]
  have hu s : 0 < (1 - rexp (-δ)) * (uniformOn (Set.univ : Set S)).real {s} := by
    rw [uniformOn_univ_real_singleton]
    have := Fintype.card_pos (α := S)
    positivity
  refine ⟨ν, hν, fun s h ↦ ?_, ?_⟩
  · have := hr s
    rw [measureReal_def, h, ENNReal.toReal_zero] at this
    linarith [hu s, mul_nonneg h0.le (measureReal_nonneg (μ := P) (s := {s}))]
  · have h : ∑ s, P.real {s} * (-δ + log (P.real {s})) = -Hm[P] - δ := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_measureReal_singleton,
        Finset.coe_univ, probReal_univ, measureEntropy_eq_sum, negMulLog, neg_mul,
        Finset.sum_neg_distrib]
      ring
    rw [← h]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rcases (measureReal_nonneg (μ := P) (s := {s})).eq_or_lt with hp | hp
    · simp [← hp]
    · refine mul_le_mul_of_nonneg_left ?_ hp.le
      rw [← log_exp (-δ), ← log_mul h0.ne' hp.ne']
      exact log_le_log (by positivity) (by rw [hr]; linarith [hu s])

/-- The best expected logarithmic score under a belief is the negative entropy of `X`, scaled by
`A`, plus the expected offset. -/
theorem decisionValue_logScore (hX : Measurable X) (hA : 0 ≤ A) :
    decisionValue (logScore X A B) μ = -(A * H[X ; μ]) + ∫ θ, B (X θ) ∂μ := by
  have hle ν : ∫ θ, logScore X A B θ ν ∂μ ≤ -(A * H[X ; μ]) + ∫ θ, B (X θ) ∂μ := by
    have := ν.2.1
    rw [integral_logScore μ hX, entropy_def, ← mul_neg]
    gcongr
    exact sum_mul_log_le_neg_measureEntropy _ _ ν.2.2
  obtain ⟨ν₀, h₀, h₀', -⟩ := exists_le_sum_mul_log (μ.map X) one_pos
  have : Nonempty {ν : Measure S // IsProbabilityMeasure ν ∧ ∀ s, ν {s} ≠ 0} := ⟨ν₀, h₀, h₀'⟩
  refine le_antisymm (ciSup_le hle) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨ν, h₁, h₂, h⟩ := exists_le_sum_mul_log (μ.map X) (δ := ε / (A + 1)) (by positivity)
  have hs : ∫ θ, logScore X A B θ ⟨ν, h₁, h₂⟩ ∂μ ≤ decisionValue (logScore X A B) μ :=
    le_ciSup (f := fun ν ↦ ∫ θ, logScore X A B θ ν ∂μ) ⟨_, Set.forall_mem_range.2 hle⟩ _
  rw [integral_logScore μ hX] at hs
  have h' := mul_le_mul_of_nonneg_left h hA
  have hε' : A * (ε / (A + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [entropy_def]
  linarith

/-- The value of an experiment to an agent who announces a distribution for `X` and receives the
logarithmic score is the expected reduction in the entropy of `X`, scaled by `A`. -/
theorem valueOfInformation_logScore [StandardBorelSpace Θ] [Nonempty Θ] {𝓧 : Type*}
    [MeasurableSpace 𝓧] [Finite 𝓧] [MeasurableSingletonClass 𝓧] (hX : Measurable X) (hA : 0 ≤ A)
    (κ : Kernel Θ 𝓧) [IsMarkovKernel κ] :
    valueOfInformation (decisionValue (logScore X A B)) κ μ =
      A * valueOfInformation (fun μ ↦ -H[X ; μ]) κ μ := by
  have hB : Integrable (fun θ ↦ B (X θ)) μ :=
    (Integrable.of_finite (μ := μ.map X) (f := B)).comp_measurable hX
  have h := valueOfInformation_integral μ κ hB
  simp only [valueOfInformation] at h ⊢
  simp_rw [decisionValue_logScore _ hX hA]
  rw [integral_add .of_finite .of_finite, integral_neg, integral_neg, integral_const_mul]
  linarith

end InformationTheory
