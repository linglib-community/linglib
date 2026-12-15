module

public import Linglib.Core.InformationTheory.Entropy.Measure
public import Linglib.Core.Probability.Kernel.Softmax
import Linglib.Core.InformationTheory.KullbackLeibler.Tilted

/-!
# Entropy and the Gibbs variational principle on a finite type

Let `ρ` be a finite measure on a finite type and `score` an extended-real score. A row of the
Gibbs kernel gives each point `s` a mass proportional to `ρ {s} * exp (score s)`. For a probability
measure `q` absolutely continuous with respect to that row, the divergence of `q` from the row is
`∫ llr q ρ ∂q - ∫ score ∂q + log ∑ s, ρ {s} * exp (score s)`. If `ρ` is a probability measure, the
first term is the divergence of `q` from `ρ`. If `ρ` is the counting measure, the row is a row of
the softmax kernel and the first term is the entropy of `q` with its sign reversed.

For a real function `f` the row over the counting measure is `Measure.count.tilted f`. The sum
`∫ f ∂q + H(q)` falls short of its value at the tilted measure, `log ∑ s, exp (f s)`, by the
divergence of `q` from the tilted measure. This is the Gibbs variational principle. It follows that
the tilted measure has the greatest entropy among the probability measures that give `f` at least
the expected value the tilted measure does.

## Main results

* `MeasureTheory.llr_gibbs_right`: the log-likelihood ratio of a measure to a Gibbs row.
* `InformationTheory.toReal_klDiv_gibbs_right_eq_integral_llr`: the divergence from a Gibbs row.
* `InformationTheory.toReal_klDiv_softmax_add_measureEntropy`: the divergence from a softmax row.
* `InformationTheory.integral_add_measureEntropy_le_log_sum_exp`,
  `InformationTheory.integral_add_measureEntropy_eq_log_sum_exp_iff`: the Gibbs variational
  principle.
* `InformationTheory.isGreatest_measureEntropy_count_tilted`: the maximum entropy principle.

## Implementation notes

The maximum entropy principle is usually stated for the measures that give `f` the same expected
value as the tilted measure. We assume only that the value is at least as great. A softmax over
`α • u` with `0 < α` then has the greatest entropy among the measures whose expected utility is at
least its own.

## References

* [cover-thomas-2006]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace InformationTheory

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype S]
  {q : Measure S}

section Gibbs

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {ρ : Measure S} {score : α → S → EReal} {a : α}

/-- The log-likelihood ratio of `q` to a row of the Gibbs kernel over `ρ` is the ratio to `ρ`, less
the score, plus the log of the total weight. -/
theorem _root_.MeasureTheory.llr_gibbs_right [IsFiniteMeasure ρ] [IsFiniteMeasure q]
    (htop : ∀ s, score a s ≠ ⊤) (hq : q ≪ Kernel.gibbs ρ score a) :
    llr q (Kernel.gibbs ρ score a) =ᵐ[q] fun s ↦
      -(score a s).toReal + log (∑ s, (ρ {s} * EReal.exp (score a s)).toReal) + llr q ρ s := by
  have hw := Kernel.gibbs_weight_ne_top (ρ := ρ) htop
  filter_upwards [llr_ae_eq_log_div hq,
    llr_ae_eq_log_div (hq.trans (Kernel.gibbs_absolutelyContinuous ρ score a)),
    ae_iff_of_countable.2 fun _ ↦ id] with s h₁ h₂ hs
  have hr := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 (mt (@hq {s}) hs)
  have hq0 : q.real {s} ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 hs
  rw [Kernel.gibbs, Kernel.ofWeights_real_singleton _ _ hw] at hr
  obtain ⟨h, hZ⟩ := div_ne_zero_iff.1 hr
  rw [ENNReal.toReal_mul] at h
  obtain ⟨hρ, he⟩ := mul_ne_zero_iff.1 h
  rw [h₁, h₂, Kernel.gibbs, Kernel.ofWeights_real_singleton _ _ hw, ENNReal.toReal_mul,
    log_div hq0 (div_ne_zero h hZ), log_div h hZ, log_mul hρ he, EReal.log_toReal_exp,
    measureReal_def (μ := ρ), log_div hq0 hρ]
  ring

variable [IsProbabilityMeasure q]

/-- The divergence from a row of the Gibbs kernel over a finite measure `ρ` is
`∫ llr q ρ ∂q - ∫ score ∂q + log ∑ s, ρ {s} * exp (score s)`. -/
theorem toReal_klDiv_gibbs_right_eq_integral_llr [IsFiniteMeasure ρ]
    (htop : ∀ s, score a s ≠ ⊤) (hq : q ≪ Kernel.gibbs ρ score a) :
    (klDiv q (Kernel.gibbs ρ score a)).toReal = ∫ s, llr q ρ s ∂q - ∫ s, (score a s).toReal ∂q
      + log (∑ s, (ρ {s} * EReal.exp (score a s)).toReal) := by
  have := Kernel.isProbabilityMeasure_gibbs_of_absolutelyContinuous htop hq
  rw [toReal_klDiv_of_measure_eq hq (by simp), integral_congr_ae (llr_gibbs_right htop hq),
    integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_neg,
    integral_const, probReal_univ, one_smul]
  ring

/-- The divergence from a row of the Gibbs kernel over a probability measure `ρ` is
`KL(q ‖ ρ) - ∫ score ∂q + log ∑ s, ρ {s} * exp (score s)`. -/
theorem toReal_klDiv_gibbs_right [IsProbabilityMeasure ρ]
    (htop : ∀ s, score a s ≠ ⊤) (hq : q ≪ Kernel.gibbs ρ score a) :
    (klDiv q (Kernel.gibbs ρ score a)).toReal = (klDiv q ρ).toReal - ∫ s, (score a s).toReal ∂q
      + log (∑ s, (ρ {s} * EReal.exp (score a s)).toReal) := by
  rw [toReal_klDiv_gibbs_right_eq_integral_llr htop hq, toReal_klDiv_of_measure_eq
    (hq.trans (Kernel.gibbs_absolutelyContinuous ρ score a)) (by simp)]

/-- The divergence from a row of the softmax kernel and the entropy add up to the log of the
row's normalizer less the expected score. -/
theorem toReal_klDiv_softmax_add_measureEntropy (htop : ∀ s, score a s ≠ ⊤)
    (hq : q ≪ Kernel.softmax score a) :
    (klDiv q (Kernel.softmax score a)).toReal + Hm[q] =
      log (∑ s, (EReal.exp (score a s)).toReal) - ∫ s, (score a s).toReal ∂q := by
  rw [← Kernel.gibbs_count] at hq ⊢
  rw [toReal_klDiv_gibbs_right_eq_integral_llr htop hq, integral_llr_count_eq_neg_measureEntropy]
  simp only [Measure.count_singleton, one_mul]
  ring

/-- For `q` absolutely continuous with respect to a row of the softmax kernel, the expected score
plus the entropy is at most the log of the row's normalizer. -/
theorem integral_toReal_add_measureEntropy_le_log_sum_exp (htop : ∀ s, score a s ≠ ⊤)
    (hq : q ≪ Kernel.softmax score a) :
    ∫ s, (score a s).toReal ∂q + Hm[q] ≤ log (∑ s, (EReal.exp (score a s)).toReal) := by
  linarith [toReal_klDiv_softmax_add_measureEntropy htop hq,
    ENNReal.toReal_nonneg (a := klDiv q (Kernel.softmax score a))]

end Gibbs

variable [IsProbabilityMeasure q]

variable (q) (f : S → ℝ)

/-- The expected value of `f` plus the entropy, as a sum over the atoms. -/
theorem integral_add_measureEntropy_eq_sum :
    ∫ s, f s ∂q + Hm[q] = ∑ s, q.real {s} * (f s - log (q.real {s})) := by
  rw [integral_fintype .of_finite, measureEntropy_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by simp only [smul_eq_mul, negMulLog]; ring

/-- The divergence from a tilt of the counting measure and the entropy add up to
`log ∑ exp f - ∫ f ∂q`. -/
theorem toReal_klDiv_count_tilted_add_measureEntropy :
    (klDiv q (Measure.count.tilted f)).toReal + Hm[q] =
      log (∑ s, exp (f s)) - ∫ s, f s ∂q := by
  rw [toReal_klDiv_tilted_right_eq_integral_llr (.mk fun s _ hs ↦ by simp_all) .of_finite
      .of_finite .of_finite, integral_llr_count_eq_neg_measureEntropy, integral_count]
  ring

omit [IsProbabilityMeasure q] in
/-- The entropy of a tilt of the counting measure is `log ∑ exp f` less the expected value of
`f`. -/
theorem measureEntropy_count_tilted [Nonempty S] :
    Hm[Measure.count.tilted f] = log (∑ s, exp (f s)) - ∫ s, f s ∂(Measure.count.tilted f) := by
  simpa using toReal_klDiv_count_tilted_add_measureEntropy (Measure.count.tilted f) f

/-- **Gibbs variational principle** on a finite type: the expected value of `f` plus the entropy
is at most `log ∑ exp f`. -/
theorem integral_add_measureEntropy_le_log_sum_exp :
    ∫ s, f s ∂q + Hm[q] ≤ log (∑ s, exp (f s)) := by
  linarith [toReal_klDiv_count_tilted_add_measureEntropy q f,
    ENNReal.toReal_nonneg (a := klDiv q (Measure.count.tilted f))]

/-- The expected value of `f` plus the entropy is `log ∑ exp f` exactly at the counting measure
tilted by `f`. -/
theorem integral_add_measureEntropy_eq_log_sum_exp_iff :
    ∫ s, f s ∂q + Hm[q] = log (∑ s, exp (f s)) ↔ q = Measure.count.tilted f := by
  rw [← integral_sub_integral_llr_eq_log_integral_exp_iff (μ := Measure.count)
      (.mk fun s _ hs ↦ by simp_all) .of_finite .of_finite .of_finite,
    integral_llr_count_eq_neg_measureEntropy, integral_count, sub_neg_eq_add]

/-- The expected value of `f` plus the entropy falls short of its value at the tilted measure by
the divergence from the tilted measure. -/
theorem integral_add_measureEntropy_add_toReal_klDiv_count_tilted :
    ∫ s, f s ∂q + Hm[q] + (klDiv q (Measure.count.tilted f)).toReal =
      ∫ s, f s ∂Measure.count.tilted f + Hm[Measure.count.tilted f] := by
  have := nonempty_of_isProbabilityMeasure q
  linarith [toReal_klDiv_count_tilted_add_measureEntropy q f, measureEntropy_count_tilted f]

/-! ### The maximum entropy principle -/

variable {q f}

/-- If `∫ f ∂(count.tilted f) ≤ ∫ f ∂q`, then `H(q) ≤ H(count.tilted f)`. -/
theorem measureEntropy_le_measureEntropy_count_tilted
    (h : ∫ s, f s ∂Measure.count.tilted f ≤ ∫ s, f s ∂q) :
    Hm[q] ≤ Hm[Measure.count.tilted f] := by
  linarith [integral_add_measureEntropy_add_toReal_klDiv_count_tilted q f,
    ENNReal.toReal_nonneg (a := klDiv q (Measure.count.tilted f))]

/-- If `∫ f ∂(count.tilted f) ≤ ∫ f ∂q`, then `q` has the entropy of the tilted measure only if
it is the tilted measure. -/
theorem measureEntropy_eq_measureEntropy_count_tilted_iff
    (h : ∫ s, f s ∂Measure.count.tilted f ≤ ∫ s, f s ∂q) :
    Hm[q] = Hm[Measure.count.tilted f] ↔ q = Measure.count.tilted f := by
  have := nonempty_of_isProbabilityMeasure q
  refine ⟨fun h' ↦ (integral_add_measureEntropy_eq_log_sum_exp_iff q f).1 ?_, congrArg _⟩
  linarith [integral_add_measureEntropy_le_log_sum_exp q f, measureEntropy_count_tilted f]

variable (f) in
/-- **Maximum entropy principle**: among the probability measures `q` with
`∫ f ∂(count.tilted f) ≤ ∫ f ∂q`, the tilted measure has the greatest entropy. -/
theorem isGreatest_measureEntropy_count_tilted [Nonempty S] :
    IsGreatest (measureEntropy '' {q : Measure S | IsProbabilityMeasure q ∧
      ∫ s, f s ∂Measure.count.tilted f ≤ ∫ s, f s ∂q}) (Hm[Measure.count.tilted f]) :=
  ⟨⟨_, ⟨inferInstance, le_rfl⟩, rfl⟩, by
    rintro _ ⟨q, ⟨hq, h⟩, rfl⟩
    exact measureEntropy_le_measureEntropy_count_tilted h⟩

end InformationTheory
