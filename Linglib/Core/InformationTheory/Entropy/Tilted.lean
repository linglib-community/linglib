/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.Measure
public import Mathlib.MeasureTheory.Measure.Tilted
import Linglib.Core.InformationTheory.KullbackLeibler.Tilted

/-!
# Entropy and tilted measures

For a probability measure `q` and a real function `f` on a finite type, the sum `∫ f ∂q + Hm[q]`
falls short of `log ∑ s, exp (f s)` by the divergence of `q` from the counting measure tilted by
`f`. This is the Gibbs variational principle. It follows that the tilted measure has the greatest
entropy among the probability measures that give `f` at least the expected value the tilted
measure does.

## Main results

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
open scoped ENNReal ProbabilityTheory

namespace InformationTheory

variable {S : Type*} [MeasurableSpace S]

variable [MeasurableSingletonClass S] [Fintype S] (q : Measure S) [IsProbabilityMeasure q]
  (f : S → ℝ)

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
  have : IsProbabilityMeasure (Measure.count.tilted f) := isProbabilityMeasure_tilted .of_finite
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
  ⟨⟨_, ⟨isProbabilityMeasure_tilted .of_finite, le_rfl⟩, rfl⟩, by
    rintro _ ⟨q, ⟨hq, h⟩, rfl⟩
    exact measureEntropy_le_measureEntropy_count_tilted h⟩

end InformationTheory
