module

public import Linglib.Pragmatics.RSA.Speaker

/-!
# The speaker over a noisy channel

A *noisy channel* takes the utterance that a speaker intends to a measure on the utterances that the
listener may perceive. A speaker who knows that the utterance may be corrupted takes the expected
utility over the perceptions. This is the speaker who addresses the *geometric pool* of the listener
over the channel, which gives each state the geometric mean of the listener's mass over the
perceptions.

## Main definitions

* `RSA.geomPool`: the geometric pool of a listener over a channel.

## Main results

* `RSA.geomPool_dirac`: with no noise the pool is the listener.
* `RSA.speaker_geomPool_eq_ofWeights`: the speaker over the channel in terms of the expected
  Kullback–Leibler divergence of the listener from the belief.

## Implementation notes

The noise is pooled into the listener, where uncertainty about the parse is put into the speaker's
belief. The belief does not depend on the utterance, and the noise does.

## References

* [bergen-goodman-2015]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Real
open scoped ENNReal

namespace RSA

variable {V U W : Type*} [MeasurableSpace U] [MeasurableSpace W] [Fintype W]

/-- The **geometric pool** of the listener `L` over the channel `N` gives each state, at an intended
utterance, the geometric mean over the perceptions of the listener's mass there. -/
noncomputable def geomPool (N : V → Measure U) (L : U → Measure W) (v : V) : Measure W :=
  ∑ w, ((N v).geomMean fun u ↦ L u {w}) • Measure.dirac w

variable [MeasurableSingletonClass W]

@[simp] theorem geomPool_apply_singleton (N : V → Measure U) (L : U → Measure W) (v : V) (w : W) :
    geomPool N L v {w} = (N v).geomMean fun u ↦ L u {w} :=
  Measure.finsetSum_smul_dirac_singleton

instance [Fintype U] [MeasurableSingletonClass U] (N : V → Measure U) (L : U → Measure W)
    [∀ u, IsFiniteMeasure (L u)] (v : V) [IsFiniteMeasure (N v)] :
    IsFiniteMeasure (geomPool N L v) :=
  have (w : W) := (Measure.dirac w).smul_finite
    (Measure.geomMean_ne_top (μ := N v) fun u _ ↦ measure_ne_top (L u) {w})
  inferInstanceAs (IsFiniteMeasure (∑ b, _ • Measure.dirac b))

/-- With no noise the geometric pool of a listener is the listener. -/
theorem geomPool_dirac [MeasurableSingletonClass U] (L : U → Measure W) :
    geomPool Measure.dirac L = L :=
  funext fun u ↦ Measure.ext_of_singleton fun w ↦ by simp

/-- The speaker over the channel weighs an utterance by the exponential of minus the expected
divergence of the listener from the belief, to the power `α`, times the cost weight
([bergen-goodman-2015], p. 345). -/
theorem speaker_geomPool_eq_ofWeights {O : Type*} [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] [MeasurableSpace V] [Fintype V] [MeasurableSingletonClass V]
    [Fintype U] [MeasurableSingletonClass U] {α : ℝ} (hα : 0 ≤ α)
    (C : V → ℝ) (N : V → Measure U) [∀ v, IsProbabilityMeasure (N v)] (L : U → Measure W)
    [∀ u, IsProbabilityMeasure (L u)] (b : O → Measure W) [∀ o, IsProbabilityMeasure (b o)] :
    speaker α C (geomPool N L) b = Kernel.ofWeights fun o v ↦
      EReal.exp (-((∫⁻ u, klDiv (b o) (L u) ∂N v : ℝ≥0∞) : EReal)) ^ α *
        ENNReal.ofReal (exp (-(α * C v))) := by
  have hc0 (x : ℝ≥0∞) (hx : x ≠ ∞) : EReal.exp (-(x : EReal)) ^ α ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (by simpa using hx))
      (by simp [EReal.coe_ennreal_ne_bot])).ne'
  have hct (x : ℝ≥0∞) : EReal.exp (-(x : EReal)) ^ α ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hα (by simp [EReal.coe_ennreal_ne_bot])
  rw [speaker_eq_ofWeights]
  refine Kernel.ofWeights_eq_of_mul
    (c := fun o ↦ EReal.exp (-(ENNReal.ofReal (Hm[b o]) : EReal)) ^ α)
    (fun o ↦ hc0 _ ENNReal.ofReal_ne_top) (fun o ↦ hct _) fun o v ↦ ?_
  simp_rw [geomPool_apply_singleton]
  rw [Measure.geomMean_comm (b o) (N v) fun w u ↦ L u {w}]
  simp_rw [geomMean_eq_exp_neg_lintegral_surprisal, lintegral_surprisal_eq_ofReal_add_klDiv]
  rw [Measure.geomMean_exp_neg, lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one, EReal.coe_ennreal_add, EReal.neg_add
      (.inl (EReal.coe_ennreal_ne_bot _)) (.inr (EReal.coe_ennreal_ne_bot _)), sub_eq_add_neg,
    EReal.exp_add,
    ENNReal.mul_rpow_of_nonneg _ _ hα]
  ring

end RSA
