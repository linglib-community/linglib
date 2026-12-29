/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.Surprisal

/-!
# Generalized surprisal

A comprehender's language model gives, in a context, a probability measure on alternative
continuations. A *generalized surprisal* model scores each alternative against the target, takes the
expected score, and applies a *warping* function to it. The score fixes what counts as an accurate
prediction, and the warping relates the accuracy to the measured cost.

If an alternative scores one when it is the target and zero otherwise, the expected score is the
probability of the target, and warping by the negative logarithm gives surprisal. If the score is a
distance, the expected score is the mean information value.

A score is *anticipatory* if it ignores the target and *responsive* otherwise. Entropy is the
expected value of an anticipatory score, the surprisal of each alternative.

## Main definitions

* `InformationTheory.expectedScore`: the expected score of a target.
* `InformationTheory.genSurprisal`: the generalized surprisal of a target.
* `InformationTheory.IsAnticipatory`: a score is constant in the target.
* `InformationTheory.indicatorScore`: the score that is one if the alternative is the target.

## Main results

* `InformationTheory.genSurprisal_negLog_indicatorScore`: the indicator model with the negative
  logarithm is surprisal.
* `InformationTheory.IsAnticipatory.expectedScore_eq`: an anticipatory score has the same expected
  value at every target.
* `InformationTheory.expectedScore_surprisal`: entropy is the expected score of an anticipatory
  model.

## Implementation notes

The definition is that of Giulianelli, Opedal, and Cotterell, whose scoring function takes the
context as a third argument. Every statement here concerns one context, so the model is a measure
and the score a function of the alternative and the target. A context-dependent model is
`expectedScore (L c) (g · · c)`.

The distinction between anticipatory and responsive scores is drawn informally by Pimentel and
colleagues.

## References

* [giulianelli-opedal-cotterell-2024]
* [giulianelli-wallbridge-fernandez-2023]
* [levy-2008]
* [pimentel-etal-2023]
* [smith-levy-2013]
-/

@[expose] public section

namespace InformationTheory

open MeasureTheory ProbabilityTheory

variable {A W : Type*} [MeasurableSpace A] {μ : Measure A} {g : A → W → ℝ} {w : W}

/-- The expected score `g a w` of the target `w` against the alternatives `a` that the language
model `μ` samples. -/
noncomputable def expectedScore (μ : Measure A) (g : A → W → ℝ) (w : W) : ℝ :=
  ∫ a, g a w ∂μ

/-- The generalized surprisal of the target `w` under the model `(f, g)` is the warping `f` of the
expected score. -/
noncomputable def genSurprisal (μ : Measure A) (f : ℝ → ℝ) (g : A → W → ℝ) (w : W) : ℝ :=
  f (expectedScore μ g w)

/-- The expected indicator of an event `S w` of alternatives is the event's probability. -/
theorem expectedScore_indicator {S : W → Set A} (hS : MeasurableSet (S w)) :
    expectedScore μ (fun a w ↦ (S w).indicator 1 a) w = μ.real (S w) :=
  integral_indicator_one hS

/-- The complementary score `1 - g` has expected value one minus that of `g`. -/
theorem expectedScore_one_sub [IsProbabilityMeasure μ] (hg : Integrable (fun a ↦ g a w) μ) :
    expectedScore μ (1 - g) w = 1 - expectedScore μ g w := by
  simp only [expectedScore, Pi.sub_apply, Pi.one_apply, integral_sub (integrable_const 1) hg,
    integral_const, probReal_univ, one_smul]

/-! ### Anticipation and responsivity -/

/-- A scoring function is anticipatory when it is constant in the target, so that the model
measures an uncertainty fixed by the context and the language model. A score that is not
anticipatory is responsive. -/
def IsAnticipatory (g : A → W → ℝ) : Prop := ∀ a w w', g a w = g a w'

/-- An anticipatory score has the same expected value at every target. -/
theorem IsAnticipatory.expectedScore_eq (hg : IsAnticipatory g) (μ : Measure A) (w w' : W) :
    expectedScore μ g w = expectedScore μ g w' := by
  simp only [expectedScore, hg _ w w']

/-! ### The indicator score -/

/-- The indicator score: one when the alternative is the target. -/
noncomputable def indicatorScore (a w : W) : ℝ := ({w} : Set W).indicator 1 a

/-- The indicator score is responsive. -/
theorem not_isAnticipatory_indicatorScore [Nontrivial W] :
    ¬ IsAnticipatory (indicatorScore : W → W → ℝ) := fun hg ↦ by
  obtain ⟨w, w', hw⟩ := exists_pair_ne W
  simpa [indicatorScore, hw] using hg w w w'

section indicatorScore

variable [MeasurableSpace W] [MeasurableSingletonClass W] (μ : Measure W) (w : W)

/-- The expected indicator score is the target's probability. -/
theorem expectedScore_indicatorScore : expectedScore μ indicatorScore w = μ.real {w} :=
  expectedScore_indicator (S := fun w ↦ {w}) (measurableSet_singleton w)

/-- Surprisal is the indicator model with the negative logarithm, through its real part: at a
target of probability zero the surprisal is `∞` and both sides are `0`. -/
theorem genSurprisal_negLog_indicatorScore [IsZeroOrProbabilityMeasure μ] :
    genSurprisal μ (fun x ↦ -Real.log x) indicatorScore w = (surprisal μ w).toReal := by
  rw [genSurprisal, expectedScore_indicatorScore, toReal_surprisal prob_le_one]

end indicatorScore

/-! ### Entropy -/

/-- The score of an alternative by the real part of its own surprisal is anticipatory. -/
theorem isAnticipatory_surprisal (μ : Measure A) :
    IsAnticipatory (fun a (_ : W) ↦ (surprisal μ a).toReal) := fun _ _ _ ↦ rfl

/-- Entropy is the expected value of the anticipatory score of each alternative by the real part
of its own surprisal; an alternative of probability zero, whose surprisal is `∞` and its real
part `0`, carries no weight. -/
theorem expectedScore_surprisal [Countable A] [MeasurableSingletonClass A] (μ : Measure A)
    [IsZeroOrProbabilityMeasure μ] (hμ : Integrable (fun a ↦ (surprisal μ a).toReal) μ) (w : W) :
    expectedScore μ (fun a (_ : W) ↦ (surprisal μ a).toReal) w = Hm[μ] :=
  (measureEntropy_eq_integral_surprisal _ hμ).symm

end InformationTheory
