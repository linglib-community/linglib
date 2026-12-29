module

public import Linglib.Pragmatics.RSA.Listener
public import Linglib.Pragmatics.RSA.Speaker

/-!
# The recursion of the Rational Speech Act model

The speaker at level `n` addresses the listener at level `n - 1`, and the listener at level `n`
interprets the speaker at level `n`. The recursion starts from a listener at level `0`, such as the
literal listener. A level is therefore an iterate of one map, which replaces a listener by the
listener of the speaker who addresses it.

If the speaker knows the state, a level raises the odds ratios of the listener to the power of the
rationality `α`. The recursion strengthens an association of utterances with states if `α` exceeds
one, and weakens it if `α` is less than one.

## Main definitions

* `RSA.recurse`: one level of the recursion.

## Main results

* `RSA.iterate_recurse_apply_eq_of_apply_eq`: synonyms remain synonyms at every level.
* `RSA.iterate_recurse_literalListener_apply_singleton_ne_zero_iff`: no level excludes a state of
  positive prior where an utterance is true.
* `RSA.oddsRatio_iterate_recurse_id_dirac`: `n` levels raise every odds ratio to the power `α ^ n`.

## References

* [bergen-levy-goodman-2016]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RSA

variable {W U O : Type*} [MeasurableSpace W] [Fintype W] [MeasurableSpace U] [Fintype U]
  [MeasurableSingletonClass U] [MeasurableSpace O] [Countable O] [MeasurableSingletonClass O]

/-- **One level of recursion** replaces a listener by the listener of the speaker who addresses it.
The speaker observes the state through `κ`, believes `b o` at an observation `o`, and has
rationality `α` and cost `C`. The listener has the prior `μ`. -/
noncomputable def recurse (μ : Measure W) (κ : Kernel W O) (b : O → Measure W) (α : ℝ) (C : U → ℝ)
    (L : Kernel U W) : Kernel U W :=
  listener μ (speaker α C L b ∘ₖ κ)

/-- At rationality one and with no cost, the speaker who knows the state is Bayes' rule applied to
the listener under the counting measure on utterances. -/
theorem speaker_one_zero_dirac_eq_listener [MeasurableSingletonClass W] (L : U → Measure W) :
    speaker 1 0 L Measure.dirac = listener Measure.count L := by
  rw [speaker_dirac_eq_ofWeights, listener, Kernel.ofDensity_count]
  simp

theorem recurse_id [MeasurableSingletonClass W] (μ : Measure W) (b : W → Measure W) (α : ℝ)
    (C : U → ℝ) (L : Kernel U W) :
    recurse μ Kernel.id b α C L = listener μ (speaker α C L b) := by
  rw [recurse, Kernel.comp_id]

variable {μ : Measure W} {κ : Kernel W O} {b : O → Measure W} {α : ℝ} {C : U → ℝ} {L : Kernel U W}
  {u u' : U} {w : W}

instance (μ : Measure W) (κ : Kernel W O) (b : O → Measure W) (α : ℝ) (C : U → ℝ) (L : Kernel U W) :
    IsFiniteKernel (recurse μ κ b α C L) :=
  inferInstanceAs (IsFiniteKernel (listener _ _))

instance (μ : Measure W) (κ : Kernel W O) (b : O → Measure W) (α : ℝ) (C : U → ℝ) (L : Kernel U W)
    (u : U) : IsZeroOrProbabilityMeasure (recurse μ κ b α C L u) :=
  inferInstanceAs (IsZeroOrProbabilityMeasure (listener _ _ u))

instance (μ : Measure W) (κ : Kernel W O) (b : O → Measure W) (α : ℝ) (C : U → ℝ) (L : Kernel U W)
    [IsFiniteKernel L] (n : ℕ) : IsFiniteKernel ((recurse μ κ b α C)^[n] L) := by
  cases n with
  | zero => assumption
  | succ n =>
    rw [Function.iterate_succ_apply']
    infer_instance

instance (μ : Measure W) (κ : Kernel W O) (b : O → Measure W) (α : ℝ) (C : U → ℝ) (L : Kernel U W)
    [∀ u, IsZeroOrProbabilityMeasure (L u)] (n : ℕ) (u : U) :
    IsZeroOrProbabilityMeasure ((recurse μ κ b α C)^[n] L u) := by
  cases n with
  | zero => exact inferInstanceAs (IsZeroOrProbabilityMeasure (L u))
  | succ n =>
    rw [Function.iterate_succ_apply']
    infer_instance

omit [Fintype W] in
/-- **Synonyms stay synonyms.** Two utterances that a listener interprets alike are interpreted
alike one level up, whatever their costs. -/
theorem recurse_apply_eq_of_apply_eq (h : L u = L u') :
    recurse μ κ b α C L u' = recurse μ κ b α C L u :=
  listener_apply_eq_of_apply_singleton_eq_mul (c := ENNReal.ofReal (Real.exp (α * (C u - C u'))))
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top fun w ↦ by
      rw [Kernel.comp_apply' _ _ _ (.singleton u'), Kernel.comp_apply' _ _ _ (.singleton u),
        ← lintegral_const_mul _ (Kernel.measurable_coe _ (.singleton u))]
      exact lintegral_congr fun o ↦ speaker_apply_singleton_eq_mul_of_apply_eq h

omit [Fintype W] in
/-- Utterances that a listener interprets alike are interpreted alike at every level of the
recursion ([bergen-levy-goodman-2016]'s Lemma 2). -/
theorem iterate_recurse_apply_eq_of_apply_eq (h : L u = L u') (n : ℕ) :
    (recurse μ κ b α C)^[n] L u' = (recurse μ κ b α C)^[n] L u := by
  induction n with
  | zero => exact h.symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact recurse_apply_eq_of_apply_eq ih.symm

theorem recurse_id_dirac [MeasurableSingletonClass W] (μ : Measure W) (α : ℝ) (C : U → ℝ)
    (L : Kernel U W) :
    recurse μ Kernel.id Measure.dirac α C L = listener μ (speaker α C L Measure.dirac) := by
  rw [recurse, Kernel.comp_id]

section Support

variable [MeasurableSingletonClass W]

theorem recurse_apply_singleton_eq_zero [Fintype O] [∀ u, IsFiniteMeasure (L u)]
    [∀ o, IsFiniteMeasure (b o)] (hα : 0 < α)
    (hb : ∀ o, μ {w} ≠ 0 → κ w {o} ≠ 0 → b o {w} ≠ 0) (h : L u {w} = 0) :
    recurse μ κ b α C L u {w} = 0 := by
  by_contra hne
  obtain ⟨hμ, hS⟩ := ne_zero_of_listener_apply_singleton_ne_zero hne
  rw [Kernel.comp_apply_singleton] at hS
  obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  exact right_ne_zero_of_mul ho ((speaker_apply_singleton_eq_zero_iff hα).2
    ⟨w, hb o hμ (left_ne_zero_of_mul ho), h⟩)

theorem iterate_recurse_id_dirac_apply_singleton_eq_zero (hα : 0 < α) (h : L u {w} = 0) (n : ℕ) :
    (recurse μ Kernel.id Measure.dirac α C)^[n] L u {w} = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', recurse_id_dirac]
    exact listener_apply_singleton_eq_zero (speaker_dirac_apply_singleton_eq_zero hα ih)

variable [IsFiniteMeasure μ]

theorem iterate_recurse_id_dirac_apply_singleton_ne_zero [IsFiniteKernel L] (hα : 0 ≤ α)
    (hμ : μ {w} ≠ 0) (h : L u {w} ≠ 0) (n : ℕ) :
    (recurse μ Kernel.id Measure.dirac α C)^[n] L u {w} ≠ 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', recurse_id_dirac]
    exact listener_apply_singleton_ne_zero hμ (speaker_dirac_apply_singleton_ne_zero hα ih)

theorem iterate_recurse_id_dirac_apply_singleton_ne_zero_iff [IsFiniteKernel L] (hα : 0 < α)
    (hL : ∀ u w, L u {w} ≠ 0 → μ {w} ≠ 0) (n : ℕ) :
    (recurse μ Kernel.id Measure.dirac α C)^[n] L u {w} ≠ 0 ↔ L u {w} ≠ 0 :=
  ⟨mt fun h ↦ iterate_recurse_id_dirac_apply_singleton_eq_zero hα h n,
    fun h ↦ iterate_recurse_id_dirac_apply_singleton_ne_zero hα.le (hL u w h) h n⟩

/-- If the speaker knows the state and the recursion starts from the literal listener, the states
possible at every level are those of positive prior where the utterance is true. -/
theorem iterate_recurse_literalListener_apply_singleton_ne_zero_iff {sem : U → Set W} (hα : 0 < α)
    (n : ℕ) :
    (recurse μ Kernel.id Measure.dirac α C)^[n] (literalListener μ sem) u {w} ≠ 0 ↔
      w ∈ sem u ∧ μ {w} ≠ 0 := by
  rw [iterate_recurse_id_dirac_apply_singleton_ne_zero_iff hα fun u w h ↦
    ((literalListener_apply_singleton_ne_zero_iff μ sem u w).1 h).2,
    literalListener_apply_singleton_ne_zero_iff]

theorem oddsRatio_recurse_id_dirac [IsFiniteKernel L] {w' : W} (hα : 0 ≤ α) (hw : μ {w} ≠ 0)
    (hw' : μ {w'} ≠ 0) :
    oddsRatio (fun u w ↦ (recurse μ Kernel.id Measure.dirac α C L u).real {w}) u u' w w' =
      oddsRatio (fun u w ↦ (L u).real {w}) u u' w w' ^ α := by
  rw [recurse_id_dirac, oddsRatio_listener μ _ hw hw', oddsRatio_speaker_dirac hα]

/-- If the speaker knows the state, `n` levels of the recursion raise every odds ratio to the power
`α ^ n`. -/
theorem oddsRatio_iterate_recurse_id_dirac [IsFiniteKernel L] {w' : W} (hα : 0 ≤ α)
    (hw : μ {w} ≠ 0) (hw' : μ {w'} ≠ 0) (n : ℕ) :
    oddsRatio (fun u w ↦ ((recurse μ Kernel.id Measure.dirac α C)^[n] L u).real {w}) u u' w w' =
      oddsRatio (fun u w ↦ (L u).real {w}) u u' w w' ^ α ^ n := by
  induction n with
  | zero => rw [pow_zero, Real.rpow_one, Function.iterate_zero, id]
  | succ n ih =>
    rw [Function.iterate_succ_apply', oddsRatio_recurse_id_dirac hα hw hw', ih,
      ← Real.rpow_mul (oddsRatio_nonneg fun _ _ ↦ measureReal_nonneg), pow_succ]

end Support

end RSA
