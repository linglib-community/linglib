module

public import Linglib.Pragmatics.RSA.Latent
public import Linglib.Pragmatics.RSA.Literal

/-!
# Speakers who address a question

A *question under discussion* is a function `q` from states to answers. A speaker who addresses `q`
knows the answer at the actual state and is informative about the answer alone. Such a speaker may
produce an utterance that is false, if it is true at another state with the same answer. In reply to
a question about whether a kettle was expensive, *it cost a million dollars* conveys that it was.

A listener who is unsure of the question holds it as a latent coordinate of the state. This is how
the models of Kao and colleagues derive hyperbole, metaphor, and irony.

## Main definitions

* `RSA.qudSpeaker`: the speaker who addresses a question.

## Main results

* `RSA.qudSpeaker_literalListener_apply_singleton_ne_zero_iff`: the condition for nonliteral
  production.
* `RSA.qudSpeaker_apply_singleton_ne_zero_of_coarser`: a coarser question allows more utterances.
* `RSA.cond_listener_qudSpeaker_preimage`: given the speaker's answer, the listener believes what
  the prior does.

## References

* [kao-etal-2014-hyperbole]
* [kao-etal-2014-metaphor]
* [kao-goodman-2015]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RSA

variable {W U X : Type*} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSingletonClass U]
  [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSingletonClass U] in
theorem map_apply_singleton_le_of_coarser {X' : Type*} [MeasurableSpace X']
    [MeasurableSingletonClass X'] [Countable W] [MeasurableSingletonClass W] (L : Kernel U W)
    {q : W → X} {q' : W → X'} {w : W} (h : ∀ w', q w' = q w → q' w' = q' w) (u : U) :
    L.map q u {q w} ≤ L.map q' u {q' w} := by
  rw [Kernel.map_apply' _ .of_discrete _ (.singleton _),
    Kernel.map_apply' _ .of_discrete _ (.singleton _)]
  exact measure_mono fun w' hw' ↦ h w' hw'

/-! ### The speaker -/

variable [Fintype U] [Fintype X] {α : ℝ}

/-- The **speaker who addresses the question** `q` knows the answer `q w` at the state `w`, and
soft-maximizes the log of the listener's probability of that answer, less the cost. -/
noncomputable def qudSpeaker (α : ℝ) (C : U → ℝ) (L : Kernel U W) (q : W → X) (w : W) :
    Measure U :=
  speaker α C (L.map q) Measure.dirac (q w)

section

variable (C : U → ℝ) (L : Kernel U W) (q : W → X)

instance (w : W) : IsZeroOrProbabilityMeasure (qudSpeaker α C L q w) :=
  inferInstanceAs (IsZeroOrProbabilityMeasure (speaker α C (L.map q) Measure.dirac (q w)))

omit [MeasurableSingletonClass U] in
variable {q} in
theorem qudSpeaker_eq_of_eq {w w' : W} (h : q w = q w') :
    qudSpeaker α C L q w = qudSpeaker α C L q w' := by
  rw [qudSpeaker, qudSpeaker, h]

omit [MeasurableSingletonClass U] in
/-- The speaker who addresses the identity question is the speaker who knows the state. -/
theorem qudSpeaker_id (L : Kernel U X) (x : X) :
    qudSpeaker α C L id x = speaker α C L Measure.dirac x := by
  rw [qudSpeaker, Kernel.map_id, id]

theorem qudSpeaker_const [Countable W] [MeasurableSingletonClass W] [IsMarkovKernel L] (x : X)
    (w : W) (u : U) :
    qudSpeaker α C L (fun _ ↦ x) w {u} =
      ENNReal.ofReal (Real.exp (-(α * C u))) / ∑ u', ENNReal.ofReal (Real.exp (-(α * C u'))) := by
  have h (v : U) : L.map (fun _ ↦ x) v {x} = 1 := by
    rw [Kernel.map_apply' _ .of_discrete _ (.singleton _),
      Set.preimage_const_of_mem (Set.mem_singleton x), measure_univ]
  simp only [qudSpeaker, speaker_dirac_apply_singleton, h, ENNReal.one_rpow, one_mul]

variable {C L q} in
/-- An utterance that can be produced in addressing a question can be produced in addressing any
coarser question. -/
theorem qudSpeaker_apply_singleton_ne_zero_of_coarser {X' : Type*} [MeasurableSpace X']
    [MeasurableSingletonClass X'] [Fintype X'] [Countable W] [MeasurableSingletonClass W]
    [IsFiniteKernel L] (hα : 0 < α) {q' : W → X'} {w : W}
    (h : ∀ w', q w' = q w → q' w' = q' w) {u : U} (hu : qudSpeaker α C L q w {u} ≠ 0) :
    qudSpeaker α C L q' w {u} ≠ 0 := by
  rw [qudSpeaker, speaker_dirac_apply_singleton_ne_zero_iff hα] at hu ⊢
  exact fun h0 ↦ hu (le_antisymm ((map_apply_singleton_le_of_coarser L h u).trans h0.le) zero_le)

end

/-- **Nonliteral production.** The speaker who addresses a question to a literal listener produces
an utterance if and only if it is true at some state of positive prior with the same answer. -/
theorem qudSpeaker_literalListener_apply_singleton_ne_zero_iff [Fintype W]
    [DiscreteMeasurableSpace W] (hα : 0 < α) (C : U → ℝ) (μ : Measure W) [IsFiniteMeasure μ]
    (sem : U → Set W) (q : W → X) (w : W) (u : U) :
    qudSpeaker α C (literalListener μ sem) q w {u} ≠ 0 ↔
      ∃ w', q w' = q w ∧ w' ∈ sem u ∧ μ {w'} ≠ 0 := by
  simp only [qudSpeaker, speaker_dirac_apply_singleton_ne_zero_iff hα]
  rw [Kernel.map_apply' _ .of_discrete _ (.singleton _), ne_eq,
    measure_null_iff_singleton (Set.to_countable _)]
  simp [literalListener_apply_singleton_ne_zero_iff]

/-! ### The listener -/

theorem listener_prod_fst_qudSpeaker_literalListener_apply_singleton_ne_zero_iff [Fintype W]
    {B : Type*} [MeasurableSpace B] [Fintype B] [MeasurableSingletonClass B]
    [DiscreteMeasurableSpace W] (hα : 0 < α) (C : U → ℝ) (μ : Measure W) [IsFiniteMeasure μ]
    (ν : Measure B) [IsFiniteMeasure ν] (sem : U → Set W) (q : B → W → X) (u : U) (w : W) :
    (listener (μ.prod ν) (fun p ↦ qudSpeaker α C (literalListener μ sem) (q p.2) p.1) u).fst
        {w} ≠ 0 ↔
      μ {w} ≠ 0 ∧ ∃ b, ν {b} ≠ 0 ∧ ∃ w', q b w' = q b w ∧ w' ∈ sem u ∧ μ {w'} ≠ 0 := by
  rw [listener_prod_fst_apply_singleton_ne_zero_iff]
  simp only [qudSpeaker_literalListener_apply_singleton_ne_zero_iff hα]

/-- **A question is sufficient for the listener.** Conditioned on the speaker's answer, the listener
of a speaker who addresses a question holds the prior conditioned on that answer. -/
theorem cond_listener_qudSpeaker_preimage [DiscreteMeasurableSpace W] (C : U → ℝ)
    (L : Kernel U W) (μ : Measure W) [IsFiniteMeasure μ] (q : W → X) {u : U} {w : W}
    (h : qudSpeaker α C L q w {u} ≠ 0) :
    (listener μ (qudSpeaker α C L q) u)[|q ⁻¹' {q w}] = μ[|q ⁻¹' {q w}] := by
  refine cond_listener_apply .of_discrete h (measure_ne_top _ _)
    (fun w' hw' ↦ by rw [qudSpeaker_eq_of_eq C L hw'])
    (ne_top_of_le_ne_top (measure_ne_top μ Set.univ) ?_)
  calc ∫⁻ w, qudSpeaker α C L q w {u} ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun _ ↦ prob_le_one
    _ = μ Set.univ := by rw [lintegral_one]

theorem cond_listener_prod_qudSpeaker_preimage {B : Type*} [MeasurableSpace B]
    [MeasurableSingletonClass B] [DiscreteMeasurableSpace W] (C : U → ℝ) (L : Kernel U W)
    (μ : Measure W) [IsFiniteMeasure μ] (ν : Measure B) [IsFiniteMeasure ν] (q : B → W → X) {u : U}
    {b : B} {w : W} (h : qudSpeaker α C L (q b) w {u} ≠ 0) :
    (listener (μ.prod ν) (fun p ↦ qudSpeaker α C L (q p.2) p.1) u)[|
        (q b ⁻¹' {q b w}) ×ˢ {b}] = (μ.prod ν)[|(q b ⁻¹' {q b w}) ×ˢ {b}] := by
  refine cond_listener_apply (MeasurableSet.of_discrete.prod (measurableSet_singleton b)) h
    (measure_ne_top _ _) (fun p hp ↦ ?_)
    (ne_top_of_le_ne_top (measure_ne_top (μ.prod ν) Set.univ) ?_)
  · obtain ⟨hx, rfl⟩ : q b p.1 = q b w ∧ p.2 = b := hp
    exact congrArg (· {u}) (qudSpeaker_eq_of_eq C L hx)
  · calc ∫⁻ p, qudSpeaker α C L (q p.2) p.1 {u} ∂μ.prod ν ≤ ∫⁻ _, 1 ∂μ.prod ν :=
          lintegral_mono fun _ ↦ prob_le_one
      _ = (μ.prod ν) Set.univ := by rw [lintegral_one]

end RSA
