module

public import Linglib.Pragmatics.RSA.Listener
public import Linglib.Pragmatics.RSA.Speaker
public import Linglib.Core.InformationTheory.ChannelCapacity
public import Linglib.Core.InformationTheory.Entropy.Basic
public import Linglib.Core.InformationTheory.Entropy.Tilted
public import Mathlib.Data.EReal.BigOperators

/-!
# The tradeoff the recursion maximizes

A speaker `S` produces an utterance for each meaning and a listener `L` infers a meaning from each
utterance, the meanings having a prior `P`. The tradeoff of the two is

  `H_S(U | M) + α 𝔼_S[V_L]`,

the conditional entropy of the speaker's utterance given the meaning, plus `α` times the
expectation of the speaker's utility `log L(m | u) - C(u)` when the meaning is drawn from the
prior and the utterance from the speaker.

Each of the two maps of the model maximizes the tradeoff in one argument. Against a fixed listener
the softmax speaker has the greatest tradeoff among all speakers, and against a fixed speaker the
Bayesian listener has the greatest tradeoff among all listeners. The speaker's map exchanges
expected utility for entropy, so the expected utility can decrease along the recursion although
the tradeoff does not.

The rate–distortion tradeoff replaces the conditional entropy by the mutual information of the
meaning and the utterance, and is to be lowered:

  `I_S(M ; U) - α 𝔼_S[V_L]`.

It differs from the tradeoff by the entropy of the speaker's marginal over the utterances. Here
the speaker's step weighs each utterance by its marginal mass under the speaker before, times the
exponential of `α` times its utility, and the listener's step is again the Bayesian listener.

## Main definitions

* `RSA.expectedUtility`: the expectation of the speaker's utility.
* `RSA.tradeoff`: the tradeoff of a speaker and a listener.
* `RSA.rateDistortion`: the rate–distortion tradeoff of a speaker and a listener.
* `RSA.rateDistortionSpeaker`: the speaker who weighs each utterance by a marginal times the
  exponential of `α` times its utility.

## Main results

* `RSA.tradeoff_le_tradeoff_speaker`: against a fixed listener, no speaker has a greater tradeoff
  than the softmax speaker.
* `RSA.expectedUtility_le_listener`, `RSA.tradeoff_le_tradeoff_listener`: against a fixed speaker,
  no listener has a greater expected utility, or a greater tradeoff, than the Bayesian listener.
* `RSA.rateDistortion_eq_sub_tradeoff`: the rate–distortion tradeoff is the entropy of the
  speaker's utterance marginal less the tradeoff.
* `RSA.rateDistortionSpeaker_eq_speaker`: against a marginal of full support, the rate–distortion
  speaker is the softmax speaker with the cost of each utterance lowered by the log of its
  marginal mass over `α`.
* `RSA.rateDistortion_speaker_le`: the speaker reweighed by the marginal of a speaker has at most
  that speaker's rate–distortion tradeoff.
* `RSA.rateDistortion_listener_le`: against a fixed speaker, no listener has a lower
  rate–distortion tradeoff than the Bayesian listener.

## Implementation notes

* The utility, its expectation and the tradeoff take values in the extended reals. A listener
  that gives a meaning no mass at an utterance makes the utility `⊥` there, and a speaker that
  gives weight to such an utterance has tradeoff `⊥`. The results therefore compare with every
  speaker and every listener, with no condition on their supports.
* The speaker's result is stated for `0 < α` and for a listener under which every meaning has
  positive mass at some utterance, which makes the softmax speaker a Markov kernel.
* The rate–distortion speaker's result is stated for a prior of positive mass everywhere. Its
  proof bounds the mutual information by the average divergence of the speaker's rows from a
  reference marginal, which exceeds it by the divergence of the speaker's own marginal from the
  reference, and applies the Gibbs variational principle to each row.

## TODO

* The speaker's result at `α = 0`, where the tradeoff is the conditional entropy and the softmax
  speaker is uniform.
* The fixed points of the recursion are stationary points of the tradeoff.
* The fixed points of the rate–distortion steps, and the two regimes of `α` on either side of
  `1`.

## References

* [zaslavsky-hu-levy-2021]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace RSA

section Sums

variable {ι : Type*}

private theorem sum_coe_mul_of_ne (s : Finset ι) {c : ι → ℝ} {x : ι → EReal}
    (hbot : ∀ i ∈ s, c i ≠ 0 → x i ≠ ⊥) (htop : ∀ i ∈ s, c i ≠ 0 → x i ≠ ⊤) :
    ∑ i ∈ s, (c i : EReal) * x i = ((∑ i ∈ s, c i * (x i).toReal : ℝ) : EReal) := by
  rw [EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hc : c i = 0
  · simp [hc]
  · rw [EReal.coe_mul, EReal.coe_toReal (htop i hi hc) (hbot i hi hc)]

private theorem sum_coe_mul_eq_bot (s : Finset ι) {c : ι → ℝ} {x : ι → EReal} {j : ι}
    (hj : j ∈ s) (hc : 0 < c j) (hx : x j = ⊥) : ∑ i ∈ s, (c i : EReal) * x i = ⊥ := by
  classical
  rw [← Finset.add_sum_erase s _ hj, hx, EReal.coe_mul_bot_of_pos hc, EReal.bot_add]

end Sums

variable {M U : Type*} [MeasurableSpace M] [MeasurableSpace U] [Fintype M] [Fintype U]
  [MeasurableSingletonClass M] [MeasurableSingletonClass U]

/-! ### The tradeoff -/

section Tradeoff

variable (P : Measure M) (C : U → ℝ) (α : ℝ)

/-- The expectation of the utility when the meaning is drawn from the prior `P` and the utterance
from the speaker `S`. -/
noncomputable def expectedUtility (S : Kernel M U) (L : Kernel U M) : EReal :=
  ∑ m, ∑ u, ((P.real {m} * (S m).real {u} : ℝ) : EReal) * utility C L (Measure.dirac m) u

/-- The tradeoff of a speaker and a listener, the conditional entropy of the speaker's utterance
given the meaning plus `α` times the expected utility. -/
noncomputable def tradeoff (S : Kernel M U) (L : Kernel U M) : EReal :=
  (H[Prod.snd | Prod.fst ; P ⊗ₘ S] : EReal) + (α : EReal) * expectedUtility P C S L

variable {P C α} {S : Kernel M U} {L : Kernel U M} {m : M} {u : U}

omit [MeasurableSingletonClass M] [MeasurableSingletonClass U] in
theorem expectedUtility_eq_bot (hw : P.real {m} * (S m).real {u} ≠ 0)
    (hV : utility C L (Measure.dirac m) u = ⊥) : expectedUtility P C S L = ⊥ := by
  classical
  have hpos : 0 < P.real {m} * (S m).real {u} :=
    lt_of_le_of_ne (mul_nonneg measureReal_nonneg measureReal_nonneg) (Ne.symm hw)
  rw [expectedUtility, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
    sum_coe_mul_eq_bot Finset.univ (Finset.mem_univ u) hpos hV, EReal.bot_add]

omit [MeasurableSingletonClass M] [MeasurableSingletonClass U] in
theorem expectedUtility_eq [IsFiniteKernel L]
    (hbot : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → utility C L (Measure.dirac m) u ≠ ⊥) :
    expectedUtility P C S L =
      ((∑ m, ∑ u, P.real {m} * (S m).real {u} *
        (utility C L (Measure.dirac m) u).toReal : ℝ) : EReal) := by
  rw [expectedUtility, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun m _ ↦
    sum_coe_mul_of_ne _ (fun u _ h ↦ hbot m u h) fun u _ _ ↦ utility_ne_top

omit [MeasurableSingletonClass M] [MeasurableSingletonClass U] in
theorem tradeoff_eq_bot (hα : 0 < α) (hw : P.real {m} * (S m).real {u} ≠ 0)
    (hV : utility C L (Measure.dirac m) u = ⊥) : tradeoff P C α S L = ⊥ := by
  rw [tradeoff, expectedUtility_eq_bot hw hV, EReal.coe_mul_bot_of_pos hα, EReal.add_bot]

omit [MeasurableSingletonClass U] in
theorem tradeoff_eq [IsProbabilityMeasure P] [IsMarkovKernel S] [IsFiniteKernel L]
    (hbot : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → utility C L (Measure.dirac m) u ≠ ⊥) :
    tradeoff P C α S L = ((∑ m, P.real {m} *
      (∑ u, (S m).real {u} * (α * (utility C L (Measure.dirac m) u).toReal) + Hm[S m]) : ℝ) :
        EReal) := by
  rw [tradeoff, expectedUtility_eq hbot, ← EReal.coe_mul, ← EReal.coe_add,
    condEntropy_snd_fst_compProd S P, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by ring

end Tradeoff

variable {P : Measure M} {C : U → ℝ} {α : ℝ} {S : Kernel M U} {L : Kernel U M}

/-! ### The speaker's step -/

section Speaker

/-- The greatest tradeoff a speaker can have at the meaning `m` against the listener `L`, the
logarithm of the sum over the utterances of the exponential of `α` times the utility. -/
noncomputable def rowValue (α : ℝ) (C : U → ℝ) (L : Kernel U M) (m : M) : ℝ :=
  Real.log (∑ u, (EReal.exp ((α : EReal) * utility C L (Measure.dirac m) u)).toReal)

theorem tradeoff_le [IsProbabilityMeasure P] [IsFiniteKernel L] [IsMarkovKernel S] (hα : 0 < α) :
    tradeoff P C α S L ≤ ((∑ m, P.real {m} * rowValue α C L m : ℝ) : EReal) := by
  by_cases hbot : ∃ m u, P.real {m} * (S m).real {u} ≠ 0 ∧ utility C L (Measure.dirac m) u = ⊥
  · obtain ⟨m, u, hw, hV⟩ := hbot
    rw [tradeoff_eq_bot hα hw hV]
    exact bot_le
  simp only [not_exists, not_and] at hbot
  rw [tradeoff_eq hbot, EReal.coe_le_coe_iff]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rcases eq_or_ne (P.real {m}) 0 with hm | hm
  · simp [hm]
  have htop : ∀ u, (α : EReal) * utility C L (Measure.dirac m) u ≠ ⊤ := fun _ ↦
    by simp [EReal.mul_ne_top, hα.le, utility_ne_top]
  have hac : S m ≪ Kernel.softmax (fun m u ↦ (α : EReal) * utility C L (Measure.dirac m) u) m := by
    rw [Measure.absolutelyContinuous_iff_singleton]
    intro u hu
    by_contra hS
    have hV : utility C L (Measure.dirac m) u ≠ ⊥ := hbot m u (mul_ne_zero hm
      ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hS))
    exact Kernel.softmax_apply_singleton_ne_zero
      (score := fun m u ↦ (α : EReal) * utility C L (Measure.dirac m) u) (w := m) (u := u)
      (by simp [EReal.mul_ne_bot, utility_ne_top, hV]) htop hu
  have key := integral_toReal_add_measureEntropy_le_log_sum_exp
    (score := fun m u ↦ (α : EReal) * utility C L (Measure.dirac m) u) htop hac
  rw [integral_fintype .of_finite] at key
  simp only [smul_eq_mul, EReal.toReal_mul, EReal.toReal_coe] at key
  exact mul_le_mul_of_nonneg_left key measureReal_nonneg

theorem tradeoff_speaker [IsProbabilityMeasure P] [IsFiniteKernel L] (hα : 0 < α)
    (hL : ∀ m, ∃ u, L u {m} ≠ 0) :
    tradeoff P C α (speaker α C L Measure.dirac) L =
      ((∑ m, P.real {m} * rowValue α C L m : ℝ) : EReal) := by
  have := isMarkovKernel_speaker_dirac hα.le C L hL
  have hbot : ∀ m u, P.real {m} * (speaker α C L Measure.dirac m).real {u} ≠ 0 →
      utility C L (Measure.dirac m) u ≠ ⊥ := fun m u hw hV ↦
    right_ne_zero_of_mul hw (by
      rw [measureReal_def, speaker_dirac_apply_singleton_eq_zero hα
        (utility_dirac_eq_bot_iff.1 hV), ENNReal.toReal_zero])
  rw [tradeoff_eq hbot]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  have htop : ∀ u, (α : EReal) * utility C L (Measure.dirac m) u ≠ ⊤ := fun _ ↦
    by simp [EReal.mul_ne_top, hα.le, utility_ne_top]
  have hS : speaker α C L Measure.dirac =
      Kernel.softmax fun m u ↦ (α : EReal) * utility C L (Measure.dirac m) u :=
    speaker_eq_softmax α C L Measure.dirac
  have key := toReal_klDiv_softmax_add_measureEntropy
    (q := speaker α C L Measure.dirac m)
    (score := fun m u ↦ (α : EReal) * utility C L (Measure.dirac m) u) (a := m) htop (by rw [hS])
  rw [integral_fintype .of_finite] at key
  simp only [smul_eq_mul, EReal.toReal_mul, EReal.toReal_coe] at key
  rw [← hS, klDiv_self, ENNReal.toReal_zero, zero_add] at key
  rw [rowValue]
  linarith

/-- Against a fixed listener, no speaker has a greater tradeoff than the softmax speaker. -/
theorem tradeoff_le_tradeoff_speaker [IsProbabilityMeasure P] [IsFiniteKernel L] [IsMarkovKernel S]
    (hα : 0 < α)
    (hL : ∀ m, ∃ u, L u {m} ≠ 0) :
    tradeoff P C α S L ≤ tradeoff P C α (speaker α C L Measure.dirac) L :=
  (tradeoff_le hα).trans_eq (tradeoff_speaker hα hL).symm

end Speaker

/-! ### The listener's step -/

section Listener

/-- Against a fixed speaker, no listener has a greater expected utility than the Bayesian
listener. -/
theorem expectedUtility_le_listener [IsFiniteMeasure P] [IsMarkovKernel S] [IsMarkovKernel L] :
    expectedUtility P C S L ≤ expectedUtility P C S (listener P S) := by
  by_cases hbot : ∃ m u, P.real {m} * (S m).real {u} ≠ 0 ∧ utility C L (Measure.dirac m) u = ⊥
  · obtain ⟨m, u, hw, hV⟩ := hbot
    rw [expectedUtility_eq_bot hw hV]
    exact bot_le
  simp only [not_exists, not_and] at hbot
  have hne : ∀ {m u}, P.real {m} * (S m).real {u} ≠ 0 → P {m} ≠ 0 ∧ S m {u} ≠ 0 := fun h ↦
    ⟨fun h0 ↦ left_ne_zero_of_mul h (by rw [measureReal_def, h0, ENNReal.toReal_zero]),
      fun h0 ↦ right_ne_zero_of_mul h (by rw [measureReal_def, h0, ENNReal.toReal_zero])⟩
  have hL0 : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → L u {m} ≠ 0 := fun m u hw ↦
    mt utility_dirac_eq_bot_iff.2 (hbot m u hw)
  have hstar0 : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → listener P S u {m} ≠ 0 :=
    fun m u hw ↦ listener_apply_singleton_ne_zero (hne hw).1 (hne hw).2
  rw [expectedUtility_eq hbot,
    expectedUtility_eq fun m u hw ↦ mt utility_dirac_eq_bot_iff.1 (hstar0 m u hw),
    EReal.coe_le_coe_iff, ← sub_nonneg, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  have hterm : ∀ m u, P.real {m} * (S m).real {u} *
      ((utility C (listener P S) (Measure.dirac m) u).toReal -
        (utility C L (Measure.dirac m) u).toReal) =
      (⇑S ∘ₘ P).real {u} * ((listener P S u).real {m} *
        Real.log ((listener P S u).real {m} / (L u).real {m})) := by
    intro m u
    rw [← mul_assoc, comp_real_mul_listener_real]
    rcases eq_or_ne (P.real {m} * (S m).real {u}) 0 with h | h
    · rw [h, zero_mul, zero_mul]
    · rw [toReal_utility_dirac (hstar0 m u h), toReal_utility_dirac (hL0 m u h),
        sub_sub_sub_cancel_right,
        Real.log_div ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 (hstar0 m u h))
          ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 (hL0 m u h))]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  rw [← Finset.mul_sum]
  rcases eq_or_ne ((⇑S ∘ₘ P) {u}) 0 with hQ | hQ
  · rw [measureReal_def, hQ, ENNReal.toReal_zero, zero_mul]
  · have := isProbabilityMeasure_listener P S hQ
    have hac : listener P S u ≪ L u := by
      rw [Measure.absolutelyContinuous_iff_singleton]
      intro m hm
      by_contra h
      obtain ⟨hP, hS⟩ := ne_zero_of_listener_apply_singleton_ne_zero h
      exact hL0 m u (mul_ne_zero ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hP)
        ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hS)) hm
    rw [← toReal_klDiv_eq_sum_log_div hac]
    exact mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg

/-- Against a fixed speaker, no listener has a greater tradeoff than the Bayesian listener. -/
theorem tradeoff_le_tradeoff_listener [IsFiniteMeasure P] [IsMarkovKernel S] [IsMarkovKernel L]
    (hα : 0 ≤ α) : tradeoff P C α S L ≤ tradeoff P C α S (listener P S) :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left expectedUtility_le_listener
    (EReal.coe_nonneg.2 hα))

end Listener

/-! ### The rate–distortion tradeoff -/

section RateDistortion

variable (P C α) in
/-- The rate–distortion tradeoff of a speaker and a listener, the mutual information of the meaning
and the speaker's utterance less `α` times the expected utility. -/
noncomputable def rateDistortion (S : Kernel M U) (L : Kernel U M) : EReal :=
  (Im[P ⊗ₘ S] : EReal) - (α : EReal) * expectedUtility P C S L

/-- The speaker who weighs each utterance by its mass under `ρ` times the exponential of `α` times
its utility. -/
noncomputable def rateDistortionSpeaker (α : ℝ) (C : U → ℝ) (L : Kernel U M) (ρ : Measure U) :
    Kernel M U :=
  Kernel.ofWeights fun m u ↦ ρ {u} * EReal.exp ((α : EReal) * utility C L (Measure.dirac m) u)

omit [MeasurableSingletonClass M] [MeasurableSingletonClass U] in
theorem rateDistortion_eq_top {m : M} {u : U} (hα : 0 < α)
    (hw : P.real {m} * (S m).real {u} ≠ 0) (hV : utility C L (Measure.dirac m) u = ⊥) :
    rateDistortion P C α S L = ⊤ := by
  rw [rateDistortion, expectedUtility_eq_bot hw hV, EReal.coe_mul_bot_of_pos hα, EReal.coe_sub_bot]

omit [MeasurableSingletonClass M] [MeasurableSingletonClass U] in
theorem rateDistortion_eq [IsFiniteKernel L]
    (hbot : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → utility C L (Measure.dirac m) u ≠ ⊥) :
    rateDistortion P C α S L = ((Im[P ⊗ₘ S] - α * ∑ m, ∑ u, P.real {m} * (S m).real {u} *
      (utility C L (Measure.dirac m) u).toReal : ℝ) : EReal) := by
  rw [rateDistortion, expectedUtility_eq hbot, ← EReal.coe_mul, ← EReal.coe_sub]

/-- The rate–distortion tradeoff is the entropy of the speaker's utterance marginal less the
tradeoff. -/
theorem rateDistortion_eq_sub_tradeoff [IsProbabilityMeasure P] [IsMarkovKernel S] :
    rateDistortion P C α S L = (Hm[S ∘ₘ P] : EReal) - tradeoff P C α S L := by
  have h : Im[P ⊗ₘ S] = Hm[S ∘ₘ P] - H[Prod.snd | Prod.fst ; P ⊗ₘ S] := by
    rw [condEntropy_snd_fst, Measure.snd_compProd]
    ring
  rw [rateDistortion, tradeoff, h, EReal.coe_sub]
  simp only [sub_eq_add_neg, EReal.neg_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    add_assoc]

omit [MeasurableSingletonClass U] in
/-- Against a marginal of full support, the rate–distortion speaker is the speaker whose cost of an
utterance is lowered by the log of its marginal mass over `α`. -/
theorem rateDistortionSpeaker_eq_speaker {ρ : Measure U} [IsFiniteMeasure ρ] (hα : α ≠ 0)
    (hρ : ∀ u, ρ {u} ≠ 0) :
    rateDistortionSpeaker α C L ρ =
      speaker α (fun u ↦ C u - Real.log (ρ.real {u}) / α) L Measure.dirac := by
  rw [speaker_dirac_eq_ofWeights, rateDistortionSpeaker]
  refine congrArg Kernel.ofWeights (funext₂ fun m u ↦ ?_)
  have h : -(α * (C u - Real.log (ρ.real {u}) / α)) = -(α * C u) + Real.log (ρ.real {u}) := by
    field_simp
    ring
  rw [exp_mul_utility, Measure.geomMean_dirac, mul_comm, mul_assoc, h, Real.exp_add,
    Real.exp_log (measureReal_def ρ {u} ▸ ENNReal.toReal_pos (hρ u) (measure_ne_top _ _)),
    ENNReal.ofReal_mul (Real.exp_nonneg _), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem rateDistortionSpeaker_apply_singleton_eq_zero {ρ : Measure U} {m : M} {u : U}
    (h : ρ {u} = 0 ∨ (0 < α ∧ utility C L (Measure.dirac m) u = ⊥)) :
    rateDistortionSpeaker α C L ρ m {u} = 0 :=
  Kernel.ofWeights_apply_singleton_eq_zero
    (w := fun m u ↦ ρ {u} * EReal.exp ((α : EReal) * utility C L (Measure.dirac m) u)) <| by
    obtain h | ⟨hα, hV⟩ := h
    · rw [h, zero_mul]
    · rw [hV, EReal.coe_mul_bot_of_pos hα, EReal.exp_bot, mul_zero]

omit [Fintype M] [Fintype U] [MeasurableSingletonClass M] [MeasurableSingletonClass U] in
private theorem weight_ne_top [IsFiniteKernel L] {ρ : Measure U} [IsFiniteMeasure ρ] (hα : 0 < α)
    (m : M) (u : U) :
    ρ {u} * EReal.exp ((α : EReal) * utility C L (Measure.dirac m) u) ≠ ∞ :=
  ENNReal.mul_ne_top (measure_ne_top _ _) (mt EReal.exp_eq_top_iff.1
    (by simp [EReal.mul_ne_top, hα.le, utility_ne_top]))

private theorem rateDistortionSpeaker_apply_singleton_ne_zero [IsFiniteKernel L] {ρ : Measure U}
    [IsFiniteMeasure ρ] {m : M} {u : U} (hα : 0 < α) (hρ : ρ {u} ≠ 0)
    (hV : utility C L (Measure.dirac m) u ≠ ⊥) : rateDistortionSpeaker α C L ρ m {u} ≠ 0 :=
  Kernel.ofWeights_apply_singleton_ne_zero
    (w := fun m u ↦ ρ {u} * EReal.exp ((α : EReal) * utility C L (Measure.dirac m) u))
    (mul_ne_zero hρ (mt EReal.exp_eq_zero_iff.1 (by simp [EReal.mul_ne_bot, utility_ne_top, hV])))
    (weight_ne_top hα m)

private theorem rateDistortion_add_toReal_klDiv [IsProbabilityMeasure P] [IsMarkovKernel S]
    [IsFiniteKernel L] (ρ : Measure U) [IsProbabilityMeasure ρ] (hα : 0 < α)
    (hbot : ∀ m u, P.real {m} * (S m).real {u} ≠ 0 → utility C L (Measure.dirac m) u ≠ ⊥)
    (hS : ∀ m, S m ≪ rateDistortionSpeaker α C L ρ m) :
    rateDistortion P C α S L + ((klDiv (S ∘ₘ P) ρ).toReal : EReal) =
      ((∑ m, P.real {m} * ((klDiv (S m) (rateDistortionSpeaker α C L ρ m)).toReal -
        Real.log (∑ u, (ρ {u} *
          EReal.exp ((α : EReal) * utility C L (Measure.dirac m) u)).toReal)) : ℝ) : EReal) := by
  have hρ (m : M) : S m ≪ ρ := Measure.absolutelyContinuous_of_singleton fun u hu ↦
    hS m (rateDistortionSpeaker_apply_singleton_eq_zero (.inl hu))
  have hrow (m : M) : (klDiv (S m) ρ).toReal -
        ∑ u, (S m).real {u} * (α * (utility C L (Measure.dirac m) u).toReal) =
      (klDiv (S m) (rateDistortionSpeaker α C L ρ m)).toReal -
        Real.log (∑ u, (ρ {u} *
          EReal.exp ((α : EReal) * utility C L (Measure.dirac m) u)).toReal) := by
    have h := toReal_klDiv_sub_integral_toReal (q := S m)
      (score := fun m u ↦ (α : EReal) * utility C L (Measure.dirac m) u) (a := m) ρ
      (fun _ ↦ by simp [EReal.mul_ne_top, hα.le, utility_ne_top]) (hS m)
    rw [integral_fintype .of_finite] at h
    simp only [smul_eq_mul, EReal.toReal_mul, EReal.toReal_coe] at h
    exact h
  have hcomp := sum_mul_toReal_klDiv S P ρ fun m _ ↦ hρ m
  have hsum : α * ∑ m, ∑ u, P.real {m} * (S m).real {u} *
        (utility C L (Measure.dirac m) u).toReal =
      ∑ m, P.real {m} * ∑ u, (S m).real {u} *
        (α * (utility C L (Measure.dirac m) u).toReal) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [rateDistortion_eq hbot, ← EReal.coe_add, EReal.coe_eq_coe_iff,
    Finset.sum_congr rfl fun m _ ↦ congrArg (P.real {m} * ·) (hrow m).symm]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hcomp, hsum]
  ring

/-- Reweighing the utterances by their marginal under a speaker does not raise the
rate–distortion tradeoff: the speaker who weighs each utterance by its marginal mass under `S`
times the exponential of `α` times its utility has at most the tradeoff of `S`. -/
theorem rateDistortion_speaker_le [IsProbabilityMeasure P] [IsMarkovKernel S] [IsFiniteKernel L]
    (hα : 0 < α) (hP : ∀ m, P {m} ≠ 0) :
    rateDistortion P C α (rateDistortionSpeaker α C L (S ∘ₘ P)) L ≤ rateDistortion P C α S L := by
  by_cases hbot : ∃ m u, P.real {m} * (S m).real {u} ≠ 0 ∧ utility C L (Measure.dirac m) u = ⊥
  · obtain ⟨m, u, hw, hV⟩ := hbot
    rw [rateDistortion_eq_top hα hw hV]
    exact le_top
  simp only [not_exists, not_and] at hbot
  have hS (m : M) : S m ≪ rateDistortionSpeaker α C L (S ∘ₘ P) m := by
    refine Measure.absolutelyContinuous_of_singleton fun u hu ↦ ?_
    by_contra hSu
    exact rateDistortionSpeaker_apply_singleton_ne_zero hα
      (Measure.comp_apply_singleton_ne_zero S P (hP m) hSu)
      (hbot m u (mul_ne_zero ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 (hP m))
        ((measureReal_ne_zero_iff (measure_ne_top _ _)).2 hSu))) hu
  have : IsMarkovKernel (rateDistortionSpeaker α C L (S ∘ₘ P)) :=
    ⟨fun m ↦ Kernel.isProbabilityMeasure_ofWeights_of_absolutelyContinuous
      (weight_ne_top hα m) (hS m)⟩
  have hbot' : ∀ m u, P.real {m} * (rateDistortionSpeaker α C L (S ∘ₘ P) m).real {u} ≠ 0 →
      utility C L (Measure.dirac m) u ≠ ⊥ := fun m u hw hV ↦ right_ne_zero_of_mul hw (by
    rw [measureReal_def, rateDistortionSpeaker_apply_singleton_eq_zero (.inr ⟨hα, hV⟩),
      ENNReal.toReal_zero])
  have h1 := rateDistortion_add_toReal_klDiv (S ∘ₘ P) hα hbot hS
  have h2 := rateDistortion_add_toReal_klDiv (S := rateDistortionSpeaker α C L (S ∘ₘ P))
    (S ∘ₘ P) hα hbot' fun _ ↦ .rfl
  rw [klDiv_self, ENNReal.toReal_zero, EReal.coe_zero, add_zero] at h1
  calc rateDistortion P C α (rateDistortionSpeaker α C L (S ∘ₘ P)) L
      ≤ rateDistortion P C α (rateDistortionSpeaker α C L (S ∘ₘ P)) L +
          ((klDiv (rateDistortionSpeaker α C L (S ∘ₘ P) ∘ₘ P) (S ∘ₘ P)).toReal : EReal) :=
        le_add_of_nonneg_right (EReal.coe_nonneg.2 ENNReal.toReal_nonneg)
    _ ≤ rateDistortion P C α S L := by
        rw [h1, h2, EReal.coe_le_coe_iff]
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        rw [klDiv_self, ENNReal.toReal_zero]
        linarith [ENNReal.toReal_nonneg
          (a := klDiv (S m) (rateDistortionSpeaker α C L (S ∘ₘ P) m))]

/-- Against a fixed speaker, no listener has a lower rate–distortion tradeoff than the Bayesian
listener. -/
theorem rateDistortion_listener_le [IsFiniteMeasure P] [IsMarkovKernel S] [IsMarkovKernel L]
    (hα : 0 ≤ α) : rateDistortion P C α S (listener P S) ≤ rateDistortion P C α S L :=
  EReal.sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left expectedUtility_le_listener (EReal.coe_nonneg.2 hα))

end RateDistortion

end RSA
