/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Analysis.SpecialFunctions.Log.Summable
public import Linglib.Processing.LanguageModel.OfMeasure
public import Linglib.Processing.LanguageModel.Trajectory

/-!
# Tight autoregressive sequence models

A model is tight when the sequence it generates almost surely contains an end symbol, so that it
generates a finite string with probability one. Survival to `n` is the probability of no end
symbol in the first `n` steps, and the conditional end probability at step `n` is the probability
of an end symbol there given survival to `n`. The mass of the string law and the limit of survival
sum to one, so a model is tight exactly when its string law is a probability measure, and exactly
when survival tends to zero. Survival is the product of one minus the conditional end
probabilities, so a model is tight exactly when that probability reaches one or has a divergent
sum. The expected length of the string is at most the total survival after the first step, with
equality in a tight model.

Over a countable alphabet survival to `n` is the total prefix probability of the strings of length
`n`, and a model is tight exactly when its string probabilities sum to one. Starting a tight model
after a prefix of positive probability gives a tight model, whose string law is the residual of the
string law by the prefix.

## Main definitions

* `AutoregressiveSequenceModel.IsTight`: the generated sequence almost surely ends.
* `AutoregressiveSequenceModel.survival`, `AutoregressiveSequenceModel.stopProb`: the probability
  of no end symbol in the first `n` steps, and of the first end symbol at step `n`.
* `AutoregressiveSequenceModel.eosHazard`: the conditional end probability.

## Main results

* `AutoregressiveSequenceModel.isTight_iff_isProbabilityMeasure`: a model is tight exactly when its
  string law is a probability measure.
* `AutoregressiveSequenceModel.isTight_iff_tsum_stringProb`: over a countable alphabet a model is
  tight exactly when its string probabilities sum to one.
* `AutoregressiveSequenceModel.isTight_iff`: a model is tight exactly when the conditional end
  probability reaches one or has a divergent sum.
* `AutoregressiveSequenceModel.isTight_of_le_next_none`: a lower bound of infinite sum on the end
  probability after every prefix of each length makes a model tight.
* `AutoregressiveSequenceModel.isTight_of_survival_after_le`: a bound below one on the probability
  of surviving the next `n` steps after every prefix makes a model tight.
* `AutoregressiveSequenceModel.IsTight.residual_stringMeasure`: in a tight model the residual of
  the string law by a prefix is the string law of the model after the prefix.
* `AutoregressiveSequenceModel.IsTight.stringMeasure_cylinder`: in a tight model the strings
  extending a prefix have total probability its prefix probability.
* `AutoregressiveSequenceModel.IsTight.lintegral_length`: in a tight model the expected length is
  the total survival after the first step.

## Implementation notes

* The source takes a finite alphabet. Tightness, survival and the expected length are defined from
  the generated sequence and hold for every measurable alphabet; the results about single prefixes
  and strings take a countable alphabet with measurable singletons.
* The criterion for a product of `1 - pₙ` to vanish is used with factors that may vanish, where
  the source takes `pₙ < 1`.
* The source counts steps from one, so its conditional end probability at step `t` is the one
  here at `t - 1`. Where survival is zero the conditional end probability is zero, since
  conditioning on a null event gives the zero measure; the characterization is unaffected, since
  survival first reaching zero forces a conditional end probability of one.

## References

* [du-etal-2023]
* [opedal-chodroff-cotterell-wilcox-2024]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped ENNReal

namespace AutoregressiveSequenceModel

variable {α : Type*} [MeasurableSpace α] (M : AutoregressiveSequenceModel α)

/-! ### Survival -/

/-- The probability that no end symbol appears in the first `n` steps. -/
noncomputable def survival (n : ℕ) : ℝ≥0∞ := M.trajMeasure (noEndBefore n)

/-- The probability that the first end symbol appears at step `n`. -/
noncomputable def stopProb (n : ℕ) : ℝ≥0∞ := M.trajMeasure (endsAt n)

@[simp] theorem survival_zero : M.survival 0 = 1 := by simp [survival]

theorem survival_antitone : Antitone M.survival := fun _ _ h ↦ measure_mono (noEndBefore_antitone h)

theorem survival_le_one (n : ℕ) : M.survival n ≤ 1 := prob_le_one

theorem survival_ne_top (n : ℕ) : M.survival n ≠ ∞ := measure_ne_top _ _

theorem survival_succ_add_stopProb (n : ℕ) :
    M.survival (n + 1) + M.stopProb n = M.survival n := by
  rw [survival, noEndBefore_succ]
  exact measure_sdiff_add_inter _ (measurableSet_apply_eq_none n)

theorem stopProb_le_survival (n : ℕ) : M.stopProb n ≤ M.survival n :=
  measure_mono Set.inter_subset_left

theorem survival_succ_eq_sub (n : ℕ) : M.survival (n + 1) = M.survival n - M.stopProb n :=
  ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (M.survival_ne_top n) (M.stopProb_le_survival n))
    (M.survival_succ_add_stopProb n)

/-- The first end symbol is at step `n` with probability at least `c` times survival to `n` when
every prefix of length `n` ends with probability at least `c`. -/
theorem mul_survival_le_stopProb {n : ℕ} {c : ℝ≥0∞}
    (hc : ∀ x : List α, x.length = n → c ≤ M.next x {none}) :
    c * M.survival n ≤ M.stopProb n := by
  rw [survival, stopProb, trajMeasure_endsAt, ← setLIntegral_const]
  exact setLIntegral_mono' (measurableSet_noEndBefore n) fun ω hω ↦ hc _ (length_symbolsBefore hω)

/-- The probability of a string is at most that of its length. -/
theorem stringProb_le_stopProb [MeasurableSingletonClass α] (x : List α) :
    M.stringProb x ≤ M.stopProb x.length := by
  rw [stopProb, ← stringMeasure_setOf_length_eq, ← stringMeasure_singleton]
  exact measure_mono (by simp)

/-! ### Tightness -/

/-- A model is tight when the sequence it generates almost surely contains an end symbol
([du-etal-2023], Definition 4.1). -/
def IsTight : Prop := M.trajMeasure (⋂ n, noEndBefore n) = 0

/-- The probability of never ending is the limit of survival. -/
theorem trajMeasure_iInter_noEndBefore :
    M.trajMeasure (⋂ n, noEndBefore n) = ⨅ n, M.survival n :=
  tendsto_nhds_unique
    (tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_noEndBefore n).nullMeasurableSet)
      noEndBefore_antitone ⟨0, measure_ne_top _ _⟩)
    (tendsto_atTop_iInf fun _ _ h ↦ measure_mono (noEndBefore_antitone h))

theorem isTight_iff_iInf_survival_eq_zero : M.IsTight ↔ ⨅ n, M.survival n = 0 := by
  rw [IsTight, trajMeasure_iInter_noEndBefore]

/-- The string law and the probability of never ending have total mass one. -/
theorem stringMeasure_univ_add_iInf_survival :
    M.stringMeasure Set.univ + ⨅ n, M.survival n = 1 := by
  rw [stringMeasure_univ, ← trajMeasure_iInter_noEndBefore, add_comm,
    prob_add_prob_compl (.iInter measurableSet_noEndBefore)]

/-- A model is tight exactly when the law of the string it generates is a probability measure. -/
theorem isTight_iff_isProbabilityMeasure : M.IsTight ↔ IsProbabilityMeasure M.stringMeasure := by
  rw [isProbabilityMeasure_iff, stringMeasure_univ,
    prob_compl_eq_one_iff (.iInter measurableSet_noEndBefore), IsTight]

theorem isTight_iff_tendsto_survival : M.IsTight ↔ Tendsto M.survival atTop (𝓝 0) := by
  have h := tendsto_atTop_iInf M.survival_antitone
  rw [isTight_iff_iInf_survival_eq_zero]
  exact ⟨fun h0 ↦ h0 ▸ h, tendsto_nhds_unique h⟩

/-- A model whose strings all end within `n` symbols is tight. -/
theorem isTight_of_survival_eq_zero {n : ℕ} (h : M.survival n = 0) : M.IsTight :=
  M.isTight_iff_tendsto_survival.2 (tendsto_atTop_of_eventually_const (i₀ := n) fun _ hm ↦
    nonpos_iff_eq_zero.1 (h ▸ M.survival_antitone hm))

/-! ### The conditional end probability -/

/-- The probability that the generated sequence ends at step `n` given no end symbol before it
([du-etal-2023], the conditional end probability at step `n + 1`). -/
noncomputable def eosHazard (n : ℕ) : ℝ≥0∞ := M.trajMeasure[{ω | ω n = none} | noEndBefore n]

/-- The conditional end probability is the probability of a string of length `n` over survival
to `n`. -/
theorem eosHazard_eq_div (n : ℕ) : M.eosHazard n = M.stopProb n / M.survival n := by
  rw [eosHazard, cond_apply (measurableSet_noEndBefore n), div_eq_mul_inv, mul_comm]
  rfl

theorem eosHazard_le_one (n : ℕ) : M.eosHazard n ≤ 1 := prob_le_one

theorem survival_succ (n : ℕ) : M.survival (n + 1) = M.survival n * (1 - M.eosHazard n) := by
  rw [survival_succ_eq_sub, eosHazard_eq_div, ENNReal.mul_sub fun _ _ ↦ M.survival_ne_top n,
    mul_one,
    ENNReal.mul_div_cancel' (fun h ↦ nonpos_iff_eq_zero.1 (h ▸ M.stopProb_le_survival n))
      fun h ↦ absurd h (M.survival_ne_top n)]

theorem survival_eq_prod (n : ℕ) : M.survival n = ∏ k ∈ range n, (1 - M.eosHazard k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [survival_succ, ih, prod_range_succ]

/-- The probability of never ending is the product of one minus the conditional end
probabilities. -/
theorem iInf_survival_eq_tprod : ⨅ n, M.survival n = ∏' n, (1 - M.eosHazard n) :=
  tendsto_nhds_unique (tendsto_atTop_iInf M.survival_antitone) <| by
    simpa only [← survival_eq_prod] using (ENNReal.multipliable_of_le_one
      fun n ↦ tsub_le_self (a := 1) (b := M.eosHazard n)).hasProd.tendsto_prod_nat

/-- A model is tight exactly when the conditional end probability reaches one or has a divergent
sum ([du-etal-2023], Theorem 4.7). -/
theorem isTight_iff : M.IsTight ↔ (∃ n, M.eosHazard n = 1) ∨ ∑' n, M.eosHazard n = ∞ := by
  rw [isTight_iff_iInf_survival_eq_zero, iInf_survival_eq_tprod,
    ENNReal.tprod_one_sub_eq_zero_iff]
  simp_rw [(M.eosHazard_le_one _).ge_iff_eq]

/-- An end probability of at least `c n` after every prefix of length `n` bounds survival by the
product of the `1 - c n`. -/
theorem survival_le_prod {c : ℕ → ℝ≥0∞} (hc : ∀ x : List α, c x.length ≤ M.next x {none})
    (n : ℕ) : M.survival n ≤ ∏ k ∈ range n, (1 - c k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstop := M.mul_survival_le_stopProb (n := n) fun x hx ↦ hx ▸ hc x
    rw [prod_range_succ, survival_succ_eq_sub]
    calc M.survival n - M.stopProb n ≤ M.survival n - c n * M.survival n :=
          tsub_le_tsub_left hstop _
      _ = M.survival n * (1 - c n) := by
        rw [ENNReal.mul_sub fun _ _ ↦ M.survival_ne_top n, mul_one, mul_comm]
      _ ≤ _ := by gcongr

/-- A model whose end probability after every prefix of length `n` is at least `c n`, with the
`c n` of infinite sum, is tight ([du-etal-2023], Proposition 4.3). -/
theorem isTight_of_le_next_none {c : ℕ → ℝ≥0∞}
    (hc : ∀ x : List α, c x.length ≤ M.next x {none}) (h : ∑' n, c n = ∞) : M.IsTight :=
  M.isTight_iff_tendsto_survival.2 <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (ENNReal.hasProd_one_sub_zero_iff.2 (.inr h)).tendsto_prod_nat
    (fun _ ↦ zero_le) (M.survival_le_prod hc)

/-- When the end probability after a prefix depends only on its length, survival is the product
of one minus it. -/
theorem survival_eq_prod_of_next_none_eq {e : ℕ → ℝ≥0∞}
    (he : ∀ x : List α, M.next x {none} = e x.length) (n : ℕ) :
    M.survival n = ∏ k ∈ range n, (1 - e k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstop : M.stopProb n = e n * M.survival n := by
      rw [survival, stopProb, trajMeasure_endsAt, ← setLIntegral_const]
      exact setLIntegral_congr_fun (measurableSet_noEndBefore n) fun ω hω ↦ by
        simp only [he, length_symbolsBefore hω]
    rw [prod_range_succ, ← ih, survival_succ_eq_sub, hstop,
      ENNReal.mul_sub fun _ _ ↦ M.survival_ne_top n, mul_one, mul_comm]

/-- When the end probability after a prefix depends only on its length, the model is tight exactly
when that probability reaches one or has a divergent sum. -/
theorem isTight_iff_of_next_none_eq {e : ℕ → ℝ≥0∞}
    (he : ∀ x : List α, M.next x {none} = e x.length) (he1 : ∀ n, e n ≤ 1) :
    M.IsTight ↔ (∃ n, e n = 1) ∨ ∑' n, e n = ∞ := by
  rw [isTight_iff_tendsto_survival, funext (M.survival_eq_prod_of_next_none_eq he),
    ← (ENNReal.multipliable_of_le_one fun _ ↦ tsub_le_self).hasProd_iff_tendsto_nat,
    ENNReal.hasProd_one_sub_zero_iff]
  simp_rw [(he1 _).ge_iff_eq]

/-- An end probability of at least `c` after every prefix makes survival decay geometrically. -/
theorem survival_le_pow {c : ℝ≥0∞} (hc : ∀ x : List α, c ≤ M.next x {none}) (n : ℕ) :
    M.survival n ≤ (1 - c) ^ n := by
  simpa using M.survival_le_prod (c := fun _ ↦ c) hc n

/-! ### Expected length

A string of length `n` is generated in `n + 1` steps, the last of them the end symbol. The number
of steps exceeds `n` when the first `n` contain no end symbol, so its expectation is at most the
total survival, with equality in a tight model. -/

/-- Survival to `n` is at least the probability of a string of length at least `n`. -/
theorem stringMeasure_setOf_le_length_le (n : ℕ) :
    M.stringMeasure {y | n ≤ y.length} ≤ M.survival n :=
  (M.stringMeasure_setOf_le_length n).trans_le (measure_mono Set.sdiff_subset)

/-- The expected number of steps is at most the total survival. -/
theorem lintegral_length_add_one_le :
    ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure ≤ ∑' n, M.survival n := by
  rw [Measure.lintegral_length_add_one]
  exact tsum_le_tsum M.stringMeasure_setOf_le_length_le

/-- An end probability of at least `c` after every prefix bounds the expected number of steps by
`c⁻¹`. -/
theorem lintegral_length_add_one_le_inv {c : ℝ≥0∞} (hc : ∀ x : List α, c ≤ M.next x {none}) :
    ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure ≤ c⁻¹ :=
  calc ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure
      ≤ ∑' n, M.survival n := M.lintegral_length_add_one_le
    _ ≤ ∑' n, (1 - c) ^ n := tsum_le_tsum fun n ↦ M.survival_le_pow hc n
    _ = c⁻¹ := by
        rw [ENNReal.tsum_geometric,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top ((hc []).trans prob_le_one)]

namespace IsTight

variable {M}

/-- In a tight model survival to `n` is the probability of a string of length at least `n`. -/
theorem stringMeasure_setOf_le_length (hM : M.IsTight) (n : ℕ) :
    M.stringMeasure {y | n ≤ y.length} = M.survival n :=
  (M.stringMeasure_setOf_le_length n).trans (measure_sdiff_null hM)

/-- In a tight model the expected number of steps is the total survival. -/
theorem lintegral_length_add_one (hM : M.IsTight) :
    ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure = ∑' n, M.survival n := by
  rw [Measure.lintegral_length_add_one]
  exact tsum_congr hM.stringMeasure_setOf_le_length

/-- In a tight model the expected length is the total survival after the first step. -/
theorem lintegral_length (hM : M.IsTight) :
    ∫⁻ x, (x.length : ℝ≥0∞) ∂M.stringMeasure = ∑' n, M.survival (n + 1) := by
  have := M.isTight_iff_isProbabilityMeasure.1 hM
  have h := hM.lintegral_length_add_one
  rw [tsum_eq_zero_add' CompleteLattice.summable, survival_zero,
    lintegral_add_right _ measurable_const, lintegral_one, measure_univ, add_comm] at h
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h

end IsTight

/-! ### Countable alphabets -/

variable [MeasurableSingletonClass α] [Countable α]

/-- Survival to `n` is the total prefix probability of the strings of length `n`. -/
theorem survival_eq_tsum (n : ℕ) :
    M.survival n = ∑' x : {x : List α // x.length = n}, M.prefixProb x :=
  M.trajMeasure_noEndBefore n

/-- A model is tight exactly when its string probabilities sum to one. -/
theorem isTight_iff_tsum_stringProb : M.IsTight ↔ ∑' x, M.stringProb x = 1 := by
  rw [isTight_iff_isProbabilityMeasure, isProbabilityMeasure_iff, tsum_stringProb]

theorem isTight_ofMeasure (μ : Measure (List α)) [IsProbabilityMeasure μ] :
    (ofMeasure μ).IsTight := by
  rw [isTight_iff_isProbabilityMeasure, stringMeasure_ofMeasure]
  infer_instance

theorem tsum_prefixProb : ∑' x, M.prefixProb x = ∑' n, M.survival n := by
  simp_rw [survival_eq_tsum]
  rw [← (Equiv.sigmaFiberEquiv List.length).tsum_eq, tsum_sigma']
  rfl

/-- A model whose prefix probabilities have a finite sum is tight. -/
theorem isTight_of_tsum_prefixProb_ne_top (h : ∑' x, M.prefixProb x ≠ ∞) : M.IsTight :=
  M.isTight_iff_tendsto_survival.2
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top (M.tsum_prefixProb ▸ h))

/-- Strings of length `m + n` are the strings of length `m` followed by a string of length `n`. -/
private def appendEquiv (m n : ℕ) :
    {x : List α // x.length = m} × {z : List α // z.length = n} ≃
      {y : List α // y.length = m + n} where
  toFun p := ⟨p.1.1 ++ p.2.1, by simp [p.1.2, p.2.2]⟩
  invFun y := (⟨y.1.take m, by simp [y.2]⟩, ⟨y.1.drop m, by simp [y.2]⟩)
  left_inv := fun ⟨⟨x, hx⟩, z⟩ ↦ by subst hx; simp
  right_inv y := Subtype.ext (List.take_append_drop m _)

/-- Surviving `m + n` steps is generating some `x` of length `m` and surviving `n` steps after
it. -/
theorem survival_add (m n : ℕ) : M.survival (m + n) =
    ∑' x : {x : List α // x.length = m}, M.prefixProb x * (M.after x).survival n := by
  simp_rw [survival_eq_tsum]
  rw [← (appendEquiv m n).tsum_eq, tsum_prod']
  simp only [appendEquiv, Equiv.coe_fn_mk, prefixProb_append, ENNReal.tsum_mul_left]

theorem prefixProb_mul_survival_after_le (x : List α) (n : ℕ) :
    M.prefixProb x * (M.after x).survival n ≤ M.survival (x.length + n) :=
  (le_tsum (fun y : {y : List α // y.length = x.length} ↦ M.prefixProb y * (M.after y).survival n)
    ⟨x, rfl⟩).trans_eq
    (M.survival_add x.length n).symm

/-- A model that, after every prefix of positive probability, survives the next `n` steps with
probability at most some `r < 1` is tight. -/
theorem isTight_of_survival_after_le {n : ℕ} {r : ℝ≥0∞} (hr : r < 1)
    (h : ∀ x, M.prefixProb x ≠ 0 → (M.after x).survival n ≤ r) : M.IsTight := by
  have hpow (k : ℕ) : M.survival (k * n) ≤ r ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [add_one_mul, survival_add, pow_succ]
      refine (tsum_le_tsum fun x ↦ ?_).trans (ENNReal.tsum_mul_right.trans_le
        (mul_le_mul_left (M.survival_eq_tsum _ ▸ ih) r))
      rcases eq_or_ne (M.prefixProb x) 0 with hx | hx
      · simp [hx]
      · gcongr
        exact h x hx
  rw [isTight_iff_iInf_survival_eq_zero, ← nonpos_iff_eq_zero]
  exact ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr) fun k ↦
    (iInf_le _ _).trans (hpow k)

/-- The model after a prefix of positive probability inherits tightness. -/
theorem IsTight.after {M : AutoregressiveSequenceModel α} (hM : M.IsTight) {x : List α}
    (hx : M.prefixProb x ≠ 0) : (M.after x).IsTight := by
  rw [isTight_iff_tendsto_survival] at hM ⊢
  have hlim : Tendsto (fun n ↦ M.survival (x.length + n) / M.prefixProb x) atTop (𝓝 0) := by
    simpa [add_comm] using
      ENNReal.Tendsto.div_const ((tendsto_add_atTop_iff_nat x.length).2 hM) (.inr hx)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun n ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (.inl hx) (.inl (M.prefixProb_ne_top x)), mul_comm]
  exact M.prefixProb_mul_survival_after_le x n

/-- In a tight model the strings extending `x` have total probability its prefix probability. -/
theorem IsTight.stringMeasure_cylinder {M : AutoregressiveSequenceModel α} (hM : M.IsTight)
    (x : List α) : M.stringMeasure x.cylinder = M.prefixProb x := by
  rw [M.stringMeasure_cylinder]
  rcases eq_or_ne (M.prefixProb x) 0 with hx | hx
  · rw [hx, zero_mul]
  · have := (isTight_iff_isProbabilityMeasure _).1 (hM.after hx)
    rw [measure_univ, mul_one]

/-- In a tight model the prefix probabilities sum to the expected length plus one, the
normalizing constant of the prefix distribution ([opedal-chodroff-cotterell-wilcox-2024],
Proposition 1). -/
theorem IsTight.tsum_prefixProb {M : AutoregressiveSequenceModel α} (hM : M.IsTight) :
    ∑' x, M.prefixProb x = ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure :=
  M.tsum_prefixProb.trans hM.lintegral_length_add_one.symm

/-- A tight model's conditional after a prefix of positive probability is the next-symbol law of
its string law. -/
theorem IsTight.next_ofMeasure_stringMeasure {M : AutoregressiveSequenceModel α} (hM : M.IsTight)
    {x : List α} (hx : M.prefixProb x ≠ 0) : (ofMeasure M.stringMeasure).next x = M.next x := by
  have := M.isTight_iff_isProbabilityMeasure.1 hM
  refine Measure.ext_of_singleton fun o ↦ ?_
  cases o with
  | some a =>
    rw [next_ofMeasure_apply_some,
      cond_apply_of_subset .of_discrete (x.cylinder_append_subset [a]),
      hM.stringMeasure_cylinder, hM.stringMeasure_cylinder, prefixProb_concat,
      mul_comm (M.prefixProb x), ENNReal.mul_div_cancel_right hx (M.prefixProb_ne_top x)]
  | none =>
    rw [next_ofMeasure_apply_none _ (by rwa [hM.stringMeasure_cylinder]),
      cond_apply_of_subset .of_discrete x.singleton_subset_cylinder, stringMeasure_singleton,
      hM.stringMeasure_cylinder, stringProb, mul_comm (M.prefixProb x),
      ENNReal.mul_div_cancel_right hx (M.prefixProb_ne_top x)]

/-- In a tight model the residual of the string law by a prefix of positive probability is the
string law of the model after the prefix. -/
theorem IsTight.residual_stringMeasure {M : AutoregressiveSequenceModel α} (hM : M.IsTight)
    {x : List α} (hx : M.prefixProb x ≠ 0) :
    M.stringMeasure.residual x = (M.after x).stringMeasure := by
  have := (M.after x).isTight_iff_isProbabilityMeasure.1 (hM.after hx)
  rw [Measure.residual, comap_append_left_stringMeasure, cond_smul hx (M.prefixProb_ne_top x),
    cond_univ]

end AutoregressiveSequenceModel
