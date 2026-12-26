/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Processing.LanguageModel.OfMeasure

/-!
# Tight autoregressive sequence models

A model is tight when it generates a finite string with probability one: when its chain on prefixes
almost surely stops, so that the probability of generating `n` symbols tends to zero. The mass of
the string law and the probability of never stopping sum to one, so a model is tight exactly when
its string law is a probability measure. The hazard of the chain at `n` is the conditional
probability of an end symbol after `n` symbols, and a model is tight exactly when that probability
reaches one or has a divergent sum.

A string of length `n` is generated in `n + 1` steps, the last of them the end symbol. The expected
number of steps is at most the total mass of the potential of the chain, with equality in a tight
model. Over a countable alphabet that mass is the sum of the prefix probabilities, the normalizing
constant of the distribution on prefixes proportional to their prefix probabilities.

Starting a tight model after a prefix of positive probability gives a tight model. Over a countable
alphabet its string law is the residual of the string law by the prefix.

## Main definitions

* `AutoregressiveSequenceModel.IsTight`: the chain on prefixes almost surely stops.

## Main results

* `AutoregressiveSequenceModel.isTight_iff_isProbabilityMeasure`: a model is tight exactly when its
  string law is a probability measure.
* `AutoregressiveSequenceModel.isTight_iff_tsum_stringProb`: over a countable alphabet a model is
  tight exactly when its string probabilities sum to one.
* `AutoregressiveSequenceModel.isTight_iff`: a model is tight exactly when the conditional end
  probability reaches one or has a divergent sum.
* `AutoregressiveSequenceModel.isTight_of_le_next_none`: a lower bound of infinite sum on the end
  probability after every prefix of each length makes a model tight.
* `AutoregressiveSequenceModel.IsTight.lintegral_length_add_one`: in a tight model the expected
  number of steps is the total mass of the potential of the chain.
* `AutoregressiveSequenceModel.IsTight.after`: the model after a prefix of positive probability
  inherits tightness.
* `AutoregressiveSequenceModel.IsTight.residual_stringMeasure`: in a tight model the residual of
  the string law by a prefix is the string law of the model after the prefix.
* `AutoregressiveSequenceModel.IsTight.stringMeasure_cylinder`: in a tight model the strings
  extending a prefix have total probability its prefix probability.

## Implementation notes

* The source defines tightness by the infinite sequence of symbols and end symbols that a model
  generates. The definition here uses the chain on prefixes, which carries no information about
  what follows an end symbol.
* The source takes a finite alphabet. Tightness and the expected length are treated here for every
  measurable alphabet; the results about single strings take measurable singletons, and those that
  sum over strings a countable alphabet.
* The criterion for a product of `1 - pₙ` to vanish is used with factors that may vanish, where
  the source takes `pₙ < 1`.
* The source counts steps from one, so its conditional end probability at step `t` is the hazard
  at `t - 1`. Where survival is zero the hazard is zero; the characterization is unaffected, since
  survival first reaching zero forces a hazard of one.

## References

* [du-etal-2023]
* [opedal-chodroff-cotterell-wilcox-2024]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped ENNReal

namespace AutoregressiveSequenceModel

variable {α : Type*} [MeasurableSpace α] (M : AutoregressiveSequenceModel α)

/-! ### Tightness -/

/-- A model is tight when the string it generates is almost surely finite
([du-etal-2023], Definition 4.1). -/
def IsTight : Prop := ⨅ n, M.step.survival n [] = 0

/-- A model is tight exactly when the law of the string it generates is a probability measure. -/
theorem isTight_iff_isProbabilityMeasure : M.IsTight ↔ IsProbabilityMeasure M.stringMeasure := by
  rw [isProbabilityMeasure_iff, stringMeasure, Kernel.stoppedLaw_univ_eq_one_iff, IsTight]

/-- A model whose strings all end within `n` symbols is tight. -/
theorem isTight_of_survival_eq_zero {n : ℕ} (h : M.step.survival n [] = 0) : M.IsTight :=
  nonpos_iff_eq_zero.1 ((iInf_le _ n).trans_eq h)

/-- A model is tight exactly when the conditional end probability reaches one or has a divergent
sum ([du-etal-2023], Theorem 4.7). -/
theorem isTight_iff :
    M.IsTight ↔ (∃ n, M.step.hazard n [] = 1) ∨ ∑' n, M.step.hazard n [] = ∞ :=
  M.step.iInf_survival_eq_zero_iff_hazard

/-- An end probability of at least `c n` after every prefix of length `n` bounds survival by the
product of the `1 - c n`. -/
theorem survival_le_prod {c : ℕ → ℝ≥0∞} (hc : ∀ x : List α, c x.length ≤ M.next x {none})
    (n : ℕ) : M.step.survival n [] ≤ ∏ k ∈ range n, (1 - c k) := by
  refine Kernel.survival_le_prod (fun k ↦ ?_) n
  filter_upwards [M.ae_length_eq k []] with x hx
  rw [step_univ]
  exact tsub_le_tsub_left (by simpa [hx] using hc x) 1

/-- A model whose end probability after every prefix of length `n` is at least `c n`, with the
`c n` of infinite sum, is tight ([du-etal-2023], Proposition 4.3). -/
theorem isTight_of_le_next_none {c : ℕ → ℝ≥0∞}
    (hc : ∀ x : List α, c x.length ≤ M.next x {none}) (h : ∑' n, c n = ∞) : M.IsTight :=
  nonpos_iff_eq_zero.1 <| ge_of_tendsto'
    (ENNReal.hasProd_one_sub_zero_iff.2 (.inr h)).tendsto_prod_nat
    fun n ↦ (iInf_le _ n).trans (M.survival_le_prod hc n)

/-- When the end probability after a prefix depends only on its length, survival is the product
of one minus it. -/
theorem survival_eq_prod_of_next_none_eq {e : ℕ → ℝ≥0∞}
    (he : ∀ x : List α, M.next x {none} = e x.length) (n : ℕ) :
    M.step.survival n [] = ∏ k ∈ range n, (1 - e k) := by
  refine Kernel.survival_eq_prod (fun k ↦ ?_) n
  filter_upwards [M.ae_length_eq k []] with x hx
  rw [step_univ, he, hx, List.length_nil, zero_add]

/-- When the end probability after a prefix depends only on its length, the model is tight exactly
when that probability reaches one or has a divergent sum. -/
theorem isTight_iff_of_next_none_eq {e : ℕ → ℝ≥0∞}
    (he : ∀ x : List α, M.next x {none} = e x.length) (he1 : ∀ n, e n ≤ 1) :
    M.IsTight ↔ (∃ n, e n = 1) ∨ ∑' n, e n = ∞ := by
  have h : ⨅ n, M.step.survival n [] = ∏' n, (1 - e n) :=
    tendsto_nhds_unique (M.step.tendsto_survival []) <| by
      simpa only [← M.survival_eq_prod_of_next_none_eq he] using (ENNReal.multipliable_of_le_one
        fun n ↦ tsub_le_self (a := 1) (b := e n)).hasProd.tendsto_prod_nat
  rw [IsTight, h, ENNReal.tprod_one_sub_eq_zero_iff]
  simp_rw [(he1 _).ge_iff_eq]

/-! ### Expected length -/

/-- The strings of length at least `n` and the event of never ending are together the event of
generating `n` symbols. -/
theorem stringMeasure_setOf_le_length_add (n : ℕ) :
    M.stringMeasure {y | n ≤ y.length} + ⨅ m, M.step.survival m [] = M.step.survival n [] := by
  have h : MeasurableSet {y : List α | n ≤ y.length} :=
    measurable_length (measurableSet_Ici (a := n))
  have hlt (m : ℕ) (hm : m < n) :
      ∫⁻ x in {y | n ≤ y.length}, M.next x {none} ∂(M.step ^ m) [] = 0 := by
    have h0 : ((M.step ^ m) []) {y | n ≤ y.length} = 0 := by
      refine measure_mono_null (fun x (hx : n ≤ x.length) ↦ ?_) (M.ae_length_eq m [])
      simpa using (hm.trans_le hx).ne'
    exact setLIntegral_measure_zero _ _ h0
  have hge (m : ℕ) : ∫⁻ x in {y | n ≤ y.length}, M.next x {none} ∂(M.step ^ (m + n)) [] =
      M.step.survival (m + n) [] - M.step.survival (m + 1 + n) [] := by
    have hae : ∀ᵐ x ∂(M.step ^ (m + n)) [], x ∈ {y : List α | n ≤ y.length} := by
      filter_upwards [M.ae_length_eq (m + n) []] with x hx
      simp [hx]
    rw [Measure.restrict_eq_self_of_ae_mem hae, add_right_comm,
      ← Kernel.lintegral_one_sub_apply_univ]
    simp_rw [one_sub_step_univ]
  have hanti := M.step.survival_antitone []
  have key := ENNReal.tsum_sub_succ_add_iInf (f := fun m ↦ M.step.survival (m + n) [])
    fun _ _ hab ↦ hanti (Nat.add_le_add_right hab n)
  rw [hanti.iInf_nat_add n] at key
  rw [stringMeasure_apply _ h,
    ← Summable.sum_add_tsum_nat_add' (k := n) CompleteLattice.summable,
    sum_eq_zero fun m hm ↦ hlt m (mem_range.1 hm), zero_add, tsum_congr hge, key, zero_add]

/-- The expected number of steps is at most the total mass of the potential. -/
theorem lintegral_length_add_one_le :
    ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure ≤ M.step.potential [] Set.univ := by
  rw [Measure.lintegral_length_add_one, Kernel.potential_univ]
  exact tsum_le_tsum fun n ↦ le_self_add.trans_eq (M.stringMeasure_setOf_le_length_add n)

/-- An end probability of at least `c` after every prefix bounds the expected number of steps by
`c⁻¹`. -/
theorem lintegral_length_add_one_le_inv {c : ℝ≥0∞} (hc : ∀ x : List α, c ≤ M.next x {none}) :
    ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure ≤ c⁻¹ :=
  calc ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure
      ≤ ∑' n, M.step.survival n [] :=
        M.lintegral_length_add_one_le.trans_eq (Kernel.potential_univ _ _)
    _ ≤ ∑' n, (1 - c) ^ n := tsum_le_tsum fun n ↦ by
        simpa using M.survival_le_prod (c := fun _ ↦ c) hc n
    _ = c⁻¹ := by
        rw [ENNReal.tsum_geometric,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top ((hc []).trans prob_le_one)]

namespace IsTight

variable {M}

/-- In a tight model survival to `n` is the probability of a string of length at least `n`. -/
theorem stringMeasure_setOf_le_length (hM : M.IsTight) (n : ℕ) :
    M.stringMeasure {y | n ≤ y.length} = M.step.survival n [] := by
  rw [← stringMeasure_setOf_le_length_add, hM, add_zero]

/-- In a tight model the expected number of steps is the total mass of the potential. -/
theorem lintegral_length_add_one (hM : M.IsTight) :
    ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure = M.step.potential [] Set.univ := by
  rw [Measure.lintegral_length_add_one, Kernel.potential_univ]
  exact tsum_congr hM.stringMeasure_setOf_le_length

/-- In a tight model the expected length is the total survival after the first step. -/
theorem lintegral_length (hM : M.IsTight) :
    ∫⁻ x, (x.length : ℝ≥0∞) ∂M.stringMeasure = ∑' n, M.step.survival (n + 1) [] := by
  have := M.isTight_iff_isProbabilityMeasure.1 hM
  have h := hM.lintegral_length_add_one
  rw [Kernel.potential_univ, tsum_eq_zero_add' CompleteLattice.summable, Kernel.survival_zero,
    lintegral_add_right _ measurable_const, lintegral_one, measure_univ, add_comm] at h
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h

/-- The model after a prefix of positive probability inherits tightness. -/
theorem after [MeasurableSingletonClass α] (hM : M.IsTight) {x : List α}
    (hx : M.prefixProb x ≠ 0) : (M.after x).IsTight := by
  simp_rw [IsTight, survival_step_after, List.append_nil]
  by_contra h
  refine hx ?_
  rw [prefixProb, ← pow_step_apply_singleton, List.nil_append]
  exact measure_mono_null (Set.singleton_subset_iff.2 h)
    (Kernel.ae_iInf_survival_eq_zero hM x.length)

end IsTight

/-! ### Countable alphabets -/

variable [MeasurableSingletonClass α] [Countable α]

/-- Survival to `n` is the total prefix probability of the strings of length `n`. -/
theorem survival_eq_tsum (n : ℕ) :
    M.step.survival n [] = ∑' x : {x : List α // x.length = n}, M.prefixProb x := by
  have h : MeasurableSet {x : List α | x.length = n} := .of_discrete
  have hae : ∀ᵐ x ∂(M.step ^ n) [], x ∈ {x : List α | x.length = n} := by
    simpa using M.ae_length_eq n []
  have hs : M.step.survival n [] = (M.step ^ n) [] {x | x.length = n} :=
    (measure_eq_measure_of_null_sdiff (Set.subset_univ _)
      (measure_mono_null (fun x hx ↦ hx.2) hae)).symm
  rw [hs, ← Measure.tsum_indicator_apply_singleton _ _ h, ← _root_.tsum_subtype]
  exact tsum_congr fun ⟨x, hx⟩ ↦ by
    rw [prefixProb, ← pow_step_apply_singleton, List.nil_append, show x.length = n from hx]

/-- A model is tight exactly when its string probabilities sum to one. -/
theorem isTight_iff_tsum_stringProb : M.IsTight ↔ ∑' x, M.stringProb x = 1 := by
  rw [isTight_iff_isProbabilityMeasure, isProbabilityMeasure_iff, tsum_stringProb]

theorem isTight_ofMeasure (μ : Measure (List α)) [IsProbabilityMeasure μ] :
    (ofMeasure μ).IsTight := by
  rw [isTight_iff_isProbabilityMeasure, stringMeasure_ofMeasure]
  infer_instance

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
    ∑' x, M.prefixProb x = ∫⁻ x, (x.length : ℝ≥0∞) + 1 ∂M.stringMeasure := by
  simp [hM.lintegral_length_add_one, ← lintegral_one, lintegral_countable']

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
