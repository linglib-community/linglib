/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.Basic
public import Linglib.Core.InformationTheory.Entropy.UncertaintyCoeff
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Binary entropy

The entropy of a two-point law of parameter `p` is the binary entropy function `binEntropy p`, which
is `0` at `0` and `1` and has its maximum `log 2` at `1 / 2`. An event is a two-point law, so its
entropy is the binary entropy of its probability.

The *uncertainty coefficient* of an event given a larger event is the share of its entropy that the
larger event removes. It decreases as the larger event grows.

## Main results

* `Real.mul_binEntropy_div_add_le`: the entropy that is lost by merging two masses is superadditive.
* `InformationTheory.entropy_mem`: the entropy of an event.
* `InformationTheory.condEntropy_mem_mem`: the entropy of an event given another.
* `InformationTheory.uncertaintyCoeff_mem_mem_of_subset`: the uncertainty coefficient of an event
  given a larger event.
* `InformationTheory.uncertaintyCoeff_mem_mem_lt_of_subset`: its strict monotonicity.

## References

* [cover-thomas-2006]
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval

namespace Real

theorem mul_binEntropy_div {p u : ℝ} (hp : 0 < p) (hu : p ≤ u) :
    u * binEntropy (p / u) = negMulLog p + negMulLog (u - p) - negMulLog u := by
  have hu0 : u ≠ 0 := (hp.trans_le hu).ne'
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - p / u = (u - p) / u by field_simp]
  rcases hu.eq_or_lt with rfl | hlt
  · simp [negMulLog, hu0]
  · simp only [negMulLog, log_div hp.ne' hu0, log_div (sub_pos.2 hlt).ne' hu0]
    field_simp
    ring

/-- For `0 < p`, the function `u ↦ u * binEntropy (p / u)` is strictly increasing on `[p, ∞)`. -/
theorem strictMonoOn_mul_binEntropy_div {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun u ↦ u * binEntropy (p / u)) (Set.Ici p) := by
  have key : StrictMonoOn (fun u ↦ negMulLog p + negMulLog (u - p) - negMulLog u) (Set.Ici p) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici p) (by fun_prop) fun u hu ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have h0 : u ≠ 0 := (hp.trans hu).ne'
    have h1 : u - p ≠ 0 := (sub_pos.2 hu).ne'
    have hd : HasDerivAt (fun u ↦ negMulLog p + negMulLog (u - p) - negMulLog u)
        ((-log (u - p) - 1) - (-log u - 1)) u := by
      convert (((hasDerivAt_negMulLog h1).comp u ((hasDerivAt_id u).sub_const p)).const_add
        (negMulLog p)).sub (hasDerivAt_negMulLog h0) using 1
      · rfl
      · ring
    rw [hd.deriv]
    linarith [log_lt_log (sub_pos.2 hu) (sub_lt_self u hp)]
  exact fun a ha b hb hab ↦ by
    simpa only [mul_binEntropy_div hp ha, mul_binEntropy_div hp hb] using key ha hb hab

section Superadditive

variable {p q u v : ℝ}

private theorem add_div_add_eq_smul_add_smul (hu : 0 < u) (hv : 0 < v) :
    (p + q) / (u + v) = (u / (u + v)) • (p / u) + (v / (u + v)) • (q / v) := by
  simp only [smul_eq_mul]
  field_simp

private theorem add_mul_smul_add_smul (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    (u + v) * ((u / (u + v)) • a + (v / (u + v)) • b) = u * a + v * b := by
  simp only [smul_eq_mul]
  field_simp

/-- The function `(p, u) ↦ u * binEntropy (p / u)` is superadditive. -/
theorem mul_binEntropy_div_add_le (hu : 0 < u) (hv : 0 < v) (hp : p ∈ Set.Icc 0 u)
    (hq : q ∈ Set.Icc 0 v) :
    u * binEntropy (p / u) + v * binEntropy (q / v) ≤ (u + v) * binEntropy ((p + q) / (u + v)) := by
  rw [add_div_add_eq_smul_add_smul hu hv, ← add_mul_smul_add_smul hu hv]
  exact mul_le_mul_of_nonneg_left (strictConcave_binEntropy.concaveOn.2
    ⟨div_nonneg hp.1 hu.le, div_le_one_of_le₀ hp.2 hu.le⟩
    ⟨div_nonneg hq.1 hv.le, div_le_one_of_le₀ hq.2 hv.le⟩ (by positivity) (by positivity)
    (by field_simp)) (by positivity)

theorem mul_binEntropy_div_add_lt (hu : 0 < u) (hv : 0 < v) (hp : p ∈ Set.Icc 0 u)
    (hq : q ∈ Set.Icc 0 v) (hne : p / u ≠ q / v) :
    u * binEntropy (p / u) + v * binEntropy (q / v) < (u + v) * binEntropy ((p + q) / (u + v)) := by
  rw [add_div_add_eq_smul_add_smul hu hv, ← add_mul_smul_add_smul hu hv]
  exact mul_lt_mul_of_pos_left (strictConcave_binEntropy.2
    ⟨div_nonneg hp.1 hu.le, div_le_one_of_le₀ hp.2 hu.le⟩
    ⟨div_nonneg hq.1 hv.le, div_le_one_of_le₀ hq.2 hv.le⟩ hne (by positivity) (by positivity)
    (by field_simp)) (by positivity)

end Superadditive

end Real

namespace InformationTheory

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- A Bernoulli measure on two distinct points has the binary entropy of its parameter. -/
theorem measureEntropy_bernoulliMeasure {x y : S} (h : x ≠ y) (p : I) :
    Hm[Ber(x, y, p)] = binEntropy p := by
  classical
  rw [measureEntropy_eq_sum_finset (A := {x, y})
      (bernoulliMeasure_apply_of_notMem_of_notMem p (Finset.measurableSet _).compl (by simp)
        (by simp)),
    Finset.sum_pair h, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [h, h.symm]

section event

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s t : Set Ω}

/-- The entropy of an event is the binary entropy of its probability. -/
theorem entropy_mem [IsZeroOrProbabilityMeasure μ] (hs : MeasurableSet s) :
    H[(· ∈ s) ; μ] = binEntropy (μ.real s) := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | h
  · simp
  rw [entropy_eq_sum (measurable_mem.2 hs) μ, Fintype.sum_Prop, Set.preimage_singleton_true,
    Set.preimage_singleton_false, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← probReal_compl_eq_one_sub hs]
  rfl

/-- The entropy of one event given another averages, over the two cases of the second, the binary
entropy of the conditional probability of the first. -/
theorem condEntropy_mem_mem [IsFiniteMeasure μ] (hs : MeasurableSet s) (ht : MeasurableSet t) :
    H[(· ∈ s) | (· ∈ t) ; μ] = μ.real t * binEntropy (μ.real (t ∩ s) / μ.real t) +
      μ.real tᶜ * binEntropy (μ.real (tᶜ ∩ s) / μ.real tᶜ) := by
  rw [condEntropy_eq_sum _ (measurable_mem.2 ht) μ, Fintype.sum_Prop, Set.preimage_singleton_true,
    Set.preimage_singleton_false, entropy_mem hs, entropy_mem hs]
  change μ.real t * binEntropy (μ[|t].real s) + μ.real tᶜ * binEntropy (μ[|tᶜ].real s) = _
  rw [cond_real_apply _ ht, cond_real_apply _ ht.compl]

/-- An event inside another has, given the larger one, the binary entropy of the ratio of their
probabilities, weighted by the probability of the larger. -/
theorem condEntropy_mem_mem_of_subset [IsFiniteMeasure μ] (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : s ⊆ t) :
    H[(· ∈ s) | (· ∈ t) ; μ] = μ.real t * binEntropy (μ.real s / μ.real t) := by
  rw [condEntropy_mem_mem hs ht, Set.inter_eq_self_of_subset_right hst,
    (Set.disjoint_compl_left_iff_subset.2 hst).inter_eq]
  simp

section probability

variable [IsProbabilityMeasure μ]

private theorem measureReal_pos_of_entropy_mem_ne_zero (hs : MeasurableSet s)
    (hH : H[(· ∈ s) ; μ] ≠ 0) : 0 < μ.real s :=
  lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hH (by rw [entropy_mem hs, ← h0]; simp)

/-- An event of probability `p` inside an event of probability `q` has uncertainty coefficient
`1 - q * binEntropy (p / q) / binEntropy p` given the larger event. -/
theorem uncertaintyCoeff_mem_mem_of_subset (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (hH : H[(· ∈ s) ; μ] ≠ 0) :
    uncertaintyCoeff (· ∈ s) (· ∈ t) μ =
      1 - μ.real t * binEntropy (μ.real s / μ.real t) / binEntropy (μ.real s) := by
  rw [uncertaintyCoeff_eq_one_sub μ (measurable_mem.2 hs) (measurable_mem.2 ht) hH,
    condEntropy_mem_mem_of_subset hs ht hst, entropy_mem hs]

/-- An event with entropy has uncertainty coefficient `0` given a larger event exactly when the
larger event has probability `1`. -/
theorem uncertaintyCoeff_mem_mem_eq_zero_iff_of_subset (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : s ⊆ t) (hH : H[(· ∈ s) ; μ] ≠ 0) :
    uncertaintyCoeff (· ∈ s) (· ∈ t) μ = 0 ↔ μ t = 1 := by
  have hp := measureReal_pos_of_entropy_mem_ne_zero hs hH
  have hb : binEntropy (μ.real s) ≠ 0 := entropy_mem (μ := μ) hs ▸ hH
  rw [uncertaintyCoeff_mem_mem_of_subset hs ht hst hH, sub_eq_zero, eq_comm,
    div_eq_one_iff_eq hb, ← ENNReal.toReal_eq_one_iff, ← measureReal_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  exact (strictMonoOn_mul_binEntropy_div hp).injOn (measureReal_mono hst)
    (show (1 : ℝ) ∈ Set.Ici (μ.real s) from measureReal_le_one) (by simpa using h)

/-- Of two events with the same probability, each inside a larger event, the one whose larger
event is less probable has the higher uncertainty coefficient given it. -/
theorem uncertaintyCoeff_mem_mem_lt_of_subset {s' t' : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hs' : MeasurableSet s')
    (ht' : MeasurableSet t') (hst : s ⊆ t) (hst' : s' ⊆ t') (hH : H[(· ∈ s) ; μ] ≠ 0)
    (hss : μ s = μ s') (h : μ.real t < μ.real t') :
    uncertaintyCoeff (· ∈ s') (· ∈ t') μ < uncertaintyCoeff (· ∈ s) (· ∈ t) μ := by
  have hr : μ.real s' = μ.real s := by rw [measureReal_def, measureReal_def, hss]
  have hp := measureReal_pos_of_entropy_mem_ne_zero hs hH
  have hH' : H[(· ∈ s') ; μ] ≠ 0 := by rwa [entropy_mem hs', hr, ← entropy_mem hs]
  rw [entropy_mem hs] at hH
  have hb : 0 < binEntropy (μ.real s) :=
    lt_of_le_of_ne (entropy_mem (μ := μ) hs ▸ entropy_nonneg _ μ) hH.symm
  rw [uncertaintyCoeff_mem_mem_of_subset hs ht hst (by rwa [entropy_mem hs]),
    uncertaintyCoeff_mem_mem_of_subset hs' ht' hst' hH', hr]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (strictMonoOn_mul_binEntropy_div hp
    (measureReal_mono hst) (hr ▸ measureReal_mono hst') h) hb) 1

end probability

end event

end InformationTheory
