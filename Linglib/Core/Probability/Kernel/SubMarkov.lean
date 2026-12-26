/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Analysis.SpecialFunctions.Log.Summable
public import Linglib.Core.MeasureTheory.MeasurableSpace.Constructions
public import Linglib.Core.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Sub-Markov kernels

A kernel is *sub-Markov* when every measure in its image has mass at most one. A sub-Markov kernel
`κ` from a space to itself is one step of a chain that may stop: from the state `a` the chain moves
according to `κ a`, and it stops at `a` with the remaining probability `1 - κ a univ`. The mass
`(κ ^ n) a univ` is the probability that the chain started at `a` makes `n` steps. It decreases in
`n`, and its limit is the probability that the chain never stops.

The state at which the chain stops has as its law the sum of the powers of `κ`, weighted by the
probability of stopping. The mass of that law and the probability of never stopping sum to one.

A chain that almost surely stops does so from almost every state it visits. On a countable space, if
the states accessible from `a` have finitely many of the functions `n ↦ (κ ^ n) b univ` among them,
the chain started at `a` almost surely stops exactly when from every state accessible from `a` a
state at which it can stop is accessible.

## Main definitions

* `ProbabilityTheory.IsSubMarkovKernel κ`: every `κ a` has mass at most one.
* `ProbabilityTheory.Kernel.stoppedLaw κ`: the law of the state at which the chain stops.

## Main results

* `ProbabilityTheory.Kernel.antitone_pow_apply_univ`: the mass of the powers of a sub-Markov kernel
  decreases.
* `ProbabilityTheory.Kernel.pow_apply_univ_le_prod`: bounds on the mass of `κ` at the states reached
  in each number of steps bound the mass of its powers by their product.
* `ProbabilityTheory.Kernel.stoppedLaw_univ_add_iInf`: the chain stops somewhere or never stops.
* `ProbabilityTheory.Kernel.stoppedLaw_apply_eq_add`: first-step analysis of the law of the state at
  which the chain stops.
* `ProbabilityTheory.Kernel.iInf_pow_apply_univ_eq_zero_iff`: the criterion for almost surely
  stopping by accessible states.

## Implementation notes

The probability of stopping is not a separate datum but the mass that `κ a` lacks, so the powers of
`κ` alone describe the chain, with no space of trajectories and no added absorbing state.

`[UPSTREAM]` candidate beside `Mathlib/Probability/Kernel/Irreducible.lean`.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- A kernel is sub-Markov if every measure in its image has mass at most one. -/
class IsSubMarkovKernel (κ : Kernel α β) : Prop where
  measure_univ_le_one (κ) : ∀ a, κ a Set.univ ≤ 1

open IsSubMarkovKernel (measure_univ_le_one)

instance (priority := 100) IsZeroOrMarkovKernel.isSubMarkovKernel (κ : Kernel α β)
    [IsZeroOrMarkovKernel κ] : IsSubMarkovKernel κ :=
  ⟨fun _ ↦ prob_le_one⟩

instance (priority := 100) IsSubMarkovKernel.isFiniteKernel (κ : Kernel α β)
    [IsSubMarkovKernel κ] : IsFiniteKernel κ :=
  ⟨1, ENNReal.one_lt_top, measure_univ_le_one κ⟩

namespace Kernel

/-- The part of a Markov kernel into `Option β` that lies in `β` has the mass that `none` lacks. -/
theorem comapRight_some_apply_univ (η : Kernel α (Option β)) [IsMarkovKernel η] (a : α) :
    η.comapRight .some a Set.univ = 1 - η a {none} := by
  rw [comapRight_apply' _ _ _ .univ, Set.image_univ, ← Set.compl_range_some,
    prob_compl_eq_one_sub MeasurableEmbedding.some.measurableSet_range,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-! ### The mass of the powers -/

variable (κ : Kernel α α) {a : α}

section

variable {κ}

theorem pow_apply_univ_eq_prod {c : ℕ → ℝ≥0∞} (h : ∀ n, ∀ᵐ b ∂(κ ^ n) a, κ b Set.univ = c n)
    (n : ℕ) : (κ ^ n) a Set.univ = ∏ k ∈ range n, c k := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ_apply_eq_lintegral _ _ _ .univ, lintegral_congr_ae (h n),
      MeasureTheory.lintegral_const, prod_range_succ, ← ih, mul_comm]

theorem pow_apply_univ_le_prod {c : ℕ → ℝ≥0∞} (h : ∀ n, ∀ᵐ b ∂(κ ^ n) a, κ b Set.univ ≤ c n)
    (n : ℕ) : (κ ^ n) a Set.univ ≤ ∏ k ∈ range n, c k := by
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [pow_succ_apply_eq_lintegral _ _ _ .univ, prod_range_succ, mul_comm]
    exact (lintegral_mono_ae (h n)).trans (by rw [MeasureTheory.lintegral_const]; gcongr)

/-- A chain that from every state it visits makes `n` further steps with probability at most `r`
makes `k * n` steps with probability at most `r ^ k`. -/
theorem pow_mul_apply_univ_le {n : ℕ} {r : ℝ≥0∞}
    (h : ∀ m, ∀ᵐ b ∂(κ ^ m) a, (κ ^ n) b Set.univ ≤ r) (k : ℕ) :
    (κ ^ (k * n)) a Set.univ ≤ r ^ k := by
  induction k with
  | zero => simp [one_def]
  | succ k ih =>
    rw [add_one_mul, pow_add_apply_eq_lintegral _ _ _ _ .univ, pow_succ']
    exact (lintegral_mono_ae (h _)).trans (by rw [MeasureTheory.lintegral_const]; gcongr)

end

variable [IsSubMarkovKernel κ]

theorem antitone_pow_apply_univ (a : α) : Antitone fun n ↦ (κ ^ n) a Set.univ :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [pow_succ_apply_eq_lintegral _ _ _ .univ]
    exact (lintegral_mono (measure_univ_le_one κ)).trans (by simp)

instance (n : ℕ) : IsSubMarkovKernel (κ ^ n) :=
  ⟨fun a ↦ (κ.antitone_pow_apply_univ a n.zero_le).trans (by simp [one_def])⟩

/-! ### The state at which the chain stops -/

/-- The law of the state at which the chain stops: the sum of the powers of the kernel, weighted by
the probability of stopping. -/
noncomputable def stoppedLaw : Kernel α α :=
  (Kernel.sum fun n ↦ κ ^ n).withDensity fun _ b ↦ 1 - κ b Set.univ

theorem stoppedLaw_apply (a : α) {s : Set α} (hs : MeasurableSet s) :
    κ.stoppedLaw a s = ∑' n, ∫⁻ b in s, (1 - κ b Set.univ) ∂(κ ^ n) a := by
  rw [stoppedLaw, Kernel.withDensity_apply _ (measurable_const.sub
    ((κ.measurable_coe .univ).comp measurable_snd)), withDensity_apply _ hs, Kernel.sum_apply,
    Measure.restrict_sum _ hs, lintegral_sum_measure]

/-- First-step analysis: the chain stops in `s` when it stops at once in `s`, or stops in `s` after
its first step. -/
theorem stoppedLaw_apply_eq_add (a : α) {s : Set α} (hs : MeasurableSet s) : κ.stoppedLaw a s =
    s.indicator (fun b ↦ 1 - κ b Set.univ) a + ∫⁻ b, κ.stoppedLaw b s ∂κ a := by
  have hf : Measurable fun b ↦ 1 - κ b Set.univ := measurable_const.sub (κ.measurable_coe .univ)
  rw [stoppedLaw_apply _ _ hs, tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · rw [pow_zero, one_def, id_apply, ← lintegral_indicator hs, lintegral_dirac' _ (hf.indicator hs)]
  · simp_rw [stoppedLaw_apply _ _ hs]
    rw [lintegral_tsum fun n ↦ (hf.setLIntegral_kernel hs).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ, mul_def, comp_apply, ← lintegral_indicator hs,
      Measure.lintegral_bind (Kernel.aemeasurable _) (hf.indicator hs).aemeasurable]
    simp_rw [lintegral_indicator hs]

/-- The chain stops after exactly `n` steps when it makes `n` steps and not `n + 1`. -/
theorem lintegral_one_sub_apply_univ (n : ℕ) (a : α) : ∫⁻ b, (1 - κ b Set.univ) ∂(κ ^ n) a =
    (κ ^ n) a Set.univ - (κ ^ (n + 1)) a Set.univ := by
  have h := pow_succ_apply_eq_lintegral κ n a .univ
  rw [lintegral_sub (κ.measurable_coe .univ) (h ▸ measure_ne_top _ _)
    (.of_forall (measure_univ_le_one κ)), lintegral_one, h]

/-- The chain stops at some state or never stops. -/
theorem stoppedLaw_univ_add_iInf (a : α) :
    κ.stoppedLaw a Set.univ + ⨅ n, (κ ^ n) a Set.univ = 1 := by
  simp_rw [stoppedLaw_apply _ _ .univ, Measure.restrict_univ, lintegral_one_sub_apply_univ]
  rw [ENNReal.tsum_sub_succ_add_iInf (κ.antitone_pow_apply_univ a)]
  simp [one_def]

theorem stoppedLaw_univ_eq_one_iff :
    κ.stoppedLaw a Set.univ = 1 ↔ ⨅ n, (κ ^ n) a Set.univ = 0 := by
  have h := κ.stoppedLaw_univ_add_iInf a
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ by rwa [h0, add_zero] at h⟩
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 ((h1 ▸ h).trans (add_zero 1).symm)

/-- A map that intertwines two sub-Markov kernels carries the law of the state at which
the one stops to that of the other. -/
theorem stoppedLaw_map {η : Kernel β β} [IsSubMarkovKernel η] {f : α → β} (hf : Measurable f)
    (h : ∀ a, η (f a) = (κ a).map f) (a : α) : η.stoppedLaw (f a) = (κ.stoppedLaw a).map f := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hf hs, stoppedLaw_apply _ _ hs, stoppedLaw_apply _ _ (hf hs)]
  have hη : Measurable fun b ↦ 1 - η b Set.univ := measurable_const.sub (η.measurable_coe .univ)
  refine tsum_congr fun n ↦ ?_
  rw [pow_apply_map hf h, setLIntegral_map hs hη hf]
  simp_rw [h, Measure.map_apply hf .univ, Set.preimage_univ]

/-! ### Stopping from the states visited -/

variable {κ}

/-- A chain that almost surely stops does so from almost every state it visits. -/
theorem ae_iInf_pow_apply_univ_eq_zero (h : ⨅ n, (κ ^ n) a Set.univ = 0) (m : ℕ) :
    ∀ᵐ b ∂(κ ^ m) a, ⨅ n, (κ ^ n) b Set.univ = 0 := by
  refine (lintegral_eq_zero_iff (.iInf fun n ↦ (κ ^ n).measurable_coe .univ)).1 ?_
  rw [lintegral_iInf (fun n ↦ (κ ^ n).measurable_coe .univ)
    (fun _ _ hmn b ↦ κ.antitone_pow_apply_univ b hmn) (by simp [one_def]),
    ← nonpos_iff_eq_zero, ← h]
  refine le_iInf fun n ↦ (iInf_le _ n).trans ?_
  rw [← pow_add_apply_eq_lintegral κ m n a .univ]
  exact κ.antitone_pow_apply_univ a (Nat.le_add_left n m)

variable [Countable α] [MeasurableSingletonClass α]

/-- The chain started at `a` can stop exactly when a state at which it can stop is accessible
from `a`. -/
theorem exists_pow_apply_univ_lt_one_iff :
    (∃ n, (κ ^ n) a Set.univ < 1) ↔ ∃ b, κ.Accessible a b ∧ κ b Set.univ < 1 := by
  constructor
  · contrapose!
    refine fun h n ↦ (pow_apply_univ_eq_prod (c := 1) (fun m ↦ ?_) n).ge.trans' (by simp)
    exact ae_iff_of_countable.2 fun b hb ↦
      (measure_univ_le_one κ b).antisymm (h b (accessible_iff_exists_pow.2 ⟨m, hb⟩))
  · rintro ⟨b, hb, h1⟩
    obtain ⟨n, hn⟩ := accessible_iff_exists_pow.1 hb
    by_contra! h
    have h2 := κ.lintegral_one_sub_apply_univ n a
    rw [tsub_eq_zero_of_le ((measure_univ_le_one _ a).trans (h (n + 1))), lintegral_countable',
      tsum_eq_zero_iff] at h2
    simpa [hn, tsub_eq_zero_iff_le, h1.not_ge] using h2 b

/-- When the states `b` accessible from `a` have finitely many of the functions
`n ↦ (κ ^ n) b univ` among them, the chain started at `a` almost surely stops exactly when from each
of them a state at which it can stop is accessible. -/
theorem iInf_pow_apply_univ_eq_zero_iff
    (hfin : ((fun b n ↦ (κ ^ n) b Set.univ) '' {b | κ.Accessible a b}).Finite) :
    ⨅ n, (κ ^ n) a Set.univ = 0 ↔
      ∀ b, κ.Accessible a b → ∃ c, κ.Accessible b c ∧ κ c Set.univ < 1 := by
  simp_rw [← exists_pow_apply_univ_lt_one_iff]
  constructor
  · intro h b hb
    obtain ⟨m, hm⟩ := accessible_iff_exists_pow.1 hb
    refine iInf_lt_iff.1 ((?_ : ⨅ n, (κ ^ n) b Set.univ = 0) ▸ one_pos)
    by_contra h0
    exact hm (measure_mono_null (Set.singleton_subset_iff.2 h0)
      (ae_iInf_pow_apply_univ_eq_zero h m))
  · intro h
    have h' : ∀ f ∈ (fun b n ↦ (κ ^ n) b Set.univ) '' {b | κ.Accessible a b},
        ∀ᶠ n in atTop, f n < 1 := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨n, hn⟩ := h b hb
      exact eventually_atTop.2 ⟨n, fun m hm ↦ (κ.antitone_pow_apply_univ b hm).trans_lt hn⟩
    obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 h').exists
    have hr : hfin.toFinset.sup (· n) < 1 :=
      (Finset.sup_lt_iff (by simp)).2 fun f hf ↦ hn f (hfin.mem_toFinset.1 hf)
    refine nonpos_iff_eq_zero.1 <| ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      fun k ↦ (iInf_le _ (k * n)).trans
        (pow_mul_apply_univ_le (fun m ↦ ae_iff_of_countable.2 fun b hb ↦ ?_) k)
    exact Finset.le_sup (f := (· n))
      (hfin.mem_toFinset.2 ⟨b, accessible_iff_exists_pow.2 ⟨m, hb⟩, rfl⟩)

end Kernel

end ProbabilityTheory
