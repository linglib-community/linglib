/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Analysis.SpecialFunctions.Log.Summable
public import Linglib.Core.MeasureTheory.MeasurableSpace.Constructions
public import Linglib.Core.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Sub-Markov kernels and the survival of a chain that may stop

A kernel is *sub-Markov* when every measure in its image has mass at most one. A sub-Markov kernel
`κ` from a space to itself is one step of a chain that may stop: from the state `a` the chain moves
according to `κ a`, and it stops at `a` with the remaining probability `1 - κ a univ`.

The *survival* of the chain to `n` is the probability `(κ ^ n) a univ` that, started at `a`, it
makes `n` steps. It decreases in `n`, and its limit is the probability that the chain never stops.
The *hazard* at `n` is the probability of stopping after exactly `n` steps given survival to `n`.
Survival is the product of one minus the hazards, so the chain almost surely stops exactly when a
hazard is one or the hazards have a divergent sum.

The *potential* of `κ` is the sum of its powers. It gives a set the expected number of visits to it,
so its total mass is the sum of the survivals. The state at which the chain stops has as its law the
potential weighted by the probability of stopping. The mass of that law and the probability of never
stopping sum to one.

A chain that almost surely stops does so from almost every state it visits. When the states it
visits have finitely many survival functions among them, as on a finite state space, it almost
surely stops exactly when from every state accessible from its start a state at which it can stop
is accessible.

A kernel into `Option β` and a map `α × β → α` make a chain on `α` that draws from the kernel, stops
on `none`, and moves by the map on any other value. It stops at a state with the probability that
the kernel gives to `none` there.

## Main definitions

* `ProbabilityTheory.IsSubMarkovKernel κ`: every `κ a` has mass at most one.
* `ProbabilityTheory.Kernel.survival κ n a`: the probability that the chain started at `a` makes
  `n` steps.
* `ProbabilityTheory.Kernel.hazard κ n a`: the conditional probability of stopping after `n` steps.
* `ProbabilityTheory.Kernel.potential κ`: the sum of the powers of `κ`.
* `ProbabilityTheory.Kernel.stoppedLaw κ`: the law of the state at which the chain stops.
* `ProbabilityTheory.Kernel.stopOnNone η f`: the chain that draws from `η`, stops on `none` and
  moves by `f` on any other value.

## Main results

* `ProbabilityTheory.Kernel.survival_add`: survival to `m + n` is the integral of survival to `n`
  over the states reached in `m` steps.
* `ProbabilityTheory.Kernel.iInf_survival_eq_zero_iff_hazard`: the chain almost surely stops
  exactly when a hazard is one or the hazards have a divergent sum.
* `ProbabilityTheory.Kernel.survival_mul_le_pow`: a bound on the survival to `n` from every state
  visited makes survival decay geometrically.
* `ProbabilityTheory.Kernel.stoppedLaw_univ_add_iInf_survival`: the chain stops somewhere or never
  stops.
* `ProbabilityTheory.Kernel.stoppedLaw_apply_eq_add`: first-step analysis of the law of the state at
  which the chain stops.
* `ProbabilityTheory.Kernel.iInf_survival_eq_zero_iff_forall_accessible`: a chain with finitely
  many survival functions almost surely stops exactly when a state at which it can stop is
  accessible from every accessible state.

## Implementation notes

The probability of stopping is not a separate datum but the mass that `κ a` lacks, so the powers of
`κ` alone describe the chain, with no space of trajectories and no added absorbing state.

`[UPSTREAM]` candidate beside `Mathlib/Probability/Kernel/Irreducible.lean`.
-/

@[expose] public section

open MeasureTheory Filter Finset Topology
open scoped ENNReal

/-- An antitone sequence is the sum of its successive decreases and its limit. -/
theorem ENNReal.tsum_sub_succ_add_iInf {f : ℕ → ℝ≥0∞} (hf : Antitone f) :
    ∑' n, (f n - f (n + 1)) + ⨅ n, f n = f 0 := by
  have h (n : ℕ) : ∑ i ∈ range n, (f i - f (i + 1)) + f n = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_assoc, tsub_add_cancel_of_le (hf n.le_succ), ih]
  refine tendsto_nhds_unique ((ENNReal.tendsto_nat_tsum _).add (tendsto_atTop_iInf hf)) ?_
  simp_rw [h]
  exact tendsto_const_nhds

namespace ProbabilityTheory

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ}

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

instance IsSubMarkovKernel.map (κ : Kernel α β) [IsSubMarkovKernel κ] (f : β → γ) :
    IsSubMarkovKernel (κ.map f) where
  measure_univ_le_one a := by
    by_cases hf : Measurable f
    · simpa [Kernel.map_apply' _ hf _ .univ] using measure_univ_le_one κ a
    · simp [Kernel.map_of_not_measurable _ hf]

instance IsSubMarkovKernel.comapRight (κ : Kernel α β) [IsSubMarkovKernel κ] {f : γ → β}
    (hf : MeasurableEmbedding f) : IsSubMarkovKernel (κ.comapRight hf) where
  measure_univ_le_one a := by
    rw [Kernel.comapRight_apply' _ _ _ .univ]
    exact (measure_mono (Set.subset_univ _)).trans (measure_univ_le_one κ a)

instance IsSubMarkovKernel.comp (η : Kernel β γ) [IsSubMarkovKernel η] (κ : Kernel α β)
    [IsSubMarkovKernel κ] : IsSubMarkovKernel (η ∘ₖ κ) where
  measure_univ_le_one a := by
    rw [Kernel.comp_apply' _ _ _ .univ]
    exact (lintegral_mono (measure_univ_le_one η)).trans (by simpa using measure_univ_le_one κ a)

instance IsSubMarkovKernel.pow (κ : Kernel α α) [IsSubMarkovKernel κ] :
    ∀ n, IsSubMarkovKernel (κ ^ n)
  | 0 => by rw [pow_zero, Kernel.one_def]; infer_instance
  | n + 1 => by
    have := IsSubMarkovKernel.pow κ n
    rw [pow_succ, Kernel.mul_def]
    infer_instance

namespace Kernel

variable (κ : Kernel α α) {a : α}

/-! ### Survival -/

/-- The probability that the chain started at `a` makes `n` steps. -/
noncomputable def survival (n : ℕ) (a : α) : ℝ≥0∞ := (κ ^ n) a Set.univ

@[fun_prop]
theorem measurable_survival (n : ℕ) : Measurable (κ.survival n) := Kernel.measurable_coe _ .univ

@[simp]
theorem survival_zero (a : α) : κ.survival 0 a = 1 := by simp [survival, one_def]

@[simp]
theorem survival_one (a : α) : κ.survival 1 a = κ a Set.univ := by simp [survival]

/-- The chain makes `m + n` steps when it makes `m` steps, and then `n` steps from where it is. -/
theorem survival_add (m n : ℕ) (a : α) :
    κ.survival (m + n) a = ∫⁻ b, κ.survival n b ∂(κ ^ m) a :=
  pow_add_apply_eq_lintegral κ m n a .univ

theorem survival_succ (n : ℕ) (a : α) :
    κ.survival (n + 1) a = ∫⁻ b, κ b Set.univ ∂(κ ^ n) a :=
  pow_succ_apply_eq_lintegral κ n a .univ

/-- A map that intertwines two kernels preserves survival. -/
theorem survival_map {η : Kernel β β} {f : α → β} (hf : Measurable f)
    (h : ∀ a, η (f a) = (κ a).map f) (n : ℕ) (a : α) : η.survival n (f a) = κ.survival n a := by
  rw [survival, pow_apply_map hf h, Measure.map_apply hf .univ, Set.preimage_univ, survival]

variable {κ}

theorem survival_eq_prod {c : ℕ → ℝ≥0∞} (h : ∀ n, ∀ᵐ b ∂(κ ^ n) a, κ b Set.univ = c n) (n : ℕ) :
    κ.survival n a = ∏ k ∈ range n, c k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [survival_succ, lintegral_congr_ae (h n), MeasureTheory.lintegral_const, prod_range_succ,
      ← ih, survival, mul_comm]

theorem survival_le_prod {c : ℕ → ℝ≥0∞} (h : ∀ n, ∀ᵐ b ∂(κ ^ n) a, κ b Set.univ ≤ c n) (n : ℕ) :
    κ.survival n a ≤ ∏ k ∈ range n, c k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [survival_succ, prod_range_succ, mul_comm]
    exact (lintegral_mono_ae (h n)).trans (by rw [MeasureTheory.lintegral_const]; gcongr; exact ih)

/-- A chain that from every state it visits makes `n` further steps with probability at most `r`
makes `k * n` steps with probability at most `r ^ k`. -/
theorem survival_mul_le_pow {n : ℕ} {r : ℝ≥0∞} (h : ∀ m, ∀ᵐ b ∂(κ ^ m) a, κ.survival n b ≤ r)
    (k : ℕ) : κ.survival (k * n) a ≤ r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_one_mul, survival_add, pow_succ']
    exact (lintegral_mono_ae (h _)).trans (by rw [MeasureTheory.lintegral_const]; gcongr; exact ih)

theorem iInf_survival_eq_zero_of_le {n : ℕ} {r : ℝ≥0∞} (hr : r < 1)
    (h : ∀ m, ∀ᵐ b ∂(κ ^ m) a, κ.survival n b ≤ r) : ⨅ n, κ.survival n a = 0 :=
  nonpos_iff_eq_zero.1 <| ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
    fun k ↦ (iInf_le _ (k * n)).trans (survival_mul_le_pow h k)

section

variable (κ) [IsSubMarkovKernel κ]

theorem survival_le_one (n : ℕ) (a : α) : κ.survival n a ≤ 1 := measure_univ_le_one _ a

theorem survival_ne_top (n : ℕ) (a : α) : κ.survival n a ≠ ∞ := measure_ne_top _ _

theorem survival_antitone (a : α) : Antitone (κ.survival · a) :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [survival_succ]
    exact (lintegral_mono (measure_univ_le_one κ)).trans (by simp [survival])

theorem tendsto_survival (a : α) :
    Tendsto (κ.survival · a) atTop (𝓝 (⨅ n, κ.survival n a)) :=
  tendsto_atTop_iInf (κ.survival_antitone a)

end

/-! ### Hazard -/

variable (κ)

/-- The probability that the chain started at `a` stops after `n` steps, given that it makes `n`
steps. -/
noncomputable def hazard (n : ℕ) (a : α) : ℝ≥0∞ :=
  (κ.survival n a - κ.survival (n + 1) a) / κ.survival n a

theorem hazard_le_one (n : ℕ) (a : α) : κ.hazard n a ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact tsub_le_self)

section

variable [IsSubMarkovKernel κ]

theorem survival_succ_eq_mul (n : ℕ) (a : α) :
    κ.survival (n + 1) a = κ.survival n a * (1 - κ.hazard n a) := by
  rw [hazard, ENNReal.mul_sub fun _ _ ↦ κ.survival_ne_top n a, mul_one,
    ENNReal.mul_div_cancel' (fun h ↦ by simp [h]) fun h ↦ absurd h (κ.survival_ne_top n a),
    ENNReal.sub_sub_cancel (κ.survival_ne_top n a) (κ.survival_antitone a n.le_succ)]

theorem survival_eq_prod_hazard (n : ℕ) (a : α) :
    κ.survival n a = ∏ k ∈ range n, (1 - κ.hazard k a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [survival_succ_eq_mul, ih, prod_range_succ]

/-- The probability of never stopping is the product of one minus the hazards. -/
theorem iInf_survival_eq_tprod (a : α) :
    ⨅ n, κ.survival n a = ∏' n, (1 - κ.hazard n a) :=
  tendsto_nhds_unique (κ.tendsto_survival a) <| by
    simpa only [← survival_eq_prod_hazard] using (ENNReal.multipliable_of_le_one
      fun n ↦ tsub_le_self (a := 1) (b := κ.hazard n a)).hasProd.tendsto_prod_nat

/-- The chain almost surely stops exactly when a hazard is one or the hazards have a divergent
sum. -/
theorem iInf_survival_eq_zero_iff_hazard : ⨅ n, κ.survival n a = 0 ↔
    (∃ n, κ.hazard n a = 1) ∨ ∑' n, κ.hazard n a = ∞ := by
  rw [iInf_survival_eq_tprod, ENNReal.tprod_one_sub_eq_zero_iff]
  simp_rw [(κ.hazard_le_one _ a).ge_iff_eq]

end

/-! ### The state at which the chain stops -/

/-- The potential of a kernel is the sum of its powers: the expected number of visits. -/
noncomputable def potential : Kernel α α := .sum fun n ↦ κ ^ n

theorem potential_univ (a : α) : κ.potential a Set.univ = ∑' n, κ.survival n a :=
  Kernel.sum_apply' _ a .univ

variable [IsSubMarkovKernel κ]

instance : IsSFiniteKernel κ.potential := by unfold potential; infer_instance

/-- The law of the state at which the chain stops. It is the potential weighted by the probability
of stopping. -/
noncomputable def stoppedLaw : Kernel α α :=
  κ.potential.withDensity fun _ b ↦ 1 - κ b Set.univ

theorem stoppedLaw_apply (a : α) :
    κ.stoppedLaw a = (κ.potential a).withDensity fun b ↦ 1 - κ b Set.univ :=
  Kernel.withDensity_apply _
    (measurable_const.sub ((κ.measurable_coe .univ).comp measurable_snd)) a

theorem stoppedLaw_apply' (a : α) {s : Set α} (hs : MeasurableSet s) :
    κ.stoppedLaw a s = ∑' n, ∫⁻ b in s, (1 - κ b Set.univ) ∂(κ ^ n) a := by
  rw [stoppedLaw_apply, withDensity_apply _ hs, potential, Kernel.sum_apply,
    Measure.restrict_sum _ hs, lintegral_sum_measure]

/-- First-step analysis: the chain stops in `s` when it stops at once in `s`, or stops in `s` after
its first step. -/
theorem stoppedLaw_apply_eq_add (a : α) {s : Set α} (hs : MeasurableSet s) : κ.stoppedLaw a s =
    s.indicator (fun b ↦ 1 - κ b Set.univ) a + ∫⁻ b, κ.stoppedLaw b s ∂κ a := by
  have hf : Measurable fun b ↦ 1 - κ b Set.univ := measurable_const.sub (κ.measurable_coe .univ)
  rw [stoppedLaw_apply' _ _ hs, tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · rw [pow_zero, one_def, id_apply, ← lintegral_indicator hs, lintegral_dirac' _ (hf.indicator hs)]
  · simp_rw [stoppedLaw_apply' _ _ hs]
    rw [lintegral_tsum fun n ↦ (hf.setLIntegral_kernel hs).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ, mul_def, comp_apply, ← lintegral_indicator hs,
      Measure.lintegral_bind (Kernel.aemeasurable _) (hf.indicator hs).aemeasurable]
    simp_rw [lintegral_indicator hs]

theorem lintegral_one_sub_apply_univ (n : ℕ) (a : α) :
    ∫⁻ b, (1 - κ b Set.univ) ∂(κ ^ n) a = κ.survival n a - κ.survival (n + 1) a := by
  rw [lintegral_sub (κ.measurable_coe .univ) (κ.survival_succ n a ▸ κ.survival_ne_top _ a)
    (.of_forall (measure_univ_le_one κ)), lintegral_one, survival_succ, survival]

/-- The chain stops at some state or never stops. -/
theorem stoppedLaw_univ_add_iInf_survival (a : α) :
    κ.stoppedLaw a Set.univ + ⨅ n, κ.survival n a = 1 := by
  simp_rw [stoppedLaw_apply' _ _ .univ, Measure.restrict_univ, lintegral_one_sub_apply_univ]
  rw [ENNReal.tsum_sub_succ_add_iInf (κ.survival_antitone a), survival_zero]

instance : IsSubMarkovKernel κ.stoppedLaw :=
  ⟨fun a ↦ (κ.stoppedLaw_univ_add_iInf_survival a).le.trans' le_self_add⟩

theorem stoppedLaw_univ_eq_one_iff : κ.stoppedLaw a Set.univ = 1 ↔ ⨅ n, κ.survival n a = 0 := by
  have h := κ.stoppedLaw_univ_add_iInf_survival a
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ by rwa [h0, add_zero] at h⟩
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 ((h1 ▸ h).trans (add_zero 1).symm)

theorem stoppedLaw_univ_ne_zero_iff :
    κ.stoppedLaw a Set.univ ≠ 0 ↔ ∃ n, κ.survival n a < 1 := by
  rw [← iInf_lt_iff, ← not_iff_not, not_not, not_lt]
  have h := κ.stoppedLaw_univ_add_iInf_survival a
  refine ⟨fun h0 ↦ by rw [← h, h0, zero_add], fun h1 ↦ ?_⟩
  have h1 := ((iInf_le _ 0).trans_eq (κ.survival_zero a)).antisymm h1
  rw [h1] at h
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).1 (h.trans (zero_add 1).symm)

/-- A map that intertwines two sub-Markov kernels carries the law of the last state of the one to
that of the other. -/
theorem stoppedLaw_map {η : Kernel β β} [IsSubMarkovKernel η] {f : α → β} (hf : Measurable f)
    (h : ∀ a, η (f a) = (κ a).map f) (a : α) : η.stoppedLaw (f a) = (κ.stoppedLaw a).map f := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hf hs, stoppedLaw_apply' _ _ hs, stoppedLaw_apply' _ _ (hf hs)]
  have hη : Measurable fun b ↦ 1 - η b Set.univ := measurable_const.sub (η.measurable_coe .univ)
  refine tsum_congr fun n ↦ ?_
  rw [pow_apply_map hf h, setLIntegral_map hs hη hf]
  simp_rw [h, Measure.map_apply hf .univ, Set.preimage_univ]

/-! ### Stopping from the states visited -/

variable {κ}

/-- A chain that almost surely stops does so from almost every state it visits. -/
theorem ae_iInf_survival_eq_zero (h : ⨅ n, κ.survival n a = 0) (m : ℕ) :
    ∀ᵐ b ∂(κ ^ m) a, ⨅ n, κ.survival n b = 0 := by
  refine (lintegral_eq_zero_iff (.iInf fun n ↦ κ.measurable_survival n)).1 ?_
  rw [lintegral_iInf κ.measurable_survival (fun _ _ hmn b ↦ κ.survival_antitone b hmn)
      (by simp), ← nonpos_iff_eq_zero, ← h]
  refine le_iInf fun n ↦ (iInf_le _ n).trans ?_
  rw [← survival_add]
  exact κ.survival_antitone a (Nat.le_add_left n m)

/-- The chain started at `a` can stop exactly when a state at which it can stop is accessible
from `a`. -/
theorem exists_survival_lt_one_iff [Countable α] [MeasurableSingletonClass α] :
    (∃ n, κ.survival n a < 1) ↔ ∃ b, κ.Accessible a b ∧ κ b Set.univ < 1 := by
  constructor
  · contrapose!
    refine fun h n ↦ (survival_eq_prod (c := 1) (fun m ↦ ?_) n).ge.trans' (by simp)
    exact ae_iff_of_countable.2 fun b hb ↦
      (measure_univ_le_one κ b).antisymm (h b (accessible_iff_exists_pow.2 ⟨m, hb⟩))
  · rintro ⟨b, hb, h1⟩
    obtain ⟨n, hn⟩ := accessible_iff_exists_pow.1 hb
    refine κ.stoppedLaw_univ_ne_zero_iff.1 fun h0 ↦ ?_
    have h2 := measure_mono_null (Set.subset_univ {b}) h0
    rw [stoppedLaw_apply' _ _ (measurableSet_singleton b), tsum_eq_zero_iff] at h2
    simpa [lintegral_singleton, hn, tsub_eq_zero_iff_le, h1.not_ge] using h2 n

/-- When the states accessible from `a` have finitely many survival functions among them, the chain
started at `a` almost surely stops exactly when from each of them a state at which it can stop is
accessible. -/
theorem iInf_survival_eq_zero_iff_forall_accessible [Countable α] [MeasurableSingletonClass α]
    (hfin : ((fun b n ↦ κ.survival n b) '' {b | κ.Accessible a b}).Finite) :
    ⨅ n, κ.survival n a = 0 ↔
      ∀ b, κ.Accessible a b → ∃ c, κ.Accessible b c ∧ κ c Set.univ < 1 := by
  simp_rw [← exists_survival_lt_one_iff]
  constructor
  · intro h b hb
    obtain ⟨m, hm⟩ := accessible_iff_exists_pow.1 hb
    refine iInf_lt_iff.1 ((?_ : ⨅ n, κ.survival n b = 0) ▸ one_pos)
    by_contra h0
    exact hm (measure_mono_null (Set.singleton_subset_iff.2 h0) (ae_iInf_survival_eq_zero h m))
  · intro h
    have h' : ∀ f ∈ (fun b n ↦ κ.survival n b) '' {b | κ.Accessible a b},
        ∀ᶠ n in atTop, f n < 1 := by
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨n, hn⟩ := h b hb
      exact eventually_atTop.2 ⟨n, fun m hm ↦ (κ.survival_antitone b hm).trans_lt hn⟩
    obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 h').exists
    refine iInf_survival_eq_zero_of_le (n := n) (r := hfin.toFinset.sup (· n))
      ((Finset.sup_lt_iff (by simp)).2 fun f hf ↦ hn f (hfin.mem_toFinset.1 hf)) fun m ↦ ?_
    rw [ae_iff_of_countable]
    exact fun b hb ↦ Finset.le_sup (f := (· n))
      (hfin.mem_toFinset.2 ⟨b, accessible_iff_exists_pow.2 ⟨m, hb⟩, rfl⟩)

/-! ### Chains that stop on `none` -/

section StopOnNone

variable (η : Kernel α (Option β)) {f : α × β → α}

/-- The chain that at `a` draws from `η a`, stops on `none`, and moves to `f (a, b)` on
`some b`. -/
noncomputable def stopOnNone (f : α × β → α) : Kernel α α :=
  ((Kernel.id ×ₖ η).comapRight (MeasurableEmbedding.id.prodMap .some)).map f

theorem stopOnNone_apply' (hf : Measurable f) (a : α) {s : Set α} (hs : MeasurableSet s)
    [IsSFiniteKernel η] : η.stopOnNone f a s = η a (some '' {b | f (a, b) ∈ s}) := by
  have h : MeasurableSet {p : α × β | f p ∈ s} := hf hs
  rw [stopOnNone, map_apply' _ hf _ hs]
  refine (comapRight_apply' _ _ _ h).trans ?_
  rw [prod_apply, id_apply, Measure.dirac_prod, Measure.map_apply
    measurable_prodMk_left ((MeasurableEmbedding.id.prodMap .some).measurableSet_image' h)]
  congr 1
  ext o
  simp [and_left_comm]

theorem stopOnNone_apply (hf : Measurable f) (a : α) [IsSFiniteKernel η] :
    η.stopOnNone f a = ((η a).comap some).map fun b ↦ f (a, b) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [stopOnNone_apply' _ hf _ hs, Measure.map_apply (by fun_prop) hs,
    MeasurableEmbedding.some.comap_apply]
  rfl

variable [IsMarkovKernel η]

instance : IsSubMarkovKernel (η.stopOnNone f) := by unfold stopOnNone; infer_instance

theorem stopOnNone_univ (hf : Measurable f) (a : α) :
    η.stopOnNone f a Set.univ = 1 - η a {none} := by
  have h : some '' {b | f (a, b) ∈ Set.univ} = ({none} : Set (Option β))ᶜ := by
    ext o
    cases o <;> simp
  rw [η.stopOnNone_apply' hf a .univ, h, prob_compl_eq_one_sub Option.measurableSet_singleton_none]

theorem one_sub_stopOnNone_univ (hf : Measurable f) (a : α) :
    1 - η.stopOnNone f a Set.univ = η a {none} := by
  rw [stopOnNone_univ _ hf, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

theorem stopOnNone_univ_lt_one_iff (hf : Measurable f) (a : α) :
    η.stopOnNone f a Set.univ < 1 ↔ η a {none} ≠ 0 := by
  rw [stopOnNone_univ _ hf, ENNReal.sub_lt_self_iff ENNReal.one_ne_top]
  simp [pos_iff_ne_zero]

end StopOnNone

end Kernel

end ProbabilityTheory
