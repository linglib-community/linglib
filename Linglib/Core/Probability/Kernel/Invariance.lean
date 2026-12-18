/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Measure.Dirac
public import Linglib.Core.Probability.Kernel.Composition.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible

/-!
# Invariant measures of kernels

This file adds to mathlib's `Kernel.Invariant` the facts about invariant measures that a Markov
chain on a finite state space needs. An invariant measure is carried along a map that intertwines
two kernels, and it is invariant for every power of its kernel. One step of a Markov kernel leaves
the mass of a set unchanged exactly when the flow out of the set balances the flow into it.

A state `b` is accessible from a state `a` when the chain started at `a` is at `b` with positive
probability after some number of steps. On a finite state space with measurable singletons this
is the reflexive and transitive closure of the relation that one step goes from the first state
to the second with positive probability, and an invariant measure that charges a state charges
every state accessible from it.

On such a space every Markov kernel has an invariant probability measure. It has exactly one
when some state is accessible from every state, and conversely. That measure charges every state
exactly when the kernel is irreducible with respect to the counting measure, which is to say that
every state is accessible from every state.

When every row of a Markov kernel on a finite type dominates a function `m`, one step shrinks
the total difference in mass of two probability measures by the factor `1 - ∑ b, m b`. If `m` has
positive total for some power of the kernel, the kernel has one invariant probability measure and
the chain converges to it from any start, at a geometric rate. That is the case when some state
can follow itself and is reached from every state.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.map`: if `η (f a) = (κ a).map f` for all `a`, an invariant
  measure of `κ` maps along `f` to an invariant measure of `η`.
* `ProbabilityTheory.Kernel.pow_apply_map`: under the same hypothesis,
  `(η ^ n) (f a) = ((κ ^ n) a).map f`.
* `ProbabilityTheory.Kernel.comp_apply_eq_iff_setLIntegral_compl`: `(κ ∘ₘ μ) s = μ s` exactly
  when `∫⁻ a in s, κ a sᶜ ∂μ = ∫⁻ a in sᶜ, κ a s ∂μ`.
* `ProbabilityTheory.Kernel.accessible_iff_reflTransGen`: on a finite type, accessibility is the
  reflexive and transitive closure of the relation `κ a {b} ≠ 0`.
* `ProbabilityTheory.Kernel.isIrreducible_count_iff`: irreducibility with respect to the counting
  measure is accessibility of every state from every state.
* `ProbabilityTheory.Kernel.Invariant.measure_singleton_ne_zero_of_accessible`: an invariant
  measure that charges a state charges every state accessible from it.
* `ProbabilityTheory.Kernel.exists_isProbabilityMeasure_invariant`: on a finite type, a Markov
  kernel has an invariant probability measure.
* `ProbabilityTheory.Kernel.Invariant.eq_of_forall_accessible`,
  `ProbabilityTheory.Kernel.exists_forall_accessible`: a Markov kernel on a finite type has at
  most one invariant probability measure exactly when some state is accessible from every state.
* `ProbabilityTheory.Kernel.isIrreducible_count_of_measure_singleton_ne_zero`: a Markov kernel on
  a finite type whose invariant probability measures all charge every point is irreducible.
* `ProbabilityTheory.Kernel.Invariant.eq_of_tendsto_pow_real_singleton`: when the chain converges
  from every state to the masses of one measure, that measure is the only invariant probability
  measure.
* `ProbabilityTheory.Kernel.sum_abs_comp_real_singleton_sub_le`,
  `ProbabilityTheory.Kernel.Invariant.sum_abs_pow_comp_real_singleton_sub_le`: the contraction of
  one step under a lower bound on the rows, and the geometric bound it gives after `n` steps.
* `ProbabilityTheory.Kernel.Invariant.sum_abs_pow_comp_real_singleton_sub_le_of_pow`: the
  geometric bound when the lower bound holds for the `k`th power of the kernel.
* `ProbabilityTheory.Kernel.Invariant.tendsto_pow_comp_real_singleton_of_forall_accessible`: the
  chain of a kernel with a state that can follow itself and is accessible from every state
  converges to its invariant probability measure.

## Main definitions

* `ProbabilityTheory.Kernel.Accessible κ a b`: the chain of `κ` started at `a` is at `b` with
  positive probability after some number of steps.

## Implementation notes

The existence proof is linear algebra rather than compactness: the transition matrix `P` fixes the
constant vector, so `P - 1` is singular and has a nonzero left null vector, whose absolute value
is a nonnegative fixed vector. Uniqueness uses the same step: the absolute value of the difference
of two invariant laws is invariant, so the positive and the negative part of the difference are
invariant measures of equal mass with disjoint supports, and both would charge a state accessible
from every state. Neither needs the Perron–Frobenius theorem.
`[UPSTREAM]` candidate for `Mathlib/Probability/Kernel/Invariance.lean`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {κ : Kernel α α}
  {μ ν : Measure α}

/-- An invariant measure of `κ` maps along `f` to an invariant measure of `η` when `η` moves the
image of a point as `κ` moves the point. -/
theorem Invariant.map {η : Kernel β β} {f : α → β} (hf : Measurable f)
    (h : ∀ a, η (f a) = (κ a).map f) (hμ : κ.Invariant μ) : η.Invariant (μ.map f) := by
  rw [Invariant, Measure.bind_map hf.aemeasurable η.measurable.aemeasurable]
  simp_rw [h]
  rw [← Measure.map_bind κ.measurable.aemeasurable hf.aemeasurable, hμ.def]

theorem Invariant.pow (hμ : κ.Invariant μ) : ∀ n, (κ ^ n).Invariant μ
  | 0 => by rw [pow_zero, one_def]; exact Measure.id_comp
  | n + 1 => by rw [pow_succ, mul_def]; exact (hμ.pow n).comp hμ

/-- A map that intertwines two kernels intertwines their powers. -/
theorem pow_apply_map {η : Kernel β β} {f : α → β} (hf : Measurable f)
    (h : ∀ a, η (f a) = (κ a).map f) : ∀ (n : ℕ) (a : α), (η ^ n) (f a) = ((κ ^ n) a).map f
  | 0, a => by simp [one_def, id_apply, Measure.map_dirac' hf]
  | n + 1, a => by
    rw [pow_succ, mul_def, comp_apply, pow_succ, mul_def, comp_apply, h,
      Measure.bind_map hf.aemeasurable (η ^ n).measurable.aemeasurable]
    simp_rw [pow_apply_map hf h n]
    rw [← Measure.map_bind (κ ^ n).measurable.aemeasurable hf.aemeasurable]

/-- One step of a Markov kernel leaves the mass of a set unchanged exactly when the flow out of the
set balances the flow into it. -/
theorem comp_apply_eq_iff_setLIntegral_compl [IsMarkovKernel κ] [IsFiniteMeasure μ] {s : Set α}
    (hs : MeasurableSet s) :
    (κ ∘ₘ μ) s = μ s ↔ ∫⁻ a in s, κ a sᶜ ∂μ = ∫⁻ a in sᶜ, κ a s ∂μ := by
  have h₁ : (κ ∘ₘ μ) s = ∫⁻ a in s, κ a s ∂μ + ∫⁻ a in sᶜ, κ a s ∂μ := by
    rw [Measure.bind_apply hs κ.aemeasurable, lintegral_add_compl _ hs]
  have h₂ : μ s = ∫⁻ a in s, κ a s ∂μ + ∫⁻ a in s, κ a sᶜ ∂μ := by
    rw [← lintegral_add_left (κ.measurable_coe hs)]
    simp_rw [prob_add_prob_compl hs]
    exact (setLIntegral_one s).symm
  have hfin : ∫⁻ a in s, κ a s ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top μ s) (h₂ ▸ le_self_add)
  rw [h₁, h₂, ENNReal.add_right_inj hfin, eq_comm]

/-- The flow of an invariant measure out of a set balances the flow into it. -/
theorem Invariant.setLIntegral_compl [IsMarkovKernel κ] [IsFiniteMeasure μ] (hμ : κ.Invariant μ)
    {s : Set α} (hs : MeasurableSet s) : ∫⁻ a in s, κ a sᶜ ∂μ = ∫⁻ a in sᶜ, κ a s ∂μ :=
  (comp_apply_eq_iff_setLIntegral_compl hs).1 (by rw [hμ.def])

/-- A path to `b` in `n` steps followed by a step from `b` to `c` reaches `c` in `n + 1` steps. -/
theorem pow_succ_apply_singleton_ne_zero [MeasurableSingletonClass α] {n : ℕ} {a b c : α}
    (hab : (κ ^ n) a {b} ≠ 0) (hbc : κ b {c} ≠ 0) : (κ ^ (n + 1)) a {c} ≠ 0 := by
  rw [pow_succ', mul_def, comp_apply]
  exact Measure.comp_apply_singleton_ne_zero κ _ hab hbc

/-! ### Accessibility -/

/-- The state `b` is accessible from the state `a` when the chain of `κ` started at `a` is at `b`
with positive probability after some number of steps. -/
def Accessible (κ : Kernel α α) (a b : α) : Prop :=
  ∃ n, (κ ^ n) a {b} ≠ 0

theorem accessible_iff {a b : α} : κ.Accessible a b ↔ ∃ n, (κ ^ n) a {b} ≠ 0 :=
  Iff.rfl

@[refl]
theorem Accessible.refl (κ : Kernel α α) (a : α) : κ.Accessible a a :=
  accessible_iff.2 ⟨0, by simp [one_def, id_apply]⟩

theorem Accessible.of_apply_ne_zero {a b : α} (h : κ a {b} ≠ 0) : κ.Accessible a b :=
  accessible_iff.2 ⟨1, by rwa [pow_one]⟩

theorem Accessible.tail [MeasurableSingletonClass α] {a b c : α} (hab : κ.Accessible a b)
    (hbc : κ b {c} ≠ 0) : κ.Accessible a c :=
  let ⟨n, hn⟩ := hab
  accessible_iff.2 ⟨n + 1, pow_succ_apply_singleton_ne_zero hn hbc⟩

/-- A map that intertwines two kernels preserves accessibility. -/
theorem Accessible.map {η : Kernel β β} {f : α → β} (hf : Measurable f)
    (h : ∀ a, η (f a) = (κ a).map f) {a b : α} (hab : κ.Accessible a b) :
    η.Accessible (f a) (f b) := by
  obtain ⟨n, hn⟩ := hab
  refine accessible_iff.2 ⟨n, fun h0 ↦ hn (nonpos_iff_eq_zero.1 ?_)⟩
  rw [← h0, pow_apply_map hf h]
  exact (measure_mono fun x hx ↦ congrArg f hx).trans (Measure.le_map_apply hf.aemeasurable _)

/-- On a space with measurable singletons, `κ` is irreducible with respect to the counting measure
when every state is accessible from every state. -/
theorem isIrreducible_count_iff [MeasurableSingletonClass α] :
    IsIrreducible Measure.count κ ↔ ∀ a b, κ.Accessible a b := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ ⟨fun A hA hφA a ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := h.irreducible (measurableSet_singleton b) (by simp) a
    exact accessible_iff.2 ⟨n, hn.ne'⟩
  · obtain ⟨b, hb⟩ : A.Nonempty := Set.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hφA
    obtain ⟨n, hn⟩ := h a b
    exact ⟨n, (pos_iff_ne_zero.2 hn).trans_le (measure_mono (Set.singleton_subset_iff.2 hb))⟩

/-- An invariant measure that charges a state charges every state accessible from it. -/
theorem Invariant.measure_singleton_ne_zero_of_accessible [MeasurableSingletonClass α]
    [Countable α] (hμ : κ.Invariant μ) {a b : α} (ha : μ {a} ≠ 0) (hab : κ.Accessible a b) :
    μ {b} ≠ 0 := by
  obtain ⟨n, hn⟩ := hab
  rw [← (hμ.pow n).def]
  exact Measure.comp_apply_singleton_ne_zero _ _ ha hn

/-- A nonzero invariant measure of an irreducible kernel charges every point. -/
theorem Invariant.measure_singleton_ne_zero [MeasurableSingletonClass α] [Countable α]
    [IsIrreducible Measure.count κ] (hμ : κ.Invariant μ) (hμ0 : μ ≠ 0) (a : α) : μ {a} ≠ 0 := by
  have : NeZero μ := ⟨hμ0⟩
  obtain ⟨b, hb⟩ := Measure.exists_measure_singleton_ne_zero μ
  exact hμ.measure_singleton_ne_zero_of_accessible hb (isIrreducible_count_iff.1 ‹_› b a)

section Finite

variable [Fintype α] [MeasurableSingletonClass α]

/-- On a finite type, invariance is the system of equations `∑ a, μ {a} κ a {b} = μ {b}`. -/
theorem invariant_iff_forall_real_singleton [IsMarkovKernel κ] [IsFiniteMeasure μ] :
    κ.Invariant μ ↔ ∀ b, ∑ a, μ.real {a} * (κ a).real {b} = μ.real {b} := by
  refine ⟨fun h b ↦ ?_, fun h ↦ Measure.ext_of_singleton fun b ↦ ?_⟩
  · rw [← Measure.comp_real_singleton, h.def]
  · rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.comp_real_singleton, h b]

/-- Accessibility is the reflexive and transitive closure of the relation that one step of the
chain goes from the first state to the second with positive probability. -/
theorem accessible_iff_reflTransGen {a b : α} :
    κ.Accessible a b ↔ Relation.ReflTransGen (fun a b ↦ κ a {b} ≠ 0) a b := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨n, hn⟩
    induction n generalizing b with
    | zero =>
      rw [pow_zero, one_def, id_apply] at hn
      rcases eq_or_ne a b with rfl | hab
      · exact .refl
      · exact absurd (by simp [hab]) hn
    | succ n ih =>
      rw [pow_succ', mul_def, comp_apply, Measure.comp_apply_singleton] at hn
      obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hn
      exact (ih (b := c) (left_ne_zero_of_mul hc)).tail (right_ne_zero_of_mul hc)
  · induction h with
    | refl => exact .refl κ a
    | tail _ hstep ih => exact ih.tail hstep

@[trans]
theorem Accessible.trans {a b c : α} (hab : κ.Accessible a b) (hbc : κ.Accessible b c) :
    κ.Accessible a c :=
  accessible_iff_reflTransGen.2 <|
    (accessible_iff_reflTransGen.1 hab).trans (accessible_iff_reflTransGen.1 hbc)

/-- A Markov kernel on a finite type has an invariant probability measure. -/
theorem exists_isProbabilityMeasure_invariant [Nonempty α] (κ : Kernel α α) [IsMarkovKernel κ] :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ κ.Invariant μ := by
  classical
  set P : Matrix α α ℝ := fun a b ↦ (κ a).real {b}
  have hP : ∀ a b, 0 ≤ P a b := fun _ _ ↦ measureReal_nonneg
  have hrow : ∀ a, ∑ b, P a b = 1 := fun a ↦ by simp [P]
  have hdet : (P - 1).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1
    ⟨fun _ ↦ 1, one_ne_zero, by ext a; simp [Matrix.mulVec, dotProduct, hrow, Matrix.one_apply]⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at hv
  set w : α → ℝ := fun a ↦ |v a|
  have hle : ∀ b ∈ univ, w b ≤ ∑ a, w a * P a b := fun b _ ↦ by
    calc w b = |∑ a, v a * P a b| := by
          show |v b| = _; rw [show v b = ∑ a, v a * P a b from (congrFun hv b).symm]
      _ ≤ ∑ a, |v a * P a b| := abs_sum_le_sum_abs _ _
      _ = ∑ a, w a * P a b := by simp_rw [abs_mul, abs_of_nonneg (hP _ _)]; rfl
  have hsum : ∑ b, w b = ∑ b, ∑ a, w a * P a b := by
    rw [Finset.sum_comm]; simp_rw [← mul_sum, hrow, mul_one]
  have hw : ∀ b, ∑ a, w a * P a b = w b := fun b ↦
    ((sum_eq_sum_iff_of_le hle).1 hsum b (mem_univ b)).symm
  have hS : 0 < ∑ a, w a := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hv0
    exact sum_pos' (fun a _ ↦ abs_nonneg _) ⟨a, mem_univ a, abs_pos.2 ha⟩
  set u : α → ℝ := fun a ↦ w a / ∑ a, w a
  have hu : ∀ a, 0 ≤ u a := fun a ↦ div_nonneg (abs_nonneg _) hS.le
  have hu1 : ∑ a, u a = 1 := by rw [← sum_div, div_self hS.ne']
  have : IsProbabilityMeasure (∑ a, ENNReal.ofReal (u a) • Measure.dirac a) :=
    Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac hu hu1
  refine ⟨_, this, invariant_iff_forall_real_singleton.2 fun b ↦ ?_⟩
  simp_rw [Measure.finsetSum_ofReal_smul_dirac_real_singleton hu]
  show ∑ a, w a / (∑ a, w a) * P a b = w b / ∑ a, w a
  rw [← hw b, sum_div]
  exact sum_congr rfl fun a _ ↦ div_mul_eq_mul_div _ _ _

/-- A Markov kernel on a finite type with a state accessible from every state has at most one
invariant probability measure. -/
theorem Invariant.eq_of_forall_accessible [IsMarkovKernel κ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : κ.Invariant μ) (hν : κ.Invariant ν) {b : α}
    (hb : ∀ a, κ.Accessible a b) : μ = ν := by
  set d : α → ℝ := fun a ↦ μ.real {a} - ν.real {a}
  have hd c : ∑ a, d a * (κ a).real {c} = d c := by
    simp only [d, sub_mul, sum_sub_distrib]
    rw [invariant_iff_forall_real_singleton.1 hμ c, invariant_iff_forall_real_singleton.1 hν c]
  have hle : ∀ c ∈ univ, |d c| ≤ ∑ a, |d a| * (κ a).real {c} := fun c _ ↦ by
    calc |d c| = |∑ a, d a * (κ a).real {c}| := by rw [hd c]
      _ ≤ ∑ a, |d a * (κ a).real {c}| := abs_sum_le_sum_abs _ _
      _ = _ := sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  have hsum : ∑ c, |d c| = ∑ c, ∑ a, |d a| * (κ a).real {c} := by
    rw [Finset.sum_comm]
    simp_rw [← mul_sum, sum_measureReal_singleton, coe_univ, probReal_univ, mul_one]
  have habs c : ∑ a, |d a| * (κ a).real {c} = |d c| :=
    ((sum_eq_sum_iff_of_le hle).1 hsum c (mem_univ c)).symm
  have key (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hinv : ∀ c, ∑ a, w a * (κ a).real {c} = w c)
      (a : α) (ha : w a ≠ 0) : w b ≠ 0 := by
    have hm : κ.Invariant (∑ a, ENNReal.ofReal (w a) • Measure.dirac a) :=
      invariant_iff_forall_real_singleton.2 fun c ↦ by
        simp_rw [Measure.finsetSum_ofReal_smul_dirac_real_singleton hw]
        exact hinv c
    have h1 := hm.measure_singleton_ne_zero_of_accessible (a := a) (by
      rw [Measure.finsetSum_smul_dirac_singleton, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact (hw a).lt_of_ne' ha) (hb a)
    rw [Measure.finsetSum_smul_dirac_singleton, Ne, ENNReal.ofReal_eq_zero, not_le] at h1
    exact h1.ne'
  refine Measure.ext_of_measureReal_singleton fun a₀ ↦ sub_eq_zero.1 ?_
  by_contra ha₀
  have h0 : ∑ a, d a = 0 := by
    simp only [d, sum_sub_distrib, sum_measureReal_singleton, coe_univ, probReal_univ, sub_self]
  have hS : ∑ a, |d a| ≠ 0 := fun h ↦
    ha₀ (abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 h a₀ (mem_univ _)))
  obtain ⟨a₁, ha₁⟩ : ∃ a, |d a| + d a ≠ 0 := by
    by_contra! h
    exact hS (by simpa [sum_add_distrib, h0] using sum_eq_zero fun a (_ : a ∈ univ) ↦ h a)
  obtain ⟨a₂, ha₂⟩ : ∃ a, |d a| - d a ≠ 0 := by
    by_contra! h
    exact hS (by simpa [sum_sub_distrib, h0] using sum_eq_zero fun a (_ : a ∈ univ) ↦ h a)
  have hp := key (fun a ↦ |d a| + d a) (fun a ↦ by linarith [neg_abs_le (d a)])
    (fun c ↦ by simp_rw [add_mul, sum_add_distrib, habs, hd]) a₁ ha₁
  have hq := key (fun a ↦ |d a| - d a) (fun a ↦ by linarith [le_abs_self (d a)])
    (fun c ↦ by simp_rw [sub_mul, sum_sub_distrib, habs, hd]) a₂ ha₂
  rcases le_total 0 (d b) with h | h
  · exact hq (by rw [abs_of_nonneg h, sub_self])
  · exact hp (by rw [abs_of_nonpos h, neg_add_cancel])

/-- An irreducible Markov kernel on a finite type has at most one invariant probability measure. -/
theorem Invariant.eq_of_isIrreducible [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : κ.Invariant μ) (hν : κ.Invariant ν) :
    μ = ν :=
  have ⟨b⟩ := nonempty_of_isProbabilityMeasure μ
  hμ.eq_of_forall_accessible hν fun a ↦ isIrreducible_count_iff.1 ‹_› a b

/-- A Markov kernel on a finite type has an invariant probability measure that charges only the
states accessible from a given state. -/
theorem exists_isProbabilityMeasure_invariant_forall_not_accessible
    (κ : Kernel α α) [IsMarkovKernel κ] (a : α) :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧ κ.Invariant μ ∧
      ∀ b, ¬ κ.Accessible a b → μ {b} = 0 := by
  classical
  set R : Set α := {x | κ.Accessible a x}
  have haR : a ∈ R := .refl κ a
  have hclosed : ∀ x ∈ R, ∀ y ∉ R, κ x {y} = 0 := fun x hx y hy ↦ by
    by_contra hxy
    exact hy (Accessible.tail hx hxy)
  have hRm : MeasurableSet R := R.toFinite.measurableSet
  have : Nonempty α := ⟨a⟩
  obtain ⟨μ, hμp, hμ⟩ :=
    exists_isProbabilityMeasure_invariant (piecewise hRm κ (const α (Measure.dirac a)))
  have hout : ∀ y ∉ R, μ {y} = 0 := fun y hy ↦ by
    rw [← hμ.def, Measure.comp_apply_singleton]
    refine sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ R
    · simp [piecewise_apply, hx, hclosed x hx y hy]
    · have hay : a ∉ ({y} : Set α) := fun h ↦ hy (h ▸ haR)
      simp [piecewise_apply, hx, hay]
  have hRc : μ Rᶜ = 0 := (measure_null_iff_singleton Rᶜ.to_countable).2 hout
  have hae : ∀ᵐ x ∂μ, κ x = piecewise hRm κ (const α (Measure.dirac a)) x := ae_iff.2 <|
    measure_mono_null (t := Rᶜ) (fun x hx hxR ↦ hx (by simp [piecewise_apply, hxR])) hRc
  exact ⟨μ, hμp, (Measure.comp_congr hae).trans hμ.def, hout⟩

/-- A Markov kernel on a finite type is irreducible when each of its invariant probability
measures charges every point. -/
theorem isIrreducible_count_of_measure_singleton_ne_zero [IsMarkovKernel κ]
    (h : ∀ μ : Measure α, IsProbabilityMeasure μ → κ.Invariant μ → ∀ a, μ {a} ≠ 0) :
    IsIrreducible Measure.count κ := by
  refine isIrreducible_count_iff.2 fun a b ↦ ?_
  by_contra hab
  obtain ⟨μ, hμp, hμ, hout⟩ := exists_isProbabilityMeasure_invariant_forall_not_accessible κ a
  exact h μ hμp hμ b (hout b hab)

/-- A Markov kernel on a finite type with at most one invariant probability measure has a state
accessible from every state. -/
theorem exists_forall_accessible [Nonempty α] [IsMarkovKernel κ]
    (h : ∀ μ ν : Measure α, IsProbabilityMeasure μ → IsProbabilityMeasure ν → κ.Invariant μ →
      κ.Invariant ν → μ = ν) : ∃ b, ∀ a, κ.Accessible a b := by
  obtain ⟨π, hπp, hπ⟩ := exists_isProbabilityMeasure_invariant κ
  obtain ⟨b, hb⟩ := Measure.exists_measure_singleton_ne_zero π
  refine ⟨b, fun a ↦ ?_⟩
  by_contra hab
  obtain ⟨μ, hμp, hμ, hout⟩ := exists_isProbabilityMeasure_invariant_forall_not_accessible κ a
  exact hb (h μ π hμp hπp hμ hπ ▸ hout b hab)

/-- When the chain of a kernel on a finite type converges from every state to the masses of `μ`,
every invariant probability measure is `μ`. -/
theorem Invariant.eq_of_tendsto_pow_real_singleton [IsMarkovKernel κ] [IsProbabilityMeasure ν]
    [IsFiniteMeasure μ] (hν : κ.Invariant ν)
    (h : ∀ a b, Filter.Tendsto (fun n : ℕ ↦ ((κ ^ n) a).real {b}) Filter.atTop
      (nhds (μ.real {b}))) : ν = μ := by
  refine Measure.ext_of_measureReal_singleton fun b ↦ ?_
  have h₁ : Filter.Tendsto (fun n : ℕ ↦ ∑ a, ν.real {a} * ((κ ^ n) a).real {b}) Filter.atTop
      (nhds (ν.real {b})) := by
    simp_rw [← Measure.comp_real_singleton, (hν.pow _).def]
    exact tendsto_const_nhds
  have h₂ := tendsto_finsetSum univ fun a _ ↦ (h a b).const_mul (ν.real {a})
  rw [← sum_mul, sum_measureReal_singleton, coe_univ, probReal_univ, one_mul] at h₂
  exact tendsto_nhds_unique h₁ h₂

/-- A state that can follow itself and is accessible from every state is reached from every state
in one and the same number of steps. -/
theorem exists_pow_forall_apply_singleton_ne_zero {b : α} (hbb : κ b {b} ≠ 0)
    (hb : ∀ a, κ.Accessible a b) : ∃ k, k ≠ 0 ∧ ∀ a, (κ ^ k) a {b} ≠ 0 := by
  choose n hn using fun a ↦ accessible_iff.1 (hb a)
  have mono (a : α) (j : ℕ) : (κ ^ (n a + j)) a {b} ≠ 0 := by
    induction j with
    | zero => exact hn a
    | succ j ih => exact pow_succ_apply_singleton_ne_zero ih hbb
  refine ⟨∑ a, n a + 1, Nat.succ_ne_zero _, fun a ↦ ?_⟩
  have hle : n a ≤ ∑ a, n a := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ a)
  have h := mono a (∑ a, n a + 1 - n a)
  rwa [Nat.add_sub_cancel' (hle.trans (Nat.le_succ _))] at h

/-! ### Convergence -/

section Convergence

variable [IsMarkovKernel κ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m : α → ℝ}

/-- When every row of a Markov kernel on a finite type dominates `m`, one step of the kernel
shrinks the total difference in mass of two probability measures by the factor `1 - ∑ b, m b`. -/
theorem sum_abs_comp_real_singleton_sub_le (κ : Kernel α α) [IsMarkovKernel κ] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hm : ∀ a b, m b ≤ (κ a).real {b}) :
    ∑ b, |(κ ∘ₘ μ).real {b} - (κ ∘ₘ ν).real {b}| ≤
      (1 - ∑ b, m b) * ∑ a, |μ.real {a} - ν.real {a}| := by
  have h0 : ∑ a, (μ.real {a} - ν.real {a}) = 0 := by
    rw [sum_sub_distrib, sum_measureReal_singleton, sum_measureReal_singleton]; simp
  have key (b : α) : (κ ∘ₘ μ).real {b} - (κ ∘ₘ ν).real {b} =
      ∑ a, (μ.real {a} - ν.real {a}) * ((κ a).real {b} - m b) := by
    have : ∑ a, (μ.real {a} - ν.real {a}) * ((κ a).real {b} - m b) =
        ∑ a, (μ.real {a} * (κ a).real {b} - ν.real {a} * (κ a).real {b}) -
          (∑ a, (μ.real {a} - ν.real {a})) * m b := by
      rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun a _ ↦ by ring
    rw [this, h0, zero_mul, sub_zero, sum_sub_distrib, ← Measure.comp_real_singleton,
      ← Measure.comp_real_singleton]
  calc ∑ b, |(κ ∘ₘ μ).real {b} - (κ ∘ₘ ν).real {b}|
      ≤ ∑ b, ∑ a, |μ.real {a} - ν.real {a}| * ((κ a).real {b} - m b) :=
        sum_le_sum fun b _ ↦ by
          rw [key]
          exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hm a b))])
    _ = (1 - ∑ b, m b) * ∑ a, |μ.real {a} - ν.real {a}| := by
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun a _ ↦ ?_
        rw [← mul_sum, sum_sub_distrib, sum_measureReal_singleton, coe_univ, probReal_univ,
          mul_comm]

/-- One step of a Markov kernel on a finite type does not increase the total difference in mass
of two probability measures. -/
theorem sum_abs_comp_real_singleton_sub_le_self (κ : Kernel α α) [IsMarkovKernel κ]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∑ b, |(κ ∘ₘ μ).real {b} - (κ ∘ₘ ν).real {b}| ≤ ∑ a, |μ.real {a} - ν.real {a}| := by
  simpa using sum_abs_comp_real_singleton_sub_le κ μ ν (m := 0) fun _ _ ↦ measureReal_nonneg

omit [IsProbabilityMeasure ν] in
private theorem sum_le_one_of_forall_le (μ : Measure α) [IsProbabilityMeasure μ]
    (hm : ∀ a b, m b ≤ (κ a).real {b}) : ∑ b, m b ≤ 1 := by
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  calc ∑ b, m b ≤ ∑ b, (κ a).real {b} := sum_le_sum fun b _ ↦ hm a b
    _ = 1 := by rw [sum_measureReal_singleton, coe_univ, probReal_univ]

/-- When every row of a Markov kernel on a finite type dominates `m`, the total difference in
mass between the chain after `n` steps and an invariant probability measure is at most
`(1 - ∑ b, m b) ^ n` times the difference at the start. -/
theorem Invariant.sum_abs_pow_comp_real_singleton_sub_le (hμ : κ.Invariant μ) (ν : Measure α)
    [IsProbabilityMeasure ν] (hm : ∀ a b, m b ≤ (κ a).real {b}) (n : ℕ) :
    ∑ b, |((κ ^ n : Kernel α α) ∘ₘ ν).real {b} - μ.real {b}| ≤
      (1 - ∑ b, m b) ^ n * ∑ a, |ν.real {a} - μ.real {a}| := by
  induction n with
  | zero => simp [one_def, Measure.id_comp]
  | succ n ih =>
    have h := sum_abs_comp_real_singleton_sub_le κ ((κ ^ n : Kernel α α) ∘ₘ ν) μ hm
    rw [hμ.def, Measure.comp_assoc, ← mul_def, ← pow_succ'] at h
    calc _ ≤ _ := h
      _ ≤ (1 - ∑ b, m b) * ((1 - ∑ b, m b) ^ n * ∑ a, |ν.real {a} - μ.real {a}|) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (sum_le_one_of_forall_le μ hm))
      _ = _ := by ring

/-- A Markov kernel on a finite type whose rows dominate a function of positive total has at most
one invariant probability measure. -/
theorem Invariant.eq_of_forall_le_real_singleton (hμ : κ.Invariant μ) (hν : κ.Invariant ν)
    (hm : ∀ a b, m b ≤ (κ a).real {b}) (hpos : 0 < ∑ b, m b) : μ = ν := by
  have h := sum_abs_comp_real_singleton_sub_le κ μ ν hm
  rw [hμ.def, hν.def] at h
  have h0 : ∑ a, |μ.real {a} - ν.real {a}| = 0 :=
    le_antisymm (by nlinarith) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact Measure.ext_of_measureReal_singleton fun a ↦ sub_eq_zero.1 <| abs_eq_zero.1 <|
    (sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).1 h0 a (mem_univ a)

/-- A Markov chain on a finite type whose kernel has rows dominating a function of positive total
converges, from any start, to its invariant probability measure. -/
theorem Invariant.tendsto_pow_comp_real_singleton (hμ : κ.Invariant μ) (ν : Measure α)
    [IsProbabilityMeasure ν] (hm : ∀ a b, m b ≤ (κ a).real {b}) (hpos : 0 < ∑ b, m b) (b : α) :
    Filter.Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel α α) ∘ₘ ν).real {b}) Filter.atTop
      (nhds (μ.real {b})) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.2 (sum_le_one_of_forall_le μ hm)) (by linarith)).mul_const
    (∑ a, |ν.real {a} - μ.real {a}|)
  rw [zero_mul] at hlim
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact (single_le_sum (f := fun b ↦ |((κ ^ n : Kernel α α) ∘ₘ ν).real {b} - μ.real {b}|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ b)).trans
    (hμ.sum_abs_pow_comp_real_singleton_sub_le ν hm n)

omit [MeasurableSingletonClass α] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem exists_forall_le_real_singleton [Nonempty α] {b : α} (hb : ∀ a, κ a {b} ≠ 0) :
    ∃ m : α → ℝ, (∀ a b, m b ≤ (κ a).real {b}) ∧ 0 < ∑ b, m b := by
  classical
  obtain ⟨a₀, -, ha₀⟩ := exists_min_image univ (fun a ↦ (κ a).real {b}) univ_nonempty
  refine ⟨Pi.single b ((κ a₀).real {b}), fun a b' ↦ ?_, ?_⟩
  · by_cases h : b' = b
    · subst h
      simpa using ha₀ a (mem_univ a)
    · simp [h]
  · simp only [sum_pi_single', mem_univ, ↓reduceIte]
    exact ENNReal.toReal_pos (hb a₀) (measure_ne_top _ _)

/-- A Markov kernel on a finite type with a state that every state reaches in one step has at
most one invariant probability measure. -/
theorem Invariant.eq_of_forall_apply_singleton_ne_zero (hμ : κ.Invariant μ) (hν : κ.Invariant ν)
    {b : α} (hb : ∀ a, κ a {b} ≠ 0) : μ = ν := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨m, hm, hpos⟩ := exists_forall_le_real_singleton hb
  exact hμ.eq_of_forall_le_real_singleton hν hm hpos

/-- A Markov chain on a finite type with a state that every state reaches in one step converges,
from any start, to its invariant probability measure. -/
theorem Invariant.tendsto_pow_comp_real_singleton_of_forall_ne_zero (hμ : κ.Invariant μ)
    (ν : Measure α) [IsProbabilityMeasure ν] {b : α} (hb : ∀ a, κ a {b} ≠ 0) (c : α) :
    Filter.Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel α α) ∘ₘ ν).real {c}) Filter.atTop
      (nhds (μ.real {c})) := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨m, hm, hpos⟩ := exists_forall_le_real_singleton hb
  exact hμ.tendsto_pow_comp_real_singleton ν hm hpos c

/-- When every row of the `k`th power of a Markov kernel on a finite type dominates `m`, the total
difference in mass between the chain after `n` steps and an invariant probability measure is at
most `(1 - ∑ b, m b) ^ (n / k)` times the difference at the start. -/
theorem Invariant.sum_abs_pow_comp_real_singleton_sub_le_of_pow (hμ : κ.Invariant μ)
    (ν : Measure α) [IsProbabilityMeasure ν] {k : ℕ} (hm : ∀ a b, m b ≤ ((κ ^ k) a).real {b})
    (n : ℕ) :
    ∑ b, |((κ ^ n : Kernel α α) ∘ₘ ν).real {b} - μ.real {b}| ≤
      (1 - ∑ b, m b) ^ (n / k) * ∑ a, |ν.real {a} - μ.real {a}| := by
  have h₂ := sum_abs_comp_real_singleton_sub_le_self (κ ^ (n % k))
    (((κ ^ k) ^ (n / k) : Kernel α α) ∘ₘ ν) μ
  have e : κ ^ (n % k) * (κ ^ k) ^ (n / k) = κ ^ n := by
    rw [← _root_.pow_mul, ← _root_.pow_add, Nat.mod_add_div]
  rw [(hμ.pow (n % k)).def, Measure.comp_assoc, ← mul_def, e] at h₂
  exact h₂.trans ((hμ.pow k).sum_abs_pow_comp_real_singleton_sub_le ν hm (n / k))

/-- A Markov chain on a finite type some power of whose kernel has rows dominating a function of
positive total converges, from any start, to its invariant probability measure. -/
theorem Invariant.tendsto_pow_comp_real_singleton_of_pow (hμ : κ.Invariant μ) (ν : Measure α)
    [IsProbabilityMeasure ν] {k : ℕ} (hk : k ≠ 0) (hm : ∀ a b, m b ≤ ((κ ^ k) a).real {b})
    (hpos : 0 < ∑ b, m b) (b : α) :
    Filter.Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel α α) ∘ₘ ν).real {b}) Filter.atTop
      (nhds (μ.real {b})) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ n / k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun j ↦
      ⟨j * k, fun n hn ↦ (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).2 hn⟩
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.2 (sum_le_one_of_forall_le μ hm)) (by linarith)).comp hdiv).mul_const
    (∑ a, |ν.real {a} - μ.real {a}|)
  rw [zero_mul] at hlim
  refine squeeze_zero_norm (fun n ↦ ?_) hlim
  rw [Real.norm_eq_abs]
  exact (single_le_sum (f := fun b ↦ |((κ ^ n : Kernel α α) ∘ₘ ν).real {b} - μ.real {b}|)
    (fun _ _ ↦ abs_nonneg _) (mem_univ b)).trans
    (hμ.sum_abs_pow_comp_real_singleton_sub_le_of_pow ν hm n)

/-- A Markov chain on a finite type with a state that can follow itself and is accessible from
every state converges, from any start, to its invariant probability measure. -/
theorem Invariant.tendsto_pow_comp_real_singleton_of_forall_accessible (hμ : κ.Invariant μ)
    (ν : Measure α) [IsProbabilityMeasure ν] {b : α} (hbb : κ b {b} ≠ 0)
    (hb : ∀ a, κ.Accessible a b) (c : α) :
    Filter.Tendsto (fun n : ℕ ↦ ((κ ^ n : Kernel α α) ∘ₘ ν).real {c}) Filter.atTop
      (nhds (μ.real {c})) := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨k, hk0, hk⟩ := exists_pow_forall_apply_singleton_ne_zero hbb hb
  obtain ⟨m, hm, hpos⟩ := exists_forall_le_real_singleton hk
  exact hμ.tendsto_pow_comp_real_singleton_of_pow ν hk0 hm hpos c

end Convergence

end Finite

end ProbabilityTheory.Kernel
