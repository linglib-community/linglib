/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Processing.LanguageModel.Tight
public import Mathlib.Computability.MyhillNerode

/-!
# Finite-state language models

The models `M.after x`, for `x` a prefix, are the states of an autoregressive sequence model: a
symbol `a` leads from `M.after x` to `M.after (x ++ [a])`, and the next symbol is drawn from the law
that the state gives to the empty prefix. A model has finitely many states exactly when its
next-symbol laws are read off the state of a deterministic finite automaton. The string laws of
these models that are probability measures are those with finitely many residuals, the counterpart
for measures of the Myhill–Nerode theorem, and the strings of positive probability then form a
regular language. A model with finitely many states is *tight* exactly when a string can be
completed from every state that is reached with positive probability.

In a *stochastic* finite-state sequence model the state is not determined by the symbols generated
so far: each state gives a probability to every pair of a symbol and a next state, so one symbol may
lead to several states. The probability of a string is the sum, over the paths that spell it, of
their probabilities. With finitely many states, the model generates a finite string with probability
one exactly when every accessible state is co-accessible: from every state that is reached with
positive probability, a state at which the string can end is reached with positive probability.

## Main definitions

* `StochasticFiniteStateSequenceModel`: an initial law on states and a kernel from states to pairs
  of a symbol and a next state, or the end of the string.
* `StochasticFiniteStateSequenceModel.transition`: the chain on states.
* `StochasticFiniteStateSequenceModel.stringLaw`: the law of the string generated from a state.
* `StochasticFiniteStateSequenceModel.stringMeasure`: the law of the string generated from the
  initial law.

## Main results

* `AutoregressiveSequenceModel.finite_range_after_iff`: a model has finitely many states exactly
  when a deterministic finite automaton computes its next-symbol laws.
* `AutoregressiveSequenceModel.finite_range_residual_iff`: a probability measure on strings has
  finitely many residuals exactly when it is the string law of a model with finitely many states.
* `AutoregressiveSequenceModel.isRegular_setOf_ne_zero`: the support of a measure on strings with
  finitely many residuals is a regular language.
* `AutoregressiveSequenceModel.isTight_iff_of_finite_range_after`: a model with finitely many states
  is tight exactly when every state reached with positive probability can end.
* `StochasticFiniteStateSequenceModel.stringLaw_nil`,
  `StochasticFiniteStateSequenceModel.stringLaw_cons`: the probability of a string, by recursion on
  the string.
* `StochasticFiniteStateSequenceModel.isProbabilityMeasure_stringMeasure_iff`: with finitely many
  states, the string law is a probability measure exactly when every accessible state is
  co-accessible.

## Implementation notes

The source of the stochastic finite-state sequence models gives a transition matrix for each symbol
and a vector of termination probabilities. Here they are one kernel from states, whose value at `s`
gives `some (a, t)` the entry at `s` and `t` of the matrix of `a`, and `none` the termination
probability of `s`. The recursion for the probability of a string is then the product of matrices in
the source.

The deterministic automata are given by a transition function and an initial state, since mathlib's
`DFA` carries a set of accepting states that has no role here.

## References

* [denis-esposito-2008]
* [du-etal-2023]
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

universe u

namespace AutoregressiveSequenceModel

variable {α : Type u} [MeasurableSpace α] {M : AutoregressiveSequenceModel α}

/-- A model has finitely many states exactly when a deterministic finite automaton computes its
next-symbol laws. -/
theorem finite_range_after_iff : (Set.range M.after).Finite ↔
    ∃ (σ : Type u) (_ : Finite σ) (step : σ → α → σ) (start : σ) (out : σ → Measure (Option α)),
      ∀ x, M.next x = out (x.foldl step start) := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, _, step, start, out, h⟩ ↦ ?_⟩
  · let step (s : Set.range M.after) (a : α) : Set.range M.after :=
      ⟨s.1.after [a], s.2.elim fun x hx ↦ ⟨x ++ [a], by rw [← hx, after_after]⟩⟩
    have hstep (x : List α) : (x.foldl step ⟨M, [], M.after_nil⟩).1 = M.after x := by
      induction x using List.reverseRecOn with
      | nil => simp
      | append_singleton x a ih => simp [step, ih]
    exact ⟨_, h, step, ⟨M, [], M.after_nil⟩, fun s ↦ s.1.next [], fun x ↦ by simp [hstep]⟩
  · have hM : M.after.FactorsThrough (List.foldl step start) := fun x y hxy ↦
      AutoregressiveSequenceModel.ext <| Kernel.ext fun u ↦ by
        simp only [next_after, h, List.foldl_append, hxy]
    rw [← hM.extend_comp fun _ ↦ M, Set.range_comp]
    exact (Set.toFinite _).image _

variable [Countable α] [MeasurableSingletonClass α]

/-- A probability measure on strings has finitely many residuals exactly when it is the string law
of a model with finitely many states. -/
theorem finite_range_residual_iff {μ : Measure (List α)} [IsProbabilityMeasure μ] :
    (Set.range μ.residual).Finite ↔
      ∃ M : AutoregressiveSequenceModel α, M.stringMeasure = μ ∧ (Set.range M.after).Finite := by
  constructor
  · refine fun h ↦ ⟨ofMeasure μ, stringMeasure_ofMeasure μ, (h.image ofMeasure).subset ?_⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, ofMeasure_residual μ x⟩
  · rintro ⟨M, rfl, h⟩
    have hM := M.isTight_iff_isProbabilityMeasure.2 inferInstance
    refine ((h.image stringMeasure).insert 0).subset ?_
    rintro _ ⟨x, rfl⟩
    rcases eq_or_ne (M.prefixProb x) 0 with hx | hx
    · exact .inl (Measure.residual_eq_zero_iff.2 (by rw [hM.stringMeasure_cylinder, hx]))
    · exact .inr ⟨_, ⟨x, rfl⟩, (hM.residual_stringMeasure hx).symm⟩

omit [Countable α] in
/-- The support of a finite measure on strings with finitely many residuals is a regular
language. -/
theorem isRegular_setOf_ne_zero {μ : Measure (List α)} [IsFiniteMeasure μ]
    (h : (Set.range μ.residual).Finite) : Language.IsRegular {w : List α | μ {w} ≠ 0} := by
  refine .of_finite_range_leftQuotient
    ((h.image fun ν ↦ ({w | ν {w} ≠ 0} : Language α)).subset ?_)
  rintro _ ⟨c, rfl⟩
  refine ⟨_, ⟨c, rfl⟩, Set.ext fun w ↦ ?_⟩
  change μ.residual c {w} ≠ 0 ↔ μ {c ++ w} ≠ 0
  simp [Measure.residual_eq_smul, measure_ne_top,
    (List.measurableEmbedding_append_left c).comap_apply]

/-- A model with finitely many states is tight exactly when some string has positive probability
after every prefix of positive probability ([du-etal-2023], Theorem 5.3). -/
theorem isTight_iff_of_finite_range_after (h : (Set.range M.after).Finite) :
    M.IsTight ↔ ∀ x, M.prefixProb x ≠ 0 → ∃ z, (M.after x).stringProb z ≠ 0 := by
  rw [IsTight, Kernel.iInf_pow_apply_univ_eq_zero_iff]
  · simp [accessible_step_iff, step_univ, ENNReal.sub_lt_self_iff, pos_iff_ne_zero, prefixProb,
      stringProb]
  · refine (h.image fun N n ↦ (N.step ^ n) [] Set.univ).subset ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, funext fun n ↦ (M.pow_step_apply_univ n x).symm⟩

end AutoregressiveSequenceModel

/-! ### Stochastic finite-state sequence models -/

/-- A stochastic finite-state sequence model: a law of the initial state, and from each state a law
of the next symbol together with the state it leads to, or of the end of the string
([du-etal-2023], Definition 5.1). -/
structure StochasticFiniteStateSequenceModel (α S : Type*) [MeasurableSpace α]
    [MeasurableSpace S] where
  /-- The law of the initial state. -/
  start : Measure S
  /-- The law of the next symbol and state, `none` marking the end of the string. -/
  next : Kernel S (Option (α × S))
  [isProbabilityMeasure_start : IsProbabilityMeasure start]
  [isMarkovKernel_next : IsMarkovKernel next]

namespace StochasticFiniteStateSequenceModel

variable {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]
  (M : StochasticFiniteStateSequenceModel α S)

attribute [instance] isProbabilityMeasure_start isMarkovKernel_next

/-- The chain on states, which stops when the string ends. -/
noncomputable def transition : Kernel S S := (M.next.comapRight .some).map Prod.snd

/-- The chain on the string generated so far and the current state. -/
noncomputable def step : Kernel (List α × S) (List α × S) :=
  (Kernel.id ×ₖ (M.next.comapRight .some).comap Prod.snd measurable_snd).map
    fun p ↦ (p.1.1 ++ [p.2.1], p.2.2)

private theorem measurable_move :
    Measurable fun p : (List α × S) × (α × S) ↦ (p.1.1 ++ [p.2.1], p.2.2) :=
  (measurable_concat.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

private theorem measurable_move_right (p : List α × S) :
    Measurable fun q : α × S ↦ (p.1 ++ [q.1], q.2) :=
  measurable_move.comp (measurable_prodMk_left (x := p))

theorem transition_apply (s : S) : M.transition s = ((M.next s).comap some).map Prod.snd := by
  rw [transition, Kernel.map_apply _ measurable_snd, Kernel.comapRight_apply]

theorem transition_univ (s : S) : M.transition s Set.univ = 1 - M.next s {none} := by
  rw [transition, Kernel.map_apply' _ measurable_snd _ .univ, Set.preimage_univ,
    Kernel.comapRight_some_apply_univ]

theorem step_apply (p : List α × S) :
    M.step p = ((M.next p.2).comap some).map fun q ↦ (p.1 ++ [q.1], q.2) := by
  rw [step, Kernel.map_apply _ measurable_move, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map measurable_move measurable_prodMk_left, Kernel.comap_apply,
    Kernel.comapRight_apply]
  rfl

theorem step_univ (p : List α × S) : M.step p Set.univ = 1 - M.next p.2 {none} := by
  rw [step_apply, Measure.map_apply (measurable_move_right p) .univ, Set.preimage_univ,
    ← Kernel.comapRight_some_apply_univ, Kernel.comapRight_apply]

instance : IsSubMarkovKernel M.transition :=
  ⟨fun s ↦ (M.transition_univ s).trans_le tsub_le_self⟩

instance : IsSubMarkovKernel M.step := ⟨fun p ↦ (M.step_univ p).trans_le tsub_le_self⟩

/-- The law of the string generated from a state. -/
noncomputable def stringLaw : Kernel S (List α) :=
  (M.step.stoppedLaw.comap (Prod.mk []) measurable_prodMk_left).map Prod.fst

/-- The law of the string generated from the initial law. -/
noncomputable def stringMeasure : Measure (List α) := M.stringLaw ∘ₘ M.start

theorem stringLaw_apply (s : S) {A : Set (List α)} (hA : MeasurableSet A) :
    M.stringLaw s A = M.step.stoppedLaw ([], s) (Prod.fst ⁻¹' A) := by
  rw [stringLaw, Kernel.map_apply' _ measurable_fst _ hA, Kernel.comap_apply]

/-- The string generated from a state is finite with the probability that the chain on states
stops. -/
theorem stringLaw_univ (s : S) : M.stringLaw s Set.univ = M.transition.stoppedLaw s Set.univ := by
  have h := M.step.stoppedLaw_map (η := M.transition) measurable_snd (fun p ↦ by
    rw [transition_apply, step_apply, Measure.map_map measurable_snd (measurable_move_right p)]
    rfl) ([], s)
  rw [M.stringLaw_apply s .univ, h, Measure.map_apply measurable_snd .univ, Set.preimage_univ,
    Set.preimage_univ]

theorem stoppedLaw_step (c : List α) (s : S) :
    M.step.stoppedLaw (c, s) = (M.step.stoppedLaw ([], s)).map (Prod.map (c ++ ·) id) := by
  have hf : Measurable (Prod.map (c ++ ·) id : List α × S → List α × S) :=
    (measurable_append_left c).prodMap measurable_id
  simpa using M.step.stoppedLaw_map (η := M.step) hf (fun p ↦ by
    rw [step_apply, step_apply, Measure.map_map hf (measurable_move_right p)]
    simp [Function.comp_def]) ([], s)

/-- The string generated from `s` is empty when it ends at once, and otherwise begins with a symbol
and continues as a string generated from the state that the symbol leads to. -/
theorem stringLaw_apply_eq_add (s : S) {A : Set (List α)} (hA : MeasurableSet A) :
    M.stringLaw s A = A.indicator (fun _ ↦ M.next s {none}) [] +
      ∫⁻ q, M.stringLaw q.2 {x | q.1 :: x ∈ A} ∂(M.next s).comap some := by
  rw [M.stringLaw_apply s hA, M.step.stoppedLaw_apply_eq_add ([], s) (measurable_fst hA)]
  congr 1
  · simp only [Set.indicator, Set.mem_preimage]
    rw [step_univ, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    rfl
  · rw [step_apply, lintegral_map (Kernel.measurable_coe _ (measurable_fst hA))
      (measurable_move_right _)]
    refine lintegral_congr fun q ↦ ?_
    have hq : MeasurableSet {x | q.1 :: x ∈ A} := measurable_append_left [q.1] hA
    rw [stoppedLaw_step, Measure.map_apply ((measurable_append_left _).prodMap measurable_id)
      (measurable_fst hA), M.stringLaw_apply _ hq]
    rfl

theorem stringLaw_nil [MeasurableSingletonClass α] (s : S) :
    M.stringLaw s {[]} = M.next s {none} := by
  simp [M.stringLaw_apply_eq_add s (measurableSet_singleton _)]

/-- The probability of `a :: x` from `s` is the sum over the states `t` of the probability that `s`
generates `a` and leads to `t`, times the probability of `x` from `t` ([du-etal-2023], the
probability of a string as a product of transition matrices). -/
theorem stringLaw_cons [MeasurableSingletonClass α] [MeasurableSingletonClass S] [Countable S]
    (s : S) (a : α) (x : List α) :
    M.stringLaw s {a :: x} = ∑' t, M.next s {some (a, t)} * M.stringLaw t {x} := by
  have hq (q : α × S) : M.stringLaw q.2 {y | q.1 :: y ∈ ({a :: x} : Set (List α))} =
      (Set.range (Prod.mk a)).indicator (fun q ↦ M.stringLaw q.2 {x}) q := by
    obtain ⟨b, t⟩ := q
    by_cases h : b = a
    · simp [h]
    · simp [h, Ne.symm h]
  have hc := Set.countable_range (Prod.mk a : S → α × S)
  rw [M.stringLaw_apply_eq_add s (measurableSet_singleton _)]
  simp_rw [hq]
  rw [lintegral_indicator hc.measurableSet, lintegral_countable _ hc,
    tsum_range (fun q ↦ M.stringLaw q.2 {x} * ((M.next s).comap some) {q})
      (Prod.mk_right_injective a)]
  simp [MeasurableEmbedding.some.comap_apply, mul_comm]

/-- The string is finite, or the chain on states never stops. -/
theorem stringMeasure_univ_add_lintegral_iInf :
    M.stringMeasure Set.univ + ∫⁻ s, ⨅ n, (M.transition ^ n) s Set.univ ∂M.start = 1 := by
  rw [stringMeasure, Measure.bind_apply .univ (Kernel.aemeasurable _),
    ← lintegral_add_left (Kernel.measurable_coe _ .univ)]
  simp_rw [stringLaw_univ, Kernel.stoppedLaw_univ_add_iInf]
  simp

/-- With finitely many states the string law is a probability measure exactly when every accessible
state is co-accessible ([du-etal-2023], Theorem 5.3). -/
theorem isProbabilityMeasure_stringMeasure_iff [Finite S] [MeasurableSingletonClass S] :
    IsProbabilityMeasure M.stringMeasure ↔ ∀ s, M.start {s} ≠ 0 → ∀ t, M.transition.Accessible s t →
      ∃ r, M.transition.Accessible t r ∧ M.next r {none} ≠ 0 := by
  have h1 := M.stringMeasure_univ_add_lintegral_iInf
  have h2 : IsProbabilityMeasure M.stringMeasure ↔
      ∫⁻ s, ⨅ n, (M.transition ^ n) s Set.univ ∂M.start = 0 := by
    rw [isProbabilityMeasure_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by rwa [h, add_zero] at h1⟩
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 ((h ▸ h1).trans (add_zero 1).symm)
  rw [h2, lintegral_eq_zero_iff (.iInf fun n ↦ (M.transition ^ n).measurable_coe .univ),
    Filter.EventuallyEq, ae_iff_of_countable]
  have hstop (r : S) : M.next r {none} ≠ 0 ↔ M.transition r Set.univ < 1 := by
    simp [transition_univ, ENNReal.sub_lt_self_iff, pos_iff_ne_zero]
  simp_rw [hstop]
  exact forall₂_congr fun s _ ↦
    Kernel.iInf_pow_apply_univ_eq_zero_iff ((Set.toFinite _).image _)

end StochasticFiniteStateSequenceModel
