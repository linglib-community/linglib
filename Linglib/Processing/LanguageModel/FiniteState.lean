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

After a prefix, a stochastic model determines the joint probability of the prefix and each state,
and each symbol acts linearly on these *forward* probabilities. They play the part of the state of a
deterministic automaton, although there may be infinitely many of them, and they turn a stochastic
model into an autoregressive one with the same string law. In the other direction, an autoregressive
model with finitely many states has the string law of a stochastic finite-state model. The strings
that a stochastic model with finitely many states generates with positive probability form a regular
language.

## Main definitions

* `StochasticFiniteStateSequenceModel`: an initial law on states and a kernel from states to pairs
  of a symbol and a next state, or the end of the string.
* `StochasticFiniteStateSequenceModel.transition`: the chain on states.
* `StochasticFiniteStateSequenceModel.stringLaw`: the law of the string generated from a state.
* `StochasticFiniteStateSequenceModel.stringMeasure`: the law of the string generated from the
  initial law.
* `StochasticFiniteStateSequenceModel.emit`: the transitions that generate a given symbol.
* `StochasticFiniteStateSequenceModel.forward`: the joint probability of a prefix and the state
  after it.
* `StochasticFiniteStateSequenceModel.autoregressive`: the autoregressive model of a stochastic
  finite-state model.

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
* `StochasticFiniteStateSequenceModel.comap_append_left_stringMeasure`: the strings that extend a
  prefix continue as strings generated from the state after it.
* `StochasticFiniteStateSequenceModel.stringMeasure_autoregressive`: a stochastic finite-state model
  and its autoregressive model have the same string law.
* `StochasticFiniteStateSequenceModel.isRegular_setOf_stringMeasure_ne_zero`: the support of the
  string law of a model with finitely many states is a regular language.
* `AutoregressiveSequenceModel.exists_stochastic_stringMeasure_eq`: the string law of an
  autoregressive model with finitely many states is that of a stochastic finite-state model.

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
* [svete-etal-2024]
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

/-- One state leads to another when some symbol does. -/
theorem transition_singleton_ne_zero_iff [Countable α] [MeasurableSingletonClass S] {s t : S} :
    M.transition s {t} ≠ 0 ↔ ∃ a, M.next s {some (a, t)} ≠ 0 := by
  have h : some '' (Prod.snd ⁻¹' {t}) = ⋃ a : α, {some (a, t)} := by
    ext o
    simp [eq_comm]
  rw [transition_apply, Measure.map_apply measurable_snd (measurableSet_singleton t),
    MeasurableEmbedding.some.comap_apply, h, Ne, measure_iUnion_null_iff, not_forall]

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

/-! ### The states after a prefix -/

section Forward

variable [MeasurableSingletonClass α]

private theorem measurableEmbedding_some_prodMk (a : α) :
    MeasurableEmbedding fun t : S ↦ some (a, t) :=
  MeasurableEmbedding.some.comp (measurableEmbedding_prodMk_left a)

/-- The transitions that generate the symbol `a`. -/
noncomputable def emit (a : α) : Kernel S S :=
  M.next.comapRight (measurableEmbedding_some_prodMk a)

theorem emit_apply (a : α) (s : S) (A : Set S) :
    M.emit a s A = M.next s ((fun t ↦ some (a, t)) '' A) := by
  rw [emit, Kernel.comapRight_apply, (measurableEmbedding_some_prodMk a).comap_apply]

theorem comapRight_cons_stringLaw (a : α) :
    M.stringLaw.comapRight (List.measurableEmbedding_cons a) = M.stringLaw ∘ₖ M.emit a := by
  refine Kernel.ext fun s ↦ Measure.ext fun A hA ↦ ?_
  have he := measurableEmbedding_prodMk_left (β := S) a
  have hq (q : α × S) : M.stringLaw q.2 {y | q.1 :: y ∈ (a :: ·) '' A} =
      (Set.range (Prod.mk a)).indicator (fun q ↦ M.stringLaw q.2 A) q := by
    obtain ⟨b, t⟩ := q
    by_cases h : b = a
    · simp [h]
    · simp [Ne.symm h]
  rw [Kernel.comapRight_apply' _ _ _ hA, M.stringLaw_apply_eq_add s
    ((List.measurableEmbedding_cons a).measurableSet_image' hA), Kernel.comp_apply' _ _ _ hA]
  simp_rw [hq]
  rw [lintegral_indicator he.measurableSet_range, ← he.map_comap, he.lintegral_map,
    emit, Kernel.comapRight_apply, Measure.comap_comap he.measurableSet_image'
      MeasurableEmbedding.some.injective MeasurableEmbedding.some.measurableSet_image']
  simp [Function.comp_def]

/-- The probability of `a :: x` from `s` is the sum over the states `t` of the probability that `s`
generates `a` and leads to `t`, times the probability of `x` from `t` ([du-etal-2023], the
probability of a string as a product of transition matrices). -/
theorem stringLaw_cons [MeasurableSingletonClass S] [Countable S] (s : S) (a : α) (x : List α) :
    M.stringLaw s {a :: x} = ∑' t, M.next s {some (a, t)} * M.stringLaw t {x} := by
  have h := congr($(M.comapRight_cons_stringLaw a) s {x})
  rw [Kernel.comapRight_apply' _ _ _ (measurableSet_singleton _), Set.image_singleton,
    Kernel.comp_apply' _ _ _ (measurableSet_singleton _), lintegral_countable'] at h
  simp [h, emit_apply, mul_comm]

/-- The joint probability of generating the prefix `x` and being in a state after it: the forward
probabilities of `x`. -/
noncomputable def forward (x : List α) : Measure S := x.foldl (fun μ a ↦ M.emit a ∘ₘ μ) M.start

@[simp] theorem forward_nil : M.forward [] = M.start := by
  rw [forward, List.foldl_nil]

@[simp] theorem forward_concat (x : List α) (a : α) :
    M.forward (x ++ [a]) = M.emit a ∘ₘ M.forward x := by
  simp [forward]

theorem forward_concat_singleton [Fintype S] [MeasurableSingletonClass S] (x : List α) (a : α)
    (t : S) : M.forward (x ++ [a]) {t} = ∑ s, M.forward x {s} * M.next s {some (a, t)} := by
  simp [Measure.comp_apply_singleton, emit_apply]

/-- The strings that extend `x` continue as strings generated from the state after `x`. -/
theorem comap_append_left_stringMeasure (x : List α) :
    M.stringMeasure.comap (x ++ ·) = M.stringLaw ∘ₘ M.forward x := by
  suffices h : ∀ μ : Measure S, (M.stringLaw ∘ₘ μ).comap (x ++ ·) =
      M.stringLaw ∘ₘ x.foldl (fun μ a ↦ M.emit a ∘ₘ μ) μ by rw [stringMeasure, h, forward]
  induction x with
  | nil => intro μ; simp
  | cons a x ih =>
    intro μ
    rw [List.foldl_cons, ← ih, Measure.comp_assoc, ← comapRight_cons_stringLaw,
      ← Measure.comap_comp,
      Measure.comap_comap (List.measurableEmbedding_append_left x).measurableSet_image'
        (List.measurableEmbedding_cons a).injective
        (List.measurableEmbedding_cons a).measurableSet_image']
    rfl

theorem stringMeasure_singleton (x : List α) :
    M.stringMeasure {x} = ∫⁻ s, M.next s {none} ∂M.forward x := by
  have h := congr($(M.comap_append_left_stringMeasure x) {[]})
  rw [(List.measurableEmbedding_append_left x).comap_apply,
    Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)] at h
  simpa [stringLaw_nil] using h

theorem forward_univ_le_one (x : List α) : M.forward x Set.univ ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [forward_concat, Measure.bind_apply .univ (Kernel.aemeasurable _)]
    refine (lintegral_mono fun s ↦ ?_).trans (lintegral_one.trans_le ih)
    exact (M.emit_apply a s _).trans_le prob_le_one

instance (x : List α) : IsFiniteMeasure (M.forward x) :=
  ⟨(M.forward_univ_le_one x).trans_lt ENNReal.one_lt_top⟩

theorem forward_concat_real_singleton [Fintype S] [MeasurableSingletonClass S] (x : List α) (a : α)
    (t : S) : (M.forward (x ++ [a])).real {t} =
      ∑ s, (M.forward x).real {s} * (M.next s).real {some (a, t)} := by
  rw [measureReal_def, forward_concat_singleton, ENNReal.toReal_sum fun s _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, measureReal_def]

theorem forward_real_le_one (x : List α) (A : Set S) : (M.forward x).real A ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ A)).trans (M.forward_univ_le_one x))

/-- The strings generated by a model with finitely many states with positive probability form a
regular language. -/
theorem isRegular_setOf_stringMeasure_ne_zero [Finite S] [MeasurableSingletonClass S] :
    Language.IsRegular {w : List α | M.stringMeasure {w} ≠ 0} := by
  refine .of_finite_range_leftQuotient ((Set.toFinite (Set.range fun A : Set S ↦
    ({w | ∃ s ∈ A, M.stringLaw s {w} ≠ 0} : Language α))).subset ?_)
  rintro _ ⟨x, rfl⟩
  refine ⟨{s | M.forward x {s} ≠ 0}, Set.ext fun w ↦ ?_⟩
  have h := congr($(M.comap_append_left_stringMeasure x) {w})
  rw [(List.measurableEmbedding_append_left x).comap_apply, Set.image_singleton,
    Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)] at h
  change _ ↔ M.stringMeasure {x ++ w} ≠ 0
  rw [h, Ne, lintegral_eq_zero_iff (Kernel.measurable_coe _ (measurableSet_singleton _)),
    Filter.EventuallyEq, ae_iff_of_countable]
  simp

variable [Countable α]

omit [MeasurableSingletonClass α] [Countable α] in
private theorem measurable_map_fst :
    Measurable (Option.map Prod.fst : Option (α × S) → Option α) :=
  measurable_option_iff.2 (measurable_some.comp measurable_fst)

open Classical in
/-- The autoregressive model of a stochastic finite-state model: after a prefix of positive
probability, the law of the next symbol from the state after the prefix, conditioned on the
prefix, and the end of the string after any other prefix. -/
noncomputable def autoregressive : AutoregressiveSequenceModel α where
  next := .ofFunOfCountable fun x ↦ if M.forward x = 0 then .dirac none
    else (M.next ∘ₘ (M.forward x)[|Set.univ]).map (Option.map Prod.fst)
  isMarkovKernel_next := ⟨fun x ↦ by
    rw [Kernel.ofFunOfCountable_apply]
    split_ifs with h
    · infer_instance
    · have : IsProbabilityMeasure ((M.forward x)[|Set.univ]) :=
        cond_isProbabilityMeasure (by simpa using h)
      infer_instance⟩

/-- The next symbol has the joint probability with the prefix that the states after the prefix
give it. -/
theorem forward_univ_mul_next_autoregressive (x : List α) (o : Option α) :
    M.forward x Set.univ * M.autoregressive.next x {o} =
      ∫⁻ s, M.next s (Option.map Prod.fst ⁻¹' {o}) ∂M.forward x := by
  have hm := measurable_map_fst (α := α) (S := S)
  rcases eq_or_ne (M.forward x) 0 with h | h
  · simp [h]
  have h0 : M.forward x Set.univ ≠ 0 := by simpa using h
  have hn : M.autoregressive.next x =
      (M.next ∘ₘ (M.forward x)[|Set.univ]).map (Option.map Prod.fst) := by
    rw [autoregressive, Kernel.ofFunOfCountable_apply, ite_eq_right h]
  rw [hn, Measure.map_apply hm (measurableSet_singleton _),
    Measure.bind_apply (hm (measurableSet_singleton _)) (Kernel.aemeasurable _),
    ProbabilityTheory.cond,
    Measure.restrict_univ, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]

/-- The probability that a string begins with `x` is the total forward probability of `x`. -/
theorem prefixProb_autoregressive (x : List α) :
    M.autoregressive.prefixProb x = M.forward x Set.univ := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [AutoregressiveSequenceModel.prefixProb_concat, ih, forward_univ_mul_next_autoregressive,
      forward_concat, Measure.bind_apply .univ (Kernel.aemeasurable _)]
    refine lintegral_congr fun s ↦ ?_
    rw [emit_apply]
    congr 1
    ext o
    cases o <;> simp [Prod.ext_iff, eq_comm]

/-- A stochastic finite-state model and its autoregressive model generate the same strings with
the same probabilities. -/
theorem stringMeasure_autoregressive : M.autoregressive.stringMeasure = M.stringMeasure :=
  Measure.ext_of_singleton fun x ↦ by
    rw [AutoregressiveSequenceModel.stringMeasure_singleton,
      AutoregressiveSequenceModel.stringProb, prefixProb_autoregressive,
      forward_univ_mul_next_autoregressive, stringMeasure_singleton]
    congr! with s
    ext o
    cases o <;> simp

end Forward

end StochasticFiniteStateSequenceModel

namespace AutoregressiveSequenceModel

variable {α : Type u} [MeasurableSpace α] {M : AutoregressiveSequenceModel α}
  [Countable α] [MeasurableSingletonClass α]

/-- The string law of a model with finitely many states is the string law of a stochastic
finite-state model. -/
theorem exists_stochastic_stringMeasure_eq (h : (Set.range M.after).Finite) :
    ∃ (S : Type u) (_ : Finite S) (_ : MeasurableSpace S) (_ : DiscreteMeasurableSpace S)
      (N : StochasticFiniteStateSequenceModel α S), N.stringMeasure = M.stringMeasure := by
  let _ : MeasurableSpace (Set.range M.after) := ⊤
  have : Finite (Set.range M.after) := h
  let st (x : List α) : Set.range M.after := ⟨M.after x, x, rfl⟩
  let step (s : Set.range M.after) (a : α) : Set.range M.after :=
    ⟨s.1.after [a], s.2.elim fun x hx ↦ ⟨x ++ [a], by rw [← hx, after_after]⟩⟩
  let N : StochasticFiniteStateSequenceModel α (Set.range M.after) :=
    { start := .dirac (st [])
      next := .ofFunOfCountable fun s ↦ (s.1.next []).map (Option.map fun a ↦ (a, step s a))
      isMarkovKernel_next := ⟨fun s ↦
        by rw [Kernel.ofFunOfCountable_apply]; infer_instance⟩ }
  have hnext (x : List α) (A : Set (Option (α × Set.range M.after))) (hA : MeasurableSet A) :
      N.next (st x) A = M.next x (Option.map (fun a ↦ (a, st (x ++ [a]))) ⁻¹' A) := by
    change ((M.after x).next []).map _ A = _
    rw [Measure.map_apply .of_discrete hA]
    simp [step, st]
  have hfwd (x : List α) : N.forward x = M.prefixProb x • .dirac (st x) := by
    induction x using List.reverseRecOn with
    | nil => simp [N]
    | append_singleton x a ih =>
      rw [N.forward_concat, ih, Measure.comp_smul, Measure.dirac_bind (Kernel.measurable _),
        prefixProb_concat, mul_smul]
      congr 1
      refine Measure.ext_of_singleton fun t ↦ ?_
      rw [N.emit_apply, Set.image_singleton, hnext _ _ (measurableSet_singleton _)]
      by_cases ht : st (x ++ [a]) = t
      · subst ht
        simp
        congr 1
        ext o
        cases o <;> simp +contextual
      · simp [ht]
        refine measure_mono_null (t := ∅) ?_ measure_empty
        rintro (_ | b) hb
        · simp at hb
        · simp at hb; exact ht (hb.1 ▸ hb.2)
  refine ⟨_, h, ⊤, inferInstance, N, Measure.ext_of_singleton fun x ↦ ?_⟩
  rw [N.stringMeasure_singleton, hfwd, lintegral_smul_measure, lintegral_dirac,
    hnext _ _ (measurableSet_singleton _), M.stringMeasure_singleton, stringProb, smul_eq_mul]
  congr 2
  ext o
  cases o <;> simp

end AutoregressiveSequenceModel
