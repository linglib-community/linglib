/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Surprisal
public import Linglib.Core.MeasureTheory.Constructions.List
public import Linglib.Core.Probability.Kernel.SubMarkov
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Autoregressive sequence models

An autoregressive sequence model over an alphabet `α` gives, after every prefix, a distribution
over the next symbol or the end of the string, `none`. The probability that a string begins with a
prefix is the product of the conditional probabilities along it, and the probability of the string
itself multiplies in the probability of ending after it. Prefixes act on a model by starting it
after the prefix.

A model is a chain on prefixes that may stop: from a prefix the chain appends the next symbol, or
stops there when the string ends. The probability of continuing a prefix with a string of length `n`
is an entry of the `n`th power of the step, and the model after a prefix is the same chain started
at the prefix. The string law of the model is the law of the prefix at which the chain stops. It
gives a string its string probability, and over a countable alphabet the part of it carried by the
strings extending a prefix is the string law of the model after the prefix, scaled by the
probability of the prefix.

## Main definitions

* `AutoregressiveSequenceModel α`: a Markov kernel from prefixes to the next symbol or the end.
* `condPrefixProb`, `prefixProb`, `stringProb`: the probability that the continuation of a context
  begins with a string, that a string begins with a prefix, and of a string itself.
* `after`: the model after a context.
* `step`: the chain on prefixes that appends the next symbol or stops.
* `stringMeasure`: the law of the generated string.

## Main results

* `AutoregressiveSequenceModel.condPrefixProb_eq_prod`: the conditional prefix probability is the
  product of the conditional probabilities of the symbols.
* `AutoregressiveSequenceModel.after_after`: the model after `c` and then after `c'` is the model
  after `c ++ c'`.
* `AutoregressiveSequenceModel.pow_step_apply_singleton`: the probability of continuing `c` with `x`
  is the probability that the chain leads from `c` to `c ++ x`.
* `AutoregressiveSequenceModel.step_append`: the model after `c` is the chain started at `c`.
* `AutoregressiveSequenceModel.stringMeasure_singleton`: the string law gives a string its string
  probability.
* `AutoregressiveSequenceModel.comap_append_left_stringMeasure`: the pullback of the string law
  along `x ++ ·` is the string law of the model after `x`, scaled by the prefix probability of `x`.

## Implementation notes

The alphabet is any measurable space; [du-etal-2023] take it finite. Prefixes carry the σ-algebra of
lists, so that the distribution of the next symbol depends measurably on the symbols before it.

The surprisal of a string counts the end of the string, so that it is the negative logarithm of the
probability of the string rather than of its prefix probability.

## References

* [du-etal-2023]
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- An autoregressive sequence model over the alphabet `α`: after each prefix, a distribution over
the next symbol, or the end of the string, `none`. -/
@[ext]
structure AutoregressiveSequenceModel (α : Type*) [MeasurableSpace α] where
  /-- The distribution of what follows a prefix. -/
  next : Kernel (List α) (Option α)
  [isMarkovKernel_next : IsMarkovKernel next]

namespace AutoregressiveSequenceModel

attribute [instance] isMarkovKernel_next

variable {α : Type*} [MeasurableSpace α] (M : AutoregressiveSequenceModel α)

/-! ### Prefix and string probabilities -/

/-- The probability that the continuation of the context `c` begins with `x`: the product of the
conditional probabilities along `x`. -/
noncomputable def condPrefixProb : List α → List α → ℝ≥0∞
  | _, [] => 1
  | c, a :: x => M.next c {some a} * condPrefixProb (c ++ [a]) x

@[simp] theorem condPrefixProb_nil (c : List α) : M.condPrefixProb c [] = 1 := rfl

@[simp] theorem condPrefixProb_cons (c : List α) (a : α) (x : List α) :
    M.condPrefixProb c (a :: x) = M.next c {some a} * M.condPrefixProb (c ++ [a]) x := rfl

theorem toReal_condPrefixProb_cons (c : List α) (a : α) (x : List α) :
    (M.condPrefixProb c (a :: x)).toReal =
      (M.next c).real {some a} * (M.condPrefixProb (c ++ [a]) x).toReal := by
  rw [condPrefixProb_cons, ENNReal.toReal_mul, measureReal_def]

/-- A property of contexts that each symbol of positive conditional probability preserves holds
after every continuation of positive conditional probability. -/
theorem induction_of_condPrefixProb_ne_zero {P : List α → Prop}
    (step : ∀ c a, P c → M.next c {some a} ≠ 0 → P (c ++ [a])) {c x : List α} (hc : P c)
    (h : M.condPrefixProb c x ≠ 0) : P (c ++ x) := by
  induction x generalizing c with
  | nil => simpa using hc
  | cons a x ih =>
    rw [condPrefixProb_cons] at h
    simpa using ih (step c a hc (left_ne_zero_of_mul h)) (right_ne_zero_of_mul h)

/-- The chain rule: a continuation begins with `x ++ y` when it begins with `x` and the
continuation of `c ++ x` begins with `y`. -/
theorem condPrefixProb_append (c x y : List α) :
    M.condPrefixProb c (x ++ y) = M.condPrefixProb c x * M.condPrefixProb (c ++ x) y := by
  induction x generalizing c with
  | nil => simp
  | cons a x ih => simp [ih, mul_assoc]

/-- The conditional prefix probability is the product of the conditional probabilities of the
symbols along the continuation. -/
theorem condPrefixProb_eq_prod (c x : List α) :
    M.condPrefixProb c x = ∏ i : Fin x.length, M.next (c ++ x.take i) {some x[i]} := by
  induction x generalizing c with
  | nil => simp
  | cons a x ih => simp [ih, Fin.prod_univ_succ]

/-- The surprisal of a continuation of positive probability, the negative log of its conditional
prefix probability, is the sum of the surprisals of its symbols. -/
theorem neg_log_condPrefixProb {c x : List α} (h : M.condPrefixProb c x ≠ 0) :
    -Real.log (M.condPrefixProb c x).toReal =
      ∑ i : Fin x.length, (surprisal (M.next (c ++ x.take i)) (some x[i])).toReal := by
  rw [condPrefixProb_eq_prod] at h ⊢
  rw [ENNReal.toReal_prod, Real.log_prod fun i _ ↦ ENNReal.toReal_ne_zero.2
    ⟨Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i), measure_ne_top _ _⟩,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (toReal_surprisal prob_le_one).symm

/-- The prefix probability of `x`: the probability that a generated string begins with `x`. -/
noncomputable def prefixProb (x : List α) : ℝ≥0∞ := M.condPrefixProb [] x

@[simp] theorem prefixProb_nil : M.prefixProb [] = 1 := rfl

theorem prefixProb_concat (x : List α) (a : α) :
    M.prefixProb (x ++ [a]) = M.prefixProb x * M.next x {some a} := by
  simp [prefixProb, condPrefixProb_append]

/-- The probability of generating exactly `x` is its prefix probability times the probability of
ending after it. -/
noncomputable def stringProb (x : List α) : ℝ≥0∞ := M.prefixProb x * M.next x {none}

/-- Models with the same next-symbol laws after the prefixes of positive probability give each
prefix the same probability. -/
theorem prefixProb_congr {M N : AutoregressiveSequenceModel α}
    (h : ∀ x, N.prefixProb x ≠ 0 → M.next x = N.next x) : M.prefixProb = N.prefixProb := by
  funext x
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    rw [prefixProb_concat, prefixProb_concat, ih]
    rcases eq_or_ne (N.prefixProb x) 0 with h0 | h0
    · simp [h0]
    · rw [h x h0]

/-! ### Continuations -/

/-- The model after the context `c`: after each prefix `u` it continues as the model does after
`c ++ u`. -/
noncomputable def after (c : List α) : AutoregressiveSequenceModel α where
  next := M.next.comap (c ++ ·) (measurable_append_left c)

@[simp] theorem next_after (c u : List α) : (M.after c).next u = M.next (c ++ u) := rfl

@[simp] theorem after_nil : M.after [] = M :=
  AutoregressiveSequenceModel.ext (Kernel.ext fun u ↦ by simp)

/-- The model after `c` and then after `c'` is the model after `c ++ c'`. -/
@[simp] theorem after_after (c c' : List α) : (M.after c).after c' = M.after (c ++ c') :=
  AutoregressiveSequenceModel.ext (Kernel.ext fun u ↦ by simp [List.append_assoc])

@[simp] theorem condPrefixProb_after (c c' z : List α) :
    (M.after c).condPrefixProb c' z = M.condPrefixProb (c ++ c') z := by
  induction z generalizing c' with
  | nil => simp
  | cons a z ih => simp [ih, List.append_assoc]

theorem prefixProb_after (c z : List α) : (M.after c).prefixProb z = M.condPrefixProb c z := by
  rw [prefixProb, condPrefixProb_after, List.append_nil]

theorem prefixProb_append (x z : List α) :
    M.prefixProb (x ++ z) = M.prefixProb x * (M.after x).prefixProb z := by
  rw [prefixProb, condPrefixProb_append, prefixProb_after, List.nil_append]
  rfl

theorem stringProb_append (x z : List α) :
    M.stringProb (x ++ z) = M.prefixProb x * (M.after x).stringProb z := by
  rw [stringProb, stringProb, prefixProb_append, next_after, mul_assoc]

theorem stringProb_cons (a : α) (x : List α) :
    M.stringProb (a :: x) = M.next [] {some a} * (M.after [a]).stringProb x := by
  simpa [prefixProb] using M.stringProb_append [a] x

theorem condPrefixProb_le_one (c x : List α) : M.condPrefixProb c x ≤ 1 := by
  induction x generalizing c with
  | nil => simp
  | cons a x ih => exact mul_le_one prob_le_one (ih _)

theorem prefixProb_ne_top (x : List α) : M.prefixProb x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (M.condPrefixProb_le_one [] x)

/-- The surprisal of a continuation, the negative log of its conditional prefix probability, is
the sum of the surprisals of its symbols. -/
theorem toENNReal_neg_log_condPrefixProb (c x : List α) :
    (-ENNReal.log (M.condPrefixProb c x)).toENNReal =
      ∑ i : Fin x.length, surprisal (M.next (c ++ x.take i)) (some x[i]) := by
  induction x generalizing c with
  | nil => simp
  | cons a x ih =>
    rw [condPrefixProb_cons, ENNReal.toENNReal_neg_log_mul (prob_le_one (μ := M.next c))
      (condPrefixProb_le_one _ _ _), ih]
    simp [Fin.sum_univ_succ, surprisal, List.append_assoc]

/-- A model whose every continuation has positive probability gives every prefix positive
probability. -/
theorem condPrefixProb_ne_zero (h : ∀ c a, M.next c {some a} ≠ 0) (c x : List α) :
    M.condPrefixProb c x ≠ 0 := by
  induction x generalizing c with
  | nil => simp
  | cons a x ih => exact mul_ne_zero (h c a) (ih _)

/-! ### The chain on prefixes -/

/-- One step of generation: from a prefix, append the next symbol, or stop when the string ends. -/
noncomputable def step : Kernel (List α) (List α) :=
  (Kernel.id ×ₖ M.next.comapRight .some).map fun p ↦ p.1 ++ [p.2]

theorem step_apply (c : List α) {s : Set (List α)} (hs : MeasurableSet s) :
    M.step c s = M.next c (some '' {a | c ++ [a] ∈ s}) := by
  have h := measurable_concat (α := α) hs
  rw [step, Kernel.map_apply' _ measurable_concat _ hs, Kernel.id_prod_apply' _ _ h,
    Kernel.comapRight_apply' _ _ _ (measurable_prodMk_left h)]
  rfl

theorem step_univ (c : List α) : M.step c Set.univ = 1 - M.next c {none} := by
  rw [step_apply _ _ .univ, ← Kernel.comapRight_some_apply_univ,
    Kernel.comapRight_apply' _ _ _ .univ]
  rfl

instance : IsSubMarkovKernel M.step := ⟨fun c ↦ (M.step_univ c).trans_le tsub_le_self⟩

/-- The chain stops at a prefix with the probability that the string ends after it. -/
theorem one_sub_step_univ (c : List α) : 1 - M.step c Set.univ = M.next c {none} := by
  rw [step_univ, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- The model after `c` is the chain started at `c`. -/
theorem step_append (c u : List α) : M.step (c ++ u) = ((M.after c).step u).map (c ++ ·) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_append_left c) hs, step_apply _ _ hs,
    step_apply _ _ (measurable_append_left c hs)]
  simp

theorem pow_step (n : ℕ) (c : List α) :
    (M.step ^ n) c = (((M.after c).step ^ n) []).map (c ++ ·) := by
  simpa using Kernel.pow_apply_map (measurable_append_left c) (M.step_append c) n []

theorem pow_step_apply_univ (n : ℕ) (c : List α) :
    (M.step ^ n) c Set.univ = ((M.after c).step ^ n) [] Set.univ := by
  rw [pow_step, Measure.map_apply (measurable_append_left c) .univ, Set.preimage_univ]

/-- After `n` steps the chain is at a prefix `n` symbols longer. -/
theorem ae_length_eq (n : ℕ) (c : List α) :
    ∀ᵐ x ∂(M.step ^ n) c, x.length = c.length + n := by
  have h (k : ℕ) : MeasurableSet {x : List α | x.length = k} :=
    measurable_length (measurableSet_singleton k)
  induction n with
  | zero => simp [Kernel.one_def, Kernel.id_apply, ae_dirac_iff (h _)]
  | succ n ih =>
    refine (Kernel.pow_succ_apply_eq_lintegral _ _ _ (h _).compl).trans ?_
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ih] with x hx
    rw [step_apply _ _ (h _).compl]
    simp [hx, add_assoc]

/-! ### The law of the string -/

/-- The law of the generated string: the law of the prefix at which the chain started at the empty
prefix stops. -/
noncomputable def stringMeasure : Measure (List α) := M.step.stoppedLaw []

theorem stringMeasure_apply {s : Set (List α)} (hs : MeasurableSet s) :
    M.stringMeasure s = ∑' n, ∫⁻ x in s, M.next x {none} ∂(M.step ^ n) [] := by
  simp_rw [stringMeasure, Kernel.stoppedLaw_apply _ _ hs, one_sub_step_univ]

variable [MeasurableSingletonClass α]

/-- The chain leads from `c` to `c ++ x` in `x.length` steps with the probability that the
continuation of `c` begins with `x`. -/
theorem pow_step_apply_singleton (c x : List α) :
    (M.step ^ x.length) c {c ++ x} = M.condPrefixProb c x := by
  induction x using List.reverseRecOn with
  | nil => simp [Kernel.one_def, Kernel.id_apply]
  | append_singleton x a ih =>
    have h (y : List α) : M.step y {c ++ (x ++ [a])} =
        ({c ++ x} : Set (List α)).indicator (fun y ↦ M.next y {some a}) y := by
      rw [step_apply _ _ (measurableSet_singleton _)]
      by_cases hy : y = c ++ x
      · simp [hy]
      · simp [hy, ← List.append_assoc]
    rw [List.length_append, List.length_singleton,
      Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton _)]
    simp_rw [h]
    rw [lintegral_indicator (measurableSet_singleton _), lintegral_singleton, ih,
      condPrefixProb_append, mul_comm]
    simp

theorem accessible_step_iff [Countable α] {c y : List α} :
    M.step.Accessible c y ↔ ∃ x, M.condPrefixProb c x ≠ 0 ∧ c ++ x = y := by
  rw [Kernel.accessible_iff_exists_pow]
  constructor
  · rintro ⟨n, hn⟩
    have hy : y.length = c.length + n := by
      by_contra h
      exact hn (measure_mono_null (Set.singleton_subset_iff.2 h) (M.ae_length_eq n c))
    obtain ⟨x, rfl⟩ : ∃ x, c ++ x = y := by
      by_contra! h
      refine hn ?_
      rw [pow_step, Measure.map_apply (measurable_append_left c) (measurableSet_singleton y),
        show (c ++ ·) ⁻¹' {y} = ∅ from Set.eq_empty_of_forall_notMem h, measure_empty]
    obtain rfl : x.length = n := by simpa using hy
    exact ⟨x, by rwa [← pow_step_apply_singleton], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.length, by rwa [pow_step_apply_singleton]⟩

/-- The expected number of visits of the chain to a prefix is its prefix probability. -/
theorem tsum_pow_step_singleton (x : List α) :
    ∑' n, (M.step ^ n) [] {x} = M.prefixProb x := by
  rw [tsum_eq_single x.length fun n hn ↦ measure_mono_null (Set.singleton_subset_iff.2 ?_)
      (M.ae_length_eq n []), prefixProb, ← pow_step_apply_singleton, List.nil_append]
  simpa using hn.symm

/-- The string law gives a string its string probability. -/
@[simp] theorem stringMeasure_singleton (x : List α) : M.stringMeasure {x} = M.stringProb x := by
  simp_rw [stringMeasure_apply _ (measurableSet_singleton x), lintegral_singleton,
    ENNReal.tsum_mul_left, tsum_pow_step_singleton, stringProb, mul_comm]

theorem stringMeasure_real_singleton (x : List α) :
    M.stringMeasure.real {x} = (M.prefixProb x).toReal * (M.next x).real {none} := by
  rw [measureReal_def, stringMeasure_singleton, stringProb, ENNReal.toReal_mul, measureReal_def]

/-- The surprisal of a string under the string law is the sum of the surprisals of its symbols and
of the end of the string after it. -/
theorem surprisal_stringMeasure (x : List α) :
    surprisal M.stringMeasure x =
      ∑ i : Fin x.length, surprisal (M.next (x.take i)) (some x[i]) +
        surprisal (M.next x) none := by
  rw [surprisal, stringMeasure_singleton, stringProb, prefixProb,
    ENNReal.toENNReal_neg_log_mul (condPrefixProb_le_one _ _ _) (prob_le_one (μ := M.next x)),
    toENNReal_neg_log_condPrefixProb]
  simp only [List.nil_append]
  rfl

variable [Countable α]

/-- Models with the same next-symbol laws after the prefixes of positive probability have the same
string law. -/
theorem stringMeasure_congr {M N : AutoregressiveSequenceModel α}
    (h : ∀ x, N.prefixProb x ≠ 0 → M.next x = N.next x) : M.stringMeasure = N.stringMeasure :=
  Measure.ext_of_singleton fun x ↦ by
    rw [stringMeasure_singleton, stringMeasure_singleton, stringProb, stringProb,
      prefixProb_congr h]
    rcases eq_or_ne (N.prefixProb x) 0 with h0 | h0
    · simp [h0]
    · rw [h x h0]

theorem tsum_stringProb : ∑' x, M.stringProb x = M.stringMeasure Set.univ := by
  simp [← lintegral_one, lintegral_countable']

/-- The pullback of the string law along `x ++ ·` is the string law of the model after `x`, scaled
by the prefix probability of `x`. -/
theorem comap_append_left_stringMeasure (x : List α) :
    M.stringMeasure.comap (x ++ ·) = M.prefixProb x • (M.after x).stringMeasure :=
  Measure.ext_of_singleton fun z ↦ by
    rw [(List.measurableEmbedding_append_left x).comap_apply, Set.image_singleton, smul_apply,
      stringMeasure_singleton, stringMeasure_singleton, stringProb_append, smul_eq_mul]

/-- The strings extending `x` have total probability the prefix probability of `x` times the
total probability of the model after `x`. -/
theorem stringMeasure_cylinder (x : List α) : M.stringMeasure x.cylinder =
    M.prefixProb x * (M.after x).stringMeasure Set.univ := by
  rw [← Measure.comap_append_left_univ, comap_append_left_stringMeasure, smul_apply, smul_eq_mul]

end AutoregressiveSequenceModel
