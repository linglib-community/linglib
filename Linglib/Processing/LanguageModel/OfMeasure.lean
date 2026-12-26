/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.ConditionalProbability
public import Linglib.Core.Probability.Kernel.Basic
public import Linglib.Processing.LanguageModel.Autoregressive

/-!
# The autoregressive model of a language model

A language model is a probability measure on strings. Its residual by a prefix of positive
probability is the law of what follows the prefix, and the first symbol of what follows, `none`
where nothing does, has a law in turn. These laws form an autoregressive model. A language model is
the string law of its model, and of every model that agrees with it after each prefix of positive
probability. Prefixes act on a measure by taking residuals and on a model by starting it after the
prefix, and the passage from measures to models carries one action to the other.

## Main definitions

* `MeasureTheory.Measure.residual μ c`: the law of what follows `c` among the strings beginning
  with `c`.
* `AutoregressiveSequenceModel.ofMeasure μ`: the model of a measure on strings.

## Main results

* `MeasureTheory.Measure.residual_append`: the residual by `c ++ u` is the residual by `u` of the
  residual by `c`.
* `AutoregressiveSequenceModel.ofMeasure_residual`: the model of the residual of a measure by `c`
  is the model of the measure after `c`.
* `AutoregressiveSequenceModel.stringMeasure_ofMeasure`: a language model is the string law of its
  model.
* `AutoregressiveSequenceModel.stringMeasure_eq_of_next_eq`: a language model is the string law of
  every model that agrees with it after each prefix of positive probability.

## Implementation notes

The residual of `μ` by `c` is the pullback of `μ` along `c ++ ·`, normalized. The pullback is the
analogue for measures of mathlib's `Language.leftQuotient`; it is linear in the measure and composes
without hypotheses, so statements about residuals are derived from statements about it. Where no
string beginning with `c` has positive probability the residual is the zero measure.

The results about string laws take a countable alphabet with measurable singletons.

## References

* [denis-esposito-2008]
* [du-etal-2023]
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Residuals -/

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure (List α))

/-- The residual of a measure on strings by `c` is the law of what follows `c` among the strings
beginning with `c`. It gives `w` the probability `μ {c ++ w} / μ c.cylinder`. -/
noncomputable def residual (c : List α) : Measure (List α) := (μ.comap (c ++ ·))[|Set.univ]

theorem residual_eq_smul (c : List α) : μ.residual c = (μ c.cylinder)⁻¹ • μ.comap (c ++ ·) := by
  rw [residual, ProbabilityTheory.cond, comap_append_left_univ, restrict_univ]

instance (c : List α) : IsZeroOrProbabilityMeasure (μ.residual c) := by
  unfold residual
  infer_instance

/-- The residual by `c` of a set `s` is the conditional probability of the strings `c ++ w` with
`w ∈ s` among the strings beginning with `c`. -/
theorem residual_apply (c : List α) (s : Set (List α)) :
    μ.residual c s = μ[(c ++ ·) '' s | c.cylinder] := by
  rw [residual_eq_smul, smul_apply, (List.measurableEmbedding_append_left c).comap_apply,
    smul_eq_mul, cond_apply c.measurableSet_cylinder,
    Set.inter_eq_right.2 (List.range_append_left c ▸ Set.image_subset_range _ s)]

theorem residual_singleton (c w : List α) : μ.residual c {w} = μ[{c ++ w} | c.cylinder] := by
  rw [residual_apply, Set.image_singleton]

theorem residual_cylinder (c w : List α) :
    μ.residual c w.cylinder = μ[(c ++ w).cylinder | c.cylinder] := by
  rw [residual_apply, List.image_append_cylinder]

variable [IsFiniteMeasure μ]

variable {μ} in
theorem residual_eq_zero_iff {c : List α} : μ.residual c = 0 ↔ μ c.cylinder = 0 := by
  simp [residual, comap_append_left_univ]

variable {μ} in
theorem isProbabilityMeasure_residual {c : List α} (hc : μ c.cylinder ≠ 0) :
    IsProbabilityMeasure (μ.residual c) :=
  (eq_zero_or_isProbabilityMeasure _).resolve_left (residual_eq_zero_iff.not.2 hc)

/-- The residual by `c ++ u` is the residual by `u` of the residual by `c`. -/
theorem residual_append (c u : List α) : μ.residual (c ++ u) = (μ.residual c).residual u := by
  rcases eq_or_ne (μ c.cylinder) 0 with h | h
  · rw [residual_eq_zero_iff.2 (measure_mono_null (c.cylinder_append_subset u) h),
      residual_eq_zero_iff.2 h, residual_eq_zero_iff.2 rfl]
  · rw [residual_eq_smul μ c, residual, residual, comap_smul,
      comap_comap (List.measurableEmbedding_append_left u).measurableSet_image'
        (List.append_right_injective c)
        (List.measurableEmbedding_append_left c).measurableSet_image',
      cond_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (ENNReal.inv_ne_top.2 h)]
    simp [Function.comp_def]

end MeasureTheory.Measure

namespace AutoregressiveSequenceModel

section ofMeasure

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  (μ : Measure (List α))

open Classical in
/-- The model of a measure on strings: after a prefix of positive finite measure, the law of the
first symbol of its residual, and the end of the string after any other prefix. -/
noncomputable def ofMeasure : AutoregressiveSequenceModel α where
  next := .ofFunOfCountable fun x ↦ if μ.residual x = 0 then .dirac none
    else (μ.residual x).map List.head?
  isMarkovKernel_next := ⟨fun x ↦ by
    rw [Kernel.ofFunOfCountable_apply]
    split_ifs with h
    · infer_instance
    · have := (eq_zero_or_isProbabilityMeasure (μ.residual x)).resolve_left h
      infer_instance⟩

open Classical in
private theorem next_ofMeasure (x : List α) :
    (ofMeasure μ).next x = if μ.residual x = 0 then .dirac none
      else (μ.residual x).map List.head? :=
  rfl

theorem next_ofMeasure_of_ne_zero {x : List α} (hx : μ.residual x ≠ 0) :
    (ofMeasure μ).next x = (μ.residual x).map List.head? := by
  rw [next_ofMeasure, ite_eq_right hx]

theorem next_ofMeasure_of_eq_zero {x : List α} (hx : μ.residual x = 0) :
    (ofMeasure μ).next x = .dirac none := by
  rw [next_ofMeasure, ite_eq_left hx]

/-- The model of the residual of a measure by `c` is the model of the measure after `c`. -/
theorem ofMeasure_residual [IsFiniteMeasure μ] (c : List α) :
    ofMeasure (μ.residual c) = (ofMeasure μ).after c :=
  AutoregressiveSequenceModel.ext <| Kernel.ext fun u ↦ by
    rw [next_after, next_ofMeasure, next_ofMeasure, ← Measure.residual_append]

theorem next_ofMeasure_apply_some (x : List α) (a : α) :
    (ofMeasure μ).next x {some a} = μ[(x ++ [a]).cylinder | x.cylinder] := by
  rw [← Measure.residual_cylinder]
  by_cases h : μ.residual x = 0
  · simp [next_ofMeasure_of_eq_zero μ h, h]
  rw [next_ofMeasure_of_ne_zero μ h, Measure.map_apply .of_discrete (measurableSet_singleton _)]
  congr 1
  ext l
  cases l <;> simp [eq_comm]

theorem next_ofMeasure_apply_none [IsFiniteMeasure μ] {x : List α} (hx : μ x.cylinder ≠ 0) :
    (ofMeasure μ).next x {none} = μ[{x} | x.cylinder] := by
  have := Measure.isProbabilityMeasure_residual hx
  rw [next_ofMeasure_of_ne_zero μ (IsProbabilityMeasure.ne_zero _),
    Measure.map_apply .of_discrete (measurableSet_singleton _),
    show List.head? ⁻¹' {none} = {([] : List α)} by ext l; cases l <;> simp,
    Measure.residual_singleton, List.append_nil]

variable [IsProbabilityMeasure μ] {μ}

/-- A model whose conditionals are the next-symbol laws of a probability measure on strings after
every prefix of positive probability gives each prefix the measure of the strings extending it. -/
theorem prefixProb_eq_of_next_eq {M : AutoregressiveSequenceModel α}
    (h : ∀ x, μ x.cylinder ≠ 0 → M.next x = (ofMeasure μ).next x) (x : List α) :
    M.prefixProb x = μ x.cylinder := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x a ih =>
    have hsub := List.cylinder_append_subset x [a]
    rw [prefixProb_concat, ih]
    rcases eq_or_ne (μ x.cylinder) 0 with h0 | h0
    · rw [h0, zero_mul, measure_mono_null hsub h0]
    rw [h x h0, next_ofMeasure_apply_some, mul_comm, cond_mul_eq_inter .of_discrete,
      Set.inter_eq_right.2 hsub]

variable (μ) in
theorem prefixProb_ofMeasure (x : List α) : (ofMeasure μ).prefixProb x = μ x.cylinder :=
  prefixProb_eq_of_next_eq (fun _ _ ↦ rfl) x

/-- After a prefix of positive probability, the model of a probability measure on strings
continues with `x` with the conditional probability of the strings extending the prefix by
`x`. -/
theorem condPrefixProb_ofMeasure {c : List α} (hc : μ c.cylinder ≠ 0) (x : List α) :
    (ofMeasure μ).condPrefixProb c x = μ[(c ++ x).cylinder | c.cylinder] := by
  have := Measure.isProbabilityMeasure_residual hc
  rw [← prefixProb_after, ← ofMeasure_residual, prefixProb_ofMeasure,
    Measure.residual_cylinder]

/-- A model whose conditionals are the next-symbol laws of a string measure at every
positive-probability prefix has that measure as its string law ([du-etal-2023], footnote 4). -/
theorem stringMeasure_eq_of_next_eq {M : AutoregressiveSequenceModel α}
    (h : ∀ x, μ x.cylinder ≠ 0 → M.next x = (ofMeasure μ).next x) : M.stringMeasure = μ := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hsub := List.singleton_subset_cylinder x
  rw [stringMeasure_singleton, stringProb, prefixProb_eq_of_next_eq h]
  rcases eq_or_ne (μ x.cylinder) 0 with h0 | h0
  · rw [h0, zero_mul, measure_mono_null hsub h0]
  rw [h x h0, next_ofMeasure_apply_none μ h0, mul_comm, cond_mul_eq_inter .of_discrete,
    Set.inter_eq_right.2 hsub]

variable (μ) in
theorem stringMeasure_ofMeasure : (ofMeasure μ).stringMeasure = μ :=
  stringMeasure_eq_of_next_eq fun _ _ ↦ rfl

/-- After a prefix of positive probability, the model of a language model generates the
residual by the prefix. -/
theorem stringMeasure_after_ofMeasure {c : List α} (hc : μ c.cylinder ≠ 0) :
    ((ofMeasure μ).after c).stringMeasure = μ.residual c := by
  have := Measure.isProbabilityMeasure_residual hc
  rw [← ofMeasure_residual, stringMeasure_ofMeasure]

variable (μ) in
theorem stringProb_ofMeasure (x : List α) : (ofMeasure μ).stringProb x = μ {x} := by
  rw [← stringMeasure_singleton, stringMeasure_ofMeasure]

variable (μ) in
/-- The surprisal of a string under a language is the sum of the surprisals of its symbols and of
the end of the string under the model of the language. -/
theorem surprisal_eq_sum_surprisal_next (x : List α) :
    surprisal μ x = ∑ i : Fin x.length, surprisal ((ofMeasure μ).next (x.take i)) (some x[i]) +
      surprisal ((ofMeasure μ).next x) none := by
  rw [← surprisal_stringMeasure, stringMeasure_ofMeasure]

end ofMeasure

end AutoregressiveSequenceModel
