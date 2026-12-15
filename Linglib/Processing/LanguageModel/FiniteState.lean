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
symbol `a` leads from `M.after x` to `M.after (x ++ [a])`, and the next symbol is drawn from the
law that the state gives to the empty prefix. A model has finitely many states exactly when its
next-symbol laws are read off the state of a deterministic finite automaton. The string laws of
these models that are probability measures are those with finitely many residuals, the counterpart
for measures of the Myhill–Nerode theorem, and the strings of positive probability then form a
regular language. A model with finitely many states is tight exactly when a string can be completed
from every state that is reached with positive probability.

## Main results

* `AutoregressiveSequenceModel.finite_range_after_iff`: a model has finitely many states exactly
  when a deterministic finite automaton computes its next-symbol laws.
* `AutoregressiveSequenceModel.finite_range_residual_iff`: a probability measure on strings has
  finitely many residuals exactly when it is the string law of a model with finitely many states.
* `AutoregressiveSequenceModel.isRegular_setOf_ne_zero`: the support of a measure on strings with
  finitely many residuals is a regular language.
* `AutoregressiveSequenceModel.isTight_iff_of_finite_range_after`: a model with finitely many states
  is tight exactly when every state reached with positive probability can end.

## Implementation notes

The automata here are deterministic. [du-etal-2023] define stochastic finite-state sequence models
by transition matrices, which also allow a symbol to lead to several states; the criterion for
tightness is stated here for the deterministic ones. An automaton is given by its transition
function and initial state, since mathlib's `DFA` carries a set of accepting states that has no
role here.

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

omit [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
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
  refine ⟨fun hM x hx ↦ ?_, fun hM ↦ ?_⟩
  · by_contra! h0
    simpa [h0] using (isTight_iff_tsum_stringProb _).1 (hM.after hx)
  · let S := M.after '' {x | M.prefixProb x ≠ 0}
    have hS : S.Finite := h.subset (Set.image_subset_range _ _)
    have hlt : ∀ N ∈ S, ∀ᶠ n in atTop, N.survival n < 1 := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz⟩ := hM x hx
      refine eventually_atTop.2 ⟨z.length + 1, fun n hn ↦
        ((M.after x).survival_antitone hn).trans_lt ?_⟩
      have hstop : (M.after x).stopProb z.length ≠ 0 := fun h0 ↦
        hz (tsum_eq_zero_iff.1 h0 ⟨z, rfl⟩)
      exact (ENNReal.lt_add_right (survival_ne_top _ _) hstop).trans_le
        ((survival_succ_add_stopProb _ _).trans_le (survival_le_one _ _))
    obtain ⟨n, hn⟩ := ((eventually_all_finite hS).2 hlt).exists
    refine M.isTight_of_survival_after_le (n := n) (r := hS.toFinset.sup (·.survival n))
      ((Finset.sup_lt_iff (by simp)).2 fun N hN ↦ hn N (hS.mem_toFinset.1 hN)) fun x hx ↦ ?_
    exact Finset.le_sup (f := (·.survival n)) (hS.mem_toFinset.2 ⟨x, hx, rfl⟩)

end AutoregressiveSequenceModel
