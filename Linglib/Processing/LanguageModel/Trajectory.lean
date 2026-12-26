/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.Kernel.IonescuTulcea.SeqLaw
public import Linglib.Processing.LanguageModel.Tight

/-!
# The trajectory measure of an autoregressive sequence model

An autoregressive sequence model generates an infinite sequence of symbols and end symbols: the
first is drawn from the model after the empty prefix, and each later one from the model after the
symbols generated so far. The law of that sequence is a probability measure on `ℕ → Option α`.

On the sequences with no end symbol in the first `n` steps, the law of the first `n` symbols is
`n` steps of the chain on prefixes, and the next term is drawn from the model after them. So the
probability of those sequences is `(M.step ^ n) [] univ`, and a model is tight exactly when the
sequence almost surely contains an end symbol. That happens exactly when the conditional probability
of an end symbol at step `n`, given none before it, is one for some `n` or has a divergent sum. The
string law is the law of what the sequence spells before its first end symbol.

## Main definitions

* `AutoregressiveSequenceModel.trajMeasure`: the law of the generated sequence.
* `AutoregressiveSequenceModel.noEndBefore`: the sequences with no end symbol in the first `n`
  steps.
* `AutoregressiveSequenceModel.symbolsBefore`: the symbols among the first `n` terms of a sequence.

## Main results

* `AutoregressiveSequenceModel.map_symbolsBefore`: the law of the first `n` symbols, on the
  sequences with no end symbol before them, is `n` steps of the chain on prefixes.
* `AutoregressiveSequenceModel.isTight_iff_trajMeasure`: a model is tight exactly when the generated
  sequence almost surely contains an end symbol.
* `AutoregressiveSequenceModel.isTight_iff`: a model is tight exactly when the conditional end
  probability is one at some step or has a divergent sum.
* `AutoregressiveSequenceModel.stringMeasure_eq_sum`: the string law is the law of the symbols
  before the first end symbol.

## Implementation notes

The events studied here constrain a sequence only up to its first end symbol, so the law of what
follows an end symbol is immaterial. The step kernel continues from the symbols generated so far,
skipping end symbols.

The model is read as a prediction rule on finite sequences of symbols and end symbols, and the
law of the generated sequence is the law of the whole sequence drawn from that rule.

The source counts steps from one, so its conditional end probability at step `t` is the one here at
`t - 1`. Where the probability of no end symbol in the first `n` steps is zero, the conditional end
probability is zero, since conditioning on a null event gives the zero measure. The characterization
of tightness is unaffected: at the last step where that probability is positive, the conditional end
probability is one.

## References

* [du-etal-2023]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AutoregressiveSequenceModel

variable {α : Type*}

/-! ### Events of sequences -/

/-- The sequences with no end symbol in the first `n` steps. -/
def noEndBefore (n : ℕ) : Set (ℕ → Option α) := {ω | ∀ k < n, (ω k).isSome}

/-- The symbols among the first `n` terms of a sequence. -/
def symbolsBefore (n : ℕ) (ω : ℕ → Option α) : List α :=
  (List.ofFn fun i : Fin n ↦ ω i).reduceOption

theorem noEndBefore_antitone : Antitone (noEndBefore (α := α)) :=
  fun _ _ h _ hω k hk ↦ hω k (hk.trans_le h)

variable [MeasurableSpace α]

@[fun_prop]
theorem measurable_symbolsBefore (n : ℕ) : Measurable (symbolsBefore (α := α) n) :=
  measurable_reduceOption.comp (measurable_ofFn.comp (by fun_prop))

theorem measurableSet_apply_eq_none (n : ℕ) : MeasurableSet {ω : ℕ → Option α | ω n = none} :=
  Option.measurableSet_singleton_none.preimage (measurable_pi_apply n)

@[measurability]
theorem measurableSet_noEndBefore (n : ℕ) : MeasurableSet (noEndBefore (α := α) n) := by
  simp_rw [noEndBefore, Set.ofPred_forall, ← Option.ne_none_iff_isSome]
  exact .iInter fun k ↦ .iInter fun _ ↦ (measurableSet_apply_eq_none k).compl

/-! ### The trajectory measure -/

variable (M : AutoregressiveSequenceModel α)

/-- The prediction rule of the model: after a sequence of symbols and end symbols, the next-symbol
kernel at the symbols among them. -/
noncomputable def rule (n : ℕ) : Kernel (Fin n → Option α) (Option α) :=
  M.next.comap (fun s ↦ (List.ofFn s).reduceOption) (by fun_prop)

instance (n : ℕ) : IsMarkovKernel (M.rule n) := by unfold rule; infer_instance

/-- The law of the infinite sequence of symbols and end symbols. -/
noncomputable def trajMeasure : Measure (ℕ → Option α) := seqTrajectory M.rule

instance : IsProbabilityMeasure M.trajMeasure := by unfold trajMeasure; infer_instance

/-- After symbols that lie in `s`, and no end symbol, the next term lies in `t` with the probability
that the model gives to `t` after those symbols. -/
private theorem trajMeasure_inter (n : ℕ) {E : Set (List α × Option α)} (hE : MeasurableSet E) :
    M.trajMeasure (noEndBefore n ∩ {ω | (symbolsBefore n ω, ω n) ∈ E}) =
      ∫⁻ ω in noEndBefore n, M.next (symbolsBefore n ω) (Prod.mk (symbolsBefore n ω) ⁻¹' E)
        ∂M.trajMeasure := by
  classical
  let S : Set (Fin n → Option α) := {t | ∀ i, (t i).isSome}
  have hS : MeasurableSet S := by
    simp_rw [S, Set.ofPred_forall, ← Option.ne_none_iff_isSome]
    exact .iInter fun i ↦
      (Option.measurableSet_singleton_none.preimage (measurable_pi_apply i)).compl
  have hred : Measurable fun p : (Fin n → Option α) × Option α ↦
      ((List.ofFn p.1).reduceOption, p.2) := by fun_prop
  have hE' := (measurable_fst hS).inter (hred hE)
  have hpre (t : Fin n → Option α) : Prod.mk t ⁻¹' (Prod.fst ⁻¹' S ∩
      (fun p : (Fin n → Option α) × Option α ↦ ((List.ofFn p.1).reduceOption, p.2)) ⁻¹' E) =
      if t ∈ S then Prod.mk (List.ofFn t).reduceOption ⁻¹' E else ∅ := by
    ext o
    by_cases ht : t ∈ S <;> simp [ht]
  have hmem (ω : ℕ → Option α) : (fun i : Fin n ↦ ω i) ∈ S ↔ ω ∈ noEndBefore n := by
    simp [S, noEndBefore, Fin.forall_iff]
  have h1 : noEndBefore n ∩ {ω | (symbolsBefore n ω, ω n) ∈ E} =
      (fun ω : ℕ → Option α ↦ ((fun i : Fin n ↦ ω i), ω n)) ⁻¹' (Prod.fst ⁻¹' S ∩
        (fun p : (Fin n → Option α) × Option α ↦ ((List.ofFn p.1).reduceOption, p.2)) ⁻¹' E) := by
    ext ω
    exact and_congr (hmem ω).symm .rfl
  rw [h1, ← Measure.map_apply (by fun_prop) hE', trajMeasure, seqTrajectory_map_prodMk,
    Measure.compProd_apply hE', ← seqTrajectory_map_fin,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE') (by fun_prop),
    ← lintegral_indicator (measurableSet_noEndBefore n)]
  refine lintegral_congr fun ω ↦ ?_
  rw [hpre]
  by_cases hω : ω ∈ noEndBefore n
  · rw [ite_eq_left ((hmem ω).2 hω), Set.indicator_of_mem hω]
    rfl
  · rw [ite_eq_right (mt (hmem ω).1 hω), Set.indicator_of_notMem hω, measure_empty]

/-- The law of the first `n` symbols, on the sequences with no end symbol before them, is `n` steps
of the chain on prefixes. -/
theorem map_symbolsBefore (n : ℕ) :
    (M.trajMeasure.restrict (noEndBefore n)).map (symbolsBefore n) = (M.step ^ n) [] := by
  induction n with
  | zero =>
    have h : symbolsBefore (α := α) 0 = fun _ ↦ [] := by ext1 ω; simp [symbolsBefore]
    simp [h, noEndBefore, Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    refine Measure.ext fun s hs ↦ ?_
    let E : Set (List α × Option α) := Prod.map id some '' {p | p.1 ++ [p.2] ∈ s}
    have hE : MeasurableSet E :=
      (MeasurableEmbedding.id.prodMap .some).measurableSet_image' (measurable_concat hs)
    have h1 : symbolsBefore (n + 1) ⁻¹' s ∩ noEndBefore (n + 1) =
        noEndBefore n ∩ {ω | (symbolsBefore n ω, ω n) ∈ E} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, E, Set.mem_ofPred_eq, noEndBefore,
        symbolsBefore, Nat.forall_lt_succ_right, List.ofFn_succ', List.concat_eq_append,
        List.reduceOption_append]
      cases h : ω n <;> simp [h, and_comm]
    rw [Measure.map_apply (measurable_symbolsBefore _) hs,
      Measure.restrict_apply (measurable_symbolsBefore _ hs), h1, M.trajMeasure_inter n hE,
      Kernel.pow_succ_apply_eq_lintegral _ _ _ hs, ← ih,
      lintegral_map (Kernel.measurable_coe _ hs) (measurable_symbolsBefore n)]
    refine lintegral_congr fun ω ↦ ?_
    rw [step_apply _ _ hs]
    congr 1
    ext o
    simp [E, and_left_comm]

/-- The probability of no end symbol in the first `n` steps is that of `n` steps of the chain. -/
theorem trajMeasure_noEndBefore (n : ℕ) :
    M.trajMeasure (noEndBefore n) = (M.step ^ n) [] Set.univ := by
  rw [← map_symbolsBefore, Measure.map_apply (measurable_symbolsBefore n) .univ,
    Set.preimage_univ, Measure.restrict_apply_univ]

/-- A model is tight exactly when the sequence it generates almost surely contains an end symbol
([du-etal-2023], Definition 4.1). -/
theorem isTight_iff_trajMeasure : M.IsTight ↔ M.trajMeasure (⋂ n, noEndBefore n) = 0 := by
  have h := tendsto_measure_iInter_atTop (μ := M.trajMeasure)
    (fun n ↦ (measurableSet_noEndBefore n).nullMeasurableSet) noEndBefore_antitone
    ⟨0, measure_ne_top _ _⟩
  simp_rw [Function.comp_def, trajMeasure_noEndBefore] at h
  rw [IsTight, tendsto_nhds_unique h (tendsto_atTop_iInf (M.step.antitone_pow_apply_univ []))]

/-- The first `n` terms spell a string in `s` and an end symbol follows. -/
theorem trajMeasure_symbolsBefore_inter (n : ℕ) {s : Set (List α)} (hs : MeasurableSet s) :
    M.trajMeasure (noEndBefore n ∩ {ω | symbolsBefore n ω ∈ s ∧ ω n = none}) =
      ∫⁻ x in s, M.next x {none} ∂(M.step ^ n) [] := by
  classical
  have h := M.trajMeasure_inter n (hs.prod Option.measurableSet_singleton_none)
  simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mk_preimage_prod_right_eq_if] at h
  have hf : Measurable (s.indicator fun x ↦ M.next x {none}) :=
    (M.next.measurable_coe Option.measurableSet_singleton_none).indicator hs
  rw [h, ← lintegral_indicator hs, ← map_symbolsBefore, lintegral_map hf
    (measurable_symbolsBefore n)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : symbolsBefore n ω ∈ s <;> simp [hω]

/-- The conditional probability of an end symbol at step `n`, given none before it, is the relative
decrease of the probability of no end symbol. -/
theorem cond_apply_eq_none (n : ℕ) : M.trajMeasure[{ω | ω n = none} | noEndBefore n] =
    ((M.step ^ n) [] Set.univ - (M.step ^ (n + 1)) [] Set.univ) / (M.step ^ n) [] Set.univ := by
  have h := M.trajMeasure_symbolsBefore_inter n .univ
  simp_rw [← one_sub_step_univ, Measure.restrict_univ, Kernel.lintegral_one_sub_apply_univ] at h
  rw [cond_apply (measurableSet_noEndBefore n), trajMeasure_noEndBefore, ← h, div_eq_mul_inv,
    mul_comm]
  simp

/-- A model is tight exactly when the conditional probability of an end symbol, given none before
it, is one at some step or has a divergent sum ([du-etal-2023], Theorem 4.7). -/
theorem isTight_iff : M.IsTight ↔ (∃ n, M.trajMeasure[{ω | ω n = none} | noEndBefore n] = 1) ∨
    ∑' n, M.trajMeasure[{ω | ω n = none} | noEndBefore n] = ∞ := by
  simp_rw [cond_apply_eq_none]
  exact ENNReal.iInf_eq_zero_iff_of_antitone (M.step.antitone_pow_apply_univ [])
    (by simp [Kernel.one_def])

/-- The string law is the law of the symbols before the first end symbol. -/
theorem stringMeasure_eq_sum : M.stringMeasure = .sum fun n ↦
    (M.trajMeasure.restrict (noEndBefore n ∩ {ω | ω n = none})).map (symbolsBefore n) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [stringMeasure_apply _ hs, Measure.sum_apply _ hs]
  refine tsum_congr fun n ↦ ?_
  rw [← trajMeasure_symbolsBefore_inter _ _ hs, Measure.map_apply (measurable_symbolsBefore n) hs,
    Measure.restrict_apply (measurable_symbolsBefore n hs)]
  congr 1
  ext ω
  exact and_left_comm

end AutoregressiveSequenceModel
