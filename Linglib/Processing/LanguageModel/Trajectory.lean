/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.Kernel.IonescuTulcea.SeqLaw
public import Linglib.Processing.LanguageModel.Autoregressive

/-!
# The trajectory measure of an autoregressive sequence model

An autoregressive sequence model over a countable alphabet generates an infinite sequence of
symbols and end symbols: the first is drawn from the model after the empty prefix, and each later
one from the model after the symbols generated so far. The law of that sequence is a probability
measure on `ℕ → Option α`. Under it the sequences that begin
with the symbols of a string have the prefix probability of the string, and those that begin with
the string followed by an end symbol have its string probability.

## Main definitions

* `AutoregressiveSequenceModel.trajMeasure`: the law of the generated sequence.
* `AutoregressiveSequenceModel.prefixEvent`: the sequences that begin with the symbols of a
  string.
* `AutoregressiveSequenceModel.noEndBefore`: the sequences with no end symbol in the first `n`
  steps.

## Main results

* `AutoregressiveSequenceModel.trajMeasure_prefixEvent_inter`: the sequences that begin with `y`
  and continue with `o` have measure `M.prefixProb y * M.next y {o}`.
* `AutoregressiveSequenceModel.trajMeasure_noEndBefore`: the measure of no end symbol in the first
  `n` steps is the total prefix probability of the strings of length `n`.

## Implementation notes

The events studied here constrain a sequence only up to its first end symbol, so the law of what
follows an end symbol is immaterial. The step kernel continues from the symbols generated so far,
skipping end symbols.

The model is read as a prediction rule on finite sequences of symbols and end symbols, and the
law of the generated sequence is the law of the whole sequence drawn from that rule.

## References

* [du-etal-2023]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace AutoregressiveSequenceModel

variable {α : Type*}

/-! ### Events of sequences -/

/-- The sequences that begin with the symbols of `x`. -/
def prefixEvent (x : List α) : Set (ℕ → Option α) := {ω | ∀ i : Fin x.length, ω i = some x[i]}

/-- The sequences with no end symbol in the first `n` steps. -/
def noEndBefore (n : ℕ) : Set (ℕ → Option α) := {ω | ∀ k < n, (ω k).isSome}

@[simp] theorem prefixEvent_nil : prefixEvent ([] : List α) = Set.univ := by simp [prefixEvent]

@[simp] theorem noEndBefore_zero : noEndBefore (α := α) 0 = Set.univ := by simp [noEndBefore]

theorem prefixEvent_concat (y : List α) (a : α) :
    prefixEvent (y ++ [a]) = prefixEvent y ∩ {ω | ω y.length = some a} := by
  ext ω
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun h i ↦ ?_⟩
  · simpa [List.getElem_append_left i.2] using h ⟨i, by simp⟩
  · simpa using h ⟨y.length, by simp⟩
  · obtain hi | hi := (Nat.lt_succ_iff_lt_or_eq.1 (by simpa using i.2) : i.1 < y.length ∨ _)
    · simpa [List.getElem_append_left hi] using h.1 ⟨i, hi⟩
    · simpa [List.getElem_append, hi] using h.2

theorem noEndBefore_antitone : Antitone (noEndBefore (α := α)) :=
  fun _ _ h _ hω k hk ↦ hω k (hk.trans_le h)

theorem noEndBefore_eq_iUnion (n : ℕ) :
    noEndBefore n = ⋃ x : {x : List α // x.length = n}, prefixEvent x.1 := by
  ext ω
  simp only [noEndBefore, Set.mem_ofPred_eq, Set.mem_iUnion, prefixEvent]
  refine ⟨fun h ↦ ⟨⟨List.ofFn fun i : Fin n ↦ (ω i).get (h i i.2), by simp⟩, fun i ↦ by simp⟩, ?_⟩
  rintro ⟨x, hx⟩ k hk
  have := hx ⟨k, by rw [x.2]; exact hk⟩
  simp [this]

theorem pairwise_disjoint_prefixEvent (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun x : {x : List α // x.length = n} ↦ prefixEvent x.1) := by
  refine fun x y hxy ↦ Set.disjoint_left.2 fun ω hx hy ↦ hxy (Subtype.ext ?_)
  refine List.ext_getElem (x.2.trans y.2.symm) fun i h₁ h₂ ↦ Option.some_injective _ ?_
  exact (hx ⟨i, h₁⟩).symm.trans (hy ⟨i, h₂⟩)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

@[measurability]
theorem measurableSet_prefixEvent (x : List α) : MeasurableSet (prefixEvent x) := by
  rw [prefixEvent, Set.ofPred_forall]
  exact .iInter fun i ↦ measurable_pi_apply (i : ℕ) (measurableSet_singleton _)

theorem measurableSet_apply_eq (n : ℕ) (o : Option α) :
    MeasurableSet {ω : ℕ → Option α | ω n = o} :=
  (measurableSet_singleton o).preimage (measurable_pi_apply n)

@[measurability]
theorem measurableSet_noEndBefore (n : ℕ) : MeasurableSet (noEndBefore (α := α) n) := by
  simp_rw [noEndBefore, Set.ofPred_forall, ← Option.ne_none_iff_isSome]
  exact .iInter fun k ↦ .iInter fun _ ↦
    ((measurableSet_singleton (none : Option α)).preimage (measurable_pi_apply k)).compl

/-! ### The trajectory measure -/

variable [Countable α] (M : AutoregressiveSequenceModel α)

/-- The prediction rule of the model: after a sequence of symbols and end symbols, the next-symbol
kernel at the symbols among them. -/
noncomputable def rule (n : ℕ) : Kernel (Fin n → Option α) (Option α) :=
  M.next.comap (fun s ↦ (List.ofFn s).reduceOption) .of_discrete

instance (n : ℕ) : IsMarkovKernel (M.rule n) := by unfold rule; infer_instance

theorem rule_some_comp {n : ℕ} (s : Fin n → α) : M.rule n (some ∘ s) = M.next (List.ofFn s) := by
  rw [rule, Kernel.comap_apply, ← List.map_ofFn, List.reduceOption, List.filterMap_map]
  simp

/-- The law of the infinite sequence of symbols and end symbols. -/
noncomputable def trajMeasure : Measure (ℕ → Option α) := seqTrajectory M.rule

instance : IsProbabilityMeasure M.trajMeasure := by unfold trajMeasure; infer_instance

theorem seqLaw_rule_some_comp : ∀ {n : ℕ} (s : Fin n → α),
    seqLaw M.rule n {some ∘ s} = M.prefixProb (List.ofFn s)
  | 0, s => by
    rw [seqLaw_zero, Measure.dirac_apply_of_mem (Set.mem_singleton_iff.2 (Subsingleton.elim _ _))]
    simp
  | n + 1, s => by
    rw [← Fin.snoc_init_self s, Fin.comp_snoc, seqLaw_succ_singleton_snoc, seqLaw_rule_some_comp,
      rule_some_comp, List.ofFn_succ', List.concat_eq_append, prefixProb_concat]
    simp

/-- The sequences that begin with `y` and continue with `o` have the prefix probability of `y`
times the probability of `o` after it. -/
theorem trajMeasure_prefixEvent_inter (y : List α) (o : Option α) :
    M.trajMeasure (prefixEvent y ∩ {ω | ω y.length = o}) = M.prefixProb y * M.next y {o} := by
  have h : prefixEvent y ∩ {ω | ω y.length = o} =
      (fun (ω : ℕ → Option α) (i : Fin (y.length + 1)) ↦ ω i) ⁻¹' {Fin.snoc (some ∘ y.get) o} := by
    ext ω
    simp [prefixEvent, funext_iff, Fin.forall_fin_succ']
  rw [h, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _), trajMeasure,
    seqTrajectory_map_fin, seqLaw_succ_singleton_snoc, seqLaw_rule_some_comp, rule_some_comp,
    List.ofFn_get]

/-- The sequences that begin with the symbols of `x` have its prefix probability. -/
theorem trajMeasure_prefixEvent (x : List α) : M.trajMeasure (prefixEvent x) = M.prefixProb x := by
  rcases List.eq_nil_or_concat x with rfl | ⟨y, a, rfl⟩
  · simp
  · rw [List.concat_eq_append, prefixEvent_concat, trajMeasure_prefixEvent_inter,
      prefixProb_concat]

/-- The sequences that spell `x` and then end have its string probability. -/
theorem trajMeasure_prefixEvent_inter_none (x : List α) :
    M.trajMeasure (prefixEvent x ∩ {ω | ω x.length = none}) = M.stringProb x :=
  M.trajMeasure_prefixEvent_inter x none

/-- The probability of no end symbol in the first `n` steps is the total prefix probability of the
strings of length `n`. -/
theorem trajMeasure_noEndBefore (n : ℕ) :
    M.trajMeasure (noEndBefore n) = ∑' x : {x : List α // x.length = n}, M.prefixProb x := by
  rw [noEndBefore_eq_iUnion, measure_iUnion (pairwise_disjoint_prefixEvent n) fun x ↦
    measurableSet_prefixEvent x.1]
  exact tsum_congr fun x ↦ M.trajMeasure_prefixEvent x

/-- The probability that the first end symbol is at step `n` is the total string probability of
the strings of length `n`. -/
theorem trajMeasure_noEndBefore_inter (n : ℕ) :
    M.trajMeasure (noEndBefore n ∩ {ω | ω n = none}) =
      ∑' x : {x : List α // x.length = n}, M.stringProb x := by
  rw [noEndBefore_eq_iUnion, Set.iUnion_inter, measure_iUnion
    (fun x y hxy ↦ (pairwise_disjoint_prefixEvent n hxy).mono Set.inter_subset_left
      Set.inter_subset_left)
    fun x ↦ (measurableSet_prefixEvent x.1).inter (measurableSet_apply_eq n none)]
  exact tsum_congr fun x ↦ by rw [← M.trajMeasure_prefixEvent_inter_none x, x.2]

end AutoregressiveSequenceModel
