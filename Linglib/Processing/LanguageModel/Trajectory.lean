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

An autoregressive sequence model generates an infinite sequence of symbols and end symbols: the
first is drawn from the model after the empty prefix, and each later one from the model after the
symbols generated so far. The law of that sequence is a probability measure on `ℕ → Option α`. Under
it the sequences that begin with the symbols of a string have the prefix probability of the string,
and those that begin with the string followed by an end symbol have its string probability.

The generated string is what the sequence spells before its first end symbol. Its law is a measure
on `List α`, of total mass the probability that the sequence contains an end symbol. It gives a
string its string probability, and over a countable alphabet the part of it carried by the strings
extending a prefix is the string law of the model after the prefix, scaled by the probability of
the prefix.

## Main definitions

* `AutoregressiveSequenceModel.trajMeasure`: the law of the generated sequence.
* `AutoregressiveSequenceModel.prefixEvent`: the sequences that begin with the symbols of a
  string.
* `AutoregressiveSequenceModel.noEndBefore`, `AutoregressiveSequenceModel.endsAt`: the sequences
  with no end symbol in the first `n` steps, and those whose first end symbol is at step `n`.
* `AutoregressiveSequenceModel.stringMeasure`: the law of the generated string.

## Main results

* `AutoregressiveSequenceModel.trajMeasure_prefixEvent_inter`: the sequences that begin with `y`
  and continue with `o` have measure `M.prefixProb y * M.next y {o}`.
* `AutoregressiveSequenceModel.trajMeasure_endsAt`: the probability that the first end symbol is at
  step `n` is the integral of the end probability over the sequences with none before it.
* `AutoregressiveSequenceModel.trajMeasure_noEndBefore`: over a countable alphabet the measure of no
  end symbol in the first `n` steps is the total prefix probability of the strings of length `n`.
* `AutoregressiveSequenceModel.stringMeasure_singleton`: the string law gives a string its string
  probability.
* `AutoregressiveSequenceModel.comap_append_left_stringMeasure`: the pullback of the string law
  along `x ++ ·` is the string law of the model after `x`, scaled by the prefix probability of `x`.

## Implementation notes

The events studied here constrain a sequence only up to its first end symbol, so the law of what
follows an end symbol is immaterial. The step kernel continues from the symbols generated so far,
skipping end symbols.

The model is read as a prediction rule on finite sequences of symbols and end symbols, and the
law of the generated sequence is the law of the whole sequence drawn from that rule.

The surprisal of a string counts the end of the string, so that it is the negative logarithm of the
probability of the string rather than of its prefix probability.

## References

* [du-etal-2023]
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace AutoregressiveSequenceModel

variable {α : Type*}

/-! ### Events of sequences -/

/-- The sequences that begin with the symbols of `x`. -/
def prefixEvent (x : List α) : Set (ℕ → Option α) := {ω | ∀ i : Fin x.length, ω i = some x[i]}

/-- The sequences with no end symbol in the first `n` steps. -/
def noEndBefore (n : ℕ) : Set (ℕ → Option α) := {ω | ∀ k < n, (ω k).isSome}

/-- The sequences whose first end symbol is at step `n`. -/
def endsAt (n : ℕ) : Set (ℕ → Option α) := noEndBefore n ∩ {ω | ω n = none}

/-- The symbols among the first `n` terms of a sequence. -/
def symbolsBefore (n : ℕ) (ω : ℕ → Option α) : List α :=
  (List.ofFn fun i : Fin n ↦ ω i).reduceOption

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

theorem noEndBefore_succ (n : ℕ) :
    noEndBefore (α := α) (n + 1) = noEndBefore n \ {ω | ω n = none} := by
  ext ω
  simp only [noEndBefore, Set.mem_sdiff, Set.mem_ofPred_eq, Nat.forall_lt_succ_right,
    Option.isSome_iff_ne_none, ne_eq]

theorem pairwise_disjoint_endsAt : Pairwise (Function.onFun Disjoint (endsAt (α := α))) :=
  (pairwise_disjoint_on _).2 fun m n hmn ↦ Set.disjoint_left.2 fun ω hm hn ↦ by
    simpa [show ω m = none from hm.2] using hn.1 m hmn

theorem iUnion_endsAt : ⋃ n, endsAt (α := α) n = (⋂ n, noEndBefore n)ᶜ := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_iInter, not_forall]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, fun h ↦ (noEndBefore_succ (α := α) n ▸ h).2 hn.2⟩, fun h ↦ ?_⟩
  obtain ⟨_, n, -, hn⟩ : ∃ m, ∃ k < m, ω k = none := by simpa [noEndBefore] using h
  have hω : ∃ n, ω n = none := ⟨n, hn⟩
  exact ⟨Nat.find hω, fun k hk ↦ Option.isSome_iff_ne_none.2 (Nat.find_min hω hk),
    Nat.find_spec hω⟩

theorem symbolsBefore_eq_iff {n : ℕ} {ω : ℕ → Option α} (h : ω ∈ noEndBefore n) {x : List α} :
    symbolsBefore n ω = x ↔ x.length = n ∧ ω ∈ prefixEvent x := by
  have hs : symbolsBefore n ω = List.ofFn fun i : Fin n ↦ (ω i).get (h i i.2) := by
    rw [symbolsBefore, show (fun i : Fin n ↦ ω i) = some ∘ fun i : Fin n ↦ (ω i).get (h i i.2) by
      ext1 i; simp, ← List.map_ofFn, List.reduceOption, List.filterMap_map]
    simp
  rw [hs]
  constructor
  · rintro rfl
    exact ⟨by simp, fun i ↦ by simp⟩
  · rintro ⟨rfl, hx⟩
    exact List.ext_getElem (by simp) fun i h₁ h₂ ↦ Option.some_injective _ <| by
      simpa using hx ⟨i, h₂⟩

theorem length_symbolsBefore {n : ℕ} {ω : ℕ → Option α} (h : ω ∈ noEndBefore n) :
    (symbolsBefore n ω).length = n :=
  ((symbolsBefore_eq_iff h).1 rfl).1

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

variable [MeasurableSpace α]

@[fun_prop]
theorem measurable_symbolsBefore (n : ℕ) : Measurable (symbolsBefore (α := α) n) :=
  measurable_reduceOption.comp (measurable_ofFn.comp (by fun_prop))

theorem measurableSet_apply_eq_none (n : ℕ) : MeasurableSet {ω : ℕ → Option α | ω n = none} :=
  Option.measurableSet_singleton_none.preimage (measurable_pi_apply n)

@[measurability]
theorem measurableSet_noEndBefore : ∀ n, MeasurableSet (noEndBefore (α := α) n)
  | 0 => by simp
  | n + 1 => noEndBefore_succ (α := α) n ▸
      (measurableSet_noEndBefore n).diff (measurableSet_apply_eq_none n)

@[measurability]
theorem measurableSet_endsAt (n : ℕ) : MeasurableSet (endsAt (α := α) n) :=
  (measurableSet_noEndBefore n).inter (measurableSet_apply_eq_none n)

@[measurability]
theorem measurableSet_prefixEvent [MeasurableSingletonClass α] (x : List α) :
    MeasurableSet (prefixEvent x) := by
  rw [prefixEvent, Set.ofPred_forall]
  exact .iInter fun i ↦ measurable_pi_apply (i : ℕ) (measurableSet_singleton _)

/-! ### The trajectory measure -/

variable (M : AutoregressiveSequenceModel α)

/-- The prediction rule of the model: after a sequence of symbols and end symbols, the next-symbol
kernel at the symbols among them. -/
noncomputable def rule (n : ℕ) : Kernel (Fin n → Option α) (Option α) :=
  M.next.comap (fun s ↦ (List.ofFn s).reduceOption) (by fun_prop)

instance (n : ℕ) : IsMarkovKernel (M.rule n) := by unfold rule; infer_instance

theorem rule_some_comp {n : ℕ} (s : Fin n → α) : M.rule n (some ∘ s) = M.next (List.ofFn s) := by
  rw [rule, Kernel.comap_apply, ← List.map_ofFn, List.reduceOption, List.filterMap_map]
  simp

/-- The law of the infinite sequence of symbols and end symbols. -/
noncomputable def trajMeasure : Measure (ℕ → Option α) := seqTrajectory M.rule

instance : IsProbabilityMeasure M.trajMeasure := by unfold trajMeasure; infer_instance

/-- The probability that the first end symbol is at step `n` is the integral, over the sequences
with none before it, of the end probability after the symbols they begin with. -/
theorem trajMeasure_endsAt (n : ℕ) : M.trajMeasure (endsAt n) =
    ∫⁻ ω in noEndBefore n, M.next (symbolsBefore n ω) {none} ∂M.trajMeasure := by
  have h : noEndBefore (α := α) n = {ω | (fun i : Fin n ↦ ω i) ∈ {s | ∀ i, (s i).isSome}} := by
    ext ω
    simp [noEndBefore, Fin.forall_iff]
  have hS : MeasurableSet {s : Fin n → Option α | ∀ i, (s i).isSome} := by
    simp_rw [Set.ofPred_forall, ← Option.ne_none_iff_isSome]
    exact .iInter fun i ↦
      (Option.measurableSet_singleton_none.preimage (measurable_pi_apply i)).compl
  rw [endsAt, h]
  exact seqTrajectory_inter n hS Option.measurableSet_singleton_none

section Singleton

variable [MeasurableSingletonClass α]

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

/-- Over a countable alphabet the probability of no end symbol in the first `n` steps is the total
prefix probability of the strings of length `n`. -/
theorem trajMeasure_noEndBefore [Countable α] (n : ℕ) :
    M.trajMeasure (noEndBefore n) = ∑' x : {x : List α // x.length = n}, M.prefixProb x := by
  rw [noEndBefore_eq_iUnion, measure_iUnion (pairwise_disjoint_prefixEvent n) fun x ↦
    measurableSet_prefixEvent x.1]
  exact tsum_congr fun x ↦ M.trajMeasure_prefixEvent x

end Singleton

/-! ### The law of the string -/

/-- The law of the generated string: for each `n`, the law of the first `n` symbols on the event
that the first end symbol is at step `n`. -/
noncomputable def stringMeasure : Measure (List α) :=
  .sum fun n ↦ (M.trajMeasure.restrict (endsAt n)).map (symbolsBefore n)

theorem stringMeasure_apply {s : Set (List α)} (hs : MeasurableSet s) :
    M.stringMeasure s = ∑' n, M.trajMeasure (symbolsBefore n ⁻¹' s ∩ endsAt n) := by
  rw [stringMeasure, Measure.sum_apply _ hs]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.map_apply (measurable_symbolsBefore n) hs,
    Measure.restrict_apply (measurable_symbolsBefore n hs)]

/-- The generated string has length at least `n` when the sequence contains an end symbol and none
in the first `n` steps. -/
theorem stringMeasure_setOf_le_length (n : ℕ) : M.stringMeasure {x | n ≤ x.length} =
    M.trajMeasure (noEndBefore n \ ⋂ m, noEndBefore m) := by
  have h : MeasurableSet {x : List α | n ≤ x.length} :=
    measurable_length (measurableSet_Ici (a := n))
  rw [stringMeasure_apply _ h, ← measure_iUnion
    (fun _ _ hm ↦ (pairwise_disjoint_endsAt hm).mono Set.inter_subset_right Set.inter_subset_right)
    fun m ↦ (measurable_symbolsBefore m h).inter (measurableSet_endsAt m)]
  congr 1
  rw [Set.sdiff_eq, ← iUnion_endsAt, Set.inter_iUnion]
  refine Set.iUnion_congr fun m ↦ Set.ext fun ω ↦ and_congr_left fun hω ↦ ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, length_symbolsBefore hω.1]
  refine ⟨fun hnm ↦ noEndBefore_antitone hnm hω.1, fun hn ↦ not_lt.1 fun hmn ↦ ?_⟩
  simpa [show ω m = none from hω.2] using hn m hmn

/-- The total mass of the string law is the probability that the generated sequence contains an end
symbol. -/
theorem stringMeasure_univ : M.stringMeasure Set.univ = M.trajMeasure (⋂ n, noEndBefore n)ᶜ := by
  simpa [Set.compl_eq_univ_sdiff] using M.stringMeasure_setOf_le_length 0

/-- The generated string has length `n` when the first end symbol is at step `n`. -/
theorem stringMeasure_setOf_length_eq (n : ℕ) :
    M.stringMeasure {x | x.length = n} = M.trajMeasure (endsAt n) := by
  have h : MeasurableSet {x : List α | x.length = n} :=
    measurable_length (measurableSet_singleton n)
  rw [stringMeasure_apply _ h, tsum_eq_single n]
  · congr 1
    exact Set.inter_eq_right.2 fun ω hω ↦ length_symbolsBefore hω.1
  · refine fun m hm ↦ measure_mono_null (fun ω hω ↦ hm ?_) measure_empty
    exact (length_symbolsBefore hω.2.1).symm.trans hω.1

variable [MeasurableSingletonClass α]

/-- The string law gives a string its string probability. -/
@[simp] theorem stringMeasure_singleton (x : List α) : M.stringMeasure {x} = M.stringProb x := by
  rw [stringMeasure_apply _ (measurableSet_singleton x), tsum_eq_single x.length, stringProb,
    ← trajMeasure_prefixEvent_inter]
  · congr 1
    ext ω
    refine ⟨fun ⟨hx, hω⟩ ↦ ⟨((symbolsBefore_eq_iff hω.1).1 hx).2, hω.2⟩, fun ⟨hx, hω⟩ ↦ ?_⟩
    have h : ω ∈ noEndBefore x.length := fun k hk ↦ by simp [hx ⟨k, hk⟩]
    exact ⟨(symbolsBefore_eq_iff h).2 ⟨rfl, hx⟩, h, hω⟩
  · refine fun m hm ↦ measure_mono_null (fun ω hω ↦ hm ?_) measure_empty
    exact ((symbolsBefore_eq_iff hω.2.1).1 hω.1).1.symm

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
