/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Gloss
public import Linglib.Data.Examples.Inference
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Set.Basic

/-!
# Fragments

A **fragment** of a language is a finite set of derivations, each with the words it is spelled by
and the points at which it is true, after Montague's fragments of English. A point is whatever
truth is relative to, such as a model or a world of a model. The parses of a printed sentence are
the derivations with its words, so an ambiguous sentence has several and a sentence outside the
fragment has none.

A fragment makes a prediction about an inference judgment. Reading each premise by one of its
parses and the hypothesis by one of its own, the premises entail the hypothesis if it is true
wherever they are all true. The inference is predicted to be an entailment if this holds on every
reading.

## Main definitions

* `Fragment`: derivations with their words and their truth conditions.
* `Fragment.parses`: the derivations with the words of a sentence.
* `Fragment.Covers`: every sentence of an inference has a parse.
* `Fragment.PredictsEntailment`: the premises of an inference entail its hypothesis on every
  reading.

## Main results

* `Fragment.predictsEntailment_iff_of_parses`: an inference whose sentences have one parse each is
  predicted to be an entailment when those parses of the premises together entail that of the
  hypothesis.
* `Fragment.predictsEntailment_iff_of_length_eq_one`: an inference with one premise is predicted to
  be an entailment when each parse of the premise entails each parse of the hypothesis.

## Implementation notes

* The derivations are a `Finset`, so that the parses of a sentence are computed by search. A study
  generates the well-formed ones, for instance those in which a determiner agrees with its noun.
* Words are compared as `Gloss.tokens` reads them, without capitalization and punctuation.
* An inference with a sentence outside the fragment is predicted to be an entailment for want of a
  reading. A study that states a prediction shows with `Fragment.Covers` that there are readings.

## References

* [montague-1973]
-/

@[expose] public section

/-- A **fragment** of a language with derivations in `D` and truth at the points in `P`. -/
structure Fragment (D P : Type*) where
  /-- The well-formed derivations. -/
  derivations : Finset D
  /-- The words of a derivation, in order. A form of several words may be one element. -/
  words : D → List String
  /-- The points at which a derivation is true. -/
  interpret : D → Set P

namespace Fragment

variable {D P : Type*} (F : Fragment D P) {s : String} {d : D} {i : InferenceJudgment}

/-- The parses of a sentence are the derivations with its words. -/
def parses (s : String) : Finset D :=
  F.derivations.filter fun d ↦ (F.words d).flatMap Gloss.tokens = Gloss.tokens s

/-- Every sentence of the inference has a parse. -/
def Covers (i : InferenceJudgment) : Prop :=
  (∀ s ∈ i.premises, (F.parses s).Nonempty) ∧ (F.parses i.hypothesis).Nonempty

instance : DecidablePred F.Covers := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The inference is predicted to be an entailment if, for every choice of a parse for each premise
and for the hypothesis, the hypothesis is true wherever the premises all are. -/
def PredictsEntailment (i : InferenceJudgment) : Prop :=
  ∀ ds : List D, List.Forall₂ (fun d s ↦ d ∈ F.parses s) ds i.premises →
    ∀ e ∈ F.parses i.hypothesis, {p | ∀ d ∈ ds, p ∈ F.interpret d} ⊆ F.interpret e

variable {F}

theorem mem_parses : d ∈ F.parses s ↔
    d ∈ F.derivations ∧ (F.words d).flatMap Gloss.tokens = Gloss.tokens s :=
  Finset.mem_filter

/-- If each of some sentences has one parse, those parses are the only choice of one for each. -/
theorem forall₂_mem_parses_iff {ds ds' : List D} {ss : List String}
    (h : List.Forall₂ (fun d s ↦ F.parses s = {d}) ds ss) :
    List.Forall₂ (fun d s ↦ d ∈ F.parses s) ds' ss ↔ ds' = ds := by
  induction h generalizing ds' with
  | nil => exact List.forall₂_nil_right_iff
  | cons hd _ ih => simp [List.forall₂_cons_right_iff, hd, ih]

/-- An inference whose sentences have one parse each is predicted to be an entailment just in case
the parses of the premises together entail the parse of the hypothesis. -/
theorem predictsEntailment_iff_of_parses {ds : List D} {e : D}
    (hds : List.Forall₂ (fun d s ↦ F.parses s = {d}) ds i.premises)
    (he : F.parses i.hypothesis = {e}) :
    F.PredictsEntailment i ↔ {p | ∀ d ∈ ds, p ∈ F.interpret d} ⊆ F.interpret e := by
  simp only [PredictsEntailment, forall₂_mem_parses_iff hds, he, Finset.mem_singleton, forall_eq]

/-- An inference with one premise is predicted to be an entailment just in case each parse of the
premise entails each parse of the hypothesis. -/
theorem predictsEntailment_iff_of_length_eq_one (h : i.premises.length = 1) :
    F.PredictsEntailment i ↔ ∀ s ∈ i.premises, ∀ d ∈ F.parses s, ∀ e ∈ F.parses i.hypothesis,
      F.interpret d ⊆ F.interpret e := by
  obtain ⟨s, hs⟩ := List.length_eq_one_iff.1 h
  simp only [PredictsEntailment, hs, List.forall₂_cons_right_iff, List.forall₂_nil_right_iff,
    List.mem_singleton, forall_eq]
  refine ⟨fun h d hd e he p hp ↦ h [d] ⟨d, [], hd, rfl, rfl⟩ e he (by simpa using hp), ?_⟩
  rintro h _ ⟨d, _, hd, rfl, rfl⟩ e he p hp
  exact h d hd e he (hp d (by simp))

end Fragment
