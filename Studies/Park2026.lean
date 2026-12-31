/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Park2026
public import Linglib.Semantics.Degree.Comparative
public import Linglib.Syntax.Ellipsis
public import Linglib.Syntax.Minimalist.Ellipsis

/-!
# Park (2026): Korean predicate phrase ellipsis

In Korean a degree phrase, *cheum cip-pota te* 'more than the first house', can be left over when
the rest of its predicate is silent. Park argues that it has then moved out of the predicate, which
is deleted as a constituent. The evidence is its scope with negation.

* *twupenccay cip-un cheum cip-pota te nelp-un cip-i ani-ess-e* 'it is not the case that the second
  house was a bigger house than the first': the degree phrase is in place below negation, and the
  houses can be of one size.
* *twupenccay cip-un cheum cip-pota te ani-ess-e*, with *nelp-un cip-i* 'big house' silent: the
  second house was smaller.

The second sentence has the reading of a sentence in which the degree phrase is heard above
negation, and so does the sentence with the proform *kule(h)*. Korean has no covert movement that
could give a degree phrase in place this scope, so an account on which it is pronounced inside the
ellipsis site wrongly predicts the reading of the full sentence.

The movement need not be assumed. The silent predicate has to be recoverable from an antecedent in
the positive form, *nelp-un cip* 'a big house', which has no phrase of *te*. If *te* were in place
in the silent predicate it would match nothing there. The same condition holds of the ellipsis
inside the than-clause, where it settles whether the than-clause has a negation of its own.

## Main definitions

* `Park2026.Te`: the comparative as a threshold that one clause meets and the other does not.
* `Park2026.Reduces`: the reduction of a than-clause to its subject.
* `Park2026.Clause.Reading`: the readings of a comparative clause.

## Main results

* `Park2026.moved_of_recoverable`: a degree phrase left over by ellipsis has moved.
* `Park2026.recoverable_aroundDegP_iff`: recoverability allows also an ellipsis around a degree
  phrase in place, so it is scope that decides between the accounts.
* `Park2026.reading_iff`: the readings of a clause by its negation and the place of its degree
  phrase.
* `Park2026.accepted_iff`: the analysis gives the examples the readings the article reports.
* `Park2026.predictedInSitu_iff`: the account with the degree phrase in place goes wrong on the
  equal reading of the elliptical sentence.

## Implementation notes

* The adjective, the noun it modifies, and the functional heads are put on one spine, on which only
  containment matters. The head Pred and the null copula have no content here and are left out, and
  the traces of subjects, which always match, are left implicit.
* Deletion of the predicate inside the than-clause is [E] on the head above the adjective, and
  clausal deletion is [E] on C. Both spare the specifier of the phrase they delete, as the article
  suggests in taking them to delete a bar-level projection. Every other place for [E] is allowed too
  and adds no reading.
* That a than-clause pronounces only its subject is assumed, as in the article. For a degree phrase
  inside a noun phrase, whose than-clause the article does not spell out, the than-clause has an
  adjectival predicate.
* The article sets aside a reading whose truth conditions are trivial, and a reading here is not
  true of every pair of measures.
* In the positive form the degree argument is filled by a null morpheme ([von-stechow-1984]), which
  can move as the degree phrase does.
* A row pairs a sentence with a situation, in which the subject measures more than the standard, as
  much, or less. For the affirmative sentences only the first is entered.
* Left out are the selection of the than-phrase (11)–(17), the scope under *required* (19), the
  universal quantifiers (25a) and (26), and the arguments that *kule(h)* is a surface anaphor
  (54)–(59).

## References

* [park-2026]
* [schwarzschild-2008]
* [von-stechow-1984]
-/

@[expose] public section

namespace Park2026

open Minimalist Spine Set
open Ellipsis (Recoverable recoverable_eq_iff)
open Examples (Example Adjective Noun)

/-! ### The comparative -/

section Te

variable {D : Type*}

/-- The degree head *te* on the threshold analysis of [schwarzschild-2008]: some degree of the
matrix clause, whose degrees are `T`, is not a degree of the than-clause, whose degrees are `S`. -/
def Te (S T : Set D) : Prop := (T \ S).Nonempty

variable [LinearOrder D] {a b : D}

/-- Between two extents the threshold analysis agrees with proper inclusion, in either polarity. -/
theorem te_smul_Iic (m : Polarity) :
    Te (m • Iic b) (m • Iic a) ↔ m.Comparative (Iic b) (Iic a) := by
  rw [Te, sdiff_nonempty]
  cases m
  · exact (not_congr Iic_subset_Iic).trans <| not_le.trans Polarity.comparative_positive_Iic.symm
  · refine (not_congr compl_subset_compl).trans <| (not_congr Iic_subset_Iic).trans <|
      not_le.trans Polarity.comparative_negative_Iic.symm

/-- A negation in the matrix clause alone makes *te* trivial, since some threshold is too high for
both. -/
theorem te_Iic_compl_Iic [NoMaxOrder D] : Te (Iic b) (Iic a)ᶜ := by
  obtain ⟨d, hd⟩ := exists_gt (max a b)
  exact ⟨d, (le_max_left a b).trans_lt hd |>.not_ge, (le_max_right a b).trans_lt hd |>.not_ge⟩

end Te

/-! ### Clauses -/

/-- What fills the degree argument of an adjective. -/
inductive Degree
  /-- The null positive morpheme. -/
  | pos
  /-- The phrase of *te* and its than-clause. -/
  | te
  /-- The null operator of a than-clause. -/
  | op
  deriving DecidableEq

/-- A clause with an adjectival predicate, or a nominal one that the adjective modifies. -/
structure Clause where
  adjective : Adjective
  noun : Option Noun := none
  negated : Bool := false
  degree : Degree
  /-- The degree phrase has moved above negation. -/
  moved : Bool := false
  deriving DecidableEq

/-- The heads of the clause, with the adjective at the bottom and negation above the predicate. -/
def spine : Spine Cat := ⟨[.A, .N, .Neg, .T, .C]⟩

/-- What a site of a clause can hold. -/
inductive Content
  | adjective (a : Adjective)
  | noun (n : Noun)
  | degree (d : Degree)
  | trace
  | negation
  | tense
  deriving DecidableEq

/-- The content of the sites of a clause. The degree phrase is in the specifier of the adjective,
where it leaves a trace if it moves. -/
def Clause.content (c : Clause) : Site → Option Content
  | .head .A => some (.adjective c.adjective)
  | .adjunct .A => some (if c.moved then .trace else .degree c.degree)
  | .head .N => c.noun.map .noun
  | .head .Neg => if c.negated then some .negation else none
  | .head .T => some .tense
  | _ => none

/-! ### Predicate phrase ellipsis -/

/-- [E] on the head above the predicate phrase. -/
def predP : Ellipsis spine := ⟨.Neg, by decide⟩

variable {a t m s : Clause} {e : Ellipsis spine} {x : Site}

theorem mem_domain_predP : x ∈ predP.domain ↔
    x = .head .A ∨ x = .adjunct .A ∨ x = .head .N := by
  rw [Ellipsis.mem_domain]
  rcases x with c | c <;> cases c <;> decide

/-- A predicate phrase is recoverable from another exactly when they agree in the adjective, the
noun, and what is in the position of the degree phrase. An adjective is no antecedent without the
noun it modifies, so *Mina isn't* after *This is an excellent paper* says that Mina is no paper. -/
theorem recoverable_predP_iff : Recoverable Eq Eq a.content t.content predP.domain ↔
    a.adjective = t.adjective ∧ a.content (.adjunct .A) = t.content (.adjunct .A) ∧
      a.noun = t.noun := by
  simp only [recoverable_eq_iff, mem_domain_predP, forall_eq_or_imp, forall_eq]
  simp [Clause.content, Option.map_inj_right fun _ _ ↦ Content.noun.inj]

/-- A degree phrase with *te* that is left over has moved out, unless the antecedent has one in the
same place. -/
theorem moved_of_recoverable (h : Recoverable Eq Eq a.content t.content predP.domain)
    (ha : a.degree ≠ t.degree) : t.moved := by
  have := (recoverable_predP_iff.1 h).2.1
  by_contra ht
  simp only [Clause.content, ht] at this
  split at this <;> simp_all

/-- After an antecedent with *te* in place, a silent degree phrase has not moved. *The day after
tomorrow won't be*, after *Tomorrow will be a hotter day than today*, has the degree phrase below
negation. -/
theorem not_moved_of_recoverable (h : Recoverable Eq Eq a.content t.content predP.domain)
    (ha : ¬ a.moved) : ¬ t.moved := fun ht ↦ by
  simpa [Clause.content, ha, ht] using (recoverable_predP_iff.1 h).2.1

/-- The silent sites if the degree phrase is pronounced in place and the rest of the predicate
phrase is silent around it. -/
def aroundDegP : Set Site := predP.domain \ {.adjunct .A}

/-- What matches the antecedent does so also where the degree phrase is pronounced in place, so
recoverability does not tell the two accounts apart. -/
theorem recoverable_aroundDegP_iff : Recoverable Eq Eq a.content t.content aroundDegP ↔
    a.adjective = t.adjective ∧ a.noun = t.noun := by
  have h x : x ∈ aroundDegP ↔ x = .head .A ∨ x = .head .N := by
    rw [aroundDegP, mem_sdiff, mem_domain_predP, mem_singleton_iff]
    aesop
  simp only [recoverable_eq_iff, h, forall_eq_or_imp, forall_eq]
  simp [Clause.content, Option.map_inj_right fun _ _ ↦ Content.noun.inj]

/-! ### Comparative deletion -/

/-- The polarity of a clause. -/
def Clause.polarity (c : Clause) : Polarity := if c.negated then .negative else .positive

/-- A site of a than-clause that would be heard: tense has a null allomorph there, and a trace is
silent. -/
def Clause.Audible (c : Clause) (x : Site) : Prop :=
  c.content x ∉ [none, some .tense, some .trace]

/-- The than-clause `s` of a degree phrase in the matrix clause `m` is reduced to its subject by
the ellipsis `e`: what `e` silences is recoverable from the matrix clause, and `e` silences all that
would be heard. -/
structure Reduces (e : Ellipsis spine) (m s : Clause) : Prop where
  degree : s.degree = .op
  moved : s.moved
  recoverable : Recoverable Eq Eq m.content s.content e.domain
  silent : ∀ x, s.Audible x → x ∈ e.domain

/-- A than-clause has a negation only if its matrix clause does and the degree phrase has moved.
Otherwise the ellipsis would have to silence the trace of the null operator with nothing to match
it but the degree phrase itself. -/
theorem Reduces.moved_of_negated (h : Reduces e m s) (hs : s.negated) :
    m.moved ∧ m.negated := by
  have hN : e.Deletes (.head .Neg) := h.silent _ (by simp [Clause.Audible, Clause.content, hs])
  have hD : e.Deletes (.adjunct .A) := hN.of_rank_le (by decide)
  have hN' := recoverable_eq_iff.1 h.recoverable _ hN
  have hD' := recoverable_eq_iff.1 h.recoverable _ hD
  simp only [Clause.content, hs, h.moved, ite_true] at hN' hD'
  constructor
  · by_contra hm
    simp [hm] at hD'
  · by_contra hm
    simp [hm] at hN'

/-- Predicate deletion, which silences the adjective and spares its specifier, is always
possible. -/
theorem reduces_predicate (m : Clause) :
    Reduces ⟨.N, by decide⟩ m { adjective := m.adjective, degree := .op, moved := true } where
  degree := rfl
  moved := rfl
  recoverable := recoverable_eq_iff.2 fun x hx ↦ by
    obtain rfl : x = .head .A := by
      rw [Ellipsis.mem_domain] at hx
      rcases x with c | c <;> cases c <;> revert hx <;> decide
    rfl
  silent x hx := by
    rcases x with c | c <;> cases c <;> simp [Clause.Audible, Clause.content] at hx ⊢
    decide

/-- Clausal deletion, which silences all below the subject, is possible where the degree phrase has
moved. -/
theorem reduces_clausal (hm : m.moved) :
    Reduces ⟨.C, by decide⟩ m { m with degree := .op } where
  degree := rfl
  moved := hm
  recoverable := recoverable_eq_iff.2 fun x _ ↦ by
    rcases x with x | x <;> cases x <;> simp [Clause.content, hm]
  silent x hx := by
    rcases x with x | x <;> cases x <;> simp [Clause.Audible, Clause.content, hm] at hx ⊢ <;> decide

/-! ### Readings -/

/-- The truth of the matrix clause `m` with the than-clause `s`, where their subjects measure `a`
and `b`. A degree phrase is interpreted where it is pronounced. -/
def Truth {D : Type*} [Preorder D] (m s : Clause) (a b : D) : Prop :=
  if m.moved then Te (s.polarity • Iic b) (m.polarity • Iic a)
  else if m.negated then ¬ Te (s.polarity • Iic b) (Iic a) else Te (s.polarity • Iic b) (Iic a)

section Reading

variable (D : Type*) [LinearOrder D]

/-- A reading of a clause with *te*: the than-clause is reduced by some ellipsis, and the result is
not true whatever the two measures. -/
def Clause.Reading {D : Type*} [LinearOrder D] (m : Clause) (a b : D) : Prop :=
  ∃ e s, Reduces e m s ∧ (¬ ∀ a b : D, Truth m s a b) ∧ Truth m s a b

/-- How the measure of the subject can compare with that of the standard if the clause is true. -/
def Clause.orders (m : Clause) : List Ordering :=
  if m.negated then if m.moved then [.lt] else [.lt, .eq] else [.gt]

variable {D} [NoMaxOrder D] {a b : D}

/-- An affirmative clause says that the subject measures more than the standard, a negative one
with the degree phrase in place that it does not, and a negative one with the degree phrase moved
that it measures less. -/
theorem reading_iff : m.Reading a b ↔ cmp a b ∈ m.orders := by
  have key {s : Clause} (hs : s.negated = (m.moved && m.negated)) (a b : D) :
      Truth m s a b ↔ cmp a b ∈ m.orders := by
    rcases hm : m.moved <;> rcases hn : m.negated <;>
      simp only [Truth, Clause.orders, Clause.polarity, hm, hn, hs, Bool.and_true, Bool.and_false,
        ite_true, ite_false, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false,
        cmp_eq_lt_iff, cmp_eq_gt_iff, cmp_eq_eq_iff]
    · exact (te_smul_Iic .positive).trans Polarity.comparative_positive_Iic
    · exact (not_congr <| (te_smul_Iic .positive).trans Polarity.comparative_positive_Iic).trans <|
        not_lt.trans le_iff_lt_or_eq
    · exact (te_smul_Iic .positive).trans Polarity.comparative_positive_Iic
    · exact (te_smul_Iic .negative).trans Polarity.comparative_negative_Iic
  have hne : ¬ ∀ a b : D, cmp a b ∈ m.orders := fun h ↦ by
    obtain ⟨c, hc⟩ := exists_gt a
    have h₁ := h a a
    have h₂ := h c a
    rw [cmp_self_eq_eq] at h₁
    rw [(cmp_eq_gt_iff _ _).2 hc] at h₂
    revert h₁ h₂
    rcases hm : m.moved <;> rcases hn : m.negated <;> simp [Clause.orders, hm, hn]
  constructor
  · rintro ⟨e, s, h, hn, ht⟩
    by_cases hs : s.negated = (m.moved && m.negated)
    · exact (key hs a b).1 ht
    · rcases hs' : s.negated
      · obtain ⟨hm, hm'⟩ : m.moved ∧ m.negated := by simpa [hs'] using hs
        refine absurd (fun a b ↦ ?_) hn
        simpa [Truth, hm, hm', Clause.polarity, hs'] using te_Iic_compl_Iic
      · exact absurd (by simp [hs', h.moved_of_negated hs']) hs
  · intro h
    rcases hm : m.moved
    · have hs := key (s := { adjective := m.adjective, degree := .op, moved := true })
        (by simp [hm])
      exact ⟨_, _, reduces_predicate m, by simpa only [hs], (hs a b).2 h⟩
    · have hs := key (s := { m with degree := .op }) (by simp [hm])
      exact ⟨_, _, reduces_clausal hm, by simpa only [hs], (hs a b).2 h⟩

end Reading

/-- A degree phrase above negation gives the *less*-comparative. -/
theorem reading_iff_comparative_negative {D : Type*} [LinearOrder D] [NoMaxOrder D] {a b : D}
    (hm : m.moved) (hn : m.negated) :
    m.Reading a b ↔ Polarity.negative.Comparative (Iic b) (Iic a) := by
  simp [reading_iff, Clause.orders, hm, hn, Polarity.comparative_negative_Iic, cmp_eq_lt_iff]

/-! ### The examples -/

/-- The clause with *te* that a sentence of the paper is, if its degree phrase is in place or has
moved. -/
def clause (x : Example) (moved : Bool) : Option Clause :=
  x.adjective.map fun A ↦ ⟨A, x.noun, x.polarity = some .negative, .te, moved⟩

/-- `t` is a clause that the sentence can be: one with the degree phrase where it is heard, or, if
the predicate phrase is silent or replaced by *kule(h)*, one with a predicate phrase recoverable
from that of an antecedent in the positive form. -/
def Derives (x : Example) (t : Clause) : Prop :=
  match x.form with
  | some .inSitu => ¬ t.moved
  | some .fronted => t.moved
  | some .ellipsis | some .proform => ∃ moved,
      Recoverable Eq Eq { t with degree := .pos, moved }.content t.content predP.domain
  | none => False

/-- The order of the subject's measure and the standard's in the situation judged. -/
def order (x : Example) : Option Ordering :=
  x.reading.map fun | .superior => .gt | .equal => .eq | .inferior => .lt

/-- The sentence is accepted in the situation judged. -/
abbrev Accepted (x : Example) : Prop := x.datum.judgment = .acceptable

/-- The analysis lets the sentence be true in the situation judged. -/
def Predicted (D : Type*) [LinearOrder D] (x : Example) : Prop :=
  ∃ moved, ∃ t ∈ clause x moved, Derives x t ∧ ∃ a b : D, cmp a b ∈ order x ∧ t.Reading a b

/-- The same with a degree phrase pronounced in place and the ellipsis around it. -/
def PredictedInSitu (D : Type*) [LinearOrder D] (x : Example) : Prop :=
  ∃ t ∈ clause x false,
    Recoverable Eq Eq { t with degree := .pos }.content t.content aroundDegP ∧
      ∃ a b : D, cmp a b ∈ order x ∧ t.Reading a b

/-- Ellipsis of the predicate phrase and its replacement by *kule(h)* both require that the degree
phrase have moved. -/
theorem derives_iff {x : Example} (ht : t.degree = .te) : Derives x t ↔
    x.form = some .inSitu ∧ ¬ t.moved ∨ x.form ≠ some .inSitu ∧ x.form ≠ none ∧ t.moved := by
  have h : (∃ moved, Recoverable Eq Eq { t with degree := .pos, moved }.content t.content
      predP.domain) ↔ t.moved :=
    ⟨fun ⟨_, h⟩ ↦ moved_of_recoverable h (by simp [ht]), fun h ↦ ⟨true, recoverable_predP_iff.2
      ⟨rfl, by simp [Clause.content, h], rfl⟩⟩⟩
  unfold Derives
  split <;> simp_all

section

variable (D : Type*) [LinearOrder D] [NoMaxOrder D] [Nonempty D]

theorem exists_cmp_reading_iff (o : Option Ordering) :
    (∃ a b : D, cmp a b ∈ o ∧ t.Reading a b) ↔ ∃ i ∈ o, i ∈ t.orders := by
  simp only [reading_iff]
  refine ⟨fun ⟨a, b, h, h'⟩ ↦ ⟨_, h, h'⟩, fun ⟨i, h, h'⟩ ↦ ?_⟩
  obtain ⟨c⟩ := ‹Nonempty D›
  obtain ⟨d, hd⟩ := exists_gt c
  cases i
  · exact ⟨c, d, (cmp_eq_lt_iff _ _).2 hd ▸ ⟨h, h'⟩⟩
  · exact ⟨c, c, cmp_self_eq_eq c ▸ ⟨h, h'⟩⟩
  · exact ⟨d, c, (cmp_eq_gt_iff _ _).2 hd ▸ ⟨h, h'⟩⟩

/-- The analysis lets each sentence be true in just the situations the article reports. -/
theorem accepted_iff (x : Example) : Accepted x ↔ Predicted D x := by
  have h : Predicted D x ↔ ∃ moved, ∃ t ∈ clause x moved,
      (x.form = some .inSitu ∧ ¬ t.moved ∨ x.form ≠ some .inSitu ∧ x.form ≠ none ∧ t.moved) ∧
        ∃ i ∈ order x, i ∈ t.orders := by
    refine exists_congr fun mv ↦ exists_congr fun t ↦ and_congr_right fun ht ↦ and_congr
      (derives_iff ?_) (exists_cmp_reading_iff D _)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 ht
    rfl
  rw [h]
  clear h
  revert x
  decide +kernel

/-- With the degree phrase pronounced in place, the elliptical sentence should have the reading of
the full one, on which the two houses can be of one size. -/
theorem predictedInSitu_iff {x : Example} (hx : x.form = some .ellipsis) :
    (Accepted x ↔ PredictedInSitu D x) ↔ x ≠ .ex_46b_equal := by
  simp only [PredictedInSitu, exists_cmp_reading_iff, recoverable_aroundDegP_iff, true_and]
  revert x
  decide +kernel

end

end Park2026
