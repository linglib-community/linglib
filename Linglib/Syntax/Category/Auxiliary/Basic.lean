/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.Sublists
public import Linglib.Morphology.Inflection.Paradigm.Agreement
public import Linglib.Morphology.Word.Features
public import Linglib.Syntax.Category.Verb.Tense

/-!
# Auxiliary

An auxiliary verb is an element on the continuum from lexical verb to functional affix that,
somewhat bleached, expresses a verbal category, most often aspect or modality but also tense,
negative polarity or voice, and forms a single clause with a lexical verb. No language-
independent criterion separates it from a lexical verb, so the class is drawn language by
language, English's by the constructions of negation, inversion, code and emphasis.

Syntactically an auxiliary is a verb that takes a nonfinite complement, as *begin* does in *She
began writing a novel*. It determines the inflectional form of the next verb in the sequence: an
English modal the plain form, perfect *have* the past participle, progressive *be* the
gerund-participle and passive *be* the past participle. A verb can therefore follow an auxiliary
only in a nonfinite form. The English modals have only finite forms, so none follows another
auxiliary, where the German modals, which have infinitives, do.

This file provides the entry of a member of such a class, a word form in the cells it is entered
for with the features those cells share, and an auxiliary in one of its uses, its finite
paradigms and its other forms with the nonfinite form it determines in the next verb. Language
files supply the entries.

## Main declarations

* `Auxiliary.Form`: the entry, a form of an auxiliary.
* `Word.Features.finite`, `Word.Features.nonfinite`: the features of a finite form, and the
  nonfinite form that the features of a token mark.
* `Auxiliary.Construction`: an auxiliary verb construction, an auxiliary with the form it
  determines in the next verb, with `Construction.forms`, its forms, `Construction.words`, its
  finite tokens, and `Construction.finite?`, its finite form for a subject.
* `Auxiliary.Construction.CanPrecede`: the second auxiliary has the form the first determines.
* `Auxiliary.Construction.Realizes`, `Auxiliary.Construction.IsSequence`: forms that realize given
  auxiliaries one by one, each later one in the form its predecessor determines; and forms that
  realize some of a list of auxiliaries in its order, the first in a primary form.
* `Auxiliary.Governs`: a form of an auxiliary governs a form in the nonfinite form the auxiliary
  determines.

## Main results

* `Auxiliary.Construction.forall_sublist_exists_realizes_iff`: every choice among the auxiliaries
  of an order is realized exactly when each has the form that every earlier one determines and
  each has a primary form.
* `Auxiliary.Construction.Realizes.unique`: forms realize one list of auxiliaries only, when no
  form belongs to two auxiliaries that determine the same form.
* `Auxiliary.exists_subset_realizes_iff`: with no order imposed, forms realize some auxiliaries
  exactly when each governs the next.

## Implementation notes

An entry is a word form, not a lexeme: English *can* and *could* are two entries, as they are two
expressions of modal meaning, and English *were* is two, the preterite and the irrealis. A syncretic
entry, English *are* of the second person and the plurals, carries no person or number, and the
cells it realizes are read off the paradigm that has it. The finite forms of an auxiliary in one use
are computed from its paradigms, each form once with the agreement features that the cells it
realizes share. The progressive and the passive of English are entered as two auxiliaries that share
the forms of *be*, each determining one form. The participles are told apart by their kind.

## References

* [anderson-2006a]
* [huddleston-pullum-2002]
-/

@[expose] public section

open Word (Features)
open Tense.Form (Nonfinite)
open scoped List

/-- The features of a finite form in a tense, and in a mood where the language marks one. -/
def Word.Features.finite (tense : Tense) (mood : Option UD.Mood := none) : Features :=
  .of (verbForm := some .finite) (tense := some tense) (mood := mood)

/-- The nonfinite form that the features of a token mark: the infinitive, or the present or the
past participle by its kind. -/
def Word.Features.nonfinite (f : Features) : Option Nonfinite :=
  match f .verbForm, f .participle with
  | some .infinitive, _ => some .infinitive
  | some .participle, some .present => some .presentParticiple
  | some .participle, some .past => some .pastParticiple
  | _, _ => none

theorem Word.Features.nonfinite_eq_none_of_fin {f : Features} (h : f .verbForm = some .finite) :
    f.nonfinite = none := by
  simp [Word.Features.nonfinite, h]

namespace Auxiliary

/-- A form of an auxiliary: a word form in the cells it is entered for, with the features those
cells share. -/
structure Form where
  form : String
  /-- The features the cells of the entry share. -/
  features : Features := .of

instance : DecidableEq Form := fun a b ↦
  decidable_of_iff (a.form = b.form ∧ a.features = b.features) <| by
    cases a; cases b; simp

/-- An auxiliary verb construction: a particular auxiliary in combination with a lexical verb
in a particular form, as English *be* with the gerund-participle in the progressive and with the
past participle in the passive ([anderson-2006a]). It holds the auxiliary, by its finite
paradigms and its other forms, and the nonfinite form it determines in the next verb. -/
structure Construction where
  /-- The finite paradigms of the auxiliary in this use, each with the features its forms share
  beside those of agreement, the tense and the mood it is for among them. -/
  finite : List (Features × Agreement.Paradigm String) := []
  /-- The forms entered one by one: the nonfinite forms, and the finite forms of no paradigm. -/
  others : List Form := []
  /-- The nonfinite form the auxiliary determines in the next verb. -/
  determines : Nonfinite

namespace Construction

instance : DecidableEq Construction := fun c c' ↦
  decidable_of_iff
    (c.finite = c'.finite ∧ c.others = c'.others ∧ c.determines = c'.determines) <| by
    cases c; cases c'; simp

/-- The finite forms of the auxiliary: each form of each paradigm once, with the features of the
paradigm and the agreement features its cells share. -/
def finiteForms (c : Construction) : List Form :=
  c.finite.flatMap fun p ↦ p.2.entries.map fun e ↦ ⟨e.2, p.1.withAgreement e.1⟩

/-- The forms of the auxiliary in this use. -/
def forms (c : Construction) : List Form := c.finiteForms ++ c.others

/-- The finite tokens of the auxiliary, one in each cell of each paradigm. -/
def words (c : Construction) : List Word := c.finite.flatMap fun p ↦ p.2.words .AUX p.1

/-- The form of the paradigm with the features `f` for a subject with the agreement features
`x`. -/
def finite? (c : Construction) (f : Features) (x : Agreement.Features) : Option String :=
  (c.finite.lookup f).bind (·.realize x)

/-- The form of the auxiliary in a nonfinite form, if it has one. -/
def form? (c : Construction) (n : Nonfinite) : Option String :=
  (c.forms.find? (·.features.nonfinite = some n)).map (·.form)

/-- `c.CanPrecede c'` when the auxiliary of `c'` has the form that the auxiliary of `c`
determines. -/
def CanPrecede (c c' : Construction) : Prop :=
  ∃ b ∈ c'.forms, b.features.nonfinite = some c.determines

instance (c c' : Construction) : Decidable (c.CanPrecede c') :=
  inferInstanceAs (Decidable (∃ b ∈ c'.forms, _))

/-- `Realizes cs l n m` when the forms `l` are forms of the auxiliaries `cs` one by one, the
first in the form `n` and each later one in the form its predecessor determines, and `m` is the
form the last determines, or `n` when there is none. The form `none` is a primary form. -/
def Realizes : List Construction → List Form → Option Nonfinite → Option Nonfinite → Prop
  | [], [], n, m => n = m
  | c :: cs, a :: l, n, m =>
    a ∈ c.forms ∧ a.features.nonfinite = n ∧ Realizes cs l (some c.determines) m
  | _, _, _, _ => False

instance : ∀ (cs : List Construction) (l : List Form) (n m : Option Nonfinite),
    Decidable (Realizes cs l n m)
  | [], [], _, _ => inferInstanceAs (Decidable (_ = _))
  | c :: cs, _ :: l, _, m =>
    haveI := instDecidableRealizes cs l (some c.determines) m
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | [], _ :: _, _, _ | _ :: _, [], _, _ => inferInstanceAs (Decidable False)

section Realizes

variable {c : Construction} {C S cs cs' : List Construction} {l : List Form}
  {n m : Option Nonfinite}

theorem realizes_cons : Realizes (c :: cs) l n m ↔
    ∃ a l', l = a :: l' ∧ a ∈ c.forms ∧ a.features.nonfinite = n ∧
      Realizes cs l' (some c.determines) m := by
  cases l with
  | nil => exact ⟨False.elim, by simp⟩
  | cons a l => simp [Realizes]

/-- The form that a realization begins in is that of its first auxiliary, or that of the verb after
the auxiliaries when there is none. -/
theorem Realizes.eq_elim_head? (h : Realizes cs l n m) :
    n = l.head?.elim m (·.features.nonfinite) := by
  cases cs <;> cases l <;> first | exact h | exact h.elim | exact h.2.1.symm

/-- Some forms realize the auxiliaries `cs` exactly when each auxiliary has the form its
predecessor determines and the first has the form `n`. -/
theorem exists_realizes_iff :
    (∃ l m, Realizes cs l n m) ↔
      cs.IsChain CanPrecede ∧ ∀ c ∈ cs.head?, ∃ a ∈ c.forms, a.features.nonfinite = n := by
  induction cs generalizing n with
  | nil => exact ⟨fun _ ↦ ⟨.nil, by simp⟩, fun _ ↦ ⟨[], n, rfl⟩⟩
  | cons c cs ih =>
    have h : (∃ l m, Realizes (c :: cs) l n m) ↔
        (∃ a ∈ c.forms, a.features.nonfinite = n) ∧
          ∃ l m, Realizes cs l (some c.determines) m := by
      simp only [realizes_cons]
      exact ⟨fun ⟨_, m, a, l, _, ha, hn, h⟩ ↦ ⟨⟨a, ha, hn⟩, l, m, h⟩,
        fun ⟨⟨a, ha, hn⟩, l, m, h⟩ ↦ ⟨_, m, a, l, rfl, ha, hn, h⟩⟩
    simp only [h, ih, List.isChain_cons, List.head?_cons, Option.mem_some_iff, forall_eq',
      CanPrecede, and_comm]

/-- Every choice among the auxiliaries of `S`, in its order, is realized with the first in a
primary form exactly when each auxiliary has the form that every earlier one determines and each
has a primary form. The auxiliaries are then all optional. -/
theorem forall_sublist_exists_realizes_iff :
    (∀ cs, cs <+ S → ∃ l m, Realizes cs l none m) ↔
      S.Pairwise CanPrecede ∧ ∀ c ∈ S, ∃ a ∈ c.forms, a.features.nonfinite = none := by
  simp only [exists_realizes_iff]
  refine ⟨fun h ↦ ⟨List.pairwise_iff_forall_sublist.2 fun hs ↦ ?_, fun c hc ↦ ?_⟩,
    fun ⟨hS, hp⟩ cs hcs ↦ ⟨(hS.sublist hcs).isChain, fun c hc ↦
      hp c (hcs.subset (List.mem_of_mem_head? hc))⟩⟩
  · exact (List.isChain_cons_cons.1 (h _ hs).1).1
  · exact (h [c] (List.singleton_sublist.2 hc)).2 c rfl

/-- Where no form belongs to two auxiliaries of `C` that determine the same form, the forms and
the form of the verb after them realize one list of auxiliaries of `C` only. -/
theorem Realizes.unique
    (hC : ∀ c ∈ C, ∀ c' ∈ C, ∀ a ∈ c.forms, a ∈ c'.forms → c.determines = c'.determines → c = c')
    (hcs : cs ⊆ C) (hcs' : cs' ⊆ C) (h : Realizes cs l n m) (h' : Realizes cs' l n m) :
    cs = cs' := by
  induction l generalizing cs cs' n with
  | nil => cases cs <;> cases cs' <;> first | rfl | exact h.elim | exact h'.elim
  | cons a l ih =>
    cases cs with
    | nil => exact h.elim
    | cons c cs => cases cs' with
      | nil => exact h'.elim
      | cons c' cs' =>
        have hd := h.2.2.eq_elim_head?.trans h'.2.2.eq_elim_head?.symm
        rw [List.cons_subset] at hcs hcs'
        obtain rfl := hC c hcs.1 c' hcs'.1 a h.1 h'.1 (Option.some_injective _ hd)
        rw [ih hcs.2 hcs'.2 h.2.2 h'.2.2]

end Realizes

/-- The forms `l` are a sequence of auxiliaries with the order `S` before a verb in the form
`m` when they realize some of the auxiliaries of `S` in its order, the first in a primary form.
-/
def IsSequence (S : List Construction) (l : List Form) (m : Option Nonfinite) : Prop :=
  ∃ cs ∈ S.sublists, Realizes cs l none m

instance (S : List Construction) (l : List Form) (m : Option Nonfinite) :
    Decidable (IsSequence S l m) :=
  inferInstanceAs (Decidable (∃ cs ∈ S.sublists, _))

/-- With no auxiliary the verb is in a primary form. -/
@[simp] theorem isSequence_nil {S : List Construction} {m : Option Nonfinite} :
    IsSequence S [] m ↔ m = none := by
  refine ⟨fun ⟨cs, _, h⟩ ↦ ?_, fun h ↦ ⟨[], List.mem_sublists.2 (List.nil_sublist _), h ▸ rfl⟩⟩
  cases cs with
  | nil => exact h.symm
  | cons => exact h.elim

/-- The first auxiliary of a sequence is in a primary form. -/
theorem IsSequence.nonfinite_head {S : List Construction} {a : Form} {l : List Form}
    {m : Option Nonfinite} (h : IsSequence S (a :: l) m) : a.features.nonfinite = none := by
  obtain ⟨cs, _, h⟩ := h
  cases cs with
  | nil => exact h.elim
  | cons => exact h.2.1

end Construction

variable {C : List Construction} {a b : Form}

/-- Among the constructions `C`, the form `a` governs the form `b` when `a` is a form of an
auxiliary that determines the nonfinite form `b` is in. -/
def Governs (C : List Construction) (a b : Form) : Prop :=
  ∃ c ∈ C, a ∈ c.forms ∧ b.features.nonfinite = some c.determines

instance (C : List Construction) (a b : Form) : Decidable (Governs C a b) :=
  inferInstanceAs (Decidable (∃ c ∈ C, _ ∧ _))

/-- A form in no nonfinite form is governed by none. -/
theorem not_governs_of_nonfinite_eq_none (h : b.features.nonfinite = none) : ¬Governs C a b :=
  fun ⟨_, _, _, hn⟩ ↦ by simp [h] at hn

/-- With no order imposed, the forms `l` realize some auxiliaries of `C` exactly when each form
governs the next, the first is in the form `n` and the last is a form of an auxiliary of `C`. -/
theorem exists_subset_realizes_iff {l : List Form} {n : Option Nonfinite} :
    (∃ cs ⊆ C, ∃ m, Construction.Realizes cs l n m) ↔ l.IsChain (Governs C) ∧
      (∀ a ∈ l.head?, a.features.nonfinite = n) ∧ ∀ a ∈ l.getLast?, ∃ c ∈ C, a ∈ c.forms := by
  induction l generalizing n with
  | nil => exact ⟨fun _ ↦ ⟨.nil, by simp⟩, fun _ ↦ ⟨[], List.nil_subset _, n, rfl⟩⟩
  | cons a l ih =>
    have h : (∃ cs ⊆ C, ∃ m, Construction.Realizes cs (a :: l) n m) ↔
        a.features.nonfinite = n ∧ ∃ c ∈ C, a ∈ c.forms ∧
          ∃ cs ⊆ C, ∃ m, Construction.Realizes cs l (some c.determines) m := by
      constructor
      · rintro ⟨_ | ⟨c, cs⟩, hcs, m, h⟩
        · exact h.elim
        · rw [List.cons_subset] at hcs
          exact ⟨h.2.1, c, hcs.1, h.1, cs, hcs.2, m, h.2.2⟩
      · rintro ⟨hn, c, hc, ha, cs, hcs, m, h⟩
        exact ⟨c :: cs, List.cons_subset.2 ⟨hc, hcs⟩, m, ha, hn, h⟩
    simp only [h, ih]
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.head?_cons, Option.mem_some_iff, forall_eq', List.isChain_cons_cons,
        List.getLast?_cons_cons, Governs]
      exact ⟨fun ⟨hn, c, hc, ha, hl, hb, hlast⟩ ↦ ⟨⟨⟨c, hc, ha, hb⟩, hl⟩, hn, hlast⟩,
        fun ⟨⟨⟨c, hc, ha, hb⟩, hl⟩, hn, hlast⟩ ↦ ⟨hn, c, hc, ha, hl, hb, hlast⟩⟩

theorem Construction.Realizes.isChain_governs {cs : List Construction} {l : List Form}
    {n m : Option Nonfinite} (hC : cs ⊆ C) (h : Realizes cs l n m) : l.IsChain (Governs C) :=
  (exists_subset_realizes_iff.1 ⟨cs, hC, m, h⟩).1

/-- In a sequence of auxiliaries each form governs the next. -/
theorem Construction.IsSequence.isChain_governs {l : List Form} {m : Option Nonfinite}
    (h : Construction.IsSequence C l m) : l.IsChain (Governs C) :=
  let ⟨_, hcs, h⟩ := h
  h.isChain_governs (List.mem_sublists.1 hcs).subset

end Auxiliary
