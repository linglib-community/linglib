/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.Sections
public import Linglib.Languages.English.Auxiliaries
public import Linglib.Languages.English.Verbs.Levin
public import Linglib.Data.Examples.HuddlestonPullum2002
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Examples.Gloss

/-!
# Combinations of English auxiliary verbs

An English verb group has up to four auxiliaries before its lexical verb, in the order modal,
perfect *have*, progressive *be*, passive *be*, and each auxiliary determines the inflectional
form of the verb after it. The first verb of the group is in a primary form. A string of verb
forms is such a group when its auxiliaries realize some of the four in that order, the first in
a primary form and each later one in the form its predecessor determines, and the lexical verb
is in the form the last auxiliary determines.

This file reads the verb group of each example from the spans the rows mark and proves that an
example is acceptable exactly when its verbs are such a group. The grammar counts sixteen
combinations, as the four auxiliaries are optional and fixed in their order, and lists them in a
table. The forms leave all four optional because each auxiliary has the form that every earlier
one determines, and the rows of the table are the sixteen choices, each once. The starred examples
fail for two reasons. In *had could win* and four others a modal is not first, which the grammar
derives from the modals' lack of secondary forms. In *is having read* and *was been eating* each
form is the one its predecessor determines, and only the order of the auxiliaries is violated.

## Main declarations

* `HuddlestonPullum2002.Examples.Example.Realizes`: the verbs of an example realize given
  auxiliaries and a lexical verb in the form the last of them determines.
* `HuddlestonPullum2002.Examples.Example.Parses`: the verbs of an example are a verb group.
* `HuddlestonPullum2002.judgment_acceptable_iff_parses`: an example is acceptable exactly when
  its verbs are a verb group.
* `HuddlestonPullum2002.table_realizes`: the rows of the table are the choices among the four
  auxiliaries.
* `HuddlestonPullum2002.exists_subset_realizes_iff`: with no order imposed on the auxiliaries, the
  examples excluded are those with a modal that is not first.

## Implementation notes

* A span names the lexeme its word is a form of. The entry is found among the forms of that
  lexeme by the spelling of the word, so *have* after a modal is read as the plain form and
  *have* after a subject as the plain present.
* The table prints no mark on the rows with two secondary forms of *be*, as *will be being taken*,
  and they are acceptable here. The grammar says that some speakers avoid them (p. 106).
* Only examples whose verbs are modals, *have*, *be* and a lexical verb are recorded, and not all of
  those. The examples with *do*, with aspectual *use* and with *be able* are not.

## References

* [huddleston-pullum-2002]
-/

@[expose] public section

namespace HuddlestonPullum2002

open English English.Auxiliaries Auxiliary
open Tense.Form (Nonfinite)
open scoped List

/-- The forms of the auxiliary that a lexeme of the rows names. A lexical verb has none. -/
def Examples.Lexeme.auxiliaryForms : Examples.Lexeme → List Auxiliary.Form
  | .will => [↑Auxiliaries.will, ↑would]
  | .can => [↑Auxiliaries.can, ↑could]
  | .may => [↑Auxiliaries.may, ↑might]
  | .haveVerb => perfect.forms
  | .beVerb => progressive.forms ++ passive.forms
  | _ => []

/-- The lexical verb that a lexeme of the rows names. -/
def Examples.Lexeme.verb? : Examples.Lexeme → Option Verbs.Verb
  | .take => some Verbs.take
  | .win => some Verbs.win
  | .read => some Verbs.read
  | .swim => some Verbs.swim
  | .help => some Verbs.help
  | .eat => some Verbs.eat
  | _ => none

namespace Examples.Example

variable (x : Examples.Example)

/-- The entries that each auxiliary span of the example can be, in order: the forms of the
lexeme the span names that are written as its word. -/
def auxiliaries : List (List Auxiliary.Form) :=
  (x.datum.spans.filter (Examples.label? · = some .auxiliary)).map fun sp ↦
    ((Examples.lexeme? sp).elim [] (·.auxiliaryForms)).filter fun a ↦
      Gloss.tokens a.form = (sp.words x.datum).map (·.wordform)

/-- The lexical verb of the example is written as its form `m`, a primary form for `none`. -/
def VerbIn (m : Option Nonfinite) : Prop :=
  ∀ sp ∈ x.datum.spans, Examples.label? sp = some .verb →
    ∃ v ∈ (Examples.lexeme? sp).bind (·.verb?), ∃ c : Verbs.Verb.Cell, c.nonfinite = m ∧
      Gloss.tokens (v.realize c) = (sp.words x.datum).map (·.wordform)

instance (m : Option Nonfinite) : Decidable (x.VerbIn m) :=
  inferInstanceAs (Decidable (∀ sp ∈ _, _))

/-- The verbs of the example realize the auxiliaries `cs`, the first verb in a primary form, and
the lexical verb is in the form they determine. -/
def Realizes (cs : List Construction) : Prop :=
  ∃ l ∈ x.auxiliaries.sections, ∃ m, Construction.Realizes cs l none m ∧ x.VerbIn m

instance (cs : List Construction) : Decidable (x.Realizes cs) :=
  inferInstanceAs (Decidable (∃ l ∈ _, _))

/-- The verbs of the example are a verb group: they realize some of the four auxiliaries in the
English order. -/
def Parses : Prop := ∃ cs ∈ sequence.sublists, x.Realizes cs

instance : Decidable x.Parses := inferInstanceAs (Decidable (∃ cs ∈ _, _))

end Examples.Example

/-! ### The words of the rows -/

theorem auxiliaryForms_subset : ∀ l : Examples.Lexeme, ∀ a ∈ l.auxiliaryForms,
    a ∈ sequence.flatMap (·.forms) := by
  decide

-- every span is written as a form of the lexeme it names
theorem spans_written : ∀ x : Examples.Example,
    (∀ c ∈ x.auxiliaries, c ≠ []) ∧ ∃ m, x.VerbIn m := by
  decide +kernel

-- no word written as a form of an auxiliary goes unmarked
theorem auxiliaries_marked : ∀ x : Examples.Example,
    (x.datum.glossedWords.filter fun w ↦
      ∃ a ∈ sequence.flatMap (·.forms), Gloss.tokens a.form = [w.wordform]).length =
        x.auxiliaries.length := by
  decide +kernel

/-! ### The judgments -/

/-- An example is acceptable exactly when its verbs are a verb group. -/
theorem judgment_acceptable_iff_parses :
    ∀ x : Examples.Example, x.datum.judgment = .acceptable ↔ x.Parses := by
  decide +kernel

/-! ### The table

The table [43] gives the lexical verb *take* with no auxiliary and with *is*, *has* or *will*
first. -/

/-- The rows of the table, in its order. -/
def table : List Examples.Example :=
  [.ex_43i, .ex_43ii, .ex_43iii, .ex_43iv, .ex_43v, .ex_43vi, .ex_43vii, .ex_43viii, .ex_43ix,
    .ex_43x, .ex_43xi, .ex_43xii, .ex_43xiii, .ex_43xiv, .ex_43xv, .ex_43xvi]

/-- The rows of the table are the choices among the four auxiliaries, each once and in the order
of `List.sublists'`, the passive varying fastest and the modal slowest. That each choice is a
combination of English is `English.Auxiliaries.exists_realizes_of_sublist`. -/
theorem table_realizes :
    List.Forall₂ (fun x cs ↦ ∀ cs' ∈ sequence.sublists', x.Realizes cs' ↔ cs' = cs)
      table sequence.sublists' := by
  decide +kernel

/-! ### The starred examples -/

/-- *is having read* realizes a perfect under a progressive, and *was been eating* a progressive
under a passive: each form is the one its predecessor determines, and only the order is
violated. -/
theorem realizes_not_parses :
    (Examples.Example.ex_41iib.Realizes [progressive, perfect] ∧
        ¬Examples.Example.ex_41iib.Parses) ∧
      Examples.Example.ex_44_wasBeenEating.Realizes [passive, progressive] ∧
        ¬Examples.Example.ex_44_wasBeenEating.Parses := by
  decide +kernel

/-- With no order imposed on the auxiliaries, the examples excluded are those with a modal that is
not first, as no auxiliary determines a form that a modal has. -/
theorem exists_subset_realizes_iff (x : Examples.Example) :
    (∃ cs ⊆ sequence, x.Realizes cs) ↔
      ∃ l ∈ x.auxiliaries.sections, ∀ a ∈ l.tail, a ∉ modal.forms := by
  refine ⟨fun ⟨_, hcs, l, hl, _, h, _⟩ ↦
    ⟨l, hl, fun _ ha hm ↦ notMem_tail_of_mem_forms_modal (h.isChain_governs hcs) hm ha⟩, ?_⟩
  have h : ∀ x : Examples.Example, (∃ l ∈ x.auxiliaries.sections, ∀ a ∈ l.tail, a ∉ modal.forms) →
      ∃ cs ∈ [progressive, perfect] :: [passive, progressive] :: sequence.sublists,
        cs ⊆ sequence ∧ x.Realizes cs := by
    decide +kernel
  exact fun hx ↦ let ⟨cs, _, hcs, hr⟩ := h x hx; ⟨cs, hcs, hr⟩

end HuddlestonPullum2002
