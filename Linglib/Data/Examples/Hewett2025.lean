module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Hewett2025` — typed example data

Auto-generated from `Linglib/Data/Examples/Hewett2025.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Hewett2025.Examples`.
-/

@[expose] public section

namespace Hewett2025.Examples

def ex_53b : Datum :=
  { id := "hewett2025_53b"
    source := ⟨"hewett-2025", "(53b)"⟩
    language := "stan1293"
    primaryText := "Mike was denied a loan by the bank."
    judgment := .acceptable
    paperFeatures := [("arguments", "DP–DP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_53c : Datum :=
  { id := "hewett2025_53c"
    source := ⟨"hewett-2025", "(53c)"⟩
    language := "stan1293"
    primaryText := "A loan was denied Mike by the bank."
    judgment := .unacceptable
    paperFeatures := [("arguments", "DP–DP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "noun phrases and clauses")] }

def ex_56a : Datum :=
  { id := "hewett2025_56a"
    source := ⟨"hewett-2025", "(56a)"⟩
    language := "stan1293"
    primaryText := "Reuben was assured that Judah was not in trouble by the principal."
    judgment := .acceptable
    paperFeatures := [("arguments", "DP–CP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_56b : Datum :=
  { id := "hewett2025_56b"
    source := ⟨"hewett-2025", "(56b)"⟩
    language := "stan1293"
    primaryText := "That Judah was not in trouble was assured Reuben by the principal."
    judgment := .unacceptable
    paperFeatures := [("arguments", "DP–CP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "noun phrases and clauses")] }

def ex_57 : Datum :=
  { id := "hewett2025_57"
    source := ⟨"hewett-2025", "(57)"⟩
    language := "stan1293"
    primaryText := "That the judge would make a ruling quickly wasn’t guaranteed."
    judgment := .acceptable
    paperFeatures := [("arguments", "CP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_57_dp : Datum :=
  { id := "hewett2025_57_dp"
    source := ⟨"hewett-2025", "(57)"⟩
    language := "stan1293"
    primaryText := "That the judge would make a ruling quickly wasn’t guaranteed the defendant."
    judgment := .unacceptable
    paperFeatures := [("arguments", "DP–CP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "noun phrases and clauses")] }

def ex_59b : Datum :=
  { id := "hewett2025_59b"
    source := ⟨"hewett-2025", "(59b)"⟩
    language := "stan1293"
    primaryText := "That idea was attributed to Joni by them."
    judgment := .acceptable
    paperFeatures := [("arguments", "DP–PP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_59c : Datum :=
  { id := "hewett2025_59c"
    source := ⟨"hewett-2025", "(59c)"⟩
    language := "stan1293"
    primaryText := "Joni was attributed that idea to by them."
    judgment := .unacceptable
    paperFeatures := [("arguments", "DP–PP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "noun phrases and clauses")] }

def ex_60b : Datum :=
  { id := "hewett2025_60b"
    source := ⟨"hewett-2025", "(60b)"⟩
    language := "stan1293"
    primaryText := "Krishna was depended on for money by the kids."
    judgment := .acceptable
    paperFeatures := [("arguments", "PP–PP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_60c : Datum :=
  { id := "hewett2025_60c"
    source := ⟨"hewett-2025", "(60c)"⟩
    language := "stan1293"
    primaryText := "Money was depended on Krishna for by the kids."
    judgment := .unacceptable
    paperFeatures := [("arguments", "PP–PP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "noun phrases and clauses")] }

def ex_64a : Datum :=
  { id := "hewett2025_64a"
    source := ⟨"hewett-2025", "(64a)"⟩
    language := "stan1293"
    primaryText := "The witnesses were talked to about the crime scene by the investigator."
    judgment := .acceptable
    paperFeatures := [("arguments", "PP–PP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_64a_late : Datum :=
  { id := "hewett2025_64a_late"
    source := ⟨"hewett-2025", "(64a)"⟩
    language := "stan1293"
    primaryText := "The witnesses were talked about the crime scene to by the investigator."
    judgment := .unacceptable
    paperFeatures := [("arguments", "PP–PP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "noun phrases and clauses")] }

def ex_64b : Datum :=
  { id := "hewett2025_64b"
    source := ⟨"hewett-2025", "(64b)"⟩
    language := "stan1293"
    primaryText := "The crime scene was talked about to the witnesses by the investigator."
    judgment := .acceptable
    paperFeatures := [("arguments", "PP–PP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_64b_late : Datum :=
  { id := "hewett2025_64b_late"
    source := ⟨"hewett-2025", "(64b)"⟩
    language := "stan1293"
    primaryText := "The crime scene was talked to the witnesses about by the investigator."
    judgment := .unacceptable
    paperFeatures := [("arguments", "PP–PP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "noun phrases and clauses")] }

def ex_66 : Datum :=
  { id := "hewett2025_66"
    source := ⟨"hewett-2025", "(66)"⟩
    language := "stan1293"
    primaryText := "That Russ should see a specialist was suggested to Vandy by the doctor."
    judgment := .acceptable
    paperFeatures := [("arguments", "CP–PP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_67 : Datum :=
  { id := "hewett2025_67"
    source := ⟨"hewett-2025", "(67)"⟩
    language := "stan1293"
    primaryText := "Vandy was suggested to that Russ should see a specialist."
    judgment := .unacceptable
    paperFeatures := [("arguments", "CP–PP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "noun phrases and clauses")] }

def ex_68 : Datum :=
  { id := "hewett2025_68"
    source := ⟨"hewett-2025", "(68)"⟩
    language := "stan1293"
    primaryText := "The gorilla was signaled to by Anthony."
    judgment := .acceptable
    paperFeatures := [("arguments", "PP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_68_cp : Datum :=
  { id := "hewett2025_68_cp"
    source := ⟨"hewett-2025", "(68)"⟩
    language := "stan1293"
    primaryText := "The gorilla was signaled to by Anthony that dinner time was near."
    judgment := .unacceptable
    paperFeatures := [("arguments", "CP–PP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "noun phrases and clauses")] }

def ex_72 : Datum :=
  { id := "hewett2025_72"
    source := ⟨"hewett-2025", "(72)"⟩
    language := "stan1293"
    primaryText := "A sandwich was eaten by every guest."
    judgment := .acceptable
    paperFeatures := [("arguments", "DP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_73 : Datum :=
  { id := "hewett2025_73"
    source := ⟨"hewett-2025", "(73)"⟩
    language := "stan1293"
    primaryText := "No group project was worked on by the students."
    judgment := .acceptable
    paperFeatures := [("arguments", "PP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_74 : Datum :=
  { id := "hewett2025_74"
    source := ⟨"hewett-2025", "(74)"⟩
    language := "stan1293"
    primaryText := "That the world is flat was written by the conspiracy theorist."
    judgment := .acceptable
    paperFeatures := [("arguments", "CP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_75 : Datum :=
  { id := "hewett2025_75"
    source := ⟨"hewett-2025", "(75)"⟩
    language := "stan1293"
    primaryText := "This couch was eaten on by every guest."
    judgment := .acceptable
    paperFeatures := [("arguments", "none"), ("adjunct", "prepositional phrase"), ("moved", "adjunct"), ("attracted", "noun phrases and clauses")] }

def ex_76 : Datum :=
  { id := "hewett2025_76"
    source := ⟨"hewett-2025", "(76)"⟩
    language := "stan1293"
    primaryText := "No classroom was worked in by the students."
    judgment := .acceptable
    paperFeatures := [("arguments", "none"), ("adjunct", "prepositional phrase"), ("moved", "adjunct"), ("attracted", "noun phrases and clauses")] }

def ex_77 : Datum :=
  { id := "hewett2025_77"
    source := ⟨"hewett-2025", "(77)"⟩
    language := "stan1293"
    primaryText := "This notebook was written in by the conspiracy theorist."
    judgment := .acceptable
    paperFeatures := [("arguments", "none"), ("adjunct", "prepositional phrase"), ("moved", "adjunct"), ("attracted", "noun phrases and clauses")] }

def ex_78a : Datum :=
  { id := "hewett2025_78a"
    source := ⟨"hewett-2025", "(78a)"⟩
    language := "stan1293"
    primaryText := "A sandwich was eaten on this couch by every guest."
    judgment := .acceptable
    paperFeatures := [("arguments", "DP"), ("adjunct", "prepositional phrase"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_78b : Datum :=
  { id := "hewett2025_78b"
    source := ⟨"hewett-2025", "(78b)"⟩
    language := "stan1293"
    primaryText := "This couch was eaten a sandwich on by every guest."
    judgment := .unacceptable
    paperFeatures := [("arguments", "DP"), ("adjunct", "prepositional phrase"), ("moved", "adjunct"), ("attracted", "noun phrases and clauses")] }

def ex_79a : Datum :=
  { id := "hewett2025_79a"
    source := ⟨"hewett-2025", "(79a)"⟩
    language := "stan1293"
    primaryText := "No group project was worked on in this classroom by the students."
    judgment := .acceptable
    paperFeatures := [("arguments", "PP"), ("adjunct", "prepositional phrase"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_79b : Datum :=
  { id := "hewett2025_79b"
    source := ⟨"hewett-2025", "(79b)"⟩
    language := "stan1293"
    primaryText := "No classroom was worked on this group project in by the students."
    judgment := .unacceptable
    paperFeatures := [("arguments", "PP"), ("adjunct", "prepositional phrase"), ("moved", "adjunct"), ("attracted", "noun phrases and clauses")] }

def ex_80a : Datum :=
  { id := "hewett2025_80a"
    source := ⟨"hewett-2025", "(80a)"⟩
    language := "stan1293"
    primaryText := "That the world is flat has never been written in this notebook by anybody before."
    judgment := .acceptable
    paperFeatures := [("arguments", "CP"), ("adjunct", "prepositional phrase"), ("moved", "first argument"), ("attracted", "noun phrases and clauses")] }

def ex_80b : Datum :=
  { id := "hewett2025_80b"
    source := ⟨"hewett-2025", "(80b)"⟩
    language := "stan1293"
    primaryText := "This notebook has never been written that the world is flat in by anybody before."
    judgment := .unacceptable
    paperFeatures := [("arguments", "CP"), ("adjunct", "prepositional phrase"), ("moved", "adjunct"), ("attracted", "noun phrases and clauses")] }

def ex_108ai : Datum :=
  { id := "hewett2025_108ai"
    source := ⟨"hewett-2025", "(108a.i)"⟩
    language := "stan1293"
    primaryText := "Who did you talk to about what?"
    judgment := .acceptable
    paperFeatures := [("arguments", "PP–PP"), ("adjunct", "none"), ("moved", "first argument"), ("attracted", "wh-phrases in both arguments")] }

def ex_108aii : Datum :=
  { id := "hewett2025_108aii"
    source := ⟨"hewett-2025", "(108a.ii)"⟩
    language := "stan1293"
    primaryText := "What did you talk to who about?"
    judgment := .unacceptable
    paperFeatures := [("arguments", "PP–PP"), ("adjunct", "none"), ("moved", "second argument"), ("attracted", "wh-phrases in both arguments")] }

def ex_108bi : Datum :=
  { id := "hewett2025_108bi"
    source := ⟨"hewett-2025", "(108b.i)"⟩
    language := "stan1293"
    primaryText := "Who did you give the cookies to on what day?"
    judgment := .acceptable
    paperFeatures := [("arguments", "DP–PP"), ("adjunct", "prepositional phrase"), ("moved", "second argument"), ("attracted", "wh-phrases in the second argument and the adjunct")] }

def ex_108bii : Datum :=
  { id := "hewett2025_108bii"
    source := ⟨"hewett-2025", "(108b.ii)"⟩
    language := "stan1293"
    primaryText := "What day did you give the cookies to who on?"
    judgment := .unacceptable
    paperFeatures := [("arguments", "DP–PP"), ("adjunct", "prepositional phrase"), ("moved", "adjunct"), ("attracted", "wh-phrases in the second argument and the adjunct")] }

def ex_108b_cf : Datum :=
  { id := "hewett2025_108b_cf"
    source := ⟨"hewett-2025", "(108b)"⟩
    language := "stan1293"
    primaryText := "What day did you give the cookies to Joni on?"
    judgment := .acceptable
    paperFeatures := [("arguments", "DP–PP"), ("adjunct", "prepositional phrase"), ("moved", "adjunct"), ("attracted", "a wh-phrase in the adjunct")] }

def ex_110a : Datum :=
  { id := "hewett2025_110a"
    source := ⟨"hewett-2025", "(110a)"⟩
    language := "stan1293"
    primaryText := "What did you eat near where?"
    judgment := .acceptable
    paperFeatures := [("arguments", "DP"), ("adjunct", "prepositional phrase"), ("moved", "first argument"), ("attracted", "wh-phrases in the first argument and the adjunct")] }

def ex_110b : Datum :=
  { id := "hewett2025_110b"
    source := ⟨"hewett-2025", "(110b)"⟩
    language := "stan1293"
    primaryText := "Where did you eat what near?"
    judgment := .unacceptable
    paperFeatures := [("arguments", "DP"), ("adjunct", "prepositional phrase"), ("moved", "adjunct"), ("attracted", "wh-phrases in the first argument and the adjunct")] }

def all : List Datum := [ex_53b, ex_53c, ex_56a, ex_56b, ex_57, ex_57_dp, ex_59b, ex_59c, ex_60b, ex_60c, ex_64a, ex_64a_late, ex_64b, ex_64b_late, ex_66, ex_67, ex_68, ex_68_cp, ex_72, ex_73, ex_74, ex_75, ex_76, ex_77, ex_78a, ex_78b, ex_79a, ex_79b, ex_80a, ex_80b, ex_108ai, ex_108aii, ex_108bi, ex_108bii, ex_108b_cf, ex_110a, ex_110b]

/-- The internal arguments of the verb in their base order, which the paper tells from constituency and from the order in the active. -/
inductive Frame where
  /-- none: no internal argument -/
  | none
  /-- DP: a noun phrase -/
  | dp
  /-- PP: a prepositional phrase -/
  | pp
  /-- CP: a clause -/
  | cp
  /-- DP–DP: two noun phrases -/
  | dpDp
  /-- DP–CP: a noun phrase and a clause -/
  | dpCp
  /-- DP–PP: a noun phrase and a prepositional phrase -/
  | dpPp
  /-- PP–PP: two prepositional phrases -/
  | ppPp
  /-- CP–PP: a clause and a prepositional phrase -/
  | cpPp
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `arguments`. -/
def frame (e : Datum) : Option Frame :=
  e.parse? "arguments" [("none", .none), ("DP", .dp), ("PP", .pp), ("CP", .cp), ("DP–DP", .dpDp), ("DP–CP", .dpCp),
    ("DP–PP", .dpPp), ("PP–PP", .ppPp), ("CP–PP", .cpPp)]

/-- The adjunct of the verb phrase, other than a *by*-phrase. -/
inductive Adjunct where
  /-- none: no adjunct -/
  | none
  /-- prepositional phrase: a prepositional phrase -/
  | pp
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `adjunct`. -/
def adjunct (e : Datum) : Option Adjunct :=
  e.parse? "adjunct" [("none", .none), ("prepositional phrase", .pp)]

/-- The constituent that moves or out of which the movement is. -/
inductive Source where
  /-- first argument: the first internal argument -/
  | first
  /-- second argument: the second internal argument -/
  | second
  /-- adjunct: the adjunct -/
  | adjunct
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `moved`. -/
def moved (e : Datum) : Option Source :=
  e.parse? "moved" [("first argument", .first), ("second argument", .second), ("adjunct", .adjunct)]

/-- What the movement attracts. -/
inductive Attracted where
  /-- noun phrases and clauses: noun phrases and clauses, by a passive head -/
  | nominal
  /-- wh-phrases in both arguments: *wh*-phrases, where both arguments have one -/
  | whBoth
  /-- wh-phrases in the second argument and the adjunct: *wh*-phrases, where the second argument and the adjunct have one -/
  | whSecondAdjunct
  /-- wh-phrases in the first argument and the adjunct: *wh*-phrases, where the first argument and the adjunct have one -/
  | whFirstAdjunct
  /-- a wh-phrase in the adjunct: *wh*-phrases, where only the adjunct has one -/
  | whAdjunct
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `attracted`. -/
def attracted (e : Datum) : Option Attracted :=
  e.parse? "attracted" [("noun phrases and clauses", .nominal), ("wh-phrases in both arguments", .whBoth),
    ("wh-phrases in the second argument and the adjunct", .whSecondAdjunct),
    ("wh-phrases in the first argument and the adjunct", .whFirstAdjunct),
    ("a wh-phrase in the adjunct", .whAdjunct)]

/-- The paper's passives and *wh*-questions with a movement out of the verb phrase. -/
inductive Example where
  | ex_53b
  | ex_53c
  | ex_56a
  | ex_56b
  | ex_57
  | ex_57_dp
  | ex_59b
  | ex_59c
  | ex_60b
  | ex_60c
  | ex_64a
  | ex_64a_late
  | ex_64b
  | ex_64b_late
  | ex_66
  | ex_67
  | ex_68
  | ex_68_cp
  | ex_72
  | ex_73
  | ex_74
  | ex_75
  | ex_76
  | ex_77
  | ex_78a
  | ex_78b
  | ex_79a
  | ex_79b
  | ex_80a
  | ex_80b
  | ex_108ai
  | ex_108aii
  | ex_108bi
  | ex_108bii
  | ex_108b_cf
  | ex_110a
  | ex_110b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_53b, .ex_53c, .ex_56a, .ex_56b, .ex_57, .ex_57_dp, .ex_59b, .ex_59c, .ex_60b, .ex_60c,
    .ex_64a, .ex_64a_late, .ex_64b, .ex_64b_late, .ex_66, .ex_67, .ex_68, .ex_68_cp, .ex_72,
    .ex_73, .ex_74, .ex_75, .ex_76, .ex_77, .ex_78a, .ex_78b, .ex_79a, .ex_79b, .ex_80a, .ex_80b,
    .ex_108ai, .ex_108aii, .ex_108bi, .ex_108bii, .ex_108b_cf, .ex_110a, .ex_110b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_53b => _root_.Hewett2025.Examples.ex_53b
  | .ex_53c => _root_.Hewett2025.Examples.ex_53c
  | .ex_56a => _root_.Hewett2025.Examples.ex_56a
  | .ex_56b => _root_.Hewett2025.Examples.ex_56b
  | .ex_57 => _root_.Hewett2025.Examples.ex_57
  | .ex_57_dp => _root_.Hewett2025.Examples.ex_57_dp
  | .ex_59b => _root_.Hewett2025.Examples.ex_59b
  | .ex_59c => _root_.Hewett2025.Examples.ex_59c
  | .ex_60b => _root_.Hewett2025.Examples.ex_60b
  | .ex_60c => _root_.Hewett2025.Examples.ex_60c
  | .ex_64a => _root_.Hewett2025.Examples.ex_64a
  | .ex_64a_late => _root_.Hewett2025.Examples.ex_64a_late
  | .ex_64b => _root_.Hewett2025.Examples.ex_64b
  | .ex_64b_late => _root_.Hewett2025.Examples.ex_64b_late
  | .ex_66 => _root_.Hewett2025.Examples.ex_66
  | .ex_67 => _root_.Hewett2025.Examples.ex_67
  | .ex_68 => _root_.Hewett2025.Examples.ex_68
  | .ex_68_cp => _root_.Hewett2025.Examples.ex_68_cp
  | .ex_72 => _root_.Hewett2025.Examples.ex_72
  | .ex_73 => _root_.Hewett2025.Examples.ex_73
  | .ex_74 => _root_.Hewett2025.Examples.ex_74
  | .ex_75 => _root_.Hewett2025.Examples.ex_75
  | .ex_76 => _root_.Hewett2025.Examples.ex_76
  | .ex_77 => _root_.Hewett2025.Examples.ex_77
  | .ex_78a => _root_.Hewett2025.Examples.ex_78a
  | .ex_78b => _root_.Hewett2025.Examples.ex_78b
  | .ex_79a => _root_.Hewett2025.Examples.ex_79a
  | .ex_79b => _root_.Hewett2025.Examples.ex_79b
  | .ex_80a => _root_.Hewett2025.Examples.ex_80a
  | .ex_80b => _root_.Hewett2025.Examples.ex_80b
  | .ex_108ai => _root_.Hewett2025.Examples.ex_108ai
  | .ex_108aii => _root_.Hewett2025.Examples.ex_108aii
  | .ex_108bi => _root_.Hewett2025.Examples.ex_108bi
  | .ex_108bii => _root_.Hewett2025.Examples.ex_108bii
  | .ex_108b_cf => _root_.Hewett2025.Examples.ex_108b_cf
  | .ex_110a => _root_.Hewett2025.Examples.ex_110a
  | .ex_110b => _root_.Hewett2025.Examples.ex_110b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Hewett2025.Examples.all := rfl

/-- The value the example records under `arguments`. -/
def Example.frame : Example → Option Frame
  | .ex_53b => some .dpDp
  | .ex_53c => some .dpDp
  | .ex_56a => some .dpCp
  | .ex_56b => some .dpCp
  | .ex_57 => some .cp
  | .ex_57_dp => some .dpCp
  | .ex_59b => some .dpPp
  | .ex_59c => some .dpPp
  | .ex_60b => some .ppPp
  | .ex_60c => some .ppPp
  | .ex_64a => some .ppPp
  | .ex_64a_late => some .ppPp
  | .ex_64b => some .ppPp
  | .ex_64b_late => some .ppPp
  | .ex_66 => some .cpPp
  | .ex_67 => some .cpPp
  | .ex_68 => some .pp
  | .ex_68_cp => some .cpPp
  | .ex_72 => some .dp
  | .ex_73 => some .pp
  | .ex_74 => some .cp
  | .ex_75 => some .none
  | .ex_76 => some .none
  | .ex_77 => some .none
  | .ex_78a => some .dp
  | .ex_78b => some .dp
  | .ex_79a => some .pp
  | .ex_79b => some .pp
  | .ex_80a => some .cp
  | .ex_80b => some .cp
  | .ex_108ai => some .ppPp
  | .ex_108aii => some .ppPp
  | .ex_108bi => some .dpPp
  | .ex_108bii => some .dpPp
  | .ex_108b_cf => some .dpPp
  | .ex_110a => some .dp
  | .ex_110b => some .dp

theorem Example.frame_datum :
    ∀ x : Example, _root_.Hewett2025.Examples.frame x.datum = x.frame := by
  decide +kernel

/-- The value the example records under `adjunct`. -/
def Example.adjunct : Example → Option Adjunct
  | .ex_53b => some .none
  | .ex_53c => some .none
  | .ex_56a => some .none
  | .ex_56b => some .none
  | .ex_57 => some .none
  | .ex_57_dp => some .none
  | .ex_59b => some .none
  | .ex_59c => some .none
  | .ex_60b => some .none
  | .ex_60c => some .none
  | .ex_64a => some .none
  | .ex_64a_late => some .none
  | .ex_64b => some .none
  | .ex_64b_late => some .none
  | .ex_66 => some .none
  | .ex_67 => some .none
  | .ex_68 => some .none
  | .ex_68_cp => some .none
  | .ex_72 => some .none
  | .ex_73 => some .none
  | .ex_74 => some .none
  | .ex_75 => some .pp
  | .ex_76 => some .pp
  | .ex_77 => some .pp
  | .ex_78a => some .pp
  | .ex_78b => some .pp
  | .ex_79a => some .pp
  | .ex_79b => some .pp
  | .ex_80a => some .pp
  | .ex_80b => some .pp
  | .ex_108ai => some .none
  | .ex_108aii => some .none
  | .ex_108bi => some .pp
  | .ex_108bii => some .pp
  | .ex_108b_cf => some .pp
  | .ex_110a => some .pp
  | .ex_110b => some .pp

theorem Example.adjunct_datum :
    ∀ x : Example, _root_.Hewett2025.Examples.adjunct x.datum = x.adjunct := by
  decide +kernel

/-- The value the example records under `moved`. -/
def Example.moved : Example → Option Source
  | .ex_53b => some .first
  | .ex_53c => some .second
  | .ex_56a => some .first
  | .ex_56b => some .second
  | .ex_57 => some .first
  | .ex_57_dp => some .second
  | .ex_59b => some .first
  | .ex_59c => some .second
  | .ex_60b => some .first
  | .ex_60c => some .second
  | .ex_64a => some .first
  | .ex_64a_late => some .second
  | .ex_64b => some .first
  | .ex_64b_late => some .second
  | .ex_66 => some .first
  | .ex_67 => some .second
  | .ex_68 => some .first
  | .ex_68_cp => some .second
  | .ex_72 => some .first
  | .ex_73 => some .first
  | .ex_74 => some .first
  | .ex_75 => some .adjunct
  | .ex_76 => some .adjunct
  | .ex_77 => some .adjunct
  | .ex_78a => some .first
  | .ex_78b => some .adjunct
  | .ex_79a => some .first
  | .ex_79b => some .adjunct
  | .ex_80a => some .first
  | .ex_80b => some .adjunct
  | .ex_108ai => some .first
  | .ex_108aii => some .second
  | .ex_108bi => some .second
  | .ex_108bii => some .adjunct
  | .ex_108b_cf => some .adjunct
  | .ex_110a => some .first
  | .ex_110b => some .adjunct

theorem Example.moved_datum :
    ∀ x : Example, _root_.Hewett2025.Examples.moved x.datum = x.moved := by
  decide +kernel

/-- The value the example records under `attracted`. -/
def Example.attracted : Example → Option Attracted
  | .ex_53b => some .nominal
  | .ex_53c => some .nominal
  | .ex_56a => some .nominal
  | .ex_56b => some .nominal
  | .ex_57 => some .nominal
  | .ex_57_dp => some .nominal
  | .ex_59b => some .nominal
  | .ex_59c => some .nominal
  | .ex_60b => some .nominal
  | .ex_60c => some .nominal
  | .ex_64a => some .nominal
  | .ex_64a_late => some .nominal
  | .ex_64b => some .nominal
  | .ex_64b_late => some .nominal
  | .ex_66 => some .nominal
  | .ex_67 => some .nominal
  | .ex_68 => some .nominal
  | .ex_68_cp => some .nominal
  | .ex_72 => some .nominal
  | .ex_73 => some .nominal
  | .ex_74 => some .nominal
  | .ex_75 => some .nominal
  | .ex_76 => some .nominal
  | .ex_77 => some .nominal
  | .ex_78a => some .nominal
  | .ex_78b => some .nominal
  | .ex_79a => some .nominal
  | .ex_79b => some .nominal
  | .ex_80a => some .nominal
  | .ex_80b => some .nominal
  | .ex_108ai => some .whBoth
  | .ex_108aii => some .whBoth
  | .ex_108bi => some .whSecondAdjunct
  | .ex_108bii => some .whSecondAdjunct
  | .ex_108b_cf => some .whAdjunct
  | .ex_110a => some .whFirstAdjunct
  | .ex_110b => some .whFirstAdjunct

theorem Example.attracted_datum :
    ∀ x : Example, _root_.Hewett2025.Examples.attracted x.datum = x.attracted := by
  decide +kernel

end Hewett2025.Examples
