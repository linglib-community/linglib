module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Hansson2010` — typed example data

Auto-generated from `Linglib/Data/Examples/Hansson2010.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Hansson2010.Examples`.
-/

@[expose] public section

namespace Hansson2010.Examples

def ex3a_i : Datum :=
  { id := "hansson2010_ex3a-i"
    source := ⟨"sapir-hoijer-1967", ""⟩
    language := "nava1243"
    primaryText := "ʃilĩ́ːʔ"
    judgment := .acceptable
    paperFeatures := [("section", "1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "ʃi-lĩ́ːʔ"), ("directionality", "anticipatory")] }

def ex3a_ii : Datum :=
  { id := "hansson2010_ex3a-ii"
    source := ⟨"sapir-hoijer-1967", ""⟩
    language := "nava1243"
    primaryText := "ʃitaːʔ"
    judgment := .acceptable
    paperFeatures := [("section", "1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "ʃi-taːʔ"), ("directionality", "anticipatory")] }

def ex3b : Datum :=
  { id := "hansson2010_ex3b"
    source := ⟨"sapir-hoijer-1967", ""⟩
    language := "nava1243"
    primaryText := "ʃítʃĩ́ːh"
    judgment := .acceptable
    paperFeatures := [("section", "1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "ʃí-tʃĩ́ːh"), ("directionality", "anticipatory")] }

def ex3c_i : Datum :=
  { id := "hansson2010_ex3c-i"
    source := ⟨"sapir-hoijer-1967", ""⟩
    language := "nava1243"
    primaryText := "sitsʼaːʔ"
    judgment := .acceptable
    paperFeatures := [("section", "1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "ʃi-tsʼaːʔ"), ("directionality", "anticipatory")] }

def ex3c_ii : Datum :=
  { id := "hansson2010_ex3c-ii"
    source := ⟨"sapir-hoijer-1967", ""⟩
    language := "nava1243"
    primaryText := "sizid"
    judgment := .acceptable
    paperFeatures := [("section", "1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "ʃi-zid"), ("directionality", "anticipatory")] }

def ex4a : Datum :=
  { id := "hansson2010_ex4a"
    source := ⟨"hansson-2010", "(4a)"⟩
    language := "nava1243"
    primaryText := "dʒidibáːh"
    judgment := .acceptable
    paperFeatures := [("section", "1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "dʒi-di-báːh"), ("directionality", "anticipatory")] }

def ex4b : Datum :=
  { id := "hansson2010_ex4b"
    source := ⟨"hansson-2010", "(4b)"⟩
    language := "nava1243"
    primaryText := "dziztĩ́"
    judgment := .acceptable
    paperFeatures := [("section", "1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "dʒi-s-tĩ́"), ("directionality", "anticipatory")] }

def ex4c : Datum :=
  { id := "hansson2010_ex4c"
    source := ⟨"hansson-2010", "(4c)"⟩
    language := "nava1243"
    primaryText := "dʒiʒɣiʃ"
    judgment := .acceptable
    paperFeatures := [("section", "1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "dʒi-s-ɣiːʃ"), ("directionality", "anticipatory")] }

def ex6a_i : Datum :=
  { id := "hansson2010_ex6a-i"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "jismas"
    judgment := .acceptable
    paperFeatures := [("section", "2.4.1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "j-iʃ-mas"), ("directionality", "anticipatory")] }

def ex6a_ii : Datum :=
  { id := "hansson2010_ex6a-ii"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "ʃidʒéːʔ"
    judgment := .acceptable
    paperFeatures := [("section", "2.4.1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "si-dʒéːʔ"), ("directionality", "anticipatory")] }

def ex6b_i : Datum :=
  { id := "hansson2010_ex6b-i"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "sisná"
    judgment := .acceptable
    paperFeatures := [("section", "2.4.1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "ʃ-is-ná"), ("directionality", "anticipatory")] }

def ex6b_ii : Datum :=
  { id := "hansson2010_ex6b-ii"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "dʒiʃtaːl"
    judgment := .acceptable
    paperFeatures := [("section", "2.4.1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "dz-iʃ-l-taːl"), ("directionality", "anticipatory")] }

def ex6c : Datum :=
  { id := "hansson2010_ex6c"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "dzistsʼin"
    judgment := .acceptable
    paperFeatures := [("section", "2.4.1.1"), ("phenomenon", "sibilantHarmony"), ("underlying", "dz-iʃ-l-tsʼin"), ("directionality", "anticipatory")] }

def ex11a_i : Datum :=
  { id := "hansson2010_ex11a-i"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "dzizdá"
    judgment := .acceptable
    paperFeatures := [("section", "3.1.2"), ("phenomenon", "sibilantHarmony"), ("underlying", "dʒ-i-z-dá"), ("directionality", "anticipatory")] }

def ex11a_ii : Datum :=
  { id := "hansson2010_ex11a-ii"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "dʒiʃhaːl"
    judgment := .acceptable
    paperFeatures := [("section", "3.1.2"), ("phenomenon", "sibilantHarmony"), ("underlying", "dz-iʃ-ɬ-haːl"), ("directionality", "anticipatory")] }

def ex11b : Datum :=
  { id := "hansson2010_ex11b"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "dzistsʼin"
    judgment := .acceptable
    paperFeatures := [("section", "3.1.2"), ("phenomenon", "sibilantHarmony"), ("underlying", "dz-iʃ-ɬ-tsʼin"), ("directionality", "anticipatory")] }

def ex12 : Datum :=
  { id := "hansson2010_ex12"
    source := ⟨"faltz-1998", "p. 74"⟩
    language := "nava1243"
    primaryText := "sis-"
    judgment := .acceptable
    contrasts := [("ʃiʃ-", .ungrammatical)]
    paperFeatures := [("section", "3.1.2"), ("phenomenon", "sibilantHarmony"), ("underlying", "s-iʃ-"), ("directionality", "perseveratory")] }

def ex13 : Datum :=
  { id := "hansson2010_ex13"
    source := ⟨"faltz-1998", "p. 383"⟩
    language := "nava1243"
    primaryText := "ʃiʃ-"
    judgment := .acceptable
    paperFeatures := [("section", "3.1.2"), ("phenomenon", "sibilantHarmony"), ("underlying", "s-iʃ-"), ("directionality", "anticipatory")] }

def ex14_i : Datum :=
  { id := "hansson2010_ex14-i"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "sisxé"
    judgment := .acceptable
    paperFeatures := [("section", "3.1.2"), ("phenomenon", "sibilantHarmony"), ("underlying", "s-iʃ-ɬ-jé"), ("directionality", "perseveratory")] }

def ex14_ii : Datum :=
  { id := "hansson2010_ex14-ii"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "sisdlí"
    judgment := .acceptable
    paperFeatures := [("section", "3.1.2"), ("phenomenon", "sibilantHarmony"), ("underlying", "s-iʃ-dlí"), ("directionality", "perseveratory")] }

def ex15 : Datum :=
  { id := "hansson2010_ex15"
    source := ⟨"mcdonough-1991", ""⟩
    language := "nava1243"
    primaryText := "ʃiʃʒeːʔ"
    judgment := .acceptable
    paperFeatures := [("section", "3.1.2"), ("phenomenon", "sibilantHarmony"), ("underlying", "s-iʃ-l-ʒeːʔ"), ("directionality", "anticipatory")] }

def all : List Datum := [ex3a_i, ex3a_ii, ex3b, ex3c_i, ex3c_ii, ex4a, ex4b, ex4c, ex6a_i, ex6a_ii, ex6b_i, ex6b_ii, ex6c, ex11a_i, ex11a_ii, ex11b, ex12, ex13, ex14_i, ex14_ii, ex15]

/-- The direction in which a form's sibilants assimilate. -/
inductive Directionality where
  /-- anticipatory: to a following sibilant -/
  | anticipatory
  /-- perseveratory: to a preceding sibilant -/
  | perseveratory
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `directionality`. -/
def directionality (e : Datum) : Option Directionality :=
  e.parse? "directionality" [("anticipatory", .anticipatory), ("perseveratory", .perseveratory)]

/-- The Navajo examples of the book. -/
inductive Example where
  | ex3a_i
  | ex3a_ii
  | ex3b
  | ex3c_i
  | ex3c_ii
  | ex4a
  | ex4b
  | ex4c
  | ex6a_i
  | ex6a_ii
  | ex6b_i
  | ex6b_ii
  | ex6c
  | ex11a_i
  | ex11a_ii
  | ex11b
  | ex12
  | ex13
  | ex14_i
  | ex14_ii
  | ex15
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex3a_i, .ex3a_ii, .ex3b, .ex3c_i, .ex3c_ii, .ex4a, .ex4b, .ex4c, .ex6a_i, .ex6a_ii, .ex6b_i,
    .ex6b_ii, .ex6c, .ex11a_i, .ex11a_ii, .ex11b, .ex12, .ex13, .ex14_i, .ex14_ii, .ex15]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex3a_i => _root_.Hansson2010.Examples.ex3a_i
  | .ex3a_ii => _root_.Hansson2010.Examples.ex3a_ii
  | .ex3b => _root_.Hansson2010.Examples.ex3b
  | .ex3c_i => _root_.Hansson2010.Examples.ex3c_i
  | .ex3c_ii => _root_.Hansson2010.Examples.ex3c_ii
  | .ex4a => _root_.Hansson2010.Examples.ex4a
  | .ex4b => _root_.Hansson2010.Examples.ex4b
  | .ex4c => _root_.Hansson2010.Examples.ex4c
  | .ex6a_i => _root_.Hansson2010.Examples.ex6a_i
  | .ex6a_ii => _root_.Hansson2010.Examples.ex6a_ii
  | .ex6b_i => _root_.Hansson2010.Examples.ex6b_i
  | .ex6b_ii => _root_.Hansson2010.Examples.ex6b_ii
  | .ex6c => _root_.Hansson2010.Examples.ex6c
  | .ex11a_i => _root_.Hansson2010.Examples.ex11a_i
  | .ex11a_ii => _root_.Hansson2010.Examples.ex11a_ii
  | .ex11b => _root_.Hansson2010.Examples.ex11b
  | .ex12 => _root_.Hansson2010.Examples.ex12
  | .ex13 => _root_.Hansson2010.Examples.ex13
  | .ex14_i => _root_.Hansson2010.Examples.ex14_i
  | .ex14_ii => _root_.Hansson2010.Examples.ex14_ii
  | .ex15 => _root_.Hansson2010.Examples.ex15

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Hansson2010.Examples.all := rfl

/-- The value the example records under `directionality`. -/
def Example.directionality : Example → Option Directionality
  | .ex3a_i => some .anticipatory
  | .ex3a_ii => some .anticipatory
  | .ex3b => some .anticipatory
  | .ex3c_i => some .anticipatory
  | .ex3c_ii => some .anticipatory
  | .ex4a => some .anticipatory
  | .ex4b => some .anticipatory
  | .ex4c => some .anticipatory
  | .ex6a_i => some .anticipatory
  | .ex6a_ii => some .anticipatory
  | .ex6b_i => some .anticipatory
  | .ex6b_ii => some .anticipatory
  | .ex6c => some .anticipatory
  | .ex11a_i => some .anticipatory
  | .ex11a_ii => some .anticipatory
  | .ex11b => some .anticipatory
  | .ex12 => some .perseveratory
  | .ex13 => some .anticipatory
  | .ex14_i => some .perseveratory
  | .ex14_ii => some .perseveratory
  | .ex15 => some .anticipatory

theorem Example.directionality_datum :
    ∀ x : Example, _root_.Hansson2010.Examples.directionality x.datum = x.directionality := by
  decide +kernel

end Hansson2010.Examples
