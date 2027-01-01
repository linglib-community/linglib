module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Inference
public import Mathlib.Tactic.DeriveFintype

/-!
# `Champollion2016b` — typed example data

Auto-generated from `Linglib/Data/Examples/Champollion2016b.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Champollion2016b.Examples`.
-/

@[expose] public section

namespace Champollion2016b.Examples

def ex3 : Datum :=
  { id := "champollion2016b_ex3"
    source := ⟨"champollion-2016b", "(3)"⟩
    language := "stan1293"
    primaryText := "My two friends and colleagues wrote their paper together."
    judgment := .acceptable
    readings := [("intersective", .acceptable)] }

def ex4 : Datum :=
  { id := "champollion2016b_ex4"
    source := ⟨"champollion-2016b", "(4)"⟩
    language := "stan1293"
    primaryText := "Ten men and women got married today in San Pietro."
    judgment := .acceptable
    readings := [("collective", .acceptable)] }

def ex5 : Datum :=
  { id := "champollion2016b_ex5"
    source := ⟨"champollion-2016b", "(5)"⟩
    language := "stan1293"
    primaryText := "Every linguist and philosopher knows the Gödel Theorem."
    judgment := .acceptable
    readings := [("intersective", .acceptable), ("collective", .acceptable)] }

def ex41 : Datum :=
  { id := "champollion2016b_ex41"
    source := ⟨"champollion-2016b", "(41)"⟩
    language := "stan1293"
    primaryText := "A doctor and lawyer met."
    context := "Someone who is both a doctor and a lawyer met someone else who is a lawyer."
    judgment := .acceptable
    verdict := some true }

def ex42 : Datum :=
  { id := "champollion2016b_ex42"
    source := ⟨"champollion-2016b", "(42)"⟩
    language := "stan1293"
    primaryText := "John met."
    judgment := .unacceptable }

def ex43 : Datum :=
  { id := "champollion2016b_ex43"
    source := ⟨"champollion-2016b", "(43)"⟩
    language := "stan1293"
    primaryText := "John and some man met."
    context := "John is a man."
    judgment := .acceptable }

def ex59a : Datum :=
  { id := "champollion2016b_ex59a"
    source := ⟨"champollion-2016b", "(59a)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "A set of pairings is called stable if under it there is no man and woman who would both prefer each other to their actual partners."
    judgment := .acceptable
    readings := [("no pair", .acceptable), ("some pair not", .unacceptable)] }

def ex60a : Datum :=
  { id := "champollion2016b_ex60a"
    source := ⟨"champollion-2016b", "(60a)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "No matter how much they desire children, no man and woman have a right to bring into the world those who are to suffer from mental or physical affliction."
    judgment := .acceptable
    readings := [("no pair", .acceptable), ("some pair not", .unacceptable)] }

def ex103a : Datum :=
  { id := "champollion2016b_ex103a"
    source := ⟨"champollion-2016b", "(103a)"⟩
    language := "stan1293"
    primaryText := "No man and no woman smiled."
    context := "John, a man, and Mary, a woman, smiled, and nobody else did."
    judgment := .acceptable
    verdict := some false }

def ex103b : Datum :=
  { id := "champollion2016b_ex103b"
    source := ⟨"champollion-2016b", "(103b)"⟩
    language := "stan1293"
    primaryText := "Mary and nobody else smiled."
    context := "John, a man, and Mary, a woman, smiled, and nobody else did."
    judgment := .acceptable
    verdict := some false }

def ex105a : Datum :=
  { id := "champollion2016b_ex105a"
    source := ⟨"champollion-2016b", "(105a)"⟩
    language := "stan1293"
    primaryText := "John and between one and three women smiled."
    context := "John and four women smiled, and nobody else did."
    judgment := .acceptable
    verdict := some false }

def ex105b : Datum :=
  { id := "champollion2016b_ex105b"
    source := ⟨"champollion-2016b", "(105b)"⟩
    language := "stan1293"
    primaryText := "John and an odd number of women smiled."
    context := "John and four women smiled, and nobody else did."
    judgment := .acceptable
    verdict := some false }

def all : List Datum := [ex3, ex4, ex5, ex41, ex42, ex43, ex59a, ex60a, ex103a, ex103b, ex105a, ex105b]

/-- The readings the paper distinguishes. -/
inductive Reading where
  /-- intersective: the sentence is about the individuals that both nouns hold of, the joint reading -/
  | intersective
  /-- collective: the sentence is about the individuals that either noun holds of or the pluralities they form, the split reading -/
  | collective
  /-- no pair: no plurality of a man and a woman has the property -/
  | noPair
  /-- some pair not: some plurality of a man and a woman lacks the property -/
  | somePairNot
  deriving DecidableEq, Repr, Fintype

/-- The name the rows give the reading. -/
def Reading.label : Reading → String
  | .intersective => "intersective"
  | .collective => "collective"
  | .noPair => "no pair"
  | .somePairNot => "some pair not"

/-- The judgment a row records for the reading, if it records one. -/
def reading (e : Datum) (r : Reading) : Option Judgment :=
  e.readings.lookup r.label

/-- The examples of the file. -/
inductive Example where
  | ex3
  | ex4
  | ex5
  | ex41
  | ex42
  | ex43
  | ex59a
  | ex60a
  | ex103a
  | ex103b
  | ex105a
  | ex105b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex3, .ex4, .ex5, .ex41, .ex42, .ex43, .ex59a, .ex60a, .ex103a, .ex103b, .ex105a, .ex105b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex3 => _root_.Champollion2016b.Examples.ex3
  | .ex4 => _root_.Champollion2016b.Examples.ex4
  | .ex5 => _root_.Champollion2016b.Examples.ex5
  | .ex41 => _root_.Champollion2016b.Examples.ex41
  | .ex42 => _root_.Champollion2016b.Examples.ex42
  | .ex43 => _root_.Champollion2016b.Examples.ex43
  | .ex59a => _root_.Champollion2016b.Examples.ex59a
  | .ex60a => _root_.Champollion2016b.Examples.ex60a
  | .ex103a => _root_.Champollion2016b.Examples.ex103a
  | .ex103b => _root_.Champollion2016b.Examples.ex103b
  | .ex105a => _root_.Champollion2016b.Examples.ex105a
  | .ex105b => _root_.Champollion2016b.Examples.ex105b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Champollion2016b.Examples.all := rfl

/-- The readings the example judges, each with its judgment. -/
def Example.readings : Example → List (Reading × Judgment)
  | .ex3 => [(.intersective, .acceptable)]
  | .ex4 => [(.collective, .acceptable)]
  | .ex5 => [(.intersective, .acceptable), (.collective, .acceptable)]
  | .ex41 => []
  | .ex42 => []
  | .ex43 => []
  | .ex59a => [(.noPair, .acceptable), (.somePairNot, .unacceptable)]
  | .ex60a => [(.noPair, .acceptable), (.somePairNot, .unacceptable)]
  | .ex103a => []
  | .ex103b => []
  | .ex105a => []
  | .ex105b => []

/-- The judgment the example records for the reading, if it records one. -/
def Example.reading (x : Example) (r : Reading) : Option Judgment :=
  (x.readings.lookup r)

theorem Example.reading_datum : ∀ (x : Example) (r : Reading),
    _root_.Champollion2016b.Examples.reading x.datum r = x.reading r := by
  decide +kernel

def inf25 : InferenceJudgment :=
  { id := "champollion2016b_inf25"
    source := ⟨"champollion-2016b", "(25)-(26)"⟩
    language := "stan1293"
    premises := ["A man and woman had a beer."]
    hypothesis := "A man had a beer and a woman had a beer."
    label := .entailment }

def inf44 : InferenceJudgment :=
  { id := "champollion2016b_inf44"
    source := ⟨"champollion-2016b", "(44)"⟩
    language := "stan1293"
    premises := ["John and every person in this room shook hands."]
    hypothesis := "John shook hands with himself."
    label := .nonEntailment }

def inf88ab : InferenceJudgment :=
  { id := "champollion2016b_inf88ab"
    source := ⟨"champollion-2016b", "(88)"⟩
    language := "stan1293"
    premises := ["Every cat and dog is licensed."]
    hypothesis := "Every cat or dog is licensed."
    label := .entailment }

def inf88ba : InferenceJudgment :=
  { id := "champollion2016b_inf88ba"
    source := ⟨"champollion-2016b", "(88)"⟩
    language := "stan1293"
    premises := ["Every cat or dog is licensed."]
    hypothesis := "Every cat and dog is licensed."
    label := .entailment }

def inf89ba : InferenceJudgment :=
  { id := "champollion2016b_inf89ba"
    source := ⟨"champollion-2016b", "(89)"⟩
    language := "stan1293"
    premises := ["A cat or dog came running in."]
    hypothesis := "A cat and dog came running in."
    label := .nonEntailment }

/-- The inference judgments of the paper. -/
def inferences : List InferenceJudgment := [inf25, inf44, inf88ab, inf88ba, inf89ba]

/-- The inference judgments of the paper, by name. -/
inductive Inference where
  | inf25
  | inf44
  | inf88ab
  | inf88ba
  | inf89ba
  deriving DecidableEq, Repr, Fintype

/-- Every inference judgment of the file, in its order. -/
def Inference.all : List Inference :=
  [.inf25, .inf44, .inf88ab, .inf88ba, .inf89ba]

/-- The row of an inference judgment. -/
def Inference.row : Inference → InferenceJudgment
  | .inf25 => _root_.Champollion2016b.Examples.inf25
  | .inf44 => _root_.Champollion2016b.Examples.inf44
  | .inf88ab => _root_.Champollion2016b.Examples.inf88ab
  | .inf88ba => _root_.Champollion2016b.Examples.inf88ba
  | .inf89ba => _root_.Champollion2016b.Examples.inf89ba

theorem Inference.map_row_all :
    Inference.all.map Inference.row = _root_.Champollion2016b.Examples.inferences := rfl

end Champollion2016b.Examples
