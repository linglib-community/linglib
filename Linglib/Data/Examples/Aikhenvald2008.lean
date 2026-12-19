module

public import Linglib.Data.Examples.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Aikhenvald2008` — typed example data

Auto-generated from `Linglib/Data/Examples/Aikhenvald2008.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Aikhenvald2008.Examples`.
-/

@[expose] public section

namespace Aikhenvald2008.Examples

def ex18_17 : Datum :=
  { id := "aikhenvald2008_ex18_17"
    source := ⟨"aikhenvald-2008", "18.17"⟩
    language := "mana1298"
    primaryText := "dǝ-kǝ-dǝ ñan gu kǝ-ku kiya-dǝ-k ata gra:d"
    glossedWords := [⟨['d', 'ǝ', '-', 'k', 'ǝ', '-', 'd', 'ǝ'], ['h', 'e', '-', 'P', 'O', 'S', 'S', '-', 'm', 'a', 's', 'c', '.', 's', 'g'], [⟨['d', 'ǝ'], ['h', 'e'], none⟩, ⟨['k', 'ǝ'], ['P', 'O', 'S', 'S'], some '-'⟩, ⟨['d', 'ǝ'], ['m', 'a', 's', 'c', '.', 's', 'g'], some '-'⟩]⟩, ⟨['ñ', 'a', 'n'], ['c', 'h', 'i', 'l', 'd'], [⟨['ñ', 'a', 'n'], ['c', 'h', 'i', 'l', 'd'], none⟩]⟩, ⟨['g', 'u'], ['w', 'a', 't', 'e', 'r'], [⟨['g', 'u'], ['w', 'a', 't', 'e', 'r'], none⟩]⟩, ⟨['k', 'ǝ', '-', 'k', 'u'], ['c', 'o', 'n', 's', 'u', 'm', 'e', '-', 'C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], [⟨['k', 'ǝ'], ['c', 'o', 'n', 's', 'u', 'm', 'e'], none⟩, ⟨['k', 'u'], ['C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], some '-'⟩]⟩, ⟨['k', 'i', 'y', 'a', '-', 'd', 'ǝ', '-', 'k'], ['d', 'i', 'e', '-', '3', 'm', 'a', 's', 'c', '.', 's', 'g', '-', 'C', 'O', 'M', 'P', 'L', '.', 'D', 'S'], [⟨['k', 'i', 'y', 'a'], ['d', 'i', 'e'], none⟩, ⟨['d', 'ǝ'], ['3', 'm', 'a', 's', 'c', '.', 's', 'g'], some '-'⟩, ⟨['k'], ['C', 'O', 'M', 'P', 'L', '.', 'D', 'S'], some '-'⟩]⟩, ⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], [⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], none⟩]⟩, ⟨['g', 'r', 'a', ':', 'd'], ['c', 'r', 'y', '+', '3', 'm', 'a', 's', 'c', '.', 's', 'g', 'B', 'A', 'S', '.', 'P'], [⟨['g', 'r', 'a', 'd'], ['c', 'r', 'y', '+', '3', 'm', 'a', 's', 'c', '.', 's', 'g', 'B', 'A', 'S', '.', 'P'], none⟩]⟩]
    judgment := .acceptable
    readings := [("after", .acceptable), ("because", .acceptable)]
    spans := [⟨3, 1, "medial", some "ku"⟩, ⟨4, 1, "medial", some "k"⟩] }

def ex18_53 : Datum :=
  { id := "aikhenvald2008_ex18_53"
    source := ⟨"aikhenvald-2008", "18.53"⟩
    language := "mana1298"
    primaryText := "dǝ-kǝ-dǝ ñan kiya-n napa-dǝ-k sǝbǝn-ǝn napa-ku makǝn ata ra:d"
    glossedWords := [⟨['d', 'ǝ', '-', 'k', 'ǝ', '-', 'd', 'ǝ'], ['h', 'e', '-', 'P', 'O', 'S', 'S', '-', 'm', 'a', 's', 'c', '.', 's', 'g'], [⟨['d', 'ǝ'], ['h', 'e'], none⟩, ⟨['k', 'ǝ'], ['P', 'O', 'S', 'S'], some '-'⟩, ⟨['d', 'ǝ'], ['m', 'a', 's', 'c', '.', 's', 'g'], some '-'⟩]⟩, ⟨['ñ', 'a', 'n'], ['c', 'h', 'i', 'l', 'd'], [⟨['ñ', 'a', 'n'], ['c', 'h', 'i', 'l', 'd'], none⟩]⟩, ⟨['k', 'i', 'y', 'a', '-', 'n'], ['d', 'i', 'e', '-', 'S', 'E', 'Q'], [⟨['k', 'i', 'y', 'a'], ['d', 'i', 'e'], none⟩, ⟨['n'], ['S', 'E', 'Q'], some '-'⟩]⟩, ⟨['n', 'a', 'p', 'a', '-', 'd', 'ǝ', '-', 'k'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B', '-', '3', 'm', 'a', 's', 'c', '.', 's', 'g', '-', 'C', 'O', 'M', 'P', 'L', '.', 'D', 'S'], [⟨['n', 'a', 'p', 'a'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B'], none⟩, ⟨['d', 'ǝ'], ['3', 'm', 'a', 's', 'c', '.', 's', 'g'], some '-'⟩, ⟨['k'], ['C', 'O', 'M', 'P', 'L', '.', 'D', 'S'], some '-'⟩]⟩, ⟨['s', 'ǝ', 'b', 'ǝ', 'n', '-', 'ǝ', 'n'], ['r', 'e', 't', 'u', 'r', 'n', '-', 'S', 'E', 'Q'], [⟨['s', 'ǝ', 'b', 'ǝ', 'n'], ['r', 'e', 't', 'u', 'r', 'n'], none⟩, ⟨['ǝ', 'n'], ['S', 'E', 'Q'], some '-'⟩]⟩, ⟨['n', 'a', 'p', 'a', '-', 'k', 'u'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B', '-', 'C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], [⟨['n', 'a', 'p', 'a'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B'], none⟩, ⟨['k', 'u'], ['C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], some '-'⟩]⟩, ⟨['m', 'a', 'k', 'ǝ', 'n'], ['i', 'n', '.', 'm', 'o', 'u', 'r', 'n', 'i', 'n', 'g'], [⟨['m', 'a', 'k', 'ǝ', 'n'], ['i', 'n', '.', 'm', 'o', 'u', 'r', 'n', 'i', 'n', 'g'], none⟩]⟩, ⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], [⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], none⟩]⟩, ⟨['r', 'a', ':', 'd'], ['s', 'i', 't', '+', '3', 'm', 'a', 's', 'c', '.', 's', 'g', 'B', 'A', 'S', '.', 'P'], [⟨['r', 'a', 'd'], ['s', 'i', 't', '+', '3', 'm', 'a', 's', 'c', '.', 's', 'g', 'B', 'A', 'S', '.', 'P'], none⟩]⟩]
    judgment := .acceptable
    readings := [("after", .acceptable), ("because", .unacceptable)]
    spans := [⟨2, 2, "medial", some "k"⟩, ⟨4, 2, "medial", some "ku"⟩] }

def all : List Datum := [ex18_17, ex18_53]

/-- The readings the grammar gives a completive medial clause. -/
inductive Reading where
  /-- after: the event of the medial clause is over before the next -/
  | after
  /-- because: the event of the medial clause is the reason for the next -/
  | because
  deriving DecidableEq, Repr, Fintype

/-- The name the rows give the reading. -/
def Reading.label : Reading → String
  | .after => "after"
  | .because => "because"

/-- The judgment a row records for the reading, if it records one. -/
def reading (e : Datum) (r : Reading) : Option Judgment :=
  e.readings.lookup r.label

/-- The labels of the spans the rows mark. -/
inductive SpanLabel where
  /-- medial: the predicate of a medial clause, which bears the clause's marker -/
  | medial
  deriving DecidableEq, Repr, Fintype

/-- The label of a span, where it is a declared one. -/
def label? (p : Datum.Span) : Option SpanLabel :=
  List.lookup p.label [("medial", .medial)]

/-- The markers of the rows' medial clauses. -/
inductive Lexeme where
  /-- ku: the same-subject completive *-ku* -/
  | ku
  /-- k: the different-subject completive *-k* -/
  | k
  deriving DecidableEq, Repr, Fintype

/-- The lexeme a span is a form of, where it names a declared one. -/
def lexeme? (p : Datum.Span) : Option Lexeme :=
  p.lexeme.bind (List.lookup · [("ku", .ku), ("k", .k)])

/-- The examples of completive medial clauses of the grammar. -/
inductive Example where
  | ex18_17
  | ex18_53
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex18_17, .ex18_53]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex18_17 => _root_.Aikhenvald2008.Examples.ex18_17
  | .ex18_53 => _root_.Aikhenvald2008.Examples.ex18_53

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Aikhenvald2008.Examples.all := rfl

/-- The lexemes the spans of the example name, each with the span's label, in order. -/
def Example.labelledLexemes : Example → List (SpanLabel × Lexeme)
  | .ex18_17 => [(.medial, .ku), (.medial, .k)]
  | .ex18_53 => [(.medial, .k), (.medial, .ku)]

/-- The lexemes the spans of the example labelled `l` name, in order. -/
def Example.lexemes (x : Example) (l : SpanLabel) : List Lexeme :=
  (x.labelledLexemes.filter (·.1 = l)).map (·.2)

theorem Example.lexemes_datum : ∀ (x : Example) (l : SpanLabel),
    (x.datum.spans.filter (_root_.Aikhenvald2008.Examples.label? · = some l)).filterMap _root_.Aikhenvald2008.Examples.lexeme? =
      x.lexemes l := by
  decide +kernel

/-- The readings the example judges, each with its judgment. -/
def Example.readings : Example → List (Reading × Judgment)
  | .ex18_17 => [(.after, .acceptable), (.because, .acceptable)]
  | .ex18_53 => [(.after, .acceptable), (.because, .unacceptable)]

/-- The judgment the example records for the reading, if it records one. -/
def Example.reading (x : Example) (r : Reading) : Option Judgment :=
  (x.readings.lookup r)

theorem Example.reading_datum : ∀ (x : Example) (r : Reading),
    _root_.Aikhenvald2008.Examples.reading x.datum r = x.reading r := by
  decide +kernel

end Aikhenvald2008.Examples
