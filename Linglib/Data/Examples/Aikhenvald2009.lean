module

public import Linglib.Data.Examples.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Aikhenvald2009` — typed example data

Auto-generated from `Linglib/Data/Examples/Aikhenvald2009.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Aikhenvald2009.Examples`.
-/

@[expose] public section

namespace Aikhenvald2009.Examples

def ex10 : Datum :=
  { id := "aikhenvald2009_ex10"
    source := ⟨"aikhenvald-2009", "(10)"⟩
    language := "mana1298"
    primaryText := "ata wukǝ-ku gra-dian"
    glossedWords := [⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], [⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], none⟩]⟩, ⟨['w', 'u', 'k', 'ǝ', '-', 'k', 'u'], ['w', 'o', 'r', 'r', 'y', '-', 'C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], [⟨['w', 'u', 'k', 'ǝ'], ['w', 'o', 'r', 'r', 'y'], none⟩, ⟨['k', 'u'], ['C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], some '-'⟩]⟩, ⟨['g', 'r', 'a', '-', 'd', 'i', 'a', 'n'], ['c', 'r', 'y', '-', '1', 'p', 'l', 'B', 'A', 'S', '.', 'P', 'A', 'S', 'T'], [⟨['g', 'r', 'a'], ['c', 'r', 'y'], none⟩, ⟨['d', 'i', 'a', 'n'], ['1', 'p', 'l', 'B', 'A', 'S', '.', 'P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    readings := [("after", .acceptable), ("because", .acceptable)]
    spans := [⟨1, 1, "medial", some "ku"⟩] }

def ex11 : Datum :=
  { id := "aikhenvald2009_ex11"
    source := ⟨"aikhenvald-2009", "(11)"⟩
    language := "mana1298"
    primaryText := "amæywa nǝbi-ar vya-tuǝ-k kiya-k-na"
    glossedWords := [⟨['a', 'm', 'æ', 'y', 'w', 'a'], ['b', 'o', 'w', '+', 'C', 'O', 'M', 'I', 'T'], [⟨['a', 'm', 'æ', 'y', 'w', 'a'], ['b', 'o', 'w', '+', 'C', 'O', 'M', 'I', 'T'], none⟩]⟩, ⟨['n', 'ǝ', 'b', 'i', '-', 'a', 'r'], ['a', 'r', 'r', 'o', 'w', '-', 'L', 'I', 'N', 'K', '+', 'I', 'N', 'S', 'T'], [⟨['n', 'ǝ', 'b', 'i'], ['a', 'r', 'r', 'o', 'w'], none⟩, ⟨['a', 'r'], ['L', 'I', 'N', 'K', '+', 'I', 'N', 'S', 'T'], some '-'⟩]⟩, ⟨['v', 'y', 'a', '-', 't', 'u', 'ǝ', '-', 'k'], ['h', 'i', 't', '-', '1', 's', 'g', '-', 'C', 'O', 'M', 'P', 'L', ':', 'D', 'S'], [⟨['v', 'y', 'a'], ['h', 'i', 't'], none⟩, ⟨['t', 'u', 'ǝ'], ['1', 's', 'g'], some '-'⟩, ⟨['k'], ['C', 'O', 'M', 'P', 'L', ':', 'D', 'S'], some '-'⟩]⟩, ⟨['k', 'i', 'y', 'a', '-', 'k', '-', 'n', 'a'], ['d', 'i', 'e', '-', 'F', 'U', 'T', '-', 'A', 'C', 'T', '.', 'F', 'O', 'C', '+', '3', 'f', 'e', 'm', '.', 's', 'g', 'B', 'A', 'S', '.', 'N', 'P', 'A', 'S', 'T'], [⟨['k', 'i', 'y', 'a'], ['d', 'i', 'e'], none⟩, ⟨['k'], ['F', 'U', 'T'], some '-'⟩, ⟨['n', 'a'], ['A', 'C', 'T', '.', 'F', 'O', 'C', '+', '3', 'f', 'e', 'm', '.', 's', 'g', 'B', 'A', 'S', '.', 'N', 'P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    readings := [("after", .acceptable), ("because", .acceptable), ("if", .acceptable)]
    spans := [⟨2, 1, "medial", some "k"⟩] }

def ex12 : Datum :=
  { id := "aikhenvald2009_ex12"
    source := ⟨"aikhenvald-2009", "(12)"⟩
    language := "mana1298"
    primaryText := "ata wukǝ-n napa-ku gra-dian"
    glossedWords := [⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], [⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], none⟩]⟩, ⟨['w', 'u', 'k', 'ǝ', '-', 'n'], ['w', 'o', 'r', 'r', 'y', '-', 'S', 'I', 'M'], [⟨['w', 'u', 'k', 'ǝ'], ['w', 'o', 'r', 'r', 'y'], none⟩, ⟨['n'], ['S', 'I', 'M'], some '-'⟩]⟩, ⟨['n', 'a', 'p', 'a', '-', 'k', 'u'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B', '-', 'C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], [⟨['n', 'a', 'p', 'a'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B'], none⟩, ⟨['k', 'u'], ['C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], some '-'⟩]⟩, ⟨['g', 'r', 'a', '-', 'd', 'i', 'a', 'n'], ['c', 'r', 'y', '-', '1', 'p', 'l', 'B', 'A', 'S', '.', 'P', 'A', 'S', 'T'], [⟨['g', 'r', 'a'], ['c', 'r', 'y'], none⟩, ⟨['d', 'i', 'a', 'n'], ['1', 'p', 'l', 'B', 'A', 'S', '.', 'P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    readings := [("after", .acceptable), ("because", .unacceptable)]
    spans := [⟨1, 2, "medial", some "ku"⟩] }

def all : List Datum := [ex10, ex11, ex12]

/-- The readings the chapter gives a completive medial clause. -/
inductive Reading where
  /-- after: relative time, the medial event over before the next -/
  | after
  /-- because: cause -/
  | because
  /-- if: real condition -/
  | condition
  deriving DecidableEq, Repr, Fintype

/-- The name the rows give the reading. -/
def Reading.label : Reading → String
  | .after => "after"
  | .because => "because"
  | .condition => "if"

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

/-- The examples of completive medial clauses of the chapter. -/
inductive Example where
  | ex10
  | ex11
  | ex12
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex10, .ex11, .ex12]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex10 => _root_.Aikhenvald2009.Examples.ex10
  | .ex11 => _root_.Aikhenvald2009.Examples.ex11
  | .ex12 => _root_.Aikhenvald2009.Examples.ex12

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Aikhenvald2009.Examples.all := rfl

/-- The lexemes the spans of the example name, each with the span's label, in order. -/
def Example.labelledLexemes : Example → List (SpanLabel × Lexeme)
  | .ex10 => [(.medial, .ku)]
  | .ex11 => [(.medial, .k)]
  | .ex12 => [(.medial, .ku)]

/-- The lexemes the spans of the example labelled `l` name, in order. -/
def Example.lexemes (x : Example) (l : SpanLabel) : List Lexeme :=
  (x.labelledLexemes.filter (·.1 = l)).map (·.2)

theorem Example.lexemes_datum : ∀ (x : Example) (l : SpanLabel),
    (x.datum.spans.filter (_root_.Aikhenvald2009.Examples.label? · = some l)).filterMap _root_.Aikhenvald2009.Examples.lexeme? =
      x.lexemes l := by
  decide +kernel

/-- The readings the example judges, each with its judgment. -/
def Example.readings : Example → List (Reading × Judgment)
  | .ex10 => [(.after, .acceptable), (.because, .acceptable)]
  | .ex11 => [(.after, .acceptable), (.because, .acceptable), (.condition, .acceptable)]
  | .ex12 => [(.after, .acceptable), (.because, .unacceptable)]

/-- The judgment the example records for the reading, if it records one. -/
def Example.reading (x : Example) (r : Reading) : Option Judgment :=
  (x.readings.lookup r)

theorem Example.reading_datum : ∀ (x : Example) (r : Reading),
    _root_.Aikhenvald2009.Examples.reading x.datum r = x.reading r := by
  decide +kernel

end Aikhenvald2009.Examples
