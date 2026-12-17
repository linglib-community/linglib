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
    readings := [("after", .acceptable), ("because", .acceptable)] }

def ex18_53 : Datum :=
  { id := "aikhenvald2008_ex18_53"
    source := ⟨"aikhenvald-2008", "18.53"⟩
    language := "mana1298"
    primaryText := "dǝ-kǝ-dǝ ñan kiya-n napa-dǝ-k sǝbǝn-ǝn napa-ku makǝn ata ra:d"
    glossedWords := [⟨['d', 'ǝ', '-', 'k', 'ǝ', '-', 'd', 'ǝ'], ['h', 'e', '-', 'P', 'O', 'S', 'S', '-', 'm', 'a', 's', 'c', '.', 's', 'g'], [⟨['d', 'ǝ'], ['h', 'e'], none⟩, ⟨['k', 'ǝ'], ['P', 'O', 'S', 'S'], some '-'⟩, ⟨['d', 'ǝ'], ['m', 'a', 's', 'c', '.', 's', 'g'], some '-'⟩]⟩, ⟨['ñ', 'a', 'n'], ['c', 'h', 'i', 'l', 'd'], [⟨['ñ', 'a', 'n'], ['c', 'h', 'i', 'l', 'd'], none⟩]⟩, ⟨['k', 'i', 'y', 'a', '-', 'n'], ['d', 'i', 'e', '-', 'S', 'E', 'Q'], [⟨['k', 'i', 'y', 'a'], ['d', 'i', 'e'], none⟩, ⟨['n'], ['S', 'E', 'Q'], some '-'⟩]⟩, ⟨['n', 'a', 'p', 'a', '-', 'd', 'ǝ', '-', 'k'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B', '-', '3', 'm', 'a', 's', 'c', '.', 's', 'g', '-', 'C', 'O', 'M', 'P', 'L', '.', 'D', 'S'], [⟨['n', 'a', 'p', 'a'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B'], none⟩, ⟨['d', 'ǝ'], ['3', 'm', 'a', 's', 'c', '.', 's', 'g'], some '-'⟩, ⟨['k'], ['C', 'O', 'M', 'P', 'L', '.', 'D', 'S'], some '-'⟩]⟩, ⟨['s', 'ǝ', 'b', 'ǝ', 'n', '-', 'ǝ', 'n'], ['r', 'e', 't', 'u', 'r', 'n', '-', 'S', 'E', 'Q'], [⟨['s', 'ǝ', 'b', 'ǝ', 'n'], ['r', 'e', 't', 'u', 'r', 'n'], none⟩, ⟨['ǝ', 'n'], ['S', 'E', 'Q'], some '-'⟩]⟩, ⟨['n', 'a', 'p', 'a', '-', 'k', 'u'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B', '-', 'C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], [⟨['n', 'a', 'p', 'a'], ['C', 'O', 'M', 'P', 'L', '.', 'V', 'B'], none⟩, ⟨['k', 'u'], ['C', 'O', 'M', 'P', 'L', '.', 'S', 'S'], some '-'⟩]⟩, ⟨['m', 'a', 'k', 'ǝ', 'n'], ['i', 'n', '.', 'm', 'o', 'u', 'r', 'n', 'i', 'n', 'g'], [⟨['m', 'a', 'k', 'ǝ', 'n'], ['i', 'n', '.', 'm', 'o', 'u', 'r', 'n', 'i', 'n', 'g'], none⟩]⟩, ⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], [⟨['a', 't', 'a'], ['t', 'h', 'e', 'n'], none⟩]⟩, ⟨['r', 'a', ':', 'd'], ['s', 'i', 't', '+', '3', 'm', 'a', 's', 'c', '.', 's', 'g', 'B', 'A', 'S', '.', 'P'], [⟨['r', 'a', 'd'], ['s', 'i', 't', '+', '3', 'm', 'a', 's', 'c', '.', 's', 'g', 'B', 'A', 'S', '.', 'P'], none⟩]⟩]
    judgment := .acceptable
    readings := [("after", .acceptable), ("because", .unacceptable)] }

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

end Aikhenvald2008.Examples
