module

public import Linglib.Data.Examples.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Gazdar1979` — typed example data

Auto-generated from `Linglib/Data/Examples/Gazdar1979.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Gazdar1979.Examples`.
-/

@[expose] public section

namespace Gazdar1979.Examples

def ex_18 : Datum :=
  { id := "gazdar1979_18"
    source := ⟨"gazdar-1979", "(18)"⟩
    language := "stan1293"
    primaryText := "John did it or Mary did it."
    judgment := .acceptable
    readings := [("not both", .acceptable)] }

def ex_19 : Datum :=
  { id := "gazdar1979_19"
    source := ⟨"gazdar-1979", "(19)"⟩
    language := "stan1293"
    primaryText := "John did it or Mary did it or both of them did it."
    judgment := .acceptable
    readings := [("not both", .unacceptable)] }

def ex_21 : Datum :=
  { id := "gazdar1979_21"
    source := ⟨"gazdar-1979", "(21)"⟩
    language := "stan1293"
    primaryText := "Some of the students were there."
    judgment := .acceptable
    readings := [("not all", .acceptable)] }

def ex_22 : Datum :=
  { id := "gazdar1979_22"
    source := ⟨"gazdar-1979", "(22)"⟩
    language := "stan1293"
    primaryText := "Some, if not all, of the students were there."
    judgment := .acceptable
    readings := [("not all", .unacceptable)] }

def ex_27_3 : Datum :=
  { id := "gazdar1979_27_3"
    source := ⟨"gazdar-1979", "(27.3)"⟩
    language := "stan1293"
    primaryText := "Some of the cats talk."
    context := "All of the cats talk. If some of the cats talk, then dogs are unhappy."
    judgment := .acceptable
    readings := [("not all", .unacceptable)] }

def ex_4_62 : Datum :=
  { id := "gazdar1979_4_62"
    source := ⟨"gazdar-1979", "(4.62)"⟩
    language := "stan1293"
    primaryText := "John smokes or drinks or both."
    judgment := .acceptable }

def ex_4_65 : Datum :=
  { id := "gazdar1979_4_65"
    source := ⟨"gazdar-1979", "(4.65)"⟩
    language := "stan1293"
    primaryText := "Some or all of them were there."
    judgment := .acceptable }

def ex_4_67 : Datum :=
  { id := "gazdar1979_4_67"
    source := ⟨"gazdar-1979", "(4.67)"⟩
    language := "stan1293"
    primaryText := "John is an American or a Californian."
    judgment := .unacceptable }

def ex_4_68 : Datum :=
  { id := "gazdar1979_4_68"
    source := ⟨"gazdar-1979", "(4.68)"⟩
    language := "stan1293"
    primaryText := "That painting is of a man or a bachelor."
    judgment := .unacceptable }

def all : List Datum := [ex_18, ex_19, ex_21, ex_22, ex_27_3, ex_4_62, ex_4_65, ex_4_67, ex_4_68]

/-- The scalar readings the book judges a sentence for. -/
inductive Reading where
  /-- not both: the disjunction is heard as exclusive -/
  | notBoth
  /-- not all: *some* is heard as *not all* -/
  | notAll
  deriving DecidableEq, Repr, Fintype

/-- The name the rows give the reading. -/
def Reading.label : Reading → String
  | .notBoth => "not both"
  | .notAll => "not all"

/-- The judgment a row records for the reading, if it records one. -/
def reading (e : Datum) (r : Reading) : Option Judgment :=
  e.readings.lookup r.label

end Gazdar1979.Examples
