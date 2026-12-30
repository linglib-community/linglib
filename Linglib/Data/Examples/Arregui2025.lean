module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Arregui2025` — typed example data

Auto-generated from `Linglib/Data/Examples/Arregui2025.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Arregui2025.Examples`.
-/

@[expose] public section

namespace Arregui2025.Examples

def ex_1b : Datum :=
  { id := "arregui2025_1b"
    source := ⟨"arregui-2025", "(1b)"⟩
    language := "stan1293"
    primaryText := "She can have at most two churros."
    context := "How many churros is Alma allowed to have? (What is the maximum amount of churros that Alma is allowed to have?) Alma's parent has authority over her diet."
    judgment := .acceptable
    readings := [("authoritative", .acceptable)]
    paperFeatures := [("modal", "can"), ("modifier", "at most")] }

def ex_2b : Datum :=
  { id := "arregui2025_2b"
    source := ⟨"arregui-2025", "(2b)"⟩
    language := "stan1293"
    primaryText := "Alma must have at least two churros."
    context := "How many churros is Alma obliged to have? (What is the minimum amount of churros that Alma is obliged to have?)"
    judgment := .acceptable
    readings := [("authoritative", .acceptable)]
    paperFeatures := [("modal", "must"), ("modifier", "at least")] }

def ex_6b : Datum :=
  { id := "arregui2025_6b"
    source := ⟨"arregui-2025", "(6b)"⟩
    language := "stan1293"
    primaryText := "She can have at least four churros."
    context := "How many churros is Alma allowed to have? (What is the maximum amount of churros that Alma is allowed to have?)"
    judgment := .acceptable
    readings := [("authoritative", .unacceptable)]
    paperFeatures := [("modal", "can"), ("modifier", "at least")] }

def all : List Datum := [ex_1b, ex_2b, ex_6b]

/-- The modals the paper compares. -/
inductive Modal where
  /-- can: the existential modal -/
  | can
  /-- must: the universal modal -/
  | must
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `modal`. -/
def modal (e : Datum) : Option Modal :=
  e.parse? "modal" [("can", .can), ("must", .must)]

/-- The superlative modifiers. -/
inductive Modifier where
  /-- at least: *at least* -/
  | atLeast
  /-- at most: *at most* -/
  | atMost
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `modifier`. -/
def modifier (e : Datum) : Option Modifier :=
  e.parse? "modifier" [("at least", .atLeast), ("at most", .atMost)]

/-- The readings the paper tests. -/
inductive Reading where
  /-- authoritative: the sentence sets a bound on what is permitted, and the speaker knows it -/
  | authoritative
  deriving DecidableEq, Repr, Fintype

/-- The name the rows give the reading. -/
def Reading.label : Reading → String
  | .authoritative => "authoritative"

/-- The judgment a row records for the reading, if it records one. -/
def reading (e : Datum) (r : Reading) : Option Judgment :=
  e.readings.lookup r.label

/-- The paper's modal sentences with a superlative numeral. -/
inductive Example where
  | ex_1b
  | ex_2b
  | ex_6b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_1b, .ex_2b, .ex_6b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_1b => _root_.Arregui2025.Examples.ex_1b
  | .ex_2b => _root_.Arregui2025.Examples.ex_2b
  | .ex_6b => _root_.Arregui2025.Examples.ex_6b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Arregui2025.Examples.all := rfl

/-- The value the example records under `modal`. -/
def Example.modal : Example → Option Modal
  | .ex_1b => some .can
  | .ex_2b => some .must
  | .ex_6b => some .can

theorem Example.modal_datum :
    ∀ x : Example, _root_.Arregui2025.Examples.modal x.datum = x.modal := by
  decide +kernel

/-- The value the example records under `modifier`. -/
def Example.modifier : Example → Option Modifier
  | .ex_1b => some .atMost
  | .ex_2b => some .atLeast
  | .ex_6b => some .atLeast

theorem Example.modifier_datum :
    ∀ x : Example, _root_.Arregui2025.Examples.modifier x.datum = x.modifier := by
  decide +kernel

/-- The readings the example judges, each with its judgment. -/
def Example.readings : Example → List (Reading × Judgment)
  | .ex_1b => [(.authoritative, .acceptable)]
  | .ex_2b => [(.authoritative, .acceptable)]
  | .ex_6b => [(.authoritative, .unacceptable)]

/-- The judgment the example records for the reading, if it records one. -/
def Example.reading (x : Example) (r : Reading) : Option Judgment :=
  (x.readings.lookup r)

theorem Example.reading_datum : ∀ (x : Example) (r : Reading),
    _root_.Arregui2025.Examples.reading x.datum r = x.reading r := by
  decide +kernel

end Arregui2025.Examples
