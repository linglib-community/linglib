module

public import Linglib.Data.Examples.Schema

/-!
# `Beavers2010` — typed example data

Auto-generated from `Linglib/Data/Examples/Beavers2010.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Beavers2010.Examples`.
-/

@[expose] public section

namespace Beavers2010.Examples

def ex_9a : Datum :=
  { id := "beavers2010_9a"
    source := ⟨"beavers-2010", "(9a)"⟩
    language := "stan1293"
    primaryText := "John loaded the hay onto the wagon."
    judgment := .acceptable }

def ex_9b : Datum :=
  { id := "beavers2010_9b"
    source := ⟨"beavers-2010", "(9b)"⟩
    language := "stan1293"
    primaryText := "John loaded the wagon with the hay."
    judgment := .acceptable }

def ex_10a : Datum :=
  { id := "beavers2010_10a"
    source := ⟨"beavers-2010", "(10a)"⟩
    language := "stan1293"
    primaryText := "Kim loaded the hay onto the wagon, but still needed a truck for the rest."
    judgment := .unacceptable }

def ex_10b : Datum :=
  { id := "beavers2010_10b"
    source := ⟨"beavers-2010", "(10b)"⟩
    language := "stan1293"
    primaryText := "Kim loaded the wagon with the hay, but still needed a truck for the rest."
    judgment := .acceptable }

def ex_10d : Datum :=
  { id := "beavers2010_10d"
    source := ⟨"beavers-2010", "(10d)"⟩
    language := "stan1293"
    primaryText := "Kim loaded the wagon with the hay, but none of the hay moved."
    judgment := .unacceptable }

def ex_11a : Datum :=
  { id := "beavers2010_11a"
    source := ⟨"beavers-2010", "(11a)"⟩
    language := "stan1293"
    primaryText := "Kim loaded the wagon with the hay, and still had extra room for the grain."
    judgment := .unacceptable }

def ex_11b : Datum :=
  { id := "beavers2010_11b"
    source := ⟨"beavers-2010", "(11b)"⟩
    language := "stan1293"
    primaryText := "Kim loaded the hay onto the wagon, and still had extra room for the grain."
    judgment := .acceptable }

def ex_11d : Datum :=
  { id := "beavers2010_11d"
    source := ⟨"beavers-2010", "(11d)"⟩
    language := "stan1293"
    primaryText := "Kim loaded the hay onto the wagon, but none of the wagon had hay on it."
    judgment := .unacceptable }

def ex_18a : Datum :=
  { id := "beavers2010_18a"
    source := ⟨"beavers-2010", "(18a)"⟩
    language := "stan1293"
    primaryText := "John cut the diamond on the glass."
    context := "John moves a sharp-edged diamond forcefully into contact with a piece of glass."
    judgment := .acceptable }

def ex_18b : Datum :=
  { id := "beavers2010_18b"
    source := ⟨"beavers-2010", "(18b)"⟩
    language := "stan1293"
    primaryText := "John cut the glass with the diamond."
    context := "Same scenario; the glass is damaged rather than the diamond."
    judgment := .acceptable }

def ex_20a : Datum :=
  { id := "beavers2010_20a"
    source := ⟨"beavers-2010", "(20a)"⟩
    language := "stan1293"
    primaryText := "Marie cut the rope."
    judgment := .acceptable }

def ex_20b : Datum :=
  { id := "beavers2010_20b"
    source := ⟨"beavers-2010", "(20b)"⟩
    language := "stan1293"
    primaryText := "Marie cut at the rope."
    judgment := .acceptable }

def ex_21a : Datum :=
  { id := "beavers2010_21a"
    source := ⟨"beavers-2010", "(21a)"⟩
    language := "stan1293"
    primaryText := "Marie ate her cake."
    judgment := .acceptable }

def ex_21b : Datum :=
  { id := "beavers2010_21b"
    source := ⟨"beavers-2010", "(21b)"⟩
    language := "stan1293"
    primaryText := "Marie ate at her cake."
    judgment := .acceptable }

def ex_22a : Datum :=
  { id := "beavers2010_22a"
    source := ⟨"beavers-2010", "(22a)"⟩
    language := "stan1293"
    primaryText := "Marie hit Defarge."
    judgment := .acceptable }

def ex_22b : Datum :=
  { id := "beavers2010_22b"
    source := ⟨"beavers-2010", "(22b)"⟩
    language := "stan1293"
    primaryText := "Marie hit at Defarge."
    judgment := .acceptable }

def ex_24a : Datum :=
  { id := "beavers2010_24a"
    source := ⟨"beavers-2010", "(24a)"⟩
    language := "stan1293"
    primaryText := "John hit the fence with the stick."
    judgment := .acceptable }

def ex_24b : Datum :=
  { id := "beavers2010_24b"
    source := ⟨"beavers-2010", "(24b)"⟩
    language := "stan1293"
    primaryText := "John hit the stick against the fence."
    judgment := .acceptable }

def ex_25a : Datum :=
  { id := "beavers2010_25a"
    source := ⟨"beavers-2010", "(25a)"⟩
    language := "stan1293"
    primaryText := "John cleared the table of the dishes."
    judgment := .acceptable }

def ex_25b : Datum :=
  { id := "beavers2010_25b"
    source := ⟨"beavers-2010", "(25b)"⟩
    language := "stan1293"
    primaryText := "John cleared the dishes off the table."
    judgment := .acceptable }

def ex_29 : Datum :=
  { id := "beavers2010_29"
    source := ⟨"beavers-2010", "(29)"⟩
    language := "stan1293"
    primaryText := "The tailor lengthened the jeans to 32ins."
    judgment := .acceptable }

def ex_30 : Datum :=
  { id := "beavers2010_30"
    source := ⟨"beavers-2010", "(30)"⟩
    language := "stan1293"
    primaryText := "The tailor lengthened the jeans."
    judgment := .acceptable }

def ex_43a : Datum :=
  { id := "beavers2010_43a"
    source := ⟨"beavers-2010", "(43a)"⟩
    language := "stan1293"
    primaryText := "John ate the pizza, but nothing is different about it."
    judgment := .unacceptable }

def ex_43b : Datum :=
  { id := "beavers2010_43b"
    source := ⟨"beavers-2010", "(43b)"⟩
    language := "stan1293"
    primaryText := "John ate at the pizza, but nothing is different about it."
    judgment := .unacceptable }

def ex_43c : Datum :=
  { id := "beavers2010_43c"
    source := ⟨"beavers-2010", "(43c)"⟩
    language := "stan1293"
    primaryText := "What happened to the pizza is John ate it."
    judgment := .acceptable }

def ex_43d : Datum :=
  { id := "beavers2010_43d"
    source := ⟨"beavers-2010", "(43d)"⟩
    language := "stan1293"
    primaryText := "What happened to the pizza is John ate at it."
    judgment := .acceptable }

def ex_45a : Datum :=
  { id := "beavers2010_45a"
    source := ⟨"beavers-2010", "(45a)"⟩
    language := "stan1293"
    primaryText := "John cut the rope, but nothing is different about it."
    judgment := .unacceptable }

def ex_45b : Datum :=
  { id := "beavers2010_45b"
    source := ⟨"beavers-2010", "(45b)"⟩
    language := "stan1293"
    primaryText := "John cut at the rope, but nothing is different about it."
    judgment := .acceptable }

def ex_45c : Datum :=
  { id := "beavers2010_45c"
    source := ⟨"beavers-2010", "(45c)"⟩
    language := "stan1293"
    primaryText := "What happened to the rope is that John cut it."
    judgment := .acceptable }

def ex_45d : Datum :=
  { id := "beavers2010_45d"
    source := ⟨"beavers-2010", "(45d)"⟩
    language := "stan1293"
    primaryText := "What happened to the rope is that John cut at it."
    judgment := .acceptable }

def ex_47a_hit : Datum :=
  { id := "beavers2010_47a_hit"
    source := ⟨"beavers-2010", "(47a)"⟩
    language := "stan1293"
    primaryText := "John hit the rope, but nothing is different about it."
    judgment := .acceptable }

def ex_47a_hitat : Datum :=
  { id := "beavers2010_47a_hitat"
    source := ⟨"beavers-2010", "(47a)"⟩
    language := "stan1293"
    primaryText := "John hit at the rope, but nothing is different about it."
    judgment := .acceptable }

def ex_48a : Datum :=
  { id := "beavers2010_48a"
    source := ⟨"beavers-2010", "(48a)"⟩
    language := "stan1293"
    primaryText := "What happened to the rope is John hit it."
    judgment := .acceptable }

def ex_48b : Datum :=
  { id := "beavers2010_48b"
    source := ⟨"beavers-2010", "(48b)"⟩
    language := "stan1293"
    primaryText := "What happened to the rope is John hit at it."
    judgment := .questionable }

def ex_81a : Datum :=
  { id := "beavers2010_81a"
    source := ⟨"beavers-2010", "(81a)"⟩
    language := "stan1293"
    primaryText := "John climbed the stairs."
    judgment := .acceptable }

def ex_81b : Datum :=
  { id := "beavers2010_81b"
    source := ⟨"beavers-2010", "(81b)"⟩
    language := "stan1293"
    primaryText := "John climbed up the stairs."
    judgment := .acceptable }

def ex_88a : Datum :=
  { id := "beavers2010_88a"
    source := ⟨"beavers-2010", "(88a)"⟩
    language := "stan1293"
    primaryText := "Kim mailed London a ball."
    judgment := .unacceptable
    readings := [("London as an agency (Scotland Yard reading)", .acceptable)] }

def ex_88b : Datum :=
  { id := "beavers2010_88b"
    source := ⟨"beavers-2010", "(88b)"⟩
    language := "stan1293"
    primaryText := "Kim mailed a ball to London."
    judgment := .acceptable }

def all : List Datum := [ex_9a, ex_9b, ex_10a, ex_10b, ex_10d, ex_11a, ex_11b, ex_11d, ex_18a, ex_18b, ex_20a, ex_20b, ex_21a, ex_21b, ex_22a, ex_22b, ex_24a, ex_24b, ex_25a, ex_25b, ex_29, ex_30, ex_43a, ex_43b, ex_43c, ex_43d, ex_45a, ex_45b, ex_45c, ex_45d, ex_47a_hit, ex_47a_hitat, ex_48a, ex_48b, ex_81a, ex_81b, ex_88a, ex_88b]

end Beavers2010.Examples
