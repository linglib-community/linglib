module

public import Linglib.Data.Examples.Schema

/-!
# `Hofmann2025` — typed example data

Auto-generated from `Linglib/Data/Examples/Hofmann2025.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Hofmann2025.Examples`.
-/

@[expose] public section

namespace Hofmann2025.Examples

def ex1a : Datum :=
  { id := "hofmann2025_ex1a"
    source := ⟨"hofmann-2025", "(1a)"⟩
    language := "stan1293"
    primaryText := "Mary owns a car. It is red."
    judgment := .acceptable }

def ex1b : Datum :=
  { id := "hofmann2025_ex1b"
    source := ⟨"hofmann-2025", "(1b)"⟩
    language := "stan1293"
    primaryText := "Mary doesn't own a car. It is red."
    judgment := .unacceptable }

def ex2a : Datum :=
  { id := "hofmann2025_ex2a"
    source := ⟨"krahmer-muskens-1995", "(5)"⟩
    language := "stan1293"
    primaryText := "It's not true that John didn't bring an umbrella. It was purple and stood in the hallway."
    judgment := .acceptable }

def ex2b : Datum :=
  { id := "hofmann2025_ex2b"
    source := ⟨"roberts-1989", "(12)"⟩
    language := "stan1293"
    primaryText := "Either there isn't a bathroom in this house or it's in a funny place."
    judgment := .acceptable }

def ex2c : Datum :=
  { id := "hofmann2025_ex2c"
    source := ⟨"hofmann-2025", "(2c)"⟩
    language := "stan1293"
    primaryText := "A: There isn't a bathroom in this house. B: (What are you talking about?) It is just in a weird place."
    judgment := .acceptable }

def ex2d : Datum :=
  { id := "hofmann2025_ex2d"
    source := ⟨"frank-1996", "(8a)"⟩
    language := "stan1293"
    primaryText := "Fred didn't buy a microwave oven. He wouldn't know what to do with it."
    judgment := .acceptable }

def ex5a : Datum :=
  { id := "hofmann2025_ex5a"
    source := ⟨"hofmann-2025", "(5a)"⟩
    language := "stan1293"
    primaryText := "Bill didn't realize that he had a dime. It was in his pocket."
    judgment := .acceptable }

def ex5b : Datum :=
  { id := "hofmann2025_ex5b"
    source := ⟨"hofmann-2025", "(5b)"⟩
    language := "stan1293"
    primaryText := "John forgot not to bring an umbrella, but we had no room for it."
    judgment := .acceptable }

def ex6a : Datum :=
  { id := "hofmann2025_ex6a"
    source := ⟨"hofmann-2025", "(6a)"⟩
    language := "stan1293"
    primaryText := "Mary doesn't own a car. It is parked outside."
    judgment := .unacceptable }

def ex6b : Datum :=
  { id := "hofmann2025_ex6b"
    source := ⟨"hofmann-2025", "(6b)"⟩
    language := "stan1293"
    primaryText := "Mary doesn't own a car. It would be parked outside."
    judgment := .acceptable }

def ex6c : Datum :=
  { id := "hofmann2025_ex6c"
    source := ⟨"hofmann-2025", "(6c)"⟩
    language := "stan1293"
    primaryText := "Mary doesn't own a car, even though Cole said that it's red."
    judgment := .acceptable }

def ex8a : Datum :=
  { id := "hofmann2025_ex8a"
    source := ⟨"roberts-1989", "(11)"⟩
    language := "stan1293"
    primaryText := "A wolf might walk in. It is gray."
    judgment := .unacceptable }

def ex8b : Datum :=
  { id := "hofmann2025_ex8b"
    source := ⟨"roberts-1989", "(11)"⟩
    language := "stan1293"
    primaryText := "A wolf might walk in. It would eat you first."
    judgment := .acceptable }

def ex9 : Datum :=
  { id := "hofmann2025_ex9"
    source := ⟨"hofmann-2025", "(9)"⟩
    language := "stan1293"
    primaryText := "It's not true that there isn't a bathroom in this house. It's upstairs."
    judgment := .acceptable }

def ex10 : Datum :=
  { id := "hofmann2025_ex10"
    source := ⟨"hofmann-2025", "(10)"⟩
    language := "stan1293"
    primaryText := "Either there isn't a bathroom in this house or it's in a weird place."
    judgment := .acceptable }

def ex11 : Datum :=
  { id := "hofmann2025_ex11"
    source := ⟨"hofmann-2025", "(11)"⟩
    language := "stan1293"
    primaryText := "There isn't a bathroom in this house. It would be easier to find."
    judgment := .acceptable }

def ex12 : Datum :=
  { id := "hofmann2025_ex12"
    source := ⟨"hofmann-2025", "(12)"⟩
    language := "stan1293"
    primaryText := "A: There isn't a bathroom in this house. B: (What are you talking about?) It's upstairs."
    judgment := .acceptable }

def ex13a : Datum :=
  { id := "hofmann2025_ex13a"
    source := ⟨"hofmann-2025", "(13a)"⟩
    language := "stan1293"
    primaryText := "S: Mary doesn't own a car, even though Cole said that it's red."
    judgment := .acceptable }

def ex13b : Datum :=
  { id := "hofmann2025_ex13b"
    source := ⟨"hofmann-2025", "(13b)"⟩
    language := "stan1293"
    primaryText := "S: Mary doesn't own a car, even though Cole knows that it's red."
    judgment := .unacceptable }

def ex15 : Datum :=
  { id := "hofmann2025_ex15"
    source := ⟨"hofmann-2025", "(15)"⟩
    language := "stan1293"
    primaryText := "John doesn't have a car, so he doesn't have to wash it."
    judgment := .acceptable }

def ex18ac : Datum :=
  { id := "hofmann2025_ex18ac"
    source := ⟨"hofmann-2025", "(18a), (18c)"⟩
    language := "stan1293"
    primaryText := "There is a bathroom here. It is upstairs."
    judgment := .acceptable }

def ex18bc : Datum :=
  { id := "hofmann2025_ex18bc"
    source := ⟨"hofmann-2025", "(18b), (18c)"⟩
    language := "stan1293"
    primaryText := "There isn't a bathroom here. It is upstairs."
    judgment := .unacceptable }

def ex26 : Datum :=
  { id := "hofmann2025_ex26"
    source := ⟨"hofmann-2025", "(26)"⟩
    language := "stan1293"
    primaryText := "There isn't a bathroom. It is upstairs."
    judgment := .unacceptable }

def ex42a : Datum :=
  { id := "hofmann2025_ex42a"
    source := ⟨"hofmann-2025", "(42a)"⟩
    language := "stan1293"
    primaryText := "It's not the case that there isn't a bathroom. It is upstairs."
    judgment := .acceptable }

def ex42b : Datum :=
  { id := "hofmann2025_ex42b"
    source := ⟨"hofmann-2025", "(42b)"⟩
    language := "stan1293"
    primaryText := "Either there isn't a bathroom, or it is upstairs."
    judgment := .acceptable }

def ex42c : Datum :=
  { id := "hofmann2025_ex42c"
    source := ⟨"hofmann-2025", "(42c)"⟩
    language := "stan1293"
    primaryText := "A: There isn't a bathroom. B: It is upstairs."
    judgment := .acceptable }

def ex42d : Datum :=
  { id := "hofmann2025_ex42d"
    source := ⟨"hofmann-2025", "(42d)"⟩
    language := "stan1293"
    primaryText := "There isn't a bathroom. It would be upstairs."
    judgment := .acceptable }

def ex45 : Datum :=
  { id := "hofmann2025_ex45"
    source := ⟨"hofmann-2025", "(45)"⟩
    language := "stan1293"
    primaryText := "Either there is a bathroom in this house, or it's upstairs."
    judgment := .unacceptable }

def ex49 : Datum :=
  { id := "hofmann2025_ex49"
    source := ⟨"hofmann-2025", "(49)"⟩
    language := "stan1293"
    primaryText := "There isn't a bathroom in this house, but Sue still hopes/believes it's upstairs."
    judgment := .acceptable }

def ex51 : Datum :=
  { id := "hofmann2025_ex51"
    source := ⟨"hofmann-2025", "(51)"⟩
    language := "stan1293"
    primaryText := "There isn't a bathroom. Sue believes it's upstairs."
    judgment := .acceptable }

def all : List Datum := [ex1a, ex1b, ex2a, ex2b, ex2c, ex2d, ex5a, ex5b, ex6a, ex6b, ex6c, ex8a, ex8b, ex9, ex10, ex11, ex12, ex13a, ex13b, ex15, ex18ac, ex18bc, ex26, ex42a, ex42b, ex42c, ex42d, ex45, ex49, ex51]

end Hofmann2025.Examples
