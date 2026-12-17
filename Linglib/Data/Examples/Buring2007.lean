module

public import Linglib.Data.Examples.Schema

/-!
# `Buring2007` — typed example data

Auto-generated from `Linglib/Data/Examples/Buring2007.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Buring2007.Examples`.
-/

@[expose] public section

namespace Buring2007.Examples

def ex_1a : Datum :=
  { id := "buring2007_1a"
    source := ⟨"buring-2007", "(1a)"⟩
    language := "stan1293"
    primaryText := "John is shorter than Mary is tall."
    judgment := .nearlyUngrammatical }

def ex_1b : Datum :=
  { id := "buring2007_1b"
    source := ⟨"buring-2007", "(1b)"⟩
    language := "stan1293"
    primaryText := "Mary is taller than John is short."
    judgment := .ungrammatical }

def ex_2a : Datum :=
  { id := "buring2007_2a"
    source := ⟨"buring-2007", "(2a)"⟩
    language := "stan1293"
    primaryText := "Unfortunately, the ladder was shorter than the house was high."
    judgment := .acceptable }

def ex_2b : Datum :=
  { id := "buring2007_2b"
    source := ⟨"buring-2007", "(2b)"⟩
    language := "stan1293"
    primaryText := "My yacht is shorter than yours is wide."
    judgment := .acceptable }

def ex_2c : Datum :=
  { id := "buring2007_2c"
    source := ⟨"buring-2007", "(2c)"⟩
    language := "stan1293"
    primaryText := "Your dinghy should be shorter than your boat is wide."
    judgment := .acceptable }

def ex_3 : Datum :=
  { id := "buring2007_3"
    source := ⟨"buring-2007", "(3)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "Funiculus narrowing medially, segments 3–5 narrower than long."
    judgment := .acceptable }

def ex_4 : Datum :=
  { id := "buring2007_4"
    source := ⟨"buring-2007", "(4)"⟩
    language := "stan1293"
    primaryText := "Unfortunately, the hose is shorter than the ladder is long."
    judgment := .nearlyUngrammatical }

def ex_5 : Datum :=
  { id := "buring2007_5"
    source := ⟨"buring-2007", "(5)"⟩
    language := "stan1293"
    primaryText := "Unfortunately, the house is higher than the ladder is short."
    judgment := .ungrammatical }

def ex_10 : Datum :=
  { id := "buring2007_10"
    source := ⟨"buring-2007", "(10)"⟩
    language := "stan1293"
    primaryText := "Unfortunately, the ladder was shorter than the house was."
    judgment := .questionable }

def ex_26 : Datum :=
  { id := "buring2007_26"
    source := ⟨"buring-2007", "(26)"⟩
    language := "stan1293"
    primaryText := "You rope is more than mine is long."
    judgment := .ungrammatical }

def ex_29 : Datum :=
  { id := "buring2007_29"
    source := ⟨"buring-2007", "(29)"⟩
    language := "stan1293"
    primaryText := "Unfortunately, the existing drawbridge is shorter than the new moat has to be wide."
    context := "A regulation requires the moat to be at least 30 feet wide; the existing drawbridge is 15 feet long."
    judgment := .acceptable
    readings := [("the minimum required width of the moat is more than the length of the drawbridge", .acceptable), ("the maximum allowed width of the moat is more than the length of the drawbridge", .ungrammatical)] }

def ex_34 : Datum :=
  { id := "buring2007_34"
    source := ⟨"buring-2007", "(34)"⟩
    language := "stan1293"
    primaryText := "The new drawbridge is less wide than the coaches have to be."
    judgment := .acceptable
    readings := [("the coaches have to be wider than the drawbridge is", .acceptable)] }

def ex_35 : Datum :=
  { id := "buring2007_35"
    source := ⟨"buring-2007", "(35)"⟩
    language := "stan1293"
    primaryText := "The new drawbridge is narrower than the coaches have to be."
    judgment := .acceptable
    readings := [("the coaches can be wider than the drawbridge is", .acceptable)] }

def ex_38 : Datum :=
  { id := "buring2007_38"
    source := ⟨"buring-2007", "(38)"⟩
    language := "stan1293"
    primaryText := "The moat around our new castle is narrower than drawbridges are allowed to be long around here."
    context := "The speaker feared that local codes allow no drawbridge long enough to span the moat."
    judgment := .acceptable
    readings := [("the width of the moat is less than the maximum permitted length of drawbridges", .acceptable), ("the width of the moat is less than the minimum permitted length of drawbridges", .ungrammatical)] }

def all : List Datum := [ex_1a, ex_1b, ex_2a, ex_2b, ex_2c, ex_3, ex_4, ex_5, ex_10, ex_26, ex_29, ex_34, ex_35, ex_38]

end Buring2007.Examples
