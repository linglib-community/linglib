module

public import Linglib.Data.Examples.Schema

/-!
# `Heim1999` — typed example data

Auto-generated from `Linglib/Data/Examples/Heim1999.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Heim1999.Examples`.
-/

@[expose] public section

namespace Heim1999.Examples

def ex_18 : Datum :=
  { id := "heim1999_18"
    source := ⟨"heim-1999", "(18)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John wants to climb the highest mountain."
    glossedTokens := []
    context := "The speaker has asked Mary, John and Bill how high a mountain each wants to climb. Mary wants to climb a mountain that is 4,000 m high, John one that is 6,000 m high and Bill one that is 1,000 m high, none of them with a particular mountain in mind."
    judgment := .acceptable
    verdict := some true
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex_32 : Datum :=
  { id := "heim1999_32"
    source := ⟨"heim-1999", "(32)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John didn't climb the highest mountain: Bill climbed one just as tall, in fact the same one."
    glossedTokens := []
    context := ""
    judgment := .variable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex_33 : Datum :=
  { id := "heim1999_33"
    source := ⟨"heim-1999", "(33)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John isn't the tallest man: Bill is equally tall."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def all : List Datum := [ex_18, ex_32, ex_33]

end Heim1999.Examples
