module

public import Linglib.Data.Examples.Schema

/-!
# `Hackl2009` — typed example data

Auto-generated from `Linglib/Data/Examples/Hackl2009.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Hackl2009.Examples`.
-/

@[expose] public section

namespace Hackl2009.Examples

def ex_43 : Datum :=
  { id := "hackl2009_43"
    source := ⟨"hackl-2009", "(43)"⟩
    language := "stan1293"
    primaryText := "John has climbed most of the two mountains in his county."
    judgment := .questionable }

def all : List Datum := [ex_43]

end Hackl2009.Examples
