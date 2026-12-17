module

public import Linglib.Data.Examples.Schema

/-!
# `Kratzer1981` — typed example data

Auto-generated from `Linglib/Data/Examples/Kratzer1981.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Kratzer1981.Examples`.
-/

@[expose] public section

namespace Kratzer1981.Examples

def first : Datum :=
  { id := "kratzer1981_first"
    source := ⟨"kratzer-1981", "p. 65"⟩
    language := "stan1293"
    primaryText := "Considering the relevant circumstances and what I want, it is necessary in w that I go to the pub regularly."
    context := "In w, all I want is to become mayor. In w, the relevant circumstances are such that I will become mayor only if I go to the pub regularly."
    judgment := .acceptable
    verdict := some true }

def one : Datum :=
  { id := "kratzer1981_one"
    source := ⟨"kratzer-1981", "p. 66, conclusion one"⟩
    language := "stan1293"
    primaryText := "Considering the relevant circumstances and what I want, it is necessary in w that I go to the pub regularly."
    context := "In w, all I want is two things, namely to become mayor and not to go to the pub regularly. In w the relevant circumstances are such that I will become mayor only if I go to the pub regularly."
    judgment := .acceptable
    verdict := some false }

def two : Datum :=
  { id := "kratzer1981_two"
    source := ⟨"kratzer-1981", "p. 66, conclusion two"⟩
    language := "stan1293"
    primaryText := "Considering the relevant circumstances and what I want, it is necessary in w that I don't go to the pub regularly."
    context := "In w, all I want is two things, namely to become mayor and not to go to the pub regularly. In w the relevant circumstances are such that I will become mayor only if I go to the pub regularly."
    judgment := .acceptable
    verdict := some false }

def three : Datum :=
  { id := "kratzer1981_three"
    source := ⟨"kratzer-1981", "p. 66, conclusion three"⟩
    language := "stan1293"
    primaryText := "Considering the relevant circumstances and what I want, it is possible in w that I don't go to the pub regularly and still will become mayor."
    context := "In w, all I want is two things, namely to become mayor and not to go to the pub regularly. In w the relevant circumstances are such that I will become mayor only if I go to the pub regularly."
    judgment := .acceptable
    verdict := some false }

def four : Datum :=
  { id := "kratzer1981_four"
    source := ⟨"kratzer-1981", "p. 66, conclusion four"⟩
    language := "stan1293"
    primaryText := "Considering the relevant circumstances and what I want, it is possible in w that I go to the pub regularly."
    context := "In w, all I want is two things, namely to become mayor and not to go to the pub regularly. In w the relevant circumstances are such that I will become mayor only if I go to the pub regularly."
    judgment := .acceptable
    verdict := some true }

def five : Datum :=
  { id := "kratzer1981_five"
    source := ⟨"kratzer-1981", "p. 66, conclusion five"⟩
    language := "stan1293"
    primaryText := "Considering the relevant circumstances and what I want, it is possible in w that I don't go to the pub regularly."
    context := "In w, all I want is two things, namely to become mayor and not to go to the pub regularly. In w the relevant circumstances are such that I will become mayor only if I go to the pub regularly."
    judgment := .acceptable
    verdict := some true }

def ex_75 : Datum :=
  { id := "kratzer1981_75"
    source := ⟨"kratzer-1981", "p. 70 (75)"⟩
    language := "stan1295"
    primaryText := "Jedem Menschen muß Gerechtigkeit widerfahren."
    context := "The modal base is empty and the ordering source is what is morally commanded."
    judgment := .acceptable
    verdict := some true }

def ex_76 : Datum :=
  { id := "kratzer1981_76"
    source := ⟨"kratzer-1981", "p. 70 (76)"⟩
    language := "stan1295"
    primaryText := "Wenn jemand ungerecht behandelt wurde, muß das Unrecht wieder gutgemacht werden."
    context := "The modal base is empty and the ordering source is what is morally commanded."
    judgment := .acceptable
    verdict := some true }

def ex_77 : Datum :=
  { id := "kratzer1981_77"
    source := ⟨"kratzer-1981", "p. 70 (77)"⟩
    language := "stan1295"
    primaryText := "Wenn jemand ungerecht behandelt wurde, muß er mundtot gemacht werden."
    context := "The modal base is empty and the ordering source is what is morally commanded."
    judgment := .acceptable
    verdict := some false }

def all : List Datum := [first, one, two, three, four, five, ex_75, ex_76, ex_77]

end Kratzer1981.Examples
