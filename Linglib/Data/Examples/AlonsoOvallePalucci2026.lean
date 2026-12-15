module

public import Linglib.Data.Examples.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `AlonsoOvallePalucci2026` — typed example data

Auto-generated from `Linglib/Data/Examples/AlonsoOvallePalucci2026.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace AlonsoOvallePalucci2026.Examples`.
-/

@[expose] public section

namespace AlonsoOvallePalucci2026.Examples

def ex_16b : Datum :=
  { id := "alonsoovallepalucci2026_16b"
    source := ⟨"alonso-ovalle-palucci-2026", "(16b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "The rumor had John quit the company."
    glossedTokens := []
    context := "There is a rumor circulating that the CEO embezzled millions of dollars from the company. Suppose the rumor is pure fabrication. John, a worker at the company, doesn’t care whether the CEO embezzled money at all. However, in his view, having any sort of negative rumor associated with the company threatened its reputation. As a result, John left the company."
    judgment := .acceptable
    verdict := some true
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex_17b : Datum :=
  { id := "alonsoovallepalucci2026_17b"
    source := ⟨"alonso-ovalle-palucci-2026", "(17b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary had a famous hockey player sign her hat."
    glossedTokens := []
    context := "Mary is a huge hockey fan. When she was out with her friends, she thought that she spotted a group of famous hockey players having dinner—but she was mistaken, they were not hockey players at all, but members of the local accountants association. Mary asked if any of them would be willing to sign her hat. One of the accountants was confused but agreed."
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex_17c : Datum :=
  { id := "alonsoovallepalucci2026_17c"
    source := ⟨"alonso-ovalle-palucci-2026", "(17c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Mary wanted a famous hockey player to sign her hat."
    glossedTokens := []
    context := "Mary is a huge hockey fan. When she was out with her friends, she thought that she spotted a group of famous hockey players having dinner—but she was mistaken, they were not hockey players at all, but members of the local accountants association. Mary asked if any of them would be willing to sign her hat. One of the accountants was confused but agreed."
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex_31b : Datum :=
  { id := "alonsoovallepalucci2026_31b"
    source := ⟨"alonso-ovalle-palucci-2026", "(31b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Rather than the usual chef, Mary had a butler make her dinner."
    glossedTokens := []
    context := "Mary is rich and has many butlers at home, in addition to her personal chef. Today, the chef was busy and Mary didn’t have the patience to wait for her chef to cook. Instead, she decided that one of her butlers would make her dinner. There is no specific butler whose cooking Mary wanted."
    judgment := .acceptable
    contrasts := []
    readings := [("non-specific", .acceptable), ("specific", .unacceptable)]
    paperFeatures := [] }

def all : List Datum := [ex_16b, ex_17b, ex_17c, ex_31b]

/-- The readings of the indefinite. -/
inductive Reading where
  /-- non-specific: The indefinite below the modal. -/
  | nonspecific
  /-- specific: The indefinite above the modal. -/
  | specific
  deriving DecidableEq, Repr, Fintype

/-- The name the rows give the reading. -/
def Reading.label : Reading → String
  | .nonspecific => "non-specific"
  | .specific => "specific"

/-- The judgment a row records for the reading, if it records one. -/
def reading (e : Datum) (r : Reading) : Option Judgment :=
  e.readings.lookup r.label

end AlonsoOvallePalucci2026.Examples
