module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Dayal2016` — typed example data

Auto-generated from `Linglib/Data/Examples/Dayal2016.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Dayal2016.Examples`.
-/

@[expose] public section

namespace Dayal2016.Examples

def ex33a : Datum :=
  { id := "dayal2016_ex33a"
    source := ⟨"dayal-2016", "(33a)"⟩
    language := "stan1293"
    primaryText := "Where did you go? What did you buy?"
    judgment := .acceptable
    paperFeatures := [("section", "2.2.2"), ("construction", "sequence")] }

def ex33b : Datum :=
  { id := "dayal2016_ex33b"
    source := ⟨"dayal-2016", "(33b)"⟩
    language := "stan1293"
    primaryText := "What do you think? What should we buy?"
    judgment := .acceptable
    paperFeatures := [("section", "2.2.2"), ("construction", "scopeMarking")] }

def ex33c : Datum :=
  { id := "dayal2016_ex33c"
    source := ⟨"dayal-2016", "(33c)"⟩
    language := "stan1293"
    primaryText := "What do you think we should buy?"
    judgment := .acceptable
    paperFeatures := [("section", "2.2.2"), ("construction", "extraction")] }

def ex34a : Datum :=
  { id := "dayal2016_ex34a"
    source := ⟨"dayal-2016", "(34a)"⟩
    language := "stan1293"
    primaryText := "What does John think? Where is Mary?"
    context := "Mary is in Paris; John thinks she is in London."
    judgment := .acceptable
    contrasts := [("John thinks Mary is in London.", .acceptable)]
    paperFeatures := [("section", "2.2.2"), ("construction", "scopeMarking")] }

def ex39a : Datum :=
  { id := "dayal2016_ex39a"
    source := ⟨"dayal-2016", "(39a)"⟩
    language := "stan1293"
    primaryText := "John is certain who was at the party."
    judgment := .acceptable
    paperFeatures := [("section", "2.2.3"), ("veridical", "false")] }

def ex39b : Datum :=
  { id := "dayal2016_ex39b"
    source := ⟨"dayal-2016", "(39b)"⟩
    language := "stan1293"
    primaryText := "John and Mary agree who was at the party."
    judgment := .acceptable
    paperFeatures := [("section", "2.2.3"), ("veridical", "false")] }

def ex41a_42a : Datum :=
  { id := "dayal2016_ex41a_42a"
    source := ⟨"dayal-2016", "(41a)/(42a)"⟩
    language := "stan1293"
    primaryText := "Which woman does John like? John likes Mary."
    context := "John likes exactly one woman, Mary."
    judgment := .acceptable
    paperFeatures := [("section", "2.3.1"), ("whNumber", "singular"), ("situation", "one")] }

def ex41a_42b : Datum :=
  { id := "dayal2016_ex41a_42b"
    source := ⟨"dayal-2016", "(41a)/(42b)"⟩
    language := "stan1293"
    primaryText := "Which woman does John like? John likes Mary and Sue."
    context := "John likes two women, Mary and Sue."
    judgment := .unacceptable
    paperFeatures := [("section", "2.3.1"), ("whNumber", "singular"), ("situation", "two")] }

def ex41b_42a : Datum :=
  { id := "dayal2016_ex41b_42a"
    source := ⟨"dayal-2016", "(41b)/(42a)"⟩
    language := "stan1293"
    primaryText := "Which women does John like? John likes Mary."
    context := "John likes exactly one woman, Mary."
    judgment := .unacceptable
    paperFeatures := [("section", "2.3.1"), ("whNumber", "plural"), ("situation", "one")] }

def ex41b_42b : Datum :=
  { id := "dayal2016_ex41b_42b"
    source := ⟨"dayal-2016", "(41b)/(42b)"⟩
    language := "stan1293"
    primaryText := "Which women does John like? John likes Mary and Sue."
    context := "John likes two women, Mary and Sue."
    judgment := .acceptable
    paperFeatures := [("section", "2.3.1"), ("whNumber", "plural"), ("situation", "two")] }

def ex41c_42a : Datum :=
  { id := "dayal2016_ex41c_42a"
    source := ⟨"dayal-2016", "(41c)/(42a)"⟩
    language := "stan1293"
    primaryText := "Who does John like? John likes Mary."
    context := "John likes exactly one woman, Mary."
    judgment := .acceptable
    paperFeatures := [("section", "2.3.1"), ("whNumber", "neutral"), ("situation", "one")] }

def ex41c_42b : Datum :=
  { id := "dayal2016_ex41c_42b"
    source := ⟨"dayal-2016", "(41c)/(42b)"⟩
    language := "stan1293"
    primaryText := "Who does John like? John likes Mary and Sue."
    context := "John likes two women, Mary and Sue."
    judgment := .acceptable
    paperFeatures := [("section", "2.3.1"), ("whNumber", "neutral"), ("situation", "two")] }

def ex47a : Datum :=
  { id := "dayal2016_ex47a"
    source := ⟨"dayal-2016", "(47a)"⟩
    language := "stan1293"
    primaryText := "How tall is Marcus?"
    judgment := .acceptable
    paperFeatures := [("section", "2.3.2"), ("phenomenon", "negativeIsland")] }

def ex47b : Datum :=
  { id := "dayal2016_ex47b"
    source := ⟨"dayal-2016", "(47b)"⟩
    language := "stan1293"
    primaryText := "How tall isn't Marcus?"
    judgment := .ungrammatical
    paperFeatures := [("section", "2.3.2"), ("phenomenon", "negativeIsland")] }

def ex51a_singular : Datum :=
  { id := "dayal2016_ex51a_singular"
    source := ⟨"dayal-2016", "(51a)"⟩
    language := "stan1293"
    primaryText := "Does John like which woman?"
    context := "Two women in the domain, Mary and Sue."
    judgment := .nearlyUngrammatical
    paperFeatures := [("section", "2.3.3"), ("whNumber", "singular"), ("construction", "polarWh")] }

def ex51a_plural : Datum :=
  { id := "dayal2016_ex51a_plural"
    source := ⟨"dayal-2016", "(51a)"⟩
    language := "stan1293"
    primaryText := "Does John like which women?"
    context := "Two women in the domain, Mary and Sue."
    judgment := .nearlyUngrammatical
    paperFeatures := [("section", "2.3.3"), ("whNumber", "plural"), ("construction", "polarWh")] }

def ex53a : Datum :=
  { id := "dayal2016_ex53a"
    source := ⟨"beck-rullmann-1999", "(13)"⟩
    language := "stan1293"
    primaryText := "How many eggs are sufficient to bake this cake?"
    context := "Two eggs are sufficient."
    judgment := .acceptable
    contrasts := [("Two eggs are sufficient.", .acceptable)]
    paperFeatures := [("section", "2.3.3"), ("scale", "upward")] }

def ex53c : Datum :=
  { id := "dayal2016_ex53c"
    source := ⟨"dayal-2016", "(53c)"⟩
    language := "stan1293"
    primaryText := "How many people left?"
    context := "Three people left."
    judgment := .acceptable
    contrasts := [("Three people left.", .acceptable)]
    paperFeatures := [("section", "2.3.3"), ("scale", "downward")] }

def ex54a : Datum :=
  { id := "dayal2016_ex54a"
    source := ⟨"beck-rullmann-1999", "(89)"⟩
    language := "stan1293"
    primaryText := "John knew only one answer to the question which Dutch Olympic athletes won a medal."
    judgment := .acceptable
    paperFeatures := [("section", "2.3.3"), ("whNumber", "plural"), ("construction", "answerNoun")] }

def ex54b : Datum :=
  { id := "dayal2016_ex54b"
    source := ⟨"dayal-2016", "(54b)"⟩
    language := "stan1293"
    primaryText := "John knew only one answer to the question which Dutch Olympic athlete won a medal."
    judgment := .unacceptable
    paperFeatures := [("section", "2.3.3"), ("whNumber", "singular"), ("construction", "answerNoun")] }

def ex55a : Datum :=
  { id := "dayal2016_ex55a"
    source := ⟨"dayal-2016", "(55a)"⟩
    language := "stan1293"
    primaryText := "Who does every man love?"
    judgment := .acceptable
    contrasts := [("Bill loves Mary and John loves Sue.", .acceptable)]
    readings := [("pair-list", .acceptable)]
    paperFeatures := [("section", "2.3.3"), ("phenomenon", "pairList"), ("quantifier", "universal")] }

def ex55b : Datum :=
  { id := "dayal2016_ex55b"
    source := ⟨"dayal-2016", "(55b)"⟩
    language := "stan1293"
    primaryText := "Who do these men love?"
    judgment := .acceptable
    contrasts := [("Bill loves Mary and John loves Sue.", .acceptable)]
    readings := [("pair-list", .acceptable)]
    paperFeatures := [("section", "2.3.3"), ("phenomenon", "pairList"), ("quantifier", "definitePlural")] }

def ex56a : Datum :=
  { id := "dayal2016_ex56a"
    source := ⟨"dayal-2016", "(56a)"⟩
    language := "stan1293"
    primaryText := "Who knows where Mary bought which book?"
    judgment := .acceptable
    contrasts := [("Bill knows where Mary bought Emma and John knows where she bought Persuasion.", .acceptable)]
    readings := [("pair-list", .acceptable)]
    paperFeatures := [("section", "2.3.3"), ("phenomenon", "pairList"), ("embedded", "whInSitu")] }

def ex56b : Datum :=
  { id := "dayal2016_ex56b"
    source := ⟨"dayal-2016", "(56b)"⟩
    language := "stan1293"
    primaryText := "Who knows where Mary bought these books?"
    judgment := .acceptable
    contrasts := [("Bill knows where Mary bought Emma and John knows where she bought Persuasion.", .acceptable)]
    readings := [("pair-list", .acceptable)]
    paperFeatures := [("section", "2.3.3"), ("phenomenon", "pairList"), ("embedded", "definitePlural")] }

def ex57a : Datum :=
  { id := "dayal2016_ex57a"
    source := ⟨"dayal-2016", "(57a)"⟩
    language := "stan1293"
    primaryText := "Speaker A: Who left the party? Speaker B: No one."
    context := "No one left the party."
    judgment := .acceptable
    paperFeatures := [("section", "2.3.4"), ("existence", "denied"), ("speaker", "other"), ("cleft", "false")] }

def ex57b : Datum :=
  { id := "dayal2016_ex57b"
    source := ⟨"karttunen-peters-1976", "p. 355"⟩
    language := "stan1293"
    primaryText := "I'm not sure whether Mary likes any student. Which student does she like?"
    judgment := .unacceptable
    paperFeatures := [("section", "2.3.4"), ("existence", "doubted"), ("speaker", "same"), ("cleft", "false")] }

def ex58a : Datum :=
  { id := "dayal2016_ex58a"
    source := ⟨"dayal-2016", "(58a)"⟩
    language := "stan1293"
    primaryText := "I'm not sure if anyone left the party but I'd like to know who, if anyone, did."
    judgment := .acceptable
    paperFeatures := [("section", "2.3.4"), ("existence", "suspended"), ("speaker", "same"), ("cleft", "false")] }

def ex58b : Datum :=
  { id := "dayal2016_ex58b"
    source := ⟨"dayal-2016", "(58b)"⟩
    language := "stan1293"
    primaryText := "Who, if anyone, does Mary like?"
    judgment := .acceptable
    paperFeatures := [("section", "2.3.4"), ("existence", "suspended"), ("speaker", "same"), ("cleft", "false")] }

def ex59a : Datum :=
  { id := "dayal2016_ex59a"
    source := ⟨"dayal-2016", "(59a)"⟩
    language := "stan1293"
    primaryText := "Who was it that left the party? No one."
    context := "No one left the party."
    judgment := .unacceptable
    paperFeatures := [("section", "2.3.4"), ("existence", "denied"), ("speaker", "other"), ("cleft", "true")] }

def ex59b : Datum :=
  { id := "dayal2016_ex59b"
    source := ⟨"dayal-2016", "(59b)"⟩
    language := "stan1293"
    primaryText := "Who, if anyone, was it that left the party."
    judgment := .ungrammatical
    paperFeatures := [("section", "2.3.4"), ("existence", "suspended"), ("speaker", "same"), ("cleft", "true")] }

def ex61a : Datum :=
  { id := "dayal2016_ex61a"
    source := ⟨"dayal-2016", "(61a)"⟩
    language := "stan1293"
    primaryText := "John knows who left the party. No one left the party. John knows that no one left the party."
    judgment := .acceptable
    paperFeatures := [("section", "2.3.4"), ("phenomenon", "strongExhaustiveness")] }

def ex61b : Datum :=
  { id := "dayal2016_ex61b"
    source := ⟨"dayal-2016", "(61b)"⟩
    language := "stan1293"
    primaryText := "No one left so John knows who did."
    judgment := .unacceptable
    paperFeatures := [("section", "2.3.4"), ("existence", "denied"), ("speaker", "same"), ("cleft", "false")] }

def ex65a_one : Datum :=
  { id := "dayal2016_ex65a_one"
    source := ⟨"dayal-2016", "(65a)"⟩
    language := "stan1293"
    primaryText := "Which woman did Bill see?"
    context := "Bill saw Alice but not Betty or Cal."
    judgment := .acceptable
    contrasts := [("Bill saw Alice.", .acceptable), ("Bill saw only Alice.", .acceptable)]
    paperFeatures := [("section", "2.4"), ("whNumber", "singular"), ("situation", "one")] }

def ex65a_two : Datum :=
  { id := "dayal2016_ex65a_two"
    source := ⟨"dayal-2016", "(65a)"⟩
    language := "stan1293"
    primaryText := "Which woman did Bill see?"
    context := "Bill saw Alice and Betty but not Cal."
    judgment := .unacceptable
    paperFeatures := [("section", "2.4"), ("whNumber", "singular"), ("situation", "two")] }

def ex65a_none : Datum :=
  { id := "dayal2016_ex65a_none"
    source := ⟨"dayal-2016", "(65a)"⟩
    language := "stan1293"
    primaryText := "Which woman did Bill see?"
    context := "Bill saw no one."
    judgment := .unacceptable
    paperFeatures := [("section", "2.4"), ("whNumber", "singular"), ("situation", "none")] }

def ex66a_two : Datum :=
  { id := "dayal2016_ex66a_two"
    source := ⟨"dayal-2016", "(66a)"⟩
    language := "stan1293"
    primaryText := "Which women did Bill see?"
    context := "Bill saw Alice and Betty but not Cal."
    judgment := .acceptable
    contrasts := [("Bill saw Alice and Betty.", .acceptable), ("Bill saw only Alice and Betty.", .acceptable)]
    paperFeatures := [("section", "2.4"), ("whNumber", "plural"), ("situation", "two")] }

def ex66a_one : Datum :=
  { id := "dayal2016_ex66a_one"
    source := ⟨"dayal-2016", "(66a)"⟩
    language := "stan1293"
    primaryText := "Which women did Bill see?"
    context := "Bill saw Alice but not Betty or Cal."
    judgment := .unacceptable
    paperFeatures := [("section", "2.4"), ("whNumber", "plural"), ("situation", "one")] }

def ex66a_none : Datum :=
  { id := "dayal2016_ex66a_none"
    source := ⟨"dayal-2016", "(66a)"⟩
    language := "stan1293"
    primaryText := "Which women did Bill see?"
    context := "Bill saw no one."
    judgment := .unacceptable
    paperFeatures := [("section", "2.4"), ("whNumber", "plural"), ("situation", "none")] }

def all : List Datum := [ex33a, ex33b, ex33c, ex34a, ex39a, ex39b, ex41a_42a, ex41a_42b, ex41b_42a, ex41b_42b, ex41c_42a, ex41c_42b, ex47a, ex47b, ex51a_singular, ex51a_plural, ex53a, ex53c, ex54a, ex54b, ex55a, ex55b, ex56a, ex56b, ex57a, ex57b, ex58a, ex58b, ex59a, ex59b, ex61a, ex61b, ex65a_one, ex65a_two, ex65a_none, ex66a_two, ex66a_one, ex66a_none]

/-- The number of the interrogative phrase. -/
inductive WhNumber where
  /-- singular: singular -/
  | singular
  /-- plural: plural -/
  | plural
  /-- neutral: unmarked for number -/
  | neutral
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `whNumber`. -/
def whNumber (e : Datum) : Option WhNumber :=
  e.parse? "whNumber" [("singular", .singular), ("plural", .plural), ("neutral", .neutral)]

end Dayal2016.Examples
