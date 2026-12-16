module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Inference

/-!
# `Gajewski2010` — typed example data

Auto-generated from `Linglib/Data/Examples/Gajewski2010.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Gajewski2010.Examples`.
-/

@[expose] public section

namespace Gajewski2010.Examples

def ex1 : Datum :=
  { id := "gajewski2010_ex1"
    source := ⟨"gajewski-2010", "(1)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Most people with any brains have already left town."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex8 : Datum :=
  { id := "gajewski2010_ex8"
    source := ⟨"gajewski-2010", "(8)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "You are the best mother I have."
    glossedTokens := []
    context := ""
    judgment := .unacceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex11b : Datum :=
  { id := "gajewski2010_ex11b"
    source := ⟨"gajewski-2010", "(11b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Art is the tallest biologist who has any publications in Crustacea."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex27a : Datum :=
  { id := "gajewski2010_ex27a"
    source := ⟨"gajewski-2010", "(27a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Sue ever owns the most books."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex27b : Datum :=
  { id := "gajewski2010_ex27b"
    source := ⟨"gajewski-2010", "(27b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Sue owns the most books that have ever been banned for profanity."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex35 : Datum :=
  { id := "gajewski2010_ex35"
    source := ⟨"gajewski-2010", "(35)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "The student I have ever seen is tall."
    glossedTokens := []
    context := ""
    judgment := .ungrammatical
    contrasts := []
    readings := []
    paperFeatures := [] }

def ex36 : Datum :=
  { id := "gajewski2010_ex36"
    source := ⟨"gajewski-2010", "(36)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Of all the Canadians I know, Bill owns the longest yacht."
    glossedTokens := []
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [] }

def all : List Datum := [ex1, ex8, ex11b, ex27a, ex27b, ex35, ex36]

def inf2 : InferenceJudgment :=
  { id := "gajewski2010_inf2"
    source := ⟨"gajewski-2010", "(2)"⟩
    language := "stan1293"
    premises := ["Most students are diligent."]
    hypothesis := "Most semantics students are diligent."
    label := .nonEntailment }

def inf13 : InferenceJudgment :=
  { id := "gajewski2010_inf13"
    source := ⟨"gajewski-2010", "(13)"⟩
    language := "stan1293"
    premises := ["Erin is the quickest athlete."]
    hypothesis := "Erin is the quickest volleyball player."
    label := .nonEntailment }

def inf14 : InferenceJudgment :=
  { id := "gajewski2010_inf14"
    source := ⟨"gajewski-2010", "(14)"⟩
    language := "stan1293"
    premises := ["Erin is the quickest athlete.", "Erin is a volleyball player.", "There is another volleyball player."]
    hypothesis := "Erin is the quickest volleyball player."
    label := .entailment }

def inf33 : InferenceJudgment :=
  { id := "gajewski2010_inf33"
    source := ⟨"gajewski-2010", "(33)"⟩
    language := "stan1293"
    premises := ["The student is tall.", "There is exactly one semantics student."]
    hypothesis := "The semantics student is tall."
    label := .entailment }

def inf34 : InferenceJudgment :=
  { id := "gajewski2010_inf34"
    source := ⟨"gajewski-2010", "(34)"⟩
    language := "stan1293"
    premises := ["The semantics student is tall.", "There is exactly one student."]
    hypothesis := "The student is tall."
    label := .entailment }

def inf39 : InferenceJudgment :=
  { id := "gajewski2010_inf39"
    source := ⟨"gajewski-2010", "(39)"⟩
    language := "stan1293"
    premises := ["Bill is the tallest semantics student."]
    hypothesis := "Bill is the tallest student."
    label := .nonEntailment }

/-- The inference judgments of the paper. -/
def inferences : List InferenceJudgment := [inf2, inf13, inf14, inf33, inf34, inf39]

end Gajewski2010.Examples
