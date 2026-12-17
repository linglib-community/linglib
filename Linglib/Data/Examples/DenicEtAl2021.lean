module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Inference
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `DenicEtAl2021` — typed example data

Auto-generated from `Linglib/Data/Examples/DenicEtAl2021.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace DenicEtAl2021.Examples`.
-/

@[expose] public section

namespace DenicEtAl2021.Examples

def ex_3 : Datum :=
  { id := "denicetal2021_3"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(3)"⟩
    language := "stan1293"
    primaryText := "This animal isn't a cat at all."
    judgment := .acceptable
    paperFeatures := [("environment", "negative"), ("pi", "npi")] }

def ex_4 : Datum :=
  { id := "denicetal2021_4"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(4)"⟩
    language := "stan1293"
    primaryText := "This animal is a cat at all."
    judgment := .ungrammatical
    paperFeatures := [("environment", "positive"), ("pi", "npi")] }

def ex_5 : Datum :=
  { id := "denicetal2021_5"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(5)"⟩
    language := "stan1293"
    primaryText := "I drank some coffee."
    judgment := .acceptable
    paperFeatures := [("environment", "positive"), ("pi", "ppi")] }

def ex_6 : Datum :=
  { id := "denicetal2021_6"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(6)"⟩
    language := "stan1293"
    primaryText := "I didn't drink some coffee."
    judgment := .acceptable
    readings := [("some narrow scope under negation", .unacceptable), ("some wide scope over negation", .acceptable)]
    paperFeatures := [("environment", "negative"), ("pi", "ppi")] }

def ex_8a : Datum :=
  { id := "denicetal2021_8a"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(8a)"⟩
    language := "stan1293"
    primaryText := "Exactly 12 aliens saw some birds."
    judgment := .acceptable
    paperFeatures := [("environment", "exactly12"), ("pi", "ppi")] }

def ex_8b : Datum :=
  { id := "denicetal2021_8b"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(8b)"⟩
    language := "stan1293"
    primaryText := "Exactly 12 aliens saw any birds."
    judgment := .acceptable
    paperFeatures := [("environment", "exactly12"), ("pi", "npi")] }

def ex_9 : Datum :=
  { id := "denicetal2021_9"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(9)"⟩
    language := "stan1293"
    primaryText := "Exactly 12 aliens saw some doves."
    judgment := .acceptable
    readings := [("some doves are such that exactly 12 aliens saw them", .acceptable)]
    paperFeatures := [("environment", "exactly12"), ("pi", "ppi")] }

def ex_13 : Datum :=
  { id := "denicetal2021_13"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(13)"⟩
    language := "stan1293"
    primaryText := "Pink aliens have scary teeth. → Pink aliens are the most terrifying."
    judgment := .acceptable
    paperFeatures := [("item", "training"), ("expected", "intermediate")] }

def ex_22a : Datum :=
  { id := "denicetal2021_22a"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(22a)"⟩
    language := "stan1293"
    primaryText := "Every alien who did not see some doves is hairy."
    judgment := .acceptable
    paperFeatures := [("environment", "everyNot"), ("pi", "ppi")] }

def ex_22b : Datum :=
  { id := "denicetal2021_22b"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(22b)"⟩
    language := "stan1293"
    primaryText := "Every alien who did not see any doves is hairy."
    judgment := .acceptable
    paperFeatures := [("environment", "everyNot"), ("pi", "npi")] }

def all : List Datum := [ex_3, ex_4, ex_5, ex_6, ex_8a, ex_8b, ex_9, ex_13, ex_22a, ex_22b]

/-- The environments of the polarity item or noun under test. -/
inductive Environment where
  /-- positive: a positive sentence with a definite or pronominal subject -/
  | positive
  /-- every: the scope of *every* -/
  | every
  /-- many: the scope of *many* -/
  | many
  /-- negative: a negated sentence -/
  | negative
  /-- no: the scope of *no* -/
  | no
  /-- few: the scope of *few* -/
  | few
  /-- exactly12: the scope of *exactly 12* -/
  | exactly12
  /-- only12: the scope of *only 12* -/
  | only12
  /-- everyNot: a negated relative clause on *every* -/
  | everyNot
  /-- noWithout: a *without*-phrase in the scope of *no* -/
  | noWithout
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `environment`. -/
def environment (e : Datum) : Option Environment :=
  e.parse? "environment" [("positive", .positive), ("every", .every), ("many", .many), ("negative", .negative),
    ("no", .no), ("few", .few), ("exactly12", .exactly12), ("only12", .only12),
    ("everyNot", .everyNot), ("noWithout", .noWithout)]

/-- The direction of a monotonicity inference. -/
inductive Direction where
  /-- subsetToSuperset: from the smaller set to the larger, an upward inference -/
  | subsetToSuperset
  /-- supersetToSubset: from the larger set to the smaller, a downward inference -/
  | supersetToSubset
  deriving DecidableEq, Repr, Fintype

/-- The polarity item of a sentence, or of the premise of an inference. -/
inductive PolarityItem where
  /-- noPI: no polarity item -/
  | noPI
  /-- ppi: the positive polarity item *some* -/
  | ppi
  /-- npi: a negative polarity item, *any* or *at all* -/
  | npi
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `pi`. -/
def pi (e : Datum) : Option PolarityItem :=
  e.parse? "pi" [("noPI", .noPI), ("ppi", .ppi), ("npi", .npi)]

/-- The examples of the paper, by name. -/
inductive Example where
  | ex_3
  | ex_4
  | ex_5
  | ex_6
  | ex_8a
  | ex_8b
  | ex_9
  | ex_13
  | ex_22a
  | ex_22b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_3, .ex_4, .ex_5, .ex_6, .ex_8a, .ex_8b, .ex_9, .ex_13, .ex_22a, .ex_22b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_3 => _root_.DenicEtAl2021.Examples.ex_3
  | .ex_4 => _root_.DenicEtAl2021.Examples.ex_4
  | .ex_5 => _root_.DenicEtAl2021.Examples.ex_5
  | .ex_6 => _root_.DenicEtAl2021.Examples.ex_6
  | .ex_8a => _root_.DenicEtAl2021.Examples.ex_8a
  | .ex_8b => _root_.DenicEtAl2021.Examples.ex_8b
  | .ex_9 => _root_.DenicEtAl2021.Examples.ex_9
  | .ex_13 => _root_.DenicEtAl2021.Examples.ex_13
  | .ex_22a => _root_.DenicEtAl2021.Examples.ex_22a
  | .ex_22b => _root_.DenicEtAl2021.Examples.ex_22b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.DenicEtAl2021.Examples.all := rfl

/-- The value the example records under `environment`. -/
def Example.environment : Example → Option Environment
  | .ex_3 => some .negative
  | .ex_4 => some .positive
  | .ex_5 => some .positive
  | .ex_6 => some .negative
  | .ex_8a => some .exactly12
  | .ex_8b => some .exactly12
  | .ex_9 => some .exactly12
  | .ex_13 => none
  | .ex_22a => some .everyNot
  | .ex_22b => some .everyNot

theorem Example.environment_datum :
    ∀ x : Example, _root_.DenicEtAl2021.Examples.environment x.datum = x.environment := by
  decide +kernel

/-- The value the example records under `pi`. -/
def Example.pi : Example → Option PolarityItem
  | .ex_3 => some .npi
  | .ex_4 => some .npi
  | .ex_5 => some .ppi
  | .ex_6 => some .ppi
  | .ex_8a => some .ppi
  | .ex_8b => some .npi
  | .ex_9 => some .ppi
  | .ex_13 => none
  | .ex_22a => some .ppi
  | .ex_22b => some .npi

theorem Example.pi_datum :
    ∀ x : Example, _root_.DenicEtAl2021.Examples.pi x.datum = x.pi := by
  decide +kernel

def ex_1 : InferenceJudgment :=
  { id := "denicetal2021_1"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(1)"⟩
    language := "stan1293"
    premises := ["This animal is a siamese cat."]
    hypothesis := "This animal is a cat."
    label := .entailment }

def ex_2 : InferenceJudgment :=
  { id := "denicetal2021_2"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(2)"⟩
    language := "stan1293"
    premises := ["This animal isn't a cat."]
    hypothesis := "This animal isn't a siamese cat."
    label := .entailment }

def ex_7ab : InferenceJudgment :=
  { id := "denicetal2021_7ab"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(7)"⟩
    language := "stan1293"
    premises := ["Exactly 12 aliens saw birds."]
    hypothesis := "Exactly 12 aliens saw doves."
    label := .nonEntailment }

def ex_7ba : InferenceJudgment :=
  { id := "denicetal2021_7ba"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(7)"⟩
    language := "stan1293"
    premises := ["Exactly 12 aliens saw doves."]
    hypothesis := "Exactly 12 aliens saw birds."
    label := .nonEntailment }

def ex_11 : InferenceJudgment :=
  { id := "denicetal2021_11"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(11)"⟩
    language := "stan1293"
    premises := ["Each alien received a high score in all human IQ tests."]
    hypothesis := "Aliens are very intelligent."
    label := .entailment }

def ex_12 : InferenceJudgment :=
  { id := "denicetal2021_12"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(12)"⟩
    language := "stan1293"
    premises := ["Few aliens visited Paris."]
    hypothesis := "All aliens visited the Eiffel Tower."
    label := .nonEntailment }

def ex_14_bare : InferenceJudgment :=
  { id := "denicetal2021_14_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(14)"⟩
    language := "stan1293"
    premises := ["The purple alien saw birds."]
    hypothesis := "The purple alien saw doves."
    label := .nonEntailment }

def ex_14_some : InferenceJudgment :=
  { id := "denicetal2021_14_some"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(14)"⟩
    language := "stan1293"
    premises := ["The purple alien saw some birds."]
    hypothesis := "The purple alien saw doves."
    label := .nonEntailment }

def ex_15_bare : InferenceJudgment :=
  { id := "denicetal2021_15_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(15)"⟩
    language := "stan1293"
    premises := ["Every alien saw birds."]
    hypothesis := "Every alien saw doves."
    label := .nonEntailment }

def ex_15_some : InferenceJudgment :=
  { id := "denicetal2021_15_some"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(15)"⟩
    language := "stan1293"
    premises := ["Every alien saw some birds."]
    hypothesis := "Every alien saw doves."
    label := .nonEntailment }

def ex_16_bare : InferenceJudgment :=
  { id := "denicetal2021_16_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(16)"⟩
    language := "stan1293"
    premises := ["Many aliens saw birds."]
    hypothesis := "Many aliens saw doves."
    label := .nonEntailment }

def ex_16_some : InferenceJudgment :=
  { id := "denicetal2021_16_some"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(16)"⟩
    language := "stan1293"
    premises := ["Many aliens saw some birds."]
    hypothesis := "Many aliens saw doves."
    label := .nonEntailment }

def ex_17_bare : InferenceJudgment :=
  { id := "denicetal2021_17_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(17)"⟩
    language := "stan1293"
    premises := ["The purple alien didn't see birds."]
    hypothesis := "The purple alien didn't see doves."
    label := .entailment }

def ex_17_any : InferenceJudgment :=
  { id := "denicetal2021_17_any"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(17)"⟩
    language := "stan1293"
    premises := ["The purple alien didn't see any birds."]
    hypothesis := "The purple alien didn't see doves."
    label := .entailment }

def ex_18_bare : InferenceJudgment :=
  { id := "denicetal2021_18_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(18)"⟩
    language := "stan1293"
    premises := ["No alien saw birds."]
    hypothesis := "No alien saw doves."
    label := .entailment }

def ex_18_any : InferenceJudgment :=
  { id := "denicetal2021_18_any"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(18)"⟩
    language := "stan1293"
    premises := ["No alien saw any birds."]
    hypothesis := "No alien saw doves."
    label := .entailment }

def ex_19_bare : InferenceJudgment :=
  { id := "denicetal2021_19_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(19)"⟩
    language := "stan1293"
    premises := ["Few aliens saw birds."]
    hypothesis := "Few aliens saw doves."
    label := .entailment }

def ex_19_any : InferenceJudgment :=
  { id := "denicetal2021_19_any"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(19)"⟩
    language := "stan1293"
    premises := ["Few aliens saw any birds."]
    hypothesis := "Few aliens saw doves."
    label := .entailment }

def ex_20_bare : InferenceJudgment :=
  { id := "denicetal2021_20_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(20)"⟩
    language := "stan1293"
    premises := ["Exactly 12 aliens saw birds."]
    hypothesis := "Exactly 12 aliens saw doves."
    label := .nonEntailment }

def ex_20_some : InferenceJudgment :=
  { id := "denicetal2021_20_some"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(20)"⟩
    language := "stan1293"
    premises := ["Exactly 12 aliens saw some birds."]
    hypothesis := "Exactly 12 aliens saw doves."
    label := .nonEntailment }

def ex_20_any : InferenceJudgment :=
  { id := "denicetal2021_20_any"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(20)"⟩
    language := "stan1293"
    premises := ["Exactly 12 aliens saw any birds."]
    hypothesis := "Exactly 12 aliens saw doves."
    label := .nonEntailment }

def ex_21_bare : InferenceJudgment :=
  { id := "denicetal2021_21_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(21)"⟩
    language := "stan1293"
    premises := ["Only 12 aliens saw birds."]
    hypothesis := "Only 12 aliens saw doves."
    label := .nonEntailment }

def ex_21_some : InferenceJudgment :=
  { id := "denicetal2021_21_some"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(21)"⟩
    language := "stan1293"
    premises := ["Only 12 aliens saw some birds."]
    hypothesis := "Only 12 aliens saw doves."
    label := .nonEntailment }

def ex_21_any : InferenceJudgment :=
  { id := "denicetal2021_21_any"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(21)"⟩
    language := "stan1293"
    premises := ["Only 12 aliens saw any birds."]
    hypothesis := "Only 12 aliens saw doves."
    label := .nonEntailment }

def ex_23_bare : InferenceJudgment :=
  { id := "denicetal2021_23_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(23)"⟩
    language := "stan1293"
    premises := ["Every alien who did not see doves is hairy."]
    hypothesis := "Every alien who did not see birds is hairy."
    label := .entailment }

def ex_23_some : InferenceJudgment :=
  { id := "denicetal2021_23_some"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(23)"⟩
    language := "stan1293"
    premises := ["Every alien who did not see some doves is hairy."]
    hypothesis := "Every alien who did not see birds is hairy."
    label := .entailment }

def ex_23_any : InferenceJudgment :=
  { id := "denicetal2021_23_any"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(23)"⟩
    language := "stan1293"
    premises := ["Every alien who did not see any doves is hairy."]
    hypothesis := "Every alien who did not see birds is hairy."
    label := .entailment }

def ex_24_bare : InferenceJudgment :=
  { id := "denicetal2021_24_bare"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(24)"⟩
    language := "stan1293"
    premises := ["No alien spent a year without seeing doves."]
    hypothesis := "No alien spent a year without seeing birds."
    label := .entailment }

def ex_24_some : InferenceJudgment :=
  { id := "denicetal2021_24_some"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(24)"⟩
    language := "stan1293"
    premises := ["No alien spent a year without seeing some doves."]
    hypothesis := "No alien spent a year without seeing birds."
    label := .entailment }

def ex_24_any : InferenceJudgment :=
  { id := "denicetal2021_24_any"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(24)"⟩
    language := "stan1293"
    premises := ["No alien spent a year without seeing any doves."]
    hypothesis := "No alien spent a year without seeing birds."
    label := .entailment }

def ex_25 : InferenceJudgment :=
  { id := "denicetal2021_25"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(25)"⟩
    language := "stan1293"
    premises := ["Exactly 12 aliens saw some doves."]
    hypothesis := "Exactly 12 aliens saw some birds."
    label := .nonEntailment }

def ex_26 : InferenceJudgment :=
  { id := "denicetal2021_26"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(26)"⟩
    language := "stan1293"
    premises := ["Every alien who did not see some doves is hairy."]
    hypothesis := "Every alien who did not see birds is hairy."
    label := .entailment }

def ex_28 : InferenceJudgment :=
  { id := "denicetal2021_28"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(28), (31)"⟩
    language := "stan1293"
    premises := ["No aliens saw birds."]
    hypothesis := "No aliens saw doves."
    label := .entailment }

def ex_29 : InferenceJudgment :=
  { id := "denicetal2021_29"
    source := ⟨"denic-homer-rothschild-chemla-2021", "(29), (31)"⟩
    language := "stan1293"
    premises := ["No aliens saw any birds."]
    hypothesis := "No aliens saw doves."
    label := .entailment }

/-- The inference judgments of the paper. -/
def inferences : List InferenceJudgment := [ex_1, ex_2, ex_7ab, ex_7ba, ex_11, ex_12, ex_14_bare, ex_14_some, ex_15_bare, ex_15_some, ex_16_bare, ex_16_some, ex_17_bare, ex_17_any, ex_18_bare, ex_18_any, ex_19_bare, ex_19_any, ex_20_bare, ex_20_some, ex_20_any, ex_21_bare, ex_21_some, ex_21_any, ex_23_bare, ex_23_some, ex_23_any, ex_24_bare, ex_24_some, ex_24_any, ex_25, ex_26, ex_28, ex_29]

/-- The inference judgments of the paper, by name. -/
inductive Inference where
  | ex_1
  | ex_2
  | ex_7ab
  | ex_7ba
  | ex_11
  | ex_12
  | ex_14_bare
  | ex_14_some
  | ex_15_bare
  | ex_15_some
  | ex_16_bare
  | ex_16_some
  | ex_17_bare
  | ex_17_any
  | ex_18_bare
  | ex_18_any
  | ex_19_bare
  | ex_19_any
  | ex_20_bare
  | ex_20_some
  | ex_20_any
  | ex_21_bare
  | ex_21_some
  | ex_21_any
  | ex_23_bare
  | ex_23_some
  | ex_23_any
  | ex_24_bare
  | ex_24_some
  | ex_24_any
  | ex_25
  | ex_26
  | ex_28
  | ex_29
  deriving DecidableEq, Repr, Fintype

/-- Every inference judgment of the file, in its order. -/
def Inference.all : List Inference :=
  [.ex_1, .ex_2, .ex_7ab, .ex_7ba, .ex_11, .ex_12, .ex_14_bare, .ex_14_some, .ex_15_bare, .ex_15_some, .ex_16_bare, .ex_16_some, .ex_17_bare, .ex_17_any, .ex_18_bare, .ex_18_any, .ex_19_bare, .ex_19_any, .ex_20_bare, .ex_20_some, .ex_20_any, .ex_21_bare, .ex_21_some, .ex_21_any, .ex_23_bare, .ex_23_some, .ex_23_any, .ex_24_bare, .ex_24_some, .ex_24_any, .ex_25, .ex_26, .ex_28, .ex_29]

/-- The row of an inference judgment. -/
def Inference.row : Inference → InferenceJudgment
  | .ex_1 => _root_.DenicEtAl2021.Examples.ex_1
  | .ex_2 => _root_.DenicEtAl2021.Examples.ex_2
  | .ex_7ab => _root_.DenicEtAl2021.Examples.ex_7ab
  | .ex_7ba => _root_.DenicEtAl2021.Examples.ex_7ba
  | .ex_11 => _root_.DenicEtAl2021.Examples.ex_11
  | .ex_12 => _root_.DenicEtAl2021.Examples.ex_12
  | .ex_14_bare => _root_.DenicEtAl2021.Examples.ex_14_bare
  | .ex_14_some => _root_.DenicEtAl2021.Examples.ex_14_some
  | .ex_15_bare => _root_.DenicEtAl2021.Examples.ex_15_bare
  | .ex_15_some => _root_.DenicEtAl2021.Examples.ex_15_some
  | .ex_16_bare => _root_.DenicEtAl2021.Examples.ex_16_bare
  | .ex_16_some => _root_.DenicEtAl2021.Examples.ex_16_some
  | .ex_17_bare => _root_.DenicEtAl2021.Examples.ex_17_bare
  | .ex_17_any => _root_.DenicEtAl2021.Examples.ex_17_any
  | .ex_18_bare => _root_.DenicEtAl2021.Examples.ex_18_bare
  | .ex_18_any => _root_.DenicEtAl2021.Examples.ex_18_any
  | .ex_19_bare => _root_.DenicEtAl2021.Examples.ex_19_bare
  | .ex_19_any => _root_.DenicEtAl2021.Examples.ex_19_any
  | .ex_20_bare => _root_.DenicEtAl2021.Examples.ex_20_bare
  | .ex_20_some => _root_.DenicEtAl2021.Examples.ex_20_some
  | .ex_20_any => _root_.DenicEtAl2021.Examples.ex_20_any
  | .ex_21_bare => _root_.DenicEtAl2021.Examples.ex_21_bare
  | .ex_21_some => _root_.DenicEtAl2021.Examples.ex_21_some
  | .ex_21_any => _root_.DenicEtAl2021.Examples.ex_21_any
  | .ex_23_bare => _root_.DenicEtAl2021.Examples.ex_23_bare
  | .ex_23_some => _root_.DenicEtAl2021.Examples.ex_23_some
  | .ex_23_any => _root_.DenicEtAl2021.Examples.ex_23_any
  | .ex_24_bare => _root_.DenicEtAl2021.Examples.ex_24_bare
  | .ex_24_some => _root_.DenicEtAl2021.Examples.ex_24_some
  | .ex_24_any => _root_.DenicEtAl2021.Examples.ex_24_any
  | .ex_25 => _root_.DenicEtAl2021.Examples.ex_25
  | .ex_26 => _root_.DenicEtAl2021.Examples.ex_26
  | .ex_28 => _root_.DenicEtAl2021.Examples.ex_28
  | .ex_29 => _root_.DenicEtAl2021.Examples.ex_29

theorem Inference.map_row_all :
    Inference.all.map Inference.row = _root_.DenicEtAl2021.Examples.inferences := rfl

/-- What the inference judgment records under `environment`. -/
def Inference.environment : Inference → Option Environment
  | .ex_1 => some .positive
  | .ex_2 => some .negative
  | .ex_7ab => some .exactly12
  | .ex_7ba => some .exactly12
  | .ex_11 => none
  | .ex_12 => none
  | .ex_14_bare => some .positive
  | .ex_14_some => some .positive
  | .ex_15_bare => some .every
  | .ex_15_some => some .every
  | .ex_16_bare => some .many
  | .ex_16_some => some .many
  | .ex_17_bare => some .negative
  | .ex_17_any => some .negative
  | .ex_18_bare => some .no
  | .ex_18_any => some .no
  | .ex_19_bare => some .few
  | .ex_19_any => some .few
  | .ex_20_bare => some .exactly12
  | .ex_20_some => some .exactly12
  | .ex_20_any => some .exactly12
  | .ex_21_bare => some .only12
  | .ex_21_some => some .only12
  | .ex_21_any => some .only12
  | .ex_23_bare => some .everyNot
  | .ex_23_some => some .everyNot
  | .ex_23_any => some .everyNot
  | .ex_24_bare => some .noWithout
  | .ex_24_some => some .noWithout
  | .ex_24_any => some .noWithout
  | .ex_25 => some .exactly12
  | .ex_26 => some .everyNot
  | .ex_28 => some .no
  | .ex_29 => some .no

/-- What the inference judgment records under `direction`. -/
def Inference.direction : Inference → Option Direction
  | .ex_1 => some .subsetToSuperset
  | .ex_2 => some .supersetToSubset
  | .ex_7ab => some .supersetToSubset
  | .ex_7ba => some .subsetToSuperset
  | .ex_11 => none
  | .ex_12 => none
  | .ex_14_bare => some .supersetToSubset
  | .ex_14_some => some .supersetToSubset
  | .ex_15_bare => some .supersetToSubset
  | .ex_15_some => some .supersetToSubset
  | .ex_16_bare => some .supersetToSubset
  | .ex_16_some => some .supersetToSubset
  | .ex_17_bare => some .supersetToSubset
  | .ex_17_any => some .supersetToSubset
  | .ex_18_bare => some .supersetToSubset
  | .ex_18_any => some .supersetToSubset
  | .ex_19_bare => some .supersetToSubset
  | .ex_19_any => some .supersetToSubset
  | .ex_20_bare => some .supersetToSubset
  | .ex_20_some => some .supersetToSubset
  | .ex_20_any => some .supersetToSubset
  | .ex_21_bare => some .supersetToSubset
  | .ex_21_some => some .supersetToSubset
  | .ex_21_any => some .supersetToSubset
  | .ex_23_bare => some .subsetToSuperset
  | .ex_23_some => some .subsetToSuperset
  | .ex_23_any => some .subsetToSuperset
  | .ex_24_bare => some .subsetToSuperset
  | .ex_24_some => some .subsetToSuperset
  | .ex_24_any => some .subsetToSuperset
  | .ex_25 => some .subsetToSuperset
  | .ex_26 => some .subsetToSuperset
  | .ex_28 => some .supersetToSubset
  | .ex_29 => some .supersetToSubset

/-- What the inference judgment records under `pi`. -/
def Inference.pi : Inference → Option PolarityItem
  | .ex_1 => none
  | .ex_2 => none
  | .ex_7ab => none
  | .ex_7ba => none
  | .ex_11 => none
  | .ex_12 => none
  | .ex_14_bare => some .noPI
  | .ex_14_some => some .ppi
  | .ex_15_bare => some .noPI
  | .ex_15_some => some .ppi
  | .ex_16_bare => some .noPI
  | .ex_16_some => some .ppi
  | .ex_17_bare => some .noPI
  | .ex_17_any => some .npi
  | .ex_18_bare => some .noPI
  | .ex_18_any => some .npi
  | .ex_19_bare => some .noPI
  | .ex_19_any => some .npi
  | .ex_20_bare => some .noPI
  | .ex_20_some => some .ppi
  | .ex_20_any => some .npi
  | .ex_21_bare => some .noPI
  | .ex_21_some => some .ppi
  | .ex_21_any => some .npi
  | .ex_23_bare => some .noPI
  | .ex_23_some => some .ppi
  | .ex_23_any => some .npi
  | .ex_24_bare => some .noPI
  | .ex_24_some => some .ppi
  | .ex_24_any => some .npi
  | .ex_25 => some .ppi
  | .ex_26 => some .ppi
  | .ex_28 => some .noPI
  | .ex_29 => some .npi

end DenicEtAl2021.Examples
