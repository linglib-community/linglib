module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Inference
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `SableMeyerMascarenhas2022` — typed example data

Auto-generated from `Linglib/Data/Examples/SableMeyerMascarenhas2022.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace SableMeyerMascarenhas2022.Examples`.
-/

@[expose] public section

namespace SableMeyerMascarenhas2022.Examples

def ex_17_linda : Datum :=
  { id := "sablemeyermascarenhas2022_17_linda"
    source := ⟨"tversky-kahneman-1983", "Linda task"⟩
    language := "stan1293"
    primaryText := "Which of these two options is the most probable?"
    judgment := .acceptable
    contrasts := [("Linda is a bank teller.", .acceptable), ("Linda is a bank teller and she is active in the feminist movement.", .acceptable)]
    paperFeatures := [("puzzle", "conjunction fallacy"), ("parallel", "the options are the disjunctive premise (f and b) or b; the description is the hint pointing to f (18)")] }

def ex_9_0_fertilizer : Datum :=
  { id := "sablemeyermascarenhas2022_9_0_fertilizer"
    source := ⟨"cummins-1995", "materials"⟩
    language := "stan1293"
    primaryText := "If fertilizer was put on the plants, then the plants grew quickly."
    context := "Norming study, d-to-a block."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConjunct"), ("item", "0"), ("removed", "excluded from the inference tasks: the d-to-b control block showed an effect driven by this item")] }

def ex_9_1_brake : Datum :=
  { id := "sablemeyermascarenhas2022_9_1_brake"
    source := ⟨"cummins-1995", "materials"⟩
    language := "stan1293"
    primaryText := "If the brake was depressed, then the car slowed down."
    context := "Norming study, d-to-a block."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConjunct"), ("item", "1")] }

def ex_9_2_pool : Datum :=
  { id := "sablemeyermascarenhas2022_9_2_pool"
    source := ⟨"cummins-1995", "materials"⟩
    language := "stan1293"
    primaryText := "If Mary jumped into the swimming pool, then Mary got wet."
    context := "Norming study, d-to-a block."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConjunct"), ("item", "2")] }

def ex_9_3_trigger : Datum :=
  { id := "sablemeyermascarenhas2022_9_3_trigger"
    source := ⟨"cummins-1995", "materials"⟩
    language := "stan1293"
    primaryText := "If the trigger was pulled, then the gun fired."
    context := "Norming study, d-to-a block; also the (8i) exemplar."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConjunct"), ("item", "3")] }

def ex_9_4_fingerprints : Datum :=
  { id := "sablemeyermascarenhas2022_9_4_fingerprints"
    source := ⟨"cummins-1995", "materials"⟩
    language := "stan1293"
    primaryText := "If Larry grasped the glass with his bare hands, then Larry left fingerprints on his glass."
    context := "Norming study, d-to-a block."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConjunct"), ("item", "4")] }

def ex_9_5_gong : Datum :=
  { id := "sablemeyermascarenhas2022_9_5_gong"
    source := ⟨"cummins-1995", "materials"⟩
    language := "stan1293"
    primaryText := "If the gong was struck, then the gong sounded."
    context := "Norming study, d-to-a block."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConjunct"), ("item", "5")] }

def ex_9_6_studied : Datum :=
  { id := "sablemeyermascarenhas2022_9_6_studied"
    source := ⟨"cummins-1995", "materials"⟩
    language := "stan1293"
    primaryText := "If John studied hard, then John did well on the test."
    context := "Norming study, d-to-a block."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConjunct"), ("item", "6")] }

def ex_9_7_apples : Datum :=
  { id := "sablemeyermascarenhas2022_9_7_apples"
    source := ⟨"cummins-1995", "materials"⟩
    language := "stan1293"
    primaryText := "If the apples were ripe, then the apples fell from the tree."
    context := "Norming study, d-to-a block."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConjunct"), ("item", "7")] }

def ex_8i_trigger_gun : Datum :=
  { id := "sablemeyermascarenhas2022_8i_trigger_gun"
    source := ⟨"sable-meyer-mascarenhas-2022", "(8i)"⟩
    language := "stan1293"
    primaryText := "If the trigger was pulled, then the gun fired."
    context := "Norming block (i), the crucial d-to-a dependence; ratings are not printed."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConjunct")] }

def ex_8ii_gun_guitar : Datum :=
  { id := "sablemeyermascarenhas2022_8ii_gun_guitar"
    source := ⟨"sable-meyer-mascarenhas-2022", "(8ii)"⟩
    language := "stan1293"
    primaryText := "If the gun fired, then the guitar was out of tune."
    context := "Norming block (ii), the a-to-b control; ratings are not printed."
    judgment := .acceptable
    paperFeatures := [("block", "conjunctToConjunct")] }

def ex_8iii_trigger_guitar : Datum :=
  { id := "sablemeyermascarenhas2022_8iii_trigger_guitar"
    source := ⟨"sable-meyer-mascarenhas-2022", "(8iii)"⟩
    language := "stan1293"
    primaryText := "If the trigger was pulled, then the guitar was out of tune."
    context := "Norming block (iii), the d-to-b control; ratings are not printed."
    judgment := .acceptable
    paperFeatures := [("block", "hintToConclusion")] }

def all : List Datum := [ex_17_linda, ex_9_0_fertilizer, ex_9_1_brake, ex_9_2_pool, ex_9_3_trigger, ex_9_4_fingerprints, ex_9_5_gong, ex_9_6_studied, ex_9_7_apples, ex_8i_trigger_gun, ex_8ii_gun_guitar, ex_8iii_trigger_guitar]

/-- The illusory inference from disjunction that participants draw; absent where the paper reports none. -/
inductive Illusion where
  /-- classical: the second premise is a conjunct of the first, and the conclusion the other conjunct -/
  | classical
  /-- hintStep: the second premise is causally linked to a conjunct of the first, Experiment 1 -/
  | hintStep
  /-- conclusionStep: the conclusion is causally linked to a conjunct of the first premise, Experiment 2 -/
  | conclusionStep
  deriving DecidableEq, Repr, Fintype

/-- The block of the norming study a conditional belongs to. -/
inductive Block where
  /-- hintToConjunct: from the second premise to a conjunct of the first, d to a -/
  | hintToConjunct
  /-- conjunctToConjunct: from one conjunct to the other, a to b -/
  | conjunctToConjunct
  /-- hintToConclusion: from the second premise to the conclusion, d to b -/
  | hintToConclusion
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `block`. -/
def block (e : Datum) : Option Block :=
  e.parse? "block" [("hintToConjunct", .hintToConjunct), ("conjunctToConjunct", .conjunctToConjunct),
    ("hintToConclusion", .hintToConclusion)]

/-- The examples of the paper, by name. -/
inductive Example where
  | ex_17_linda
  | ex_9_0_fertilizer
  | ex_9_1_brake
  | ex_9_2_pool
  | ex_9_3_trigger
  | ex_9_4_fingerprints
  | ex_9_5_gong
  | ex_9_6_studied
  | ex_9_7_apples
  | ex_8i_trigger_gun
  | ex_8ii_gun_guitar
  | ex_8iii_trigger_guitar
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_17_linda, .ex_9_0_fertilizer, .ex_9_1_brake, .ex_9_2_pool, .ex_9_3_trigger,
    .ex_9_4_fingerprints, .ex_9_5_gong, .ex_9_6_studied, .ex_9_7_apples, .ex_8i_trigger_gun,
    .ex_8ii_gun_guitar, .ex_8iii_trigger_guitar]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_17_linda => _root_.SableMeyerMascarenhas2022.Examples.ex_17_linda
  | .ex_9_0_fertilizer => _root_.SableMeyerMascarenhas2022.Examples.ex_9_0_fertilizer
  | .ex_9_1_brake => _root_.SableMeyerMascarenhas2022.Examples.ex_9_1_brake
  | .ex_9_2_pool => _root_.SableMeyerMascarenhas2022.Examples.ex_9_2_pool
  | .ex_9_3_trigger => _root_.SableMeyerMascarenhas2022.Examples.ex_9_3_trigger
  | .ex_9_4_fingerprints => _root_.SableMeyerMascarenhas2022.Examples.ex_9_4_fingerprints
  | .ex_9_5_gong => _root_.SableMeyerMascarenhas2022.Examples.ex_9_5_gong
  | .ex_9_6_studied => _root_.SableMeyerMascarenhas2022.Examples.ex_9_6_studied
  | .ex_9_7_apples => _root_.SableMeyerMascarenhas2022.Examples.ex_9_7_apples
  | .ex_8i_trigger_gun => _root_.SableMeyerMascarenhas2022.Examples.ex_8i_trigger_gun
  | .ex_8ii_gun_guitar => _root_.SableMeyerMascarenhas2022.Examples.ex_8ii_gun_guitar
  | .ex_8iii_trigger_guitar => _root_.SableMeyerMascarenhas2022.Examples.ex_8iii_trigger_guitar

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.SableMeyerMascarenhas2022.Examples.all := rfl

/-- The value the example records under `block`. -/
def Example.block : Example → Option Block
  | .ex_17_linda => none
  | .ex_9_0_fertilizer => some .hintToConjunct
  | .ex_9_1_brake => some .hintToConjunct
  | .ex_9_2_pool => some .hintToConjunct
  | .ex_9_3_trigger => some .hintToConjunct
  | .ex_9_4_fingerprints => some .hintToConjunct
  | .ex_9_5_gong => some .hintToConjunct
  | .ex_9_6_studied => some .hintToConjunct
  | .ex_9_7_apples => some .hintToConjunct
  | .ex_8i_trigger_gun => some .hintToConjunct
  | .ex_8ii_gun_guitar => some .conjunctToConjunct
  | .ex_8iii_trigger_guitar => some .hintToConclusion

theorem Example.block_datum :
    ∀ x : Example, _root_.SableMeyerMascarenhas2022.Examples.block x.datum = x.block := by
  decide +kernel

def inf1 : InferenceJudgment :=
  { id := "sablemeyermascarenhas2022_inf1"
    source := ⟨"sable-meyer-mascarenhas-2022", "(1)"⟩
    language := "stan1293"
    premises := ["John speaks English and Mary speaks French, or otherwise Bill speaks German.", "John speaks English."]
    hypothesis := "Mary speaks French."
    label := .nonEntailment }

def inf2 : InferenceJudgment :=
  { id := "sablemeyermascarenhas2022_inf2"
    source := ⟨"sable-meyer-mascarenhas-2022", "(2)"⟩
    language := "stan1293"
    premises := ["The car slowed down and the guitar was out of tune, or someone was in the attic.", "The brake was depressed."]
    hypothesis := "The guitar was out of tune."
    label := .nonEntailment }

def inf3 : InferenceJudgment :=
  { id := "sablemeyermascarenhas2022_inf3"
    source := ⟨"walsh-johnson-laird-2004", "items"⟩
    language := "stan1293"
    premises := ["Either Jane is kneeling by the fire and she is looking at the TV, or otherwise Mark is standing at the window and he is peering into the garden.", "Jane is kneeling by the fire."]
    hypothesis := "She is looking at the TV."
    label := .nonEntailment }

def inf11 : InferenceJudgment :=
  { id := "sablemeyermascarenhas2022_inf11"
    source := ⟨"sable-meyer-mascarenhas-2022", "(11)"⟩
    language := "stan1293"
    premises := ["The guitar was out of tune and the brake was depressed, or someone was in the attic.", "The guitar was out of tune."]
    hypothesis := "The car slowed down."
    label := .nonEntailment }

def inf13_1 : InferenceJudgment :=
  { id := "sablemeyermascarenhas2022_inf13_1"
    source := ⟨"sable-meyer-mascarenhas-2022", "(13)"⟩
    language := "stan1293"
    premises := ["John speaks English and Mary speaks French, or otherwise Bill speaks German.", "John speaks English."]
    hypothesis := "Mary speaks French."
    label := .nonEntailment }

def inf13_2 : InferenceJudgment :=
  { id := "sablemeyermascarenhas2022_inf13_2"
    source := ⟨"sable-meyer-mascarenhas-2022", "(13)"⟩
    language := "stan1293"
    premises := ["John speaks English and Mary speaks French, or otherwise Bill speaks German.", "John speaks English."]
    hypothesis := "Bill speaks German."
    label := .nonEntailment }

def inf7 : InferenceJudgment :=
  { id := "sablemeyermascarenhas2022_inf7"
    source := ⟨"sable-meyer-mascarenhas-2022", "(7)"⟩
    language := "stan1293"
    premises := ["At least one student was late to class today.", "When two or more students are late to class, the principal gets worried."]
    hypothesis := "The principal was worried."
    label := .nonEntailment }

/-- The inference judgments of the paper. -/
def inferences : List InferenceJudgment := [inf1, inf2, inf3, inf11, inf13_1, inf13_2, inf7]

/-- The inference judgments of the paper, by name. -/
inductive Inference where
  | inf1
  | inf2
  | inf3
  | inf11
  | inf13_1
  | inf13_2
  | inf7
  deriving DecidableEq, Repr, Fintype

/-- Every inference judgment of the file, in its order. -/
def Inference.all : List Inference :=
  [.inf1, .inf2, .inf3, .inf11, .inf13_1, .inf13_2, .inf7]

/-- The row of an inference judgment. -/
def Inference.row : Inference → InferenceJudgment
  | .inf1 => _root_.SableMeyerMascarenhas2022.Examples.inf1
  | .inf2 => _root_.SableMeyerMascarenhas2022.Examples.inf2
  | .inf3 => _root_.SableMeyerMascarenhas2022.Examples.inf3
  | .inf11 => _root_.SableMeyerMascarenhas2022.Examples.inf11
  | .inf13_1 => _root_.SableMeyerMascarenhas2022.Examples.inf13_1
  | .inf13_2 => _root_.SableMeyerMascarenhas2022.Examples.inf13_2
  | .inf7 => _root_.SableMeyerMascarenhas2022.Examples.inf7

theorem Inference.map_row_all :
    Inference.all.map Inference.row = _root_.SableMeyerMascarenhas2022.Examples.inferences := rfl

/-- What the inference judgment records under `illusion`. -/
def Inference.illusion : Inference → Option Illusion
  | .inf1 => some .classical
  | .inf2 => some .hintStep
  | .inf3 => some .classical
  | .inf11 => some .conclusionStep
  | .inf13_1 => some .classical
  | .inf13_2 => none
  | .inf7 => none

end SableMeyerMascarenhas2022.Examples
