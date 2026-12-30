module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Rett2020a` — typed example data

Auto-generated from `Linglib/Data/Examples/Rett2020a.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Rett2020a.Examples`.
-/

@[expose] public section

namespace Rett2020a.Examples

def ex_4a : Datum :=
  { id := "rett2020a_4a"
    source := ⟨"rett-2020a", "(4a)"⟩
    language := "stan1293"
    primaryText := "John met Mary before she was president."
    judgment := .acceptable
    readings := [("initial", .acceptable), ("final", .unacceptable)]
    paperFeatures := [("construction", "before"), ("embedded", "process")] }

def ex_4b : Datum :=
  { id := "rett2020a_4b"
    source := ⟨"rett-2020a", "(4b)"⟩
    language := "stan1293"
    primaryText := "John met Mary after she climbed the mountain."
    judgment := .acceptable
    readings := [("initial", .unacceptable), ("final", .acceptable)]
    paperFeatures := [("construction", "after"), ("embedded", "culmination")] }

def ex_5a : Datum :=
  { id := "rett2020a_5a"
    source := ⟨"rett-2020a", "(5a)"⟩
    language := "stan1293"
    primaryText := "John met Mary before she climbed the mountain."
    judgment := .acceptable
    readings := [("initial", .acceptable), ("final", .acceptable)]
    paperFeatures := [("construction", "before"), ("embedded", "culmination")] }

def ex_5b : Datum :=
  { id := "rett2020a_5b"
    source := ⟨"rett-2020a", "(5b)"⟩
    language := "stan1293"
    primaryText := "John met Mary after she was president."
    judgment := .acceptable
    readings := [("initial", .acceptable), ("final", .acceptable)]
    paperFeatures := [("construction", "after"), ("embedded", "process")] }

def ex_9 : Datum :=
  { id := "rett2020a_9"
    source := ⟨"rett-2020a", "(9)"⟩
    method := some .elicitation
    language := "taga1270"
    primaryText := "Nakilala ni-Mary si-John bago siya um-akyat sa bundok."
    glossedWords := [⟨['N', 'a', 'k', 'i', 'l', 'a', 'l', 'a'], ['P', 'F', 'V', '.', 'T', 'V', '-', 'm', 'e', 'e', 't'], []⟩, ⟨['n', 'i', '-', 'M', 'a', 'r', 'y'], ['G', 'E', 'N', '-', 'M', 'a', 'r', 'y'], [⟨['n', 'i'], ['G', 'E', 'N'], none⟩, ⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], some '-'⟩]⟩, ⟨['s', 'i', '-', 'J', 'o', 'h', 'n'], ['S', 'U', 'B', 'J', '-', 'J', 'o', 'h', 'n'], [⟨['s', 'i'], ['S', 'U', 'B', 'J'], none⟩, ⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], some '-'⟩]⟩, ⟨['b', 'a', 'g', 'o'], ['b', 'e', 'f', 'o', 'r', 'e'], [⟨['b', 'a', 'g', 'o'], ['b', 'e', 'f', 'o', 'r', 'e'], none⟩]⟩, ⟨['s', 'i', 'y', 'a'], ['S', 'U', 'B', 'J', '.', '3', 'S', 'G'], [⟨['s', 'i', 'y', 'a'], ['S', 'U', 'B', 'J', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['u', 'm', '-', 'a', 'k', 'y', 'a', 't'], ['P', 'F', 'V', '.', 'A', 'V', '-', 'c', 'l', 'i', 'm', 'b'], [⟨['u', 'm'], ['P', 'F', 'V', '.', 'A', 'V'], none⟩, ⟨['a', 'k', 'y', 'a', 't'], ['c', 'l', 'i', 'm', 'b'], some '-'⟩]⟩, ⟨['s', 'a'], ['O', 'B', 'L'], [⟨['s', 'a'], ['O', 'B', 'L'], none⟩]⟩, ⟨['b', 'u', 'n', 'd', 'o', 'k'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'u', 'n', 'd', 'o', 'k'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩]
    judgment := .acceptable
    readings := [("initial", .acceptable), ("final", .unacceptable)]
    paperFeatures := [("construction", "before"), ("embedded", "culmination")] }

def ex_10 : Datum :=
  { id := "rett2020a_10"
    source := ⟨"rett-2020a", "(10)"⟩
    method := some .elicitation
    language := "stan1295"
    primaryText := "Mary hat John getroffen, nachdem er Single war."
    glossedWords := [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 'd', '-', '3', 'S', 'G'], []⟩, ⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩]⟩, ⟨['g', 'e', 't', 'r', 'o', 'f', 'f', 'e', 'n', ','], ['m', 'e', 't'], [⟨['g', 'e', 't', 'r', 'o', 'f', 'f', 'e', 'n'], ['m', 'e', 't'], none⟩]⟩, ⟨['n', 'a', 'c', 'h', 'd', 'e', 'm'], ['a', 'f', 't', 'e', 'r'], [⟨['n', 'a', 'c', 'h', 'd', 'e', 'm'], ['a', 'f', 't', 'e', 'r'], none⟩]⟩, ⟨['e', 'r'], ['h', 'e'], [⟨['e', 'r'], ['h', 'e'], none⟩]⟩, ⟨['S', 'i', 'n', 'g', 'l', 'e'], ['s', 'i', 'n', 'g', 'l', 'e'], [⟨['S', 'i', 'n', 'g', 'l', 'e'], ['s', 'i', 'n', 'g', 'l', 'e'], none⟩]⟩, ⟨['w', 'a', 'r', '.'], ['w', 'a', 's', '-', '3', 'S', 'G'], []⟩]
    judgment := .acceptable
    readings := [("final", .acceptable), ("initial", .unacceptable)]
    paperFeatures := [("construction", "after"), ("embedded", "process")] }

def ex_11a : Datum :=
  { id := "rett2020a_11a"
    source := ⟨"rett-2020a", "(11a)"⟩
    method := some .elicitation
    language := "sout1528"
    primaryText := "Mary je srela Johna pre nego što se peo na vrh planine."
    glossedWords := [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y', '-', 'N', 'O', 'M'], []⟩, ⟨['j', 'e'], ['i', 's', '-', 'P', 'R', 'E', 'S', '-', '3', 'F', 'S'], []⟩, ⟨['s', 'r', 'e', 'l', 'a'], ['m', 'e', 't', '-', 'P', 'P', '-', '3', 'F', 'S'], []⟩, ⟨['J', 'o', 'h', 'n', 'a'], ['J', 'o', 'h', 'n', '-', 'A', 'C', 'C'], []⟩, ⟨['p', 'r', 'e'], ['b', 'e', 'f', 'o', 'r', 'e'], [⟨['p', 'r', 'e'], ['b', 'e', 'f', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'e', 'g', 'o'], ['t', 'h', 'a', 'n'], [⟨['n', 'e', 'g', 'o'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['š', 't', 'o'], ['P', 'T', 'C', 'L'], [⟨['š', 't', 'o'], ['P', 'T', 'C', 'L'], none⟩]⟩, ⟨['s', 'e'], ['R', 'E', 'F', 'L'], [⟨['s', 'e'], ['R', 'E', 'F', 'L'], none⟩]⟩, ⟨['p', 'e', 'o'], ['c', 'l', 'i', 'm', 'b', '-', 'I', 'M', 'P', '-', '3', 'M', 'S'], []⟩, ⟨['n', 'a'], ['o', 'n'], [⟨['n', 'a'], ['o', 'n'], none⟩]⟩, ⟨['v', 'r', 'h'], ['t', 'o', 'p', '-', 'A', 'C', 'C'], []⟩, ⟨['p', 'l', 'a', 'n', 'i', 'n', 'e', '.'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n', '-', 'G', 'E', 'N'], []⟩]
    judgment := .acceptable
    readings := [("initial", .acceptable)]
    paperFeatures := [("construction", "before"), ("embedded", "culmination"), ("aspect", "imperfective")] }

def ex_11b : Datum :=
  { id := "rett2020a_11b"
    source := ⟨"rett-2020a", "(11b)"⟩
    method := some .elicitation
    language := "sout1528"
    primaryText := "Mary je srela Johna pre nego što se popeo na vrh planine."
    glossedWords := [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y', '-', 'N', 'O', 'M'], []⟩, ⟨['j', 'e'], ['i', 's', '-', 'P', 'R', 'E', 'S', '-', '3', 'F', 'S'], []⟩, ⟨['s', 'r', 'e', 'l', 'a'], ['m', 'e', 't', '-', 'P', 'P', '-', '3', 'F', 'S'], []⟩, ⟨['J', 'o', 'h', 'n', 'a'], ['J', 'o', 'h', 'n', '-', 'A', 'C', 'C'], []⟩, ⟨['p', 'r', 'e'], ['b', 'e', 'f', 'o', 'r', 'e'], [⟨['p', 'r', 'e'], ['b', 'e', 'f', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'e', 'g', 'o'], ['t', 'h', 'a', 'n'], [⟨['n', 'e', 'g', 'o'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['š', 't', 'o'], ['P', 'T', 'C', 'L'], [⟨['š', 't', 'o'], ['P', 'T', 'C', 'L'], none⟩]⟩, ⟨['s', 'e'], ['R', 'E', 'F', 'L'], [⟨['s', 'e'], ['R', 'E', 'F', 'L'], none⟩]⟩, ⟨['p', 'o', 'p', 'e', 'o'], ['c', 'l', 'i', 'm', 'b', '-', 'P', 'P', '-', '3', 'M', 'S'], []⟩, ⟨['n', 'a'], ['o', 'n'], [⟨['n', 'a'], ['o', 'n'], none⟩]⟩, ⟨['v', 'r', 'h'], ['t', 'o', 'p', '-', 'A', 'C', 'C'], []⟩, ⟨['p', 'l', 'a', 'n', 'i', 'n', 'e', '.'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n', '-', 'G', 'E', 'N'], []⟩]
    judgment := .acceptable
    readings := [("final", .acceptable)]
    paperFeatures := [("construction", "before"), ("embedded", "culmination"), ("aspect", "perfective")] }

def ex_12a : Datum :=
  { id := "rett2020a_12a"
    source := ⟨"rett-2020a", "(12a)"⟩
    method := some .elicitation
    language := "taga1270"
    primaryText := "Um-alis siya bago niya w<in>alis-an ang-sahig."
    glossedWords := [⟨['U', 'm', '-', 'a', 'l', 'i', 's'], ['A', 'V', '.', 'P', 'F', 'V', '.', 'N', 'E', 'U', 'T', '-', 'l', 'e', 'a', 'v', 'e'], [⟨['U', 'm'], ['A', 'V', '.', 'P', 'F', 'V', '.', 'N', 'E', 'U', 'T'], none⟩, ⟨['a', 'l', 'i', 's'], ['l', 'e', 'a', 'v', 'e'], some '-'⟩]⟩, ⟨['s', 'i', 'y', 'a'], ['S', 'U', 'B', 'J', '.', '3', 'S', 'G'], [⟨['s', 'i', 'y', 'a'], ['S', 'U', 'B', 'J', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['b', 'a', 'g', 'o'], ['b', 'e', 'f', 'o', 'r', 'e'], [⟨['b', 'a', 'g', 'o'], ['b', 'e', 'f', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'i', 'y', 'a'], ['N', 'O', 'N', '.', 'S', 'U', 'B', 'J', '.', '3', 'S', 'G'], [⟨['n', 'i', 'y', 'a'], ['N', 'O', 'N', '.', 'S', 'U', 'B', 'J', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['w', '<', 'i', 'n', '>', 'a', 'l', 'i', 's', '-', 'a', 'n'], ['P', 'F', 'V', '.', 'N', 'E', 'U', 'T', '-', 's', 'w', 'e', 'e', 'p', '-', 'L', 'V'], []⟩, ⟨['a', 'n', 'g', '-', 's', 'a', 'h', 'i', 'g', '.'], ['S', 'U', 'B', 'J', '-', 'f', 'l', 'o', 'o', 'r'], [⟨['a', 'n', 'g'], ['S', 'U', 'B', 'J'], none⟩, ⟨['s', 'a', 'h', 'i', 'g'], ['f', 'l', 'o', 'o', 'r'], some '-'⟩]⟩]
    judgment := .acceptable
    readings := [("initial", .acceptable)]
    paperFeatures := [("construction", "before"), ("embedded", "culmination"), ("aspect", "neutral")] }

def ex_12b : Datum :=
  { id := "rett2020a_12b"
    source := ⟨"rett-2020a", "(12b)"⟩
    method := some .elicitation
    language := "taga1270"
    primaryText := "Um-alis siya bago niya na-walis-an ang-sahig."
    glossedWords := [⟨['U', 'm', '-', 'a', 'l', 'i', 's'], ['A', 'V', '.', 'P', 'F', 'V', '.', 'N', 'E', 'U', 'T', '-', 'l', 'e', 'a', 'v', 'e'], [⟨['U', 'm'], ['A', 'V', '.', 'P', 'F', 'V', '.', 'N', 'E', 'U', 'T'], none⟩, ⟨['a', 'l', 'i', 's'], ['l', 'e', 'a', 'v', 'e'], some '-'⟩]⟩, ⟨['s', 'i', 'y', 'a'], ['S', 'U', 'B', 'J', '.', '3', 'S', 'G'], [⟨['s', 'i', 'y', 'a'], ['S', 'U', 'B', 'J', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['b', 'a', 'g', 'o'], ['b', 'e', 'f', 'o', 'r', 'e'], [⟨['b', 'a', 'g', 'o'], ['b', 'e', 'f', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'i', 'y', 'a'], ['N', 'O', 'N', '.', 'S', 'U', 'B', 'J', '.', '3', 'S', 'G'], [⟨['n', 'i', 'y', 'a'], ['N', 'O', 'N', '.', 'S', 'U', 'B', 'J', '.', '3', 'S', 'G'], none⟩]⟩, ⟨['n', 'a', '-', 'w', 'a', 'l', 'i', 's', '-', 'a', 'n'], ['P', 'F', 'V', '.', 'A', 'I', 'A', '-', 's', 'w', 'e', 'e', 'p', '-', 'L', 'V'], [⟨['n', 'a'], ['P', 'F', 'V', '.', 'A', 'I', 'A'], none⟩, ⟨['w', 'a', 'l', 'i', 's'], ['s', 'w', 'e', 'e', 'p'], some '-'⟩, ⟨['a', 'n'], ['L', 'V'], some '-'⟩]⟩, ⟨['a', 'n', 'g', '-', 's', 'a', 'h', 'i', 'g', '.'], ['S', 'U', 'B', 'J', '-', 'f', 'l', 'o', 'o', 'r'], [⟨['a', 'n', 'g'], ['S', 'U', 'B', 'J'], none⟩, ⟨['s', 'a', 'h', 'i', 'g'], ['f', 'l', 'o', 'o', 'r'], some '-'⟩]⟩]
    judgment := .acceptable
    readings := [("final", .acceptable)]
    paperFeatures := [("construction", "before"), ("embedded", "culmination"), ("aspect", "aia")] }

def all : List Datum := [ex_4a, ex_4b, ex_5a, ex_5b, ex_9, ex_10, ex_11a, ex_11b, ex_12a, ex_12b]

/-- The temporal connective of the sentence. -/
inductive Connective where
  /-- before: *before* and its counterparts -/
  | before
  /-- after: *after* and its counterparts -/
  | after
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `construction`. -/
def construction (e : Datum) : Option Connective :=
  e.parse? "construction" [("before", .before), ("after", .after)]

/-- The aspectual class of the embedded clause. -/
inductive Class where
  /-- process: a state or an activity -/
  | process
  /-- culmination: an accomplishment or an achievement -/
  | culmination
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `embedded`. -/
def embedded (e : Datum) : Option Class :=
  e.parse? "embedded" [("process", .process), ("culmination", .culmination)]

/-- The overt aspect of the embedded verb, where the paper contrasts two forms. -/
inductive Aspect where
  /-- imperfective: the Serbo-Croatian imperfective -/
  | imperfective
  /-- perfective: the Serbo-Croatian perfective -/
  | perfective
  /-- neutral: the Tagalog neutral perfective -/
  | neutral
  /-- aia: the Tagalog perfective of ability and involuntary action -/
  | aia
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `aspect`. -/
def aspect (e : Datum) : Option Aspect :=
  e.parse? "aspect" [("imperfective", .imperfective), ("perfective", .perfective), ("neutral", .neutral),
    ("aia", .aia)]

/-- The bound of the embedded eventuality that the main clause is ordered against. -/
inductive Reading where
  /-- initial: the start of the embedded eventuality -/
  | initial
  /-- final: the end of the embedded eventuality -/
  | final
  deriving DecidableEq, Repr, Fintype

/-- The name the rows give the reading. -/
def Reading.label : Reading → String
  | .initial => "initial"
  | .final => "final"

/-- The judgment a row records for the reading, if it records one. -/
def reading (e : Datum) (r : Reading) : Option Judgment :=
  e.readings.lookup r.label

/-- The examples of the paper. -/
inductive Example where
  | ex_4a
  | ex_4b
  | ex_5a
  | ex_5b
  | ex_9
  | ex_10
  | ex_11a
  | ex_11b
  | ex_12a
  | ex_12b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_4a, .ex_4b, .ex_5a, .ex_5b, .ex_9, .ex_10, .ex_11a, .ex_11b, .ex_12a, .ex_12b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_4a => _root_.Rett2020a.Examples.ex_4a
  | .ex_4b => _root_.Rett2020a.Examples.ex_4b
  | .ex_5a => _root_.Rett2020a.Examples.ex_5a
  | .ex_5b => _root_.Rett2020a.Examples.ex_5b
  | .ex_9 => _root_.Rett2020a.Examples.ex_9
  | .ex_10 => _root_.Rett2020a.Examples.ex_10
  | .ex_11a => _root_.Rett2020a.Examples.ex_11a
  | .ex_11b => _root_.Rett2020a.Examples.ex_11b
  | .ex_12a => _root_.Rett2020a.Examples.ex_12a
  | .ex_12b => _root_.Rett2020a.Examples.ex_12b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Rett2020a.Examples.all := rfl

/-- The value the example records under `construction`. -/
def Example.construction : Example → Option Connective
  | .ex_4a => some .before
  | .ex_4b => some .after
  | .ex_5a => some .before
  | .ex_5b => some .after
  | .ex_9 => some .before
  | .ex_10 => some .after
  | .ex_11a => some .before
  | .ex_11b => some .before
  | .ex_12a => some .before
  | .ex_12b => some .before

theorem Example.construction_datum :
    ∀ x : Example, _root_.Rett2020a.Examples.construction x.datum = x.construction := by
  decide +kernel

/-- The value the example records under `embedded`. -/
def Example.embedded : Example → Option Class
  | .ex_4a => some .process
  | .ex_4b => some .culmination
  | .ex_5a => some .culmination
  | .ex_5b => some .process
  | .ex_9 => some .culmination
  | .ex_10 => some .process
  | .ex_11a => some .culmination
  | .ex_11b => some .culmination
  | .ex_12a => some .culmination
  | .ex_12b => some .culmination

theorem Example.embedded_datum :
    ∀ x : Example, _root_.Rett2020a.Examples.embedded x.datum = x.embedded := by
  decide +kernel

/-- The value the example records under `aspect`. -/
def Example.aspect : Example → Option Aspect
  | .ex_4a => none
  | .ex_4b => none
  | .ex_5a => none
  | .ex_5b => none
  | .ex_9 => none
  | .ex_10 => none
  | .ex_11a => some .imperfective
  | .ex_11b => some .perfective
  | .ex_12a => some .neutral
  | .ex_12b => some .aia

theorem Example.aspect_datum :
    ∀ x : Example, _root_.Rett2020a.Examples.aspect x.datum = x.aspect := by
  decide +kernel

/-- The readings the example judges, each with its judgment. -/
def Example.readings : Example → List (Reading × Judgment)
  | .ex_4a => [(.initial, .acceptable), (.final, .unacceptable)]
  | .ex_4b => [(.initial, .unacceptable), (.final, .acceptable)]
  | .ex_5a => [(.initial, .acceptable), (.final, .acceptable)]
  | .ex_5b => [(.initial, .acceptable), (.final, .acceptable)]
  | .ex_9 => [(.initial, .acceptable), (.final, .unacceptable)]
  | .ex_10 => [(.final, .acceptable), (.initial, .unacceptable)]
  | .ex_11a => [(.initial, .acceptable)]
  | .ex_11b => [(.final, .acceptable)]
  | .ex_12a => [(.initial, .acceptable)]
  | .ex_12b => [(.final, .acceptable)]

/-- The judgment the example records for the reading, if it records one. -/
def Example.reading (x : Example) (r : Reading) : Option Judgment :=
  (x.readings.lookup r)

theorem Example.reading_datum : ∀ (x : Example) (r : Reading),
    _root_.Rett2020a.Examples.reading x.datum r = x.reading r := by
  decide +kernel

end Rett2020a.Examples
