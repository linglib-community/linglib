module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Bresnan1982` — typed example data

Auto-generated from `Linglib/Data/Examples/Bresnan1982.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Bresnan1982.Examples`.
-/

@[expose] public section

namespace Bresnan1982.Examples

def ex_83a : Datum :=
  { id := "bresnan1982_83a"
    source := ⟨"bresnan-1982", "(83a)"⟩
    language := "stan1293"
    primaryText := "His friends regard him as pompous."
    judgment := .acceptable
    paperFeatures := [("entry", "regard as"), ("construction", "active")] }

def ex_83b : Datum :=
  { id := "bresnan1982_83b"
    source := ⟨"bresnan-1982", "(83b)"⟩
    language := "stan1293"
    primaryText := "Aunt Mary made the boys good little housekeepers."
    judgment := .acceptable
    paperFeatures := [("entry", "make into"), ("construction", "active")] }

def ex_83c : Datum :=
  { id := "bresnan1982_83c"
    source := ⟨"bresnan-1982", "(83c)"⟩
    language := "stan1293"
    primaryText := "Her friends had failed her in some unclear way."
    judgment := .acceptable
    paperFeatures := [("entry", "fail in"), ("construction", "active")] }

def ex_83d : Datum :=
  { id := "bresnan1982_83d"
    source := ⟨"bresnan-1982", "(83d)"⟩
    language := "stan1293"
    primaryText := "The vision struck him blind."
    judgment := .acceptable
    paperFeatures := [("entry", "strike blind"), ("construction", "active")] }

def ex_83e : Datum :=
  { id := "bresnan1982_83e"
    source := ⟨"bresnan-1982", "(83e)"⟩
    language := "stan1293"
    primaryText := "Frank persuaded Mary to leave."
    judgment := .acceptable
    paperFeatures := [("entry", "persuade"), ("construction", "active")] }

def ex_84a : Datum :=
  { id := "bresnan1982_84a"
    source := ⟨"bresnan-1982", "(84a)"⟩
    language := "stan1293"
    primaryText := "He strikes his friends as pompous."
    judgment := .acceptable
    paperFeatures := [("entry", "strike as"), ("construction", "active")] }

def ex_84b : Datum :=
  { id := "bresnan1982_84b"
    source := ⟨"bresnan-1982", "(84b)"⟩
    language := "stan1293"
    primaryText := "The boys made Aunt Mary good little housekeepers."
    judgment := .acceptable
    paperFeatures := [("entry", "make for"), ("construction", "active")] }

def ex_84c : Datum :=
  { id := "bresnan1982_84c"
    source := ⟨"bresnan-1982", "(84c)"⟩
    language := "stan1293"
    primaryText := "Max failed her as a husband."
    judgment := .acceptable
    paperFeatures := [("entry", "fail as"), ("construction", "active")] }

def ex_84d : Datum :=
  { id := "bresnan1982_84d"
    source := ⟨"bresnan-1982", "(84d)"⟩
    language := "stan1293"
    primaryText := "The vision struck him as a beautiful revelation."
    judgment := .acceptable
    paperFeatures := [("entry", "strike as"), ("construction", "active")] }

def ex_84e : Datum :=
  { id := "bresnan1982_84e"
    source := ⟨"bresnan-1982", "(84e)"⟩
    language := "stan1293"
    primaryText := "Mary promised Frank to leave."
    judgment := .acceptable
    paperFeatures := [("entry", "promise to"), ("construction", "active")] }

def ex_85a : Datum :=
  { id := "bresnan1982_85a"
    source := ⟨"bresnan-1982", "(85a)"⟩
    language := "stan1293"
    primaryText := "He is regarded by his friends as pompous."
    judgment := .acceptable
    paperFeatures := [("entry", "regard as"), ("construction", "passive")] }

def ex_85b : Datum :=
  { id := "bresnan1982_85b"
    source := ⟨"bresnan-1982", "(85b)"⟩
    language := "stan1293"
    primaryText := "The boys were made good little housekeepers by Aunt Mary."
    judgment := .acceptable
    paperFeatures := [("entry", "make into"), ("construction", "passive")] }

def ex_85c : Datum :=
  { id := "bresnan1982_85c"
    source := ⟨"bresnan-1982", "(85c)"⟩
    language := "stan1293"
    primaryText := "She had been failed by her friends in some unclear way."
    judgment := .acceptable
    paperFeatures := [("entry", "fail in"), ("construction", "passive")] }

def ex_85d : Datum :=
  { id := "bresnan1982_85d"
    source := ⟨"bresnan-1982", "(85d)"⟩
    language := "stan1293"
    primaryText := "He was struck blind by the vision."
    judgment := .acceptable
    paperFeatures := [("entry", "strike blind"), ("construction", "passive")] }

def ex_85e : Datum :=
  { id := "bresnan1982_85e"
    source := ⟨"bresnan-1982", "(85e)"⟩
    language := "stan1293"
    primaryText := "Mary was persuaded to leave by Frank."
    judgment := .acceptable
    paperFeatures := [("entry", "persuade"), ("construction", "passive")] }

def ex_86a : Datum :=
  { id := "bresnan1982_86a"
    source := ⟨"bresnan-1982", "(86a)"⟩
    language := "stan1293"
    primaryText := "His friends are struck by him as pompous."
    judgment := .ungrammatical
    paperFeatures := [("entry", "strike as"), ("construction", "passive")] }

def ex_86b : Datum :=
  { id := "bresnan1982_86b"
    source := ⟨"bresnan-1982", "(86b)"⟩
    language := "stan1293"
    primaryText := "Aunt Mary was made good little housekeepers by the boys."
    judgment := .ungrammatical
    paperFeatures := [("entry", "make for"), ("construction", "passive")] }

def ex_86c : Datum :=
  { id := "bresnan1982_86c"
    source := ⟨"bresnan-1982", "(86c)"⟩
    language := "stan1293"
    primaryText := "She was failed by Max as a husband."
    judgment := .ungrammatical
    paperFeatures := [("entry", "fail as"), ("construction", "passive")] }

def ex_86d : Datum :=
  { id := "bresnan1982_86d"
    source := ⟨"bresnan-1982", "(86d)"⟩
    language := "stan1293"
    primaryText := "He was struck by the vision as a beautiful revelation."
    judgment := .ungrammatical
    paperFeatures := [("entry", "strike as"), ("construction", "passive")] }

def ex_86e : Datum :=
  { id := "bresnan1982_86e"
    source := ⟨"bresnan-1982", "(86e)"⟩
    language := "stan1293"
    primaryText := "Frank was promised to leave by Mary."
    judgment := .ungrammatical
    paperFeatures := [("entry", "promise to"), ("construction", "passive")] }

def ex_87a : Datum :=
  { id := "bresnan1982_87a"
    source := ⟨"bresnan-1982", "(87a)"⟩
    language := "stan1293"
    primaryText := "John promised Mary to be on time."
    judgment := .acceptable
    paperFeatures := [("entry", "promise to"), ("construction", "active")] }

def ex_87b : Datum :=
  { id := "bresnan1982_87b"
    source := ⟨"bresnan-1982", "(87b)"⟩
    language := "stan1293"
    primaryText := "Mary was promised by John to be on time."
    judgment := .ungrammatical
    paperFeatures := [("entry", "promise to"), ("construction", "passive")] }

def ex_88a : Datum :=
  { id := "bresnan1982_88a"
    source := ⟨"bresnan-1982", "(88a)"⟩
    language := "stan1293"
    primaryText := "John promised Mary that he would be on time."
    judgment := .acceptable
    paperFeatures := [("entry", "promise that"), ("construction", "active")] }

def ex_88b : Datum :=
  { id := "bresnan1982_88b"
    source := ⟨"bresnan-1982", "(88b)"⟩
    language := "stan1293"
    primaryText := "Mary was promised by John that he would be on time."
    judgment := .acceptable
    paperFeatures := [("entry", "promise that"), ("construction", "passive")] }

def ex_90a : Datum :=
  { id := "bresnan1982_90a"
    source := ⟨"bresnan-1982", "(90a)"⟩
    language := "stan1293"
    primaryText := "Mary was never promised to be allowed to leave."
    judgment := .acceptable
    paperFeatures := [("entry", "promise that"), ("construction", "passive")] }

def ex_90b : Datum :=
  { id := "bresnan1982_90b"
    source := ⟨"bresnan-1982", "(90b)"⟩
    language := "stan1293"
    primaryText := "It was never promised to Mary to be allowed to leave."
    judgment := .acceptable
    paperFeatures := [("entry", "promise that"), ("construction", "extraposed")] }

def ex_90c : Datum :=
  { id := "bresnan1982_90c"
    source := ⟨"bresnan-1982", "(90c)"⟩
    language := "stan1293"
    primaryText := "To be allowed to leave was never promised to Mary."
    judgment := .acceptable
    paperFeatures := [("entry", "promise that"), ("construction", "clausal subject")] }

def ex_91a : Datum :=
  { id := "bresnan1982_91a"
    source := ⟨"bresnan-1982", "(91a)"⟩
    language := "stan1293"
    primaryText := "Mary was never promised that she would be allowed to leave."
    judgment := .acceptable
    paperFeatures := [("entry", "promise that"), ("construction", "passive")] }

def ex_91b : Datum :=
  { id := "bresnan1982_91b"
    source := ⟨"bresnan-1982", "(91b)"⟩
    language := "stan1293"
    primaryText := "It was never promised to Mary that she would be allowed to leave."
    judgment := .acceptable
    paperFeatures := [("entry", "promise that"), ("construction", "extraposed")] }

def ex_91c : Datum :=
  { id := "bresnan1982_91c"
    source := ⟨"bresnan-1982", "(91c)"⟩
    language := "stan1293"
    primaryText := "That she would be allowed to leave was never promised to Mary."
    judgment := .acceptable
    paperFeatures := [("entry", "promise that"), ("construction", "clausal subject")] }

def ex_92b : Datum :=
  { id := "bresnan1982_92b"
    source := ⟨"bresnan-1982", "(92b)"⟩
    language := "stan1293"
    primaryText := "It was promised to Mary to be on time."
    judgment := .ungrammatical
    paperFeatures := [("entry", "promise to"), ("construction", "extraposed")] }

def ex_92c : Datum :=
  { id := "bresnan1982_92c"
    source := ⟨"bresnan-1982", "(92c)"⟩
    language := "stan1293"
    primaryText := "To be on time was promised to Mary."
    judgment := .ungrammatical
    paperFeatures := [("entry", "promise to"), ("construction", "clausal subject")] }

def ex_121a : Datum :=
  { id := "bresnan1982_121a"
    source := ⟨"bresnan-1982", "(121a)"⟩
    language := "stan1293"
    primaryText := "Louise promised Tom to be on time."
    judgment := .acceptable
    paperFeatures := [("entry", "promise to"), ("construction", "active")] }

def ex_121b : Datum :=
  { id := "bresnan1982_121b"
    source := ⟨"bresnan-1982", "(121b)"⟩
    language := "stan1293"
    primaryText := "Louise promised to be on time."
    judgment := .acceptable
    paperFeatures := [("entry", "promise to"), ("construction", "object omitted")] }

def ex_122a : Datum :=
  { id := "bresnan1982_122a"
    source := ⟨"bresnan-1982", "(122a)"⟩
    language := "stan1293"
    primaryText := "Louise taught Tom to smoke."
    judgment := .acceptable
    paperFeatures := [("entry", "teach"), ("construction", "active")] }

def ex_122b : Datum :=
  { id := "bresnan1982_122b"
    source := ⟨"bresnan-1982", "(122b)"⟩
    language := "stan1293"
    primaryText := "Louise taught to smoke."
    judgment := .ungrammatical
    paperFeatures := [("entry", "teach"), ("construction", "object omitted")] }

def ex_123a : Datum :=
  { id := "bresnan1982_123a"
    source := ⟨"bresnan-1982", "(123a)"⟩
    language := "stan1293"
    primaryText := "Louise signaled Tom to follow her."
    judgment := .acceptable
    paperFeatures := [("entry", "signal"), ("construction", "active")] }

def ex_123b : Datum :=
  { id := "bresnan1982_123b"
    source := ⟨"bresnan-1982", "(123b)"⟩
    language := "stan1293"
    primaryText := "Louise signaled to follow her."
    judgment := .acceptable
    paperFeatures := [("entry", "signal"), ("construction", "object omitted")] }

def ex_124 : Datum :=
  { id := "bresnan1982_124"
    source := ⟨"bresnan-1982", "(124)"⟩
    language := "stan1293"
    primaryText := "Louise taught Tom for him to smoke."
    judgment := .ungrammatical
    paperFeatures := [("entry", "teach"), ("construction", "overt subject")] }

def ex_125 : Datum :=
  { id := "bresnan1982_125"
    source := ⟨"bresnan-1982", "(125)"⟩
    language := "stan1293"
    primaryText := "Louise signaled Tom for him to follow her."
    judgment := .acceptable
    paperFeatures := [("entry", "signal"), ("construction", "overt subject")] }

def ex_126c : Datum :=
  { id := "bresnan1982_126c"
    source := ⟨"bresnan-1982", "(126c)"⟩
    language := "stan1293"
    primaryText := "John called someone a fool."
    judgment := .acceptable
    paperFeatures := [("entry", "call"), ("construction", "active")] }

def ex_126d : Datum :=
  { id := "bresnan1982_126d"
    source := ⟨"bresnan-1982", "(126d)"⟩
    language := "stan1293"
    primaryText := "John called a fool."
    judgment := .ungrammatical
    paperFeatures := [("entry", "call"), ("construction", "object omitted")] }

def ex_127c : Datum :=
  { id := "bresnan1982_127c"
    source := ⟨"bresnan-1982", "(127c)"⟩
    language := "stan1293"
    primaryText := "John painted something black."
    judgment := .acceptable
    paperFeatures := [("entry", "paint"), ("construction", "active")] }

def ex_127d : Datum :=
  { id := "bresnan1982_127d"
    source := ⟨"bresnan-1982", "(127d)"⟩
    language := "stan1293"
    primaryText := "John painted black."
    judgment := .ungrammatical
    paperFeatures := [("entry", "paint"), ("construction", "object omitted")] }

def all : List Datum := [ex_83a, ex_83b, ex_83c, ex_83d, ex_83e, ex_84a, ex_84b, ex_84c, ex_84d, ex_84e, ex_85a, ex_85b, ex_85c, ex_85d, ex_85e, ex_86a, ex_86b, ex_86c, ex_86d, ex_86e, ex_87a, ex_87b, ex_88a, ex_88b, ex_90a, ex_90b, ex_90c, ex_91a, ex_91b, ex_91c, ex_92b, ex_92c, ex_121a, ex_121b, ex_122a, ex_122b, ex_123a, ex_123b, ex_124, ex_125, ex_126c, ex_126d, ex_127c, ex_127d]

/-- The lexical entry the example is built on, a verb with one of its complements. -/
inductive Entry where
  /-- regard as: *regard* with an object and an *as*-phrase -/
  | regard
  /-- make into: *make* of causing the object to have the property -/
  | makeInto
  /-- fail in: *fail* with an object and an *in*-phrase, as the source gives it -/
  | failIn
  /-- strike blind: *strike* of the effect of a blow -/
  | strikeBlind
  /-- persuade: *persuade* with an object and an infinitive -/
  | persuade
  /-- strike as: *strike* of the impression made on someone -/
  | strikeAs
  /-- make for: *make* of the subject's being something for someone -/
  | makeFor
  /-- fail as: *fail* with an object and an *as*-phrase -/
  | failAs
  /-- promise to: *promise* of committing oneself to act -/
  | promiseTo
  /-- promise that: *promise* of committing oneself to the transfer of a benefit -/
  | promiseThat
  /-- teach: *teach* with an object and an infinitive -/
  | teach
  /-- signal: *signal* with an object and an infinitive -/
  | signal
  /-- call: *call* with an object and a predicate nominal -/
  | call
  /-- paint: *paint* with an object and a predicate adjective -/
  | paint
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `entry`. -/
def entry (e : Datum) : Option Entry :=
  e.parse? "entry" [("regard as", .regard), ("make into", .makeInto), ("fail in", .failIn),
    ("strike blind", .strikeBlind), ("persuade", .persuade), ("strike as", .strikeAs),
    ("make for", .makeFor), ("fail as", .failAs), ("promise to", .promiseTo),
    ("promise that", .promiseThat), ("teach", .teach), ("signal", .signal), ("call", .call),
    ("paint", .paint)]

/-- The construction the entry stands in. -/
inductive Construction where
  /-- active: every argument expressed, the agent as the subject -/
  | active
  /-- passive: the passive, the agent unexpressed or in a *by*-phrase -/
  | passive
  /-- object omitted: the active with the object left unexpressed -/
  | omitted
  /-- extraposed: the passive with the complement extraposed and *it* as the subject -/
  | extraposed
  /-- clausal subject: the passive with the complement as the subject -/
  | clausalSubject
  /-- overt subject: the active, the complement having an expressed subject after *for* -/
  | overtSubject
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `construction`. -/
def construction (e : Datum) : Option Construction :=
  e.parse? "construction" [("active", .active), ("passive", .passive), ("object omitted", .omitted),
    ("extraposed", .extraposed), ("clausal subject", .clausalSubject),
    ("overt subject", .overtSubject)]

/-- The source's examples of passives and omitted objects of verbs with a complement. -/
inductive Example where
  | ex_83a
  | ex_83b
  | ex_83c
  | ex_83d
  | ex_83e
  | ex_84a
  | ex_84b
  | ex_84c
  | ex_84d
  | ex_84e
  | ex_85a
  | ex_85b
  | ex_85c
  | ex_85d
  | ex_85e
  | ex_86a
  | ex_86b
  | ex_86c
  | ex_86d
  | ex_86e
  | ex_87a
  | ex_87b
  | ex_88a
  | ex_88b
  | ex_90a
  | ex_90b
  | ex_90c
  | ex_91a
  | ex_91b
  | ex_91c
  | ex_92b
  | ex_92c
  | ex_121a
  | ex_121b
  | ex_122a
  | ex_122b
  | ex_123a
  | ex_123b
  | ex_124
  | ex_125
  | ex_126c
  | ex_126d
  | ex_127c
  | ex_127d
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_83a, .ex_83b, .ex_83c, .ex_83d, .ex_83e, .ex_84a, .ex_84b, .ex_84c, .ex_84d, .ex_84e,
    .ex_85a, .ex_85b, .ex_85c, .ex_85d, .ex_85e, .ex_86a, .ex_86b, .ex_86c, .ex_86d, .ex_86e,
    .ex_87a, .ex_87b, .ex_88a, .ex_88b, .ex_90a, .ex_90b, .ex_90c, .ex_91a, .ex_91b, .ex_91c,
    .ex_92b, .ex_92c, .ex_121a, .ex_121b, .ex_122a, .ex_122b, .ex_123a, .ex_123b, .ex_124,
    .ex_125, .ex_126c, .ex_126d, .ex_127c, .ex_127d]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_83a => _root_.Bresnan1982.Examples.ex_83a
  | .ex_83b => _root_.Bresnan1982.Examples.ex_83b
  | .ex_83c => _root_.Bresnan1982.Examples.ex_83c
  | .ex_83d => _root_.Bresnan1982.Examples.ex_83d
  | .ex_83e => _root_.Bresnan1982.Examples.ex_83e
  | .ex_84a => _root_.Bresnan1982.Examples.ex_84a
  | .ex_84b => _root_.Bresnan1982.Examples.ex_84b
  | .ex_84c => _root_.Bresnan1982.Examples.ex_84c
  | .ex_84d => _root_.Bresnan1982.Examples.ex_84d
  | .ex_84e => _root_.Bresnan1982.Examples.ex_84e
  | .ex_85a => _root_.Bresnan1982.Examples.ex_85a
  | .ex_85b => _root_.Bresnan1982.Examples.ex_85b
  | .ex_85c => _root_.Bresnan1982.Examples.ex_85c
  | .ex_85d => _root_.Bresnan1982.Examples.ex_85d
  | .ex_85e => _root_.Bresnan1982.Examples.ex_85e
  | .ex_86a => _root_.Bresnan1982.Examples.ex_86a
  | .ex_86b => _root_.Bresnan1982.Examples.ex_86b
  | .ex_86c => _root_.Bresnan1982.Examples.ex_86c
  | .ex_86d => _root_.Bresnan1982.Examples.ex_86d
  | .ex_86e => _root_.Bresnan1982.Examples.ex_86e
  | .ex_87a => _root_.Bresnan1982.Examples.ex_87a
  | .ex_87b => _root_.Bresnan1982.Examples.ex_87b
  | .ex_88a => _root_.Bresnan1982.Examples.ex_88a
  | .ex_88b => _root_.Bresnan1982.Examples.ex_88b
  | .ex_90a => _root_.Bresnan1982.Examples.ex_90a
  | .ex_90b => _root_.Bresnan1982.Examples.ex_90b
  | .ex_90c => _root_.Bresnan1982.Examples.ex_90c
  | .ex_91a => _root_.Bresnan1982.Examples.ex_91a
  | .ex_91b => _root_.Bresnan1982.Examples.ex_91b
  | .ex_91c => _root_.Bresnan1982.Examples.ex_91c
  | .ex_92b => _root_.Bresnan1982.Examples.ex_92b
  | .ex_92c => _root_.Bresnan1982.Examples.ex_92c
  | .ex_121a => _root_.Bresnan1982.Examples.ex_121a
  | .ex_121b => _root_.Bresnan1982.Examples.ex_121b
  | .ex_122a => _root_.Bresnan1982.Examples.ex_122a
  | .ex_122b => _root_.Bresnan1982.Examples.ex_122b
  | .ex_123a => _root_.Bresnan1982.Examples.ex_123a
  | .ex_123b => _root_.Bresnan1982.Examples.ex_123b
  | .ex_124 => _root_.Bresnan1982.Examples.ex_124
  | .ex_125 => _root_.Bresnan1982.Examples.ex_125
  | .ex_126c => _root_.Bresnan1982.Examples.ex_126c
  | .ex_126d => _root_.Bresnan1982.Examples.ex_126d
  | .ex_127c => _root_.Bresnan1982.Examples.ex_127c
  | .ex_127d => _root_.Bresnan1982.Examples.ex_127d

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Bresnan1982.Examples.all := rfl

/-- The value the example records under `entry`. -/
def Example.entry : Example → Option Entry
  | .ex_83a => some .regard
  | .ex_83b => some .makeInto
  | .ex_83c => some .failIn
  | .ex_83d => some .strikeBlind
  | .ex_83e => some .persuade
  | .ex_84a => some .strikeAs
  | .ex_84b => some .makeFor
  | .ex_84c => some .failAs
  | .ex_84d => some .strikeAs
  | .ex_84e => some .promiseTo
  | .ex_85a => some .regard
  | .ex_85b => some .makeInto
  | .ex_85c => some .failIn
  | .ex_85d => some .strikeBlind
  | .ex_85e => some .persuade
  | .ex_86a => some .strikeAs
  | .ex_86b => some .makeFor
  | .ex_86c => some .failAs
  | .ex_86d => some .strikeAs
  | .ex_86e => some .promiseTo
  | .ex_87a => some .promiseTo
  | .ex_87b => some .promiseTo
  | .ex_88a => some .promiseThat
  | .ex_88b => some .promiseThat
  | .ex_90a => some .promiseThat
  | .ex_90b => some .promiseThat
  | .ex_90c => some .promiseThat
  | .ex_91a => some .promiseThat
  | .ex_91b => some .promiseThat
  | .ex_91c => some .promiseThat
  | .ex_92b => some .promiseTo
  | .ex_92c => some .promiseTo
  | .ex_121a => some .promiseTo
  | .ex_121b => some .promiseTo
  | .ex_122a => some .teach
  | .ex_122b => some .teach
  | .ex_123a => some .signal
  | .ex_123b => some .signal
  | .ex_124 => some .teach
  | .ex_125 => some .signal
  | .ex_126c => some .call
  | .ex_126d => some .call
  | .ex_127c => some .paint
  | .ex_127d => some .paint

theorem Example.entry_datum :
    ∀ x : Example, _root_.Bresnan1982.Examples.entry x.datum = x.entry := by
  decide +kernel

/-- The value the example records under `construction`. -/
def Example.construction : Example → Option Construction
  | .ex_83a => some .active
  | .ex_83b => some .active
  | .ex_83c => some .active
  | .ex_83d => some .active
  | .ex_83e => some .active
  | .ex_84a => some .active
  | .ex_84b => some .active
  | .ex_84c => some .active
  | .ex_84d => some .active
  | .ex_84e => some .active
  | .ex_85a => some .passive
  | .ex_85b => some .passive
  | .ex_85c => some .passive
  | .ex_85d => some .passive
  | .ex_85e => some .passive
  | .ex_86a => some .passive
  | .ex_86b => some .passive
  | .ex_86c => some .passive
  | .ex_86d => some .passive
  | .ex_86e => some .passive
  | .ex_87a => some .active
  | .ex_87b => some .passive
  | .ex_88a => some .active
  | .ex_88b => some .passive
  | .ex_90a => some .passive
  | .ex_90b => some .extraposed
  | .ex_90c => some .clausalSubject
  | .ex_91a => some .passive
  | .ex_91b => some .extraposed
  | .ex_91c => some .clausalSubject
  | .ex_92b => some .extraposed
  | .ex_92c => some .clausalSubject
  | .ex_121a => some .active
  | .ex_121b => some .omitted
  | .ex_122a => some .active
  | .ex_122b => some .omitted
  | .ex_123a => some .active
  | .ex_123b => some .omitted
  | .ex_124 => some .overtSubject
  | .ex_125 => some .overtSubject
  | .ex_126c => some .active
  | .ex_126d => some .omitted
  | .ex_127c => some .active
  | .ex_127d => some .omitted

theorem Example.construction_datum :
    ∀ x : Example, _root_.Bresnan1982.Examples.construction x.datum = x.construction := by
  decide +kernel

end Bresnan1982.Examples
