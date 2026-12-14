module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `BergenGoodman2015` — typed example data

Auto-generated from `Linglib/Data/Examples/BergenGoodman2015.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace BergenGoodman2015.Examples`.
-/

@[expose] public section

namespace BergenGoodman2015.Examples

def fragment_answer : Datum :=
  { id := "bergengoodman2015_fragment_answer"
    source := ⟨"bergen-goodman-2015", "(1)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Bob"
    glossedTokens := []
    context := "A: Who went to the movies?"
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("fragment", "Bob"), ("proposition", "Bob went to the movies")] }

def stressed_subject : Datum :=
  { id := "bergengoodman2015_stressed_subject"
    source := ⟨"bergen-goodman-2015", "(2)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "BOB went to the movies."
    glossedTokens := []
    context := "Q: Who went to the movies? (CAPS = prosodic stress)"
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stress", "subject"), ("reading", "exhaustive")] }

def unstressed_subject : Datum :=
  { id := "bergengoodman2015_unstressed_subject"
    source := ⟨"bergen-goodman-2015", "(2), unstressed"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Bob went to the movies."
    glossedTokens := []
    context := "Q: Who went to the movies?"
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("stress", "none"), ("reading", "nonExhaustive")] }

def all : List Datum := [fragment_answer, stressed_subject, unstressed_subject]

/-- The name a fragment answer to *Who went to the movies?* consists of. -/
inductive Name where
  /-- Alice: *Alice* -/
  | alice
  /-- Bob: *Bob* -/
  | bob
  /-- Nobody: *Nobody* -/
  | nobody
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `fragment`. -/
def fragment (e : Datum) : Option Name :=
  e.parse? "fragment" [("Alice", .alice), ("Bob", .bob), ("Nobody", .nobody)]

/-- The proposition a fragment answer expresses. -/
inductive Proposition where
  /-- Alice went to the movies: Alice went to the movies. -/
  | aliceWent
  /-- Bob went to the movies: Bob went to the movies. -/
  | bobWent
  /-- Nobody went to the movies: Nobody went to the movies. -/
  | nobodyWent
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `proposition`. -/
def proposition (e : Datum) : Option Proposition :=
  e.parse? "proposition" [("Alice went to the movies", .aliceWent), ("Bob went to the movies", .bobWent),
    ("Nobody went to the movies", .nobodyWent)]

/-- Where the answer carries prosodic stress. -/
inductive Stress where
  /-- subject: on the subject -/
  | subject
  /-- none: nowhere -/
  | unstressed
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `stress`. -/
def stress (e : Datum) : Option Stress :=
  e.parse? "stress" [("subject", .subject), ("none", .unstressed)]

/-- How the answer is read. -/
inductive Reading where
  /-- exhaustive: only the subject went -/
  | exhaustive
  /-- nonExhaustive: others may have gone as well -/
  | nonExhaustive
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `reading`. -/
def reading (e : Datum) : Option Reading :=
  e.parse? "reading" [("exhaustive", .exhaustive), ("nonExhaustive", .nonExhaustive)]

/-- The examples of the paper. -/
inductive Example where
  | fragment_answer
  | stressed_subject
  | unstressed_subject
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.fragment_answer, .stressed_subject, .unstressed_subject]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .fragment_answer => _root_.BergenGoodman2015.Examples.fragment_answer
  | .stressed_subject => _root_.BergenGoodman2015.Examples.stressed_subject
  | .unstressed_subject => _root_.BergenGoodman2015.Examples.unstressed_subject

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.BergenGoodman2015.Examples.all := rfl

/-- The value the example records under `fragment`. -/
def Example.fragment : Example → Option Name
  | .fragment_answer => some .bob
  | .stressed_subject => none
  | .unstressed_subject => none

theorem Example.fragment_datum :
    ∀ x : Example, _root_.BergenGoodman2015.Examples.fragment x.datum = x.fragment := by
  decide +kernel

/-- The value the example records under `proposition`. -/
def Example.proposition : Example → Option Proposition
  | .fragment_answer => some .bobWent
  | .stressed_subject => none
  | .unstressed_subject => none

theorem Example.proposition_datum :
    ∀ x : Example, _root_.BergenGoodman2015.Examples.proposition x.datum = x.proposition := by
  decide +kernel

/-- The value the example records under `stress`. -/
def Example.stress : Example → Option Stress
  | .fragment_answer => none
  | .stressed_subject => some .subject
  | .unstressed_subject => some .unstressed

theorem Example.stress_datum :
    ∀ x : Example, _root_.BergenGoodman2015.Examples.stress x.datum = x.stress := by
  decide +kernel

/-- The value the example records under `reading`. -/
def Example.reading : Example → Option Reading
  | .fragment_answer => none
  | .stressed_subject => some .exhaustive
  | .unstressed_subject => some .nonExhaustive

theorem Example.reading_datum :
    ∀ x : Example, _root_.BergenGoodman2015.Examples.reading x.datum = x.reading := by
  decide +kernel

end BergenGoodman2015.Examples
