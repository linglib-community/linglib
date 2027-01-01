module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Nilsen2003` — typed example data

Auto-generated from `Linglib/Data/Examples/Nilsen2003.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Nilsen2003.Examples`.
-/

@[expose] public section

namespace Nilsen2003.Examples

def ex_4a : Datum :=
  { id := "nilsen2003_4a"
    source := ⟨"nilsen-2003", "(4a)"⟩
    language := "norw1258"
    primaryText := "Ståle har muligens ikke spist hvetekakene sine."
    glossedWords := [⟨['S', 't', 'å', 'l', 'e'], ['S'], [⟨['S', 't', 'å', 'l', 'e'], ['S'], none⟩]⟩, ⟨['h', 'a', 'r'], ['h', 'a', 's'], [⟨['h', 'a', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], [⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], none⟩]⟩, ⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], [⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], none⟩]⟩, ⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], [⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'v', 'e', 't', 'e', 'k', 'a', 'k', 'e', 'n', 'e'], ['t', 'h', 'e', '-', 'w', 'h', 'e', 'a', 't', 'i', 'e', 's'], []⟩, ⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], [⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("expression", "possibly"), ("expression", "not")] }

def ex_4b : Datum :=
  { id := "nilsen2003_4b"
    source := ⟨"nilsen-2003", "(4b)"⟩
    language := "norw1258"
    primaryText := "Ståle har ikke muligens spist hvetekakene sine."
    glossedWords := [⟨['S', 't', 'å', 'l', 'e'], ['S'], [⟨['S', 't', 'å', 'l', 'e'], ['S'], none⟩]⟩, ⟨['h', 'a', 'r'], ['h', 'a', 's'], [⟨['h', 'a', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], [⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], none⟩]⟩, ⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], [⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], none⟩]⟩, ⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], [⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'v', 'e', 't', 'e', 'k', 'a', 'k', 'e', 'n', 'e'], ['t', 'h', 'e', '-', 'w', 'h', 'e', 'a', 't', 'i', 'e', 's'], []⟩, ⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], [⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("expression", "not"), ("expression", "possibly")] }

def ex_5a : Datum :=
  { id := "nilsen2003_5a"
    source := ⟨"nilsen-2003", "(5a)"⟩
    language := "norw1258"
    primaryText := "Ståle hadde ikke alltid spist hvetekakene sine."
    glossedWords := [⟨['S', 't', 'å', 'l', 'e'], ['S'], [⟨['S', 't', 'å', 'l', 'e'], ['S'], none⟩]⟩, ⟨['h', 'a', 'd', 'd', 'e'], ['h', 'a', 'd'], [⟨['h', 'a', 'd', 'd', 'e'], ['h', 'a', 'd'], none⟩]⟩, ⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], [⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], none⟩]⟩, ⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], [⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'v', 'e', 't', 'e', 'k', 'a', 'k', 'e', 'n', 'e'], ['t', 'h', 'e', '-', 'w', 'h', 'e', 'a', 't', 'i', 'e', 's'], []⟩, ⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], [⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("expression", "not"), ("expression", "always")] }

def ex_5b : Datum :=
  { id := "nilsen2003_5b"
    source := ⟨"nilsen-2003", "(5b)"⟩
    language := "norw1258"
    primaryText := "Ståle hadde alltid ikke spist hvetekakene sine."
    glossedWords := [⟨['S', 't', 'å', 'l', 'e'], ['S'], [⟨['S', 't', 'å', 'l', 'e'], ['S'], none⟩]⟩, ⟨['h', 'a', 'd', 'd', 'e'], ['h', 'a', 'd'], [⟨['h', 'a', 'd', 'd', 'e'], ['h', 'a', 'd'], none⟩]⟩, ⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], [⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], none⟩]⟩, ⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], [⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'v', 'e', 't', 'e', 'k', 'a', 'k', 'e', 'n', 'e'], ['t', 'h', 'e', '-', 'w', 'h', 'e', 'a', 't', 'i', 'e', 's'], []⟩, ⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], [⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("expression", "always"), ("expression", "not")] }

def ex_6a : Datum :=
  { id := "nilsen2003_6a"
    source := ⟨"nilsen-2003", "(6a)"⟩
    language := "stan1293"
    primaryText := "This is a fun, free game where you're always possibly a click away from winning $1000!"
    judgment := .acceptable
    paperFeatures := [("expression", "always"), ("expression", "possibly")] }

def ex_6b : Datum :=
  { id := "nilsen2003_6b"
    source := ⟨"nilsen-2003", "(6b)"⟩
    language := "stan1293"
    primaryText := "This is a fun, free game where you're never possibly further than a click away from winning $1000!"
    judgment := .questionable
    paperFeatures := [("expression", "never"), ("expression", "possibly")] }

def ex_7a : Datum :=
  { id := "nilsen2003_7a"
    source := ⟨"nilsen-2003", "(7a)"⟩
    language := "norw1258"
    primaryText := "Dette er et morsomt, gratis spill hvor spillerne alltid muligens er et klikk fra å vinne $1000!"
    glossedWords := [⟨['D', 'e', 't', 't', 'e'], ['t', 'h', 'i', 's'], [⟨['D', 'e', 't', 't', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['e', 'r'], ['i', 's'], [⟨['e', 'r'], ['i', 's'], none⟩]⟩, ⟨['e', 't'], ['a'], [⟨['e', 't'], ['a'], none⟩]⟩, ⟨['m', 'o', 'r', 's', 'o', 'm', 't', ','], ['f', 'u', 'n'], [⟨['m', 'o', 'r', 's', 'o', 'm', 't'], ['f', 'u', 'n'], none⟩]⟩, ⟨['g', 'r', 'a', 't', 'i', 's'], ['f', 'r', 'e', 'e'], [⟨['g', 'r', 'a', 't', 'i', 's'], ['f', 'r', 'e', 'e'], none⟩]⟩, ⟨['s', 'p', 'i', 'l', 'l'], ['g', 'a', 'm', 'e'], [⟨['s', 'p', 'i', 'l', 'l'], ['g', 'a', 'm', 'e'], none⟩]⟩, ⟨['h', 'v', 'o', 'r'], ['w', 'h', 'e', 'r', 'e'], [⟨['h', 'v', 'o', 'r'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['s', 'p', 'i', 'l', 'l', 'e', 'r', 'n', 'e'], ['t', 'h', 'e', '-', 'p', 'l', 'a', 'y', 'e', 'r', 's'], []⟩, ⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], [⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], none⟩]⟩, ⟨['e', 'r'], ['a', 'r', 'e'], [⟨['e', 'r'], ['a', 'r', 'e'], none⟩]⟩, ⟨['e', 't'], ['o', 'n', 'e'], [⟨['e', 't'], ['o', 'n', 'e'], none⟩]⟩, ⟨['k', 'l', 'i', 'k', 'k'], ['c', 'l', 'i', 'c', 'k'], [⟨['k', 'l', 'i', 'k', 'k'], ['c', 'l', 'i', 'c', 'k'], none⟩]⟩, ⟨['f', 'r', 'a'], ['f', 'r', 'o', 'm'], [⟨['f', 'r', 'a'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['å'], ['t', 'o'], [⟨['å'], ['t', 'o'], none⟩]⟩, ⟨['v', 'i', 'n', 'n', 'e'], ['w', 'i', 'n'], [⟨['v', 'i', 'n', 'n', 'e'], ['w', 'i', 'n'], none⟩]⟩, ⟨['$', '1', '0', '0', '0'], ['$', '1', '0', '0', '0'], [⟨['$', '1', '0', '0', '0'], ['$', '1', '0', '0', '0'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("expression", "always"), ("expression", "possibly")] }

def ex_7b : Datum :=
  { id := "nilsen2003_7b"
    source := ⟨"nilsen-2003", "(7b)"⟩
    language := "norw1258"
    primaryText := "Dette er et morsomt, gratis spill hvor spillerne aldri muligens er lenger enn et klikk fra å vinne $1000!"
    glossedWords := [⟨['D', 'e', 't', 't', 'e'], ['t', 'h', 'i', 's'], [⟨['D', 'e', 't', 't', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['e', 'r'], ['i', 's'], [⟨['e', 'r'], ['i', 's'], none⟩]⟩, ⟨['e', 't'], ['a'], [⟨['e', 't'], ['a'], none⟩]⟩, ⟨['m', 'o', 'r', 's', 'o', 'm', 't', ','], ['f', 'u', 'n'], [⟨['m', 'o', 'r', 's', 'o', 'm', 't'], ['f', 'u', 'n'], none⟩]⟩, ⟨['g', 'r', 'a', 't', 'i', 's'], ['f', 'r', 'e', 'e'], [⟨['g', 'r', 'a', 't', 'i', 's'], ['f', 'r', 'e', 'e'], none⟩]⟩, ⟨['s', 'p', 'i', 'l', 'l'], ['g', 'a', 'm', 'e'], [⟨['s', 'p', 'i', 'l', 'l'], ['g', 'a', 'm', 'e'], none⟩]⟩, ⟨['h', 'v', 'o', 'r'], ['w', 'h', 'e', 'r', 'e'], [⟨['h', 'v', 'o', 'r'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['s', 'p', 'i', 'l', 'l', 'e', 'r', 'n', 'e'], ['t', 'h', 'e', '-', 'p', 'l', 'a', 'y', 'e', 'r', 's'], []⟩, ⟨['a', 'l', 'd', 'r', 'i'], ['n', 'e', 'v', 'e', 'r'], [⟨['a', 'l', 'd', 'r', 'i'], ['n', 'e', 'v', 'e', 'r'], none⟩]⟩, ⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], [⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], none⟩]⟩, ⟨['e', 'r'], ['a', 'r', 'e'], [⟨['e', 'r'], ['a', 'r', 'e'], none⟩]⟩, ⟨['l', 'e', 'n', 'g', 'e', 'r'], ['f', 'u', 'r', 't', 'h', 'e', 'r'], [⟨['l', 'e', 'n', 'g', 'e', 'r'], ['f', 'u', 'r', 't', 'h', 'e', 'r'], none⟩]⟩, ⟨['e', 'n', 'n'], ['t', 'h', 'a', 'n'], [⟨['e', 'n', 'n'], ['t', 'h', 'a', 'n'], none⟩]⟩, ⟨['e', 't'], ['o', 'n', 'e'], [⟨['e', 't'], ['o', 'n', 'e'], none⟩]⟩, ⟨['k', 'l', 'i', 'k', 'k'], ['c', 'l', 'i', 'c', 'k'], [⟨['k', 'l', 'i', 'k', 'k'], ['c', 'l', 'i', 'c', 'k'], none⟩]⟩, ⟨['f', 'r', 'a'], ['f', 'r', 'o', 'm'], [⟨['f', 'r', 'a'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['å'], ['t', 'o'], [⟨['å'], ['t', 'o'], none⟩]⟩, ⟨['v', 'i', 'n', 'n', 'e'], ['w', 'i', 'n'], [⟨['v', 'i', 'n', 'n', 'e'], ['w', 'i', 'n'], none⟩]⟩, ⟨['$', '1', '0', '0', '0'], ['$', '1', '0', '0', '0'], [⟨['$', '1', '0', '0', '0'], ['$', '1', '0', '0', '0'], none⟩]⟩]
    judgment := .questionable
    paperFeatures := [("expression", "never"), ("expression", "possibly")] }

def ex_51a : Datum :=
  { id := "nilsen2003_51a"
    source := ⟨"nilsen-2003", "(51a)"⟩
    language := "stan1293"
    primaryText := "His retaliations killed or endangered innocents and often possibly had little effect in locating terrorists."
    judgment := .acceptable
    paperFeatures := [("expression", "often"), ("expression", "possibly")] }

def ex_51b : Datum :=
  { id := "nilsen2003_51b"
    source := ⟨"nilsen-2003", "(51b)"⟩
    language := "stan1293"
    primaryText := "His retaliations killed or endangered innocents and rarely possibly had an effect in locating terrorists."
    judgment := .questionable
    paperFeatures := [("expression", "rarely"), ("expression", "possibly")] }

def ex_54a : Datum :=
  { id := "nilsen2003_54a"
    source := ⟨"nilsen-2003", "(54a)"⟩
    language := "stan1293"
    primaryText := "In Wall Street, Enron was already allegedly going bankrupt."
    judgment := .acceptable
    paperFeatures := [("expression", "already"), ("expression", "allegedly")] }

def ex_54b : Datum :=
  { id := "nilsen2003_54b"
    source := ⟨"nilsen-2003", "(54b)"⟩
    language := "stan1293"
    primaryText := "In Wall Street, Enron was allegedly already going bankrupt."
    judgment := .acceptable
    paperFeatures := [("expression", "allegedly"), ("expression", "already")] }

def ex_55a : Datum :=
  { id := "nilsen2003_55a"
    source := ⟨"nilsen-2003", "(55a)"⟩
    language := "stan1293"
    primaryText := "On Wall Street, Enron was not yet allegedly going bankrupt."
    judgment := .questionable
    paperFeatures := [("expression", "not yet"), ("expression", "allegedly")] }

def ex_55b : Datum :=
  { id := "nilsen2003_55b"
    source := ⟨"nilsen-2003", "(55b)"⟩
    language := "stan1293"
    primaryText := "On Wall Street, Enron was allegedly not yet going bankrupt."
    judgment := .acceptable
    paperFeatures := [("expression", "allegedly"), ("expression", "not yet")] }

def ex_71a : Datum :=
  { id := "nilsen2003_71a"
    source := ⟨"nilsen-2003", "(71a)"⟩
    language := "stan1293"
    primaryText := "Jospin didn't possibly win."
    judgment := .ungrammatical
    paperFeatures := [("expression", "not"), ("expression", "possibly")] }

def ex_95 : Datum :=
  { id := "nilsen2003_95"
    source := ⟨"nilsen-2003", "(95)"⟩
    language := "stan1293"
    primaryText := "Stanley didn't possibly eat his wheaties."
    judgment := .questionable
    paperFeatures := [("expression", "not"), ("expression", "possibly")] }

def ex_96 : Datum :=
  { id := "nilsen2003_96"
    source := ⟨"nilsen-2003", "(96)"⟩
    language := "stan1293"
    primaryText := "Few students possibly ate their wheaties."
    judgment := .questionable
    paperFeatures := [("expression", "few students"), ("expression", "possibly")] }

def ex_98a : Datum :=
  { id := "nilsen2003_98a"
    source := ⟨"nilsen-2003", "(98a)"⟩
    language := "stan1293"
    primaryText := "This is a fun, free game where you're not possibly further than a click away from winning $1000!"
    judgment := .ungrammatical
    paperFeatures := [("expression", "not"), ("expression", "possibly")] }

def ex_98b : Datum :=
  { id := "nilsen2003_98b"
    source := ⟨"nilsen-2003", "(98b)"⟩
    language := "stan1293"
    primaryText := "This is a fun, free game where you're not always possibly a click away from winning $1000!"
    judgment := .acceptable
    paperFeatures := [("expression", "not"), ("expression", "always"), ("expression", "possibly")] }

def all : List Datum := [ex_4a, ex_4b, ex_5a, ex_5b, ex_6a, ex_6b, ex_7a, ex_7b, ex_51a, ex_51b, ex_54a, ex_54b, ex_55a, ex_55b, ex_71a, ex_95, ex_96, ex_98a, ex_98b]

/-- The adverbs and the quantified subject whose order is at issue, from left to right. -/
inductive Expression where
  /-- possibly: *muligens* ‘possibly’ -/
  | possibly
  /-- allegedly: *allegedly* -/
  | allegedly
  /-- not: *ikke* ‘not’ -/
  | negation
  /-- always: *alltid* ‘always’ -/
  | always
  /-- never: *aldri* ‘never’ -/
  | never
  /-- often: *often* -/
  | often
  /-- rarely: *rarely* -/
  | rarely
  /-- already: *already* -/
  | already
  /-- not yet: *not yet* -/
  | notYet
  /-- few students: the subject *few students* -/
  | few
  deriving DecidableEq, Repr, Fintype

/-- The values a row records under `expression`. -/
def expressions (e : Datum) : List Expression :=
  (e.features "expression").filterMap (List.lookup · [("possibly", .possibly), ("allegedly", .allegedly), ("not", .negation), ("always", .always),
    ("never", .never), ("often", .often), ("rarely", .rarely), ("already", .already),
    ("not yet", .notYet), ("few students", .few)])

/-- The examples of the thesis that order an adverb and a scope-bearing expression. -/
inductive Example where
  | ex_4a
  | ex_4b
  | ex_5a
  | ex_5b
  | ex_6a
  | ex_6b
  | ex_7a
  | ex_7b
  | ex_51a
  | ex_51b
  | ex_54a
  | ex_54b
  | ex_55a
  | ex_55b
  | ex_71a
  | ex_95
  | ex_96
  | ex_98a
  | ex_98b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_4a, .ex_4b, .ex_5a, .ex_5b, .ex_6a, .ex_6b, .ex_7a, .ex_7b, .ex_51a, .ex_51b, .ex_54a,
    .ex_54b, .ex_55a, .ex_55b, .ex_71a, .ex_95, .ex_96, .ex_98a, .ex_98b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_4a => _root_.Nilsen2003.Examples.ex_4a
  | .ex_4b => _root_.Nilsen2003.Examples.ex_4b
  | .ex_5a => _root_.Nilsen2003.Examples.ex_5a
  | .ex_5b => _root_.Nilsen2003.Examples.ex_5b
  | .ex_6a => _root_.Nilsen2003.Examples.ex_6a
  | .ex_6b => _root_.Nilsen2003.Examples.ex_6b
  | .ex_7a => _root_.Nilsen2003.Examples.ex_7a
  | .ex_7b => _root_.Nilsen2003.Examples.ex_7b
  | .ex_51a => _root_.Nilsen2003.Examples.ex_51a
  | .ex_51b => _root_.Nilsen2003.Examples.ex_51b
  | .ex_54a => _root_.Nilsen2003.Examples.ex_54a
  | .ex_54b => _root_.Nilsen2003.Examples.ex_54b
  | .ex_55a => _root_.Nilsen2003.Examples.ex_55a
  | .ex_55b => _root_.Nilsen2003.Examples.ex_55b
  | .ex_71a => _root_.Nilsen2003.Examples.ex_71a
  | .ex_95 => _root_.Nilsen2003.Examples.ex_95
  | .ex_96 => _root_.Nilsen2003.Examples.ex_96
  | .ex_98a => _root_.Nilsen2003.Examples.ex_98a
  | .ex_98b => _root_.Nilsen2003.Examples.ex_98b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Nilsen2003.Examples.all := rfl

/-- The values the example records under `expression`. -/
def Example.expressions : Example → List Expression
  | .ex_4a => [.possibly, .negation]
  | .ex_4b => [.negation, .possibly]
  | .ex_5a => [.negation, .always]
  | .ex_5b => [.always, .negation]
  | .ex_6a => [.always, .possibly]
  | .ex_6b => [.never, .possibly]
  | .ex_7a => [.always, .possibly]
  | .ex_7b => [.never, .possibly]
  | .ex_51a => [.often, .possibly]
  | .ex_51b => [.rarely, .possibly]
  | .ex_54a => [.already, .allegedly]
  | .ex_54b => [.allegedly, .already]
  | .ex_55a => [.notYet, .allegedly]
  | .ex_55b => [.allegedly, .notYet]
  | .ex_71a => [.negation, .possibly]
  | .ex_95 => [.negation, .possibly]
  | .ex_96 => [.few, .possibly]
  | .ex_98a => [.negation, .possibly]
  | .ex_98b => [.negation, .always, .possibly]

theorem Example.expressions_datum :
    ∀ x : Example, _root_.Nilsen2003.Examples.expressions x.datum = x.expressions := by
  decide +kernel

end Nilsen2003.Examples
