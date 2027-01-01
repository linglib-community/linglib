module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `KeineBhatt2025` — typed example data

Auto-generated from `Linglib/Data/Examples/KeineBhatt2025.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace KeineBhatt2025.Examples`.
-/

@[expose] public section

namespace KeineBhatt2025.Examples

def ex_11 : Datum :=
  { id := "keinebhatt2025_11"
    source := ⟨"keine-bhatt-2025", "(11)"⟩
    language := "hind1269"
    primaryText := "Har laṛke-kii behin-ko us-ke dost-ne ḍããṭaa."
    glossedWords := [⟨['H', 'a', 'r'], ['e', 'v', 'e', 'r', 'y'], [⟨['H', 'a', 'r'], ['e', 'v', 'e', 'r', 'y'], none⟩]⟩, ⟨['l', 'a', 'ṛ', 'k', 'e', '-', 'k', 'i', 'i'], ['b', 'o', 'y', '-', 'g', 'e', 'n'], [⟨['l', 'a', 'ṛ', 'k', 'e'], ['b', 'o', 'y'], none⟩, ⟨['k', 'i', 'i'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['b', 'e', 'h', 'i', 'n', '-', 'k', 'o'], ['s', 'i', 's', 't', 'e', 'r', '-', 'a', 'c', 'c'], [⟨['b', 'e', 'h', 'i', 'n'], ['s', 'i', 's', 't', 'e', 'r'], none⟩, ⟨['k', 'o'], ['a', 'c', 'c'], some '-'⟩]⟩, ⟨['u', 's', '-', 'k', 'e'], ['h', 'e', '-', 'g', 'e', 'n'], [⟨['u', 's'], ['h', 'e'], none⟩, ⟨['k', 'e'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['d', 'o', 's', 't', '-', 'n', 'e'], ['f', 'r', 'i', 'e', 'n', 'd', '-', 'e', 'r', 'g'], [⟨['d', 'o', 's', 't'], ['f', 'r', 'i', 'e', 'n', 'd'], none⟩, ⟨['n', 'e'], ['e', 'r', 'g'], some '-'⟩]⟩, ⟨['ḍ', 'ã', 'ã', 'ṭ', 'a', 'a', '.'], ['s', 'c', 'o', 'l', 'd', 'e', 'd'], [⟨['ḍ', 'ã', 'ã', 'ṭ', 'a', 'a'], ['s', 'c', 'o', 'l', 'd', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "accusative scrambling"), ("pronoun", "inside an argument"), ("possessor", "quantifier")] }

def ex_12 : Datum :=
  { id := "keinebhatt2025_12"
    source := ⟨"keine-bhatt-2025", "(12)"⟩
    language := "hind1269"
    primaryText := "Har laṛke-kii behin-ko us-ne ḍããṭaa."
    glossedWords := [⟨['H', 'a', 'r'], ['e', 'v', 'e', 'r', 'y'], [⟨['H', 'a', 'r'], ['e', 'v', 'e', 'r', 'y'], none⟩]⟩, ⟨['l', 'a', 'ṛ', 'k', 'e', '-', 'k', 'i', 'i'], ['b', 'o', 'y', '-', 'g', 'e', 'n'], [⟨['l', 'a', 'ṛ', 'k', 'e'], ['b', 'o', 'y'], none⟩, ⟨['k', 'i', 'i'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['b', 'e', 'h', 'i', 'n', '-', 'k', 'o'], ['s', 'i', 's', 't', 'e', 'r', '-', 'a', 'c', 'c'], [⟨['b', 'e', 'h', 'i', 'n'], ['s', 'i', 's', 't', 'e', 'r'], none⟩, ⟨['k', 'o'], ['a', 'c', 'c'], some '-'⟩]⟩, ⟨['u', 's', '-', 'n', 'e'], ['h', 'e', '-', 'e', 'r', 'g'], [⟨['u', 's'], ['h', 'e'], none⟩, ⟨['n', 'e'], ['e', 'r', 'g'], some '-'⟩]⟩, ⟨['ḍ', 'ã', 'ã', 'ṭ', 'a', 'a', '.'], ['s', 'c', 'o', 'l', 'd', 'e', 'd'], [⟨['ḍ', 'ã', 'ã', 'ṭ', 'a', 'a'], ['s', 'c', 'o', 'l', 'd', 'e', 'd'], none⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("movement", "accusative scrambling"), ("pronoun", "argument"), ("possessor", "quantifier")] }

def ex_14a : Datum :=
  { id := "keinebhatt2025_14a"
    source := ⟨"keine-bhatt-2025", "(14a)"⟩
    language := "stan1293"
    primaryText := "Whose mother does he admire?"
    judgment := .unacceptable
    paperFeatures := [("movement", "English Ā-movement"), ("pronoun", "argument"), ("possessor", "quantifier")] }

def ex_14b : Datum :=
  { id := "keinebhatt2025_14b"
    source := ⟨"keine-bhatt-2025", "(14b)"⟩
    language := "stan1293"
    primaryText := "Whose mother do his friends admire?"
    judgment := .unacceptable
    paperFeatures := [("movement", "English Ā-movement"), ("pronoun", "inside an argument"), ("possessor", "quantifier")] }

def ex_15a : Datum :=
  { id := "keinebhatt2025_15a"
    source := ⟨"keine-bhatt-2025", "(15a)"⟩
    language := "stan1293"
    primaryText := "Every boy's mother seems to him to be a genius."
    judgment := .acceptable
    paperFeatures := [("movement", "English A-movement"), ("pronoun", "argument"), ("possessor", "quantifier")] }

def ex_15b : Datum :=
  { id := "keinebhatt2025_15b"
    source := ⟨"keine-bhatt-2025", "(15b)"⟩
    language := "stan1293"
    primaryText := "Every boy's mother seems to his friends to be a genius."
    judgment := .acceptable
    paperFeatures := [("movement", "English A-movement"), ("pronoun", "inside an argument"), ("possessor", "quantifier")] }

def ex_20b : Datum :=
  { id := "keinebhatt2025_20b"
    source := ⟨"keine-bhatt-2025", "(20b)"⟩
    language := "hind1269"
    primaryText := "Sita-ke bhaaii-ko us-ne ḍããṭaa."
    glossedWords := [⟨['S', 'i', 't', 'a', '-', 'k', 'e'], ['S', 'i', 't', 'a', '-', 'g', 'e', 'n'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩, ⟨['k', 'e'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['b', 'h', 'a', 'a', 'i', 'i', '-', 'k', 'o'], ['b', 'r', 'o', 't', 'h', 'e', 'r', '-', 'a', 'c', 'c'], [⟨['b', 'h', 'a', 'a', 'i', 'i'], ['b', 'r', 'o', 't', 'h', 'e', 'r'], none⟩, ⟨['k', 'o'], ['a', 'c', 'c'], some '-'⟩]⟩, ⟨['u', 's', '-', 'n', 'e'], ['s', 'h', 'e', '-', 'e', 'r', 'g'], [⟨['u', 's'], ['s', 'h', 'e'], none⟩, ⟨['n', 'e'], ['e', 'r', 'g'], some '-'⟩]⟩, ⟨['ḍ', 'ã', 'ã', 'ṭ', 'a', 'a', '.'], ['s', 'c', 'o', 'l', 'd', 'e', 'd'], [⟨['ḍ', 'ã', 'ã', 'ṭ', 'a', 'a'], ['s', 'c', 'o', 'l', 'd', 'e', 'd'], none⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("movement", "accusative scrambling"), ("pronoun", "argument"), ("possessor", "name")] }

def ex_21 : Datum :=
  { id := "keinebhatt2025_21"
    source := ⟨"keine-bhatt-2025", "(21)"⟩
    language := "hind1269"
    primaryText := "Sita-ke bhaaii-ko us-kii sahelii-ne ḍããṭaa."
    glossedWords := [⟨['S', 'i', 't', 'a', '-', 'k', 'e'], ['S', 'i', 't', 'a', '-', 'g', 'e', 'n'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩, ⟨['k', 'e'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['b', 'h', 'a', 'a', 'i', 'i', '-', 'k', 'o'], ['b', 'r', 'o', 't', 'h', 'e', 'r', '-', 'a', 'c', 'c'], [⟨['b', 'h', 'a', 'a', 'i', 'i'], ['b', 'r', 'o', 't', 'h', 'e', 'r'], none⟩, ⟨['k', 'o'], ['a', 'c', 'c'], some '-'⟩]⟩, ⟨['u', 's', '-', 'k', 'i', 'i'], ['s', 'h', 'e', '-', 'g', 'e', 'n'], [⟨['u', 's'], ['s', 'h', 'e'], none⟩, ⟨['k', 'i', 'i'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['s', 'a', 'h', 'e', 'l', 'i', 'i', '-', 'n', 'e'], ['f', 'e', 'm', 'a', 'l', 'e', '.', 'f', 'r', 'i', 'e', 'n', 'd', '-', 'e', 'r', 'g'], [⟨['s', 'a', 'h', 'e', 'l', 'i', 'i'], ['f', 'e', 'm', 'a', 'l', 'e', '.', 'f', 'r', 'i', 'e', 'n', 'd'], none⟩, ⟨['n', 'e'], ['e', 'r', 'g'], some '-'⟩]⟩, ⟨['ḍ', 'ã', 'ã', 'ṭ', 'a', 'a', '.'], ['s', 'c', 'o', 'l', 'd', 'e', 'd'], [⟨['ḍ', 'ã', 'ã', 'ṭ', 'a', 'a'], ['s', 'c', 'o', 'l', 'd', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "accusative scrambling"), ("pronoun", "inside an argument"), ("possessor", "name")] }

def ex_57 : Datum :=
  { id := "keinebhatt2025_57"
    source := ⟨"keine-bhatt-2025", "(57)"⟩
    language := "hind1269"
    primaryText := "Anu-kii beṭii use imaandaar lagtii hai."
    glossedWords := [⟨['A', 'n', 'u', '-', 'k', 'i', 'i'], ['A', 'n', 'u', '-', 'g', 'e', 'n'], [⟨['A', 'n', 'u'], ['A', 'n', 'u'], none⟩, ⟨['k', 'i', 'i'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['b', 'e', 'ṭ', 'i', 'i'], ['s', 'i', 's', 't', 'e', 'r'], [⟨['b', 'e', 'ṭ', 'i', 'i'], ['s', 'i', 's', 't', 'e', 'r'], none⟩]⟩, ⟨['u', 's', 'e'], ['h', 'e', 'r', '.', 'd', 'a', 't'], [⟨['u', 's', 'e'], ['h', 'e', 'r', '.', 'd', 'a', 't'], none⟩]⟩, ⟨['i', 'm', 'a', 'a', 'n', 'd', 'a', 'a', 'r'], ['h', 'o', 'n', 'e', 's', 't'], [⟨['i', 'm', 'a', 'a', 'n', 'd', 'a', 'a', 'r'], ['h', 'o', 'n', 'e', 's', 't'], none⟩]⟩, ⟨['l', 'a', 'g', 't', 'i', 'i'], ['s', 'e', 'e', 'm'], [⟨['l', 'a', 'g', 't', 'i', 'i'], ['s', 'e', 'e', 'm'], none⟩]⟩, ⟨['h', 'a', 'i', '.'], ['a', 'u', 'x'], [⟨['h', 'a', 'i'], ['a', 'u', 'x'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "nominative scrambling"), ("pronoun", "argument"), ("possessor", "name")] }

def ex_62 : Datum :=
  { id := "keinebhatt2025_62"
    source := ⟨"keine-bhatt-2025", "(62)"⟩
    language := "hind1269"
    primaryText := "Har laṛkii-kaa dost us-kii behin-ko imaandaar lagtaa hai."
    glossedWords := [⟨['H', 'a', 'r'], ['e', 'v', 'e', 'r', 'y'], [⟨['H', 'a', 'r'], ['e', 'v', 'e', 'r', 'y'], none⟩]⟩, ⟨['l', 'a', 'ṛ', 'k', 'i', 'i', '-', 'k', 'a', 'a'], ['g', 'i', 'r', 'l', '-', 'g', 'e', 'n'], [⟨['l', 'a', 'ṛ', 'k', 'i', 'i'], ['g', 'i', 'r', 'l'], none⟩, ⟨['k', 'a', 'a'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['d', 'o', 's', 't'], ['f', 'r', 'i', 'e', 'n', 'd'], [⟨['d', 'o', 's', 't'], ['f', 'r', 'i', 'e', 'n', 'd'], none⟩]⟩, ⟨['u', 's', '-', 'k', 'i', 'i'], ['s', '/', 'h', 'e', '-', 'g', 'e', 'n'], [⟨['u', 's'], ['s', '/', 'h', 'e'], none⟩, ⟨['k', 'i', 'i'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['b', 'e', 'h', 'i', 'n', '-', 'k', 'o'], ['s', 'i', 's', 't', 'e', 'r', '-', 'd', 'a', 't'], [⟨['b', 'e', 'h', 'i', 'n'], ['s', 'i', 's', 't', 'e', 'r'], none⟩, ⟨['k', 'o'], ['d', 'a', 't'], some '-'⟩]⟩, ⟨['i', 'm', 'a', 'a', 'n', 'd', 'a', 'a', 'r'], ['h', 'o', 'n', 'e', 's', 't'], [⟨['i', 'm', 'a', 'a', 'n', 'd', 'a', 'a', 'r'], ['h', 'o', 'n', 'e', 's', 't'], none⟩]⟩, ⟨['l', 'a', 'g', 't', 'a', 'a'], ['s', 'e', 'e', 'm'], [⟨['l', 'a', 'g', 't', 'a', 'a'], ['s', 'e', 'e', 'm'], none⟩]⟩, ⟨['h', 'a', 'i', '.'], ['a', 'u', 'x'], [⟨['h', 'a', 'i'], ['a', 'u', 'x'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "nominative scrambling"), ("pronoun", "inside an argument"), ("possessor", "quantifier")] }

def ex_63 : Datum :=
  { id := "keinebhatt2025_63"
    source := ⟨"keine-bhatt-2025", "(63)"⟩
    language := "hind1269"
    primaryText := "Har laṛkii-kaa dost use imaandaar lagtaa hai."
    glossedWords := [⟨['H', 'a', 'r'], ['e', 'v', 'e', 'r', 'y'], [⟨['H', 'a', 'r'], ['e', 'v', 'e', 'r', 'y'], none⟩]⟩, ⟨['l', 'a', 'ṛ', 'k', 'i', 'i', '-', 'k', 'a', 'a'], ['g', 'i', 'r', 'l', '-', 'g', 'e', 'n'], [⟨['l', 'a', 'ṛ', 'k', 'i', 'i'], ['g', 'i', 'r', 'l'], none⟩, ⟨['k', 'a', 'a'], ['g', 'e', 'n'], some '-'⟩]⟩, ⟨['d', 'o', 's', 't'], ['f', 'r', 'i', 'e', 'n', 'd'], [⟨['d', 'o', 's', 't'], ['f', 'r', 'i', 'e', 'n', 'd'], none⟩]⟩, ⟨['u', 's', 'e'], ['s', '/', 'h', 'e', '.', 'd', 'a', 't'], [⟨['u', 's', 'e'], ['s', '/', 'h', 'e', '.', 'd', 'a', 't'], none⟩]⟩, ⟨['i', 'm', 'a', 'a', 'n', 'd', 'a', 'a', 'r'], ['h', 'o', 'n', 'e', 's', 't'], [⟨['i', 'm', 'a', 'a', 'n', 'd', 'a', 'a', 'r'], ['h', 'o', 'n', 'e', 's', 't'], none⟩]⟩, ⟨['l', 'a', 'g', 't', 'a', 'a'], ['s', 'e', 'e', 'm'], [⟨['l', 'a', 'g', 't', 'a', 'a'], ['s', 'e', 'e', 'm'], none⟩]⟩, ⟨['h', 'a', 'i', '.'], ['a', 'u', 'x'], [⟨['h', 'a', 'i'], ['a', 'u', 'x'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "nominative scrambling"), ("pronoun", "argument"), ("possessor", "quantifier")] }

def all : List Datum := [ex_11, ex_12, ex_14a, ex_14b, ex_15a, ex_15b, ex_20b, ex_21, ex_57, ex_62, ex_63]

/-- The movements the paper compares. -/
inductive Movement where
  /-- accusative scrambling: Hindi scrambling of an object with accusative case -/
  | accusativeScrambling
  /-- nominative scrambling: Hindi scrambling of an internal argument with nominative case -/
  | nominativeScrambling
  /-- English A-movement: English A-movement -/
  | aMovement
  /-- English Ā-movement: English Ā-movement -/
  | aBarMovement
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `movement`. -/
def movement (e : Datum) : Option Movement :=
  e.parse? "movement" [("accusative scrambling", .accusativeScrambling),
    ("nominative scrambling", .nominativeScrambling), ("English A-movement", .aMovement),
    ("English Ā-movement", .aBarMovement)]

/-- Where the pronoun crossed by the movement is. -/
inductive Pronoun where
  /-- argument: the pronoun is itself the argument crossed -/
  | argument
  /-- inside an argument: the pronoun is the possessor of the argument crossed -/
  | inside
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `pronoun`. -/
def pronoun (e : Datum) : Option Pronoun :=
  e.parse? "pronoun" [("argument", .argument), ("inside an argument", .inside)]

/-- The possessor of the moved noun phrase. -/
inductive Possessor where
  /-- quantifier: a quantifier or a *wh*-phrase -/
  | quantifier
  /-- name: a name -/
  | name
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `possessor`. -/
def possessor (e : Datum) : Option Possessor :=
  e.parse? "possessor" [("quantifier", .quantifier), ("name", .name)]

/-- The paper's sentences in which a noun phrase with a possessor moves over a pronoun. -/
inductive Example where
  | ex_11
  | ex_12
  | ex_14a
  | ex_14b
  | ex_15a
  | ex_15b
  | ex_20b
  | ex_21
  | ex_57
  | ex_62
  | ex_63
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_11, .ex_12, .ex_14a, .ex_14b, .ex_15a, .ex_15b, .ex_20b, .ex_21, .ex_57, .ex_62, .ex_63]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_11 => _root_.KeineBhatt2025.Examples.ex_11
  | .ex_12 => _root_.KeineBhatt2025.Examples.ex_12
  | .ex_14a => _root_.KeineBhatt2025.Examples.ex_14a
  | .ex_14b => _root_.KeineBhatt2025.Examples.ex_14b
  | .ex_15a => _root_.KeineBhatt2025.Examples.ex_15a
  | .ex_15b => _root_.KeineBhatt2025.Examples.ex_15b
  | .ex_20b => _root_.KeineBhatt2025.Examples.ex_20b
  | .ex_21 => _root_.KeineBhatt2025.Examples.ex_21
  | .ex_57 => _root_.KeineBhatt2025.Examples.ex_57
  | .ex_62 => _root_.KeineBhatt2025.Examples.ex_62
  | .ex_63 => _root_.KeineBhatt2025.Examples.ex_63

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.KeineBhatt2025.Examples.all := rfl

/-- The value the example records under `movement`. -/
def Example.movement : Example → Option Movement
  | .ex_11 => some .accusativeScrambling
  | .ex_12 => some .accusativeScrambling
  | .ex_14a => some .aBarMovement
  | .ex_14b => some .aBarMovement
  | .ex_15a => some .aMovement
  | .ex_15b => some .aMovement
  | .ex_20b => some .accusativeScrambling
  | .ex_21 => some .accusativeScrambling
  | .ex_57 => some .nominativeScrambling
  | .ex_62 => some .nominativeScrambling
  | .ex_63 => some .nominativeScrambling

theorem Example.movement_datum :
    ∀ x : Example, _root_.KeineBhatt2025.Examples.movement x.datum = x.movement := by
  decide +kernel

/-- The value the example records under `pronoun`. -/
def Example.pronoun : Example → Option Pronoun
  | .ex_11 => some .inside
  | .ex_12 => some .argument
  | .ex_14a => some .argument
  | .ex_14b => some .inside
  | .ex_15a => some .argument
  | .ex_15b => some .inside
  | .ex_20b => some .argument
  | .ex_21 => some .inside
  | .ex_57 => some .argument
  | .ex_62 => some .inside
  | .ex_63 => some .argument

theorem Example.pronoun_datum :
    ∀ x : Example, _root_.KeineBhatt2025.Examples.pronoun x.datum = x.pronoun := by
  decide +kernel

/-- The value the example records under `possessor`. -/
def Example.possessor : Example → Option Possessor
  | .ex_11 => some .quantifier
  | .ex_12 => some .quantifier
  | .ex_14a => some .quantifier
  | .ex_14b => some .quantifier
  | .ex_15a => some .quantifier
  | .ex_15b => some .quantifier
  | .ex_20b => some .name
  | .ex_21 => some .name
  | .ex_57 => some .name
  | .ex_62 => some .quantifier
  | .ex_63 => some .quantifier

theorem Example.possessor_datum :
    ∀ x : Example, _root_.KeineBhatt2025.Examples.possessor x.datum = x.possessor := by
  decide +kernel

end KeineBhatt2025.Examples
