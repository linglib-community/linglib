module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `JereticEtAl2025` — typed example data

Auto-generated from `Linglib/Data/Examples/JereticEtAl2025.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace JereticEtAl2025.Examples`.
-/

@[expose] public section

namespace JereticEtAl2025.Examples

def jeretic2025_1a : Datum :=
  { id := "jeretic2025_1a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(1a)"⟩
    language := "stan1293"
    primaryText := "Lea broke all her arms."
    judgment := .unacceptable
    paperFeatures := [("slot", "universal"), ("marking", "plain")] }

def jeretic2025_1c : Datum :=
  { id := "jeretic2025_1c"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(1c)"⟩
    language := "stan1293"
    primaryText := "Lea broke both her arms."
    judgment := .acceptable
    paperFeatures := [("slot", "universal"), ("marking", "dual")] }

def jeretic2025_2a : Datum :=
  { id := "jeretic2025_2a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(2a)"⟩
    language := "stan1290"
    primaryText := "Léa s'est cassé tous les bras."
    judgment := .unacceptable
    paperFeatures := [("slot", "universal"), ("marking", "plain")] }

def jeretic2025_2b : Datum :=
  { id := "jeretic2025_2b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(2b)"⟩
    language := "stan1290"
    primaryText := "Léa s'est cassé les deux bras."
    judgment := .acceptable
    paperFeatures := [("slot", "universal"), ("marking", "dual")] }

def jeretic2025_6a : Datum :=
  { id := "jeretic2025_6a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(6a)"⟩
    language := "stan1293"
    primaryText := "None of the sides of this sheet of paper has been used."
    judgment := .unacceptable
    paperFeatures := [("slot", "negative"), ("marking", "plain")] }

def jeretic2025_6a_neither : Datum :=
  { id := "jeretic2025_6a_neither"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(6a)"⟩
    language := "stan1293"
    primaryText := "Neither of the sides of this sheet of paper has been used."
    judgment := .acceptable
    paperFeatures := [("slot", "negative"), ("marking", "dual")] }

def jeretic2025_6b : Datum :=
  { id := "jeretic2025_6b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(6b)"⟩
    language := "stan1290"
    primaryText := "Aucun des côtés de cette feuille n'a été utilisé."
    judgment := .acceptable
    paperFeatures := [("slot", "negative"), ("marking", "plain")] }

def jeretic2025_6c : Datum :=
  { id := "jeretic2025_6c"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(6c)"⟩
    language := "stan1295"
    primaryText := "Keine der Seiten dieses Blattes wurde verwendet."
    judgment := .acceptable
    paperFeatures := [("slot", "negative"), ("marking", "plain")] }

def jeretic2025_7a : Datum :=
  { id := "jeretic2025_7a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(7a)"⟩
    method := some .elicitation
    language := "icel1247"
    primaryText := "Á hvor-um handlegg-num brotna-ði hún?"
    judgment := .acceptable
    paperFeatures := [("slot", "which"), ("marking", "dual")] }

def jeretic2025_7b : Datum :=
  { id := "jeretic2025_7b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(7b)"⟩
    method := some .elicitation
    language := "icel1247"
    primaryText := "Á hvaða handlegg brotna-ði hún?"
    judgment := .marginal
    paperFeatures := [("slot", "which"), ("marking", "plain")] }

def jeretic2025_8a : Datum :=
  { id := "jeretic2025_8a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(8a)"⟩
    language := "nucl1643"
    primaryText := "Taroo-wa dotti-no ude-o o-tta-no?"
    judgment := .acceptable
    paperFeatures := [("slot", "which"), ("marking", "dual")] }

def jeretic2025_8b : Datum :=
  { id := "jeretic2025_8b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(8b)"⟩
    language := "nucl1643"
    primaryText := "Taroo-wa dono ude-o o-tta-no?"
    judgment := .unacceptable
    paperFeatures := [("slot", "which"), ("marking", "plain")] }

def jeretic2025_9a : Datum :=
  { id := "jeretic2025_9a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(9a)"⟩
    language := "nucl1643"
    primaryText := "Taroo-wa dotti-no ude-mo o-tta."
    judgment := .acceptable
    paperFeatures := [("slot", "each"), ("marking", "dual")] }

def jeretic2025_9b : Datum :=
  { id := "jeretic2025_9b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(9b)"⟩
    language := "nucl1643"
    primaryText := "Taroo-wa dono ude-mo o-tta."
    judgment := .unacceptable
    paperFeatures := [("slot", "each"), ("marking", "plain")] }

def jeretic2025_10a : Datum :=
  { id := "jeretic2025_10a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(10a)"⟩
    language := "nucl1643"
    primaryText := "Taroo-wa dotti-no ude-ka-o o-tta."
    judgment := .acceptable
    paperFeatures := [("slot", "one"), ("marking", "dual")] }

def jeretic2025_10b : Datum :=
  { id := "jeretic2025_10b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(10b)"⟩
    language := "nucl1643"
    primaryText := "Taroo-wa dono ude-ka-o o-tta."
    judgment := .unacceptable
    paperFeatures := [("slot", "one"), ("marking", "plain")] }

def jeretic2025_11a : Datum :=
  { id := "jeretic2025_11a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(11a)"⟩
    language := "stan1293"
    primaryText := "Which arm hurts you?"
    judgment := .acceptable
    paperFeatures := [("slot", "which"), ("marking", "plain")] }

def jeretic2025_11b : Datum :=
  { id := "jeretic2025_11b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(11b)"⟩
    language := "stan1293"
    primaryText := "I have a problem with each arm."
    judgment := .acceptable
    paperFeatures := [("slot", "each"), ("marking", "plain")] }

def jeretic2025_11c : Datum :=
  { id := "jeretic2025_11c"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(11c)"⟩
    language := "stan1293"
    primaryText := "One arm hurts me."
    judgment := .acceptable
    paperFeatures := [("slot", "one"), ("marking", "plain")] }

def jeretic2025_12a : Datum :=
  { id := "jeretic2025_12a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(12a)"⟩
    language := "stan1290"
    primaryText := "Quel bras te fait mal?"
    judgment := .acceptable
    paperFeatures := [("slot", "which"), ("marking", "plain")] }

def jeretic2025_12b : Datum :=
  { id := "jeretic2025_12b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(12b)"⟩
    language := "stan1290"
    primaryText := "J'ai un problème à chaque bras."
    judgment := .acceptable
    paperFeatures := [("slot", "each"), ("marking", "plain")] }

def jeretic2025_12c : Datum :=
  { id := "jeretic2025_12c"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(12c)"⟩
    language := "stan1290"
    primaryText := "Un bras me fait mal."
    judgment := .acceptable
    paperFeatures := [("slot", "one"), ("marking", "plain")] }

def jeretic2025_80a : Datum :=
  { id := "jeretic2025_80a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(80a)"⟩
    language := "stan1293"
    primaryText := "She came twice to visit us, and she always brought us flowers."
    judgment := .unacceptable
    paperFeatures := [("slot", "always"), ("marking", "plain")] }

def jeretic2025_80b : Datum :=
  { id := "jeretic2025_80b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(80b)"⟩
    language := "stan1293"
    primaryText := "She came twice to visit us, and both times she brought us flowers."
    judgment := .acceptable
    paperFeatures := [("slot", "always"), ("marking", "dual")] }

def jeretic2025_81a : Datum :=
  { id := "jeretic2025_81a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(81a)"⟩
    language := "stan1290"
    primaryText := "Elle est venue deux fois nous rendre visite, et elle nous a toujours apporté des fleurs."
    judgment := .acceptable
    paperFeatures := [("slot", "always"), ("marking", "plain")] }

def jeretic2025_83a : Datum :=
  { id := "jeretic2025_83a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(83a)"⟩
    language := "stan1295"
    primaryText := "Sie hat uns zweimal besucht und uns immer Blumen mitgebracht."
    judgment := .unacceptable
    paperFeatures := [("slot", "always"), ("marking", "plain")] }

def jeretic2025_83b : Datum :=
  { id := "jeretic2025_83b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(83b)"⟩
    language := "nucl1643"
    primaryText := "Kanozyo-wa watasi-tati-o ni-kai tazunete-kite, itu-mo hana-o motte-kita."
    judgment := .unacceptable
    paperFeatures := [("slot", "always"), ("marking", "plain")] }

def jeretic2025_85 : Datum :=
  { id := "jeretic2025_85"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(85)"⟩
    language := "nucl1643"
    primaryText := "Kanozyo-wa watasi-tati-o ni-kai tazunete-kite, ni-kai hana-o motte-kita."
    judgment := .acceptable
    paperFeatures := [("slot", "always"), ("marking", "dual")] }

def jeretic2025_36 : Datum :=
  { id := "jeretic2025_36"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(36)"⟩
    language := "slov1268"
    primaryText := "Računalnik-a sta pokvarjen-a"
    judgment := .acceptable
    paperFeatures := [("slot", "definite"), ("marking", "dual")] }

def jeretic2025_25a : Datum :=
  { id := "jeretic2025_25a"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(25a)"⟩
    language := "stan1290"
    primaryText := "Tous les verres sont pleins."
    judgment := .acceptable }

def jeretic2025_25b : Datum :=
  { id := "jeretic2025_25b"
    source := ⟨"jeretic-bassi-gonzalez-yatsushiro-meyer-sauerland-2025", "(25b)"⟩
    language := "stan1290"
    primaryText := "Les deux verres sont pleins."
    judgment := .acceptable }

def all : List Datum := [jeretic2025_1a, jeretic2025_1c, jeretic2025_2a, jeretic2025_2b, jeretic2025_6a, jeretic2025_6a_neither, jeretic2025_6b, jeretic2025_6c, jeretic2025_7a, jeretic2025_7b, jeretic2025_8a, jeretic2025_8b, jeretic2025_9a, jeretic2025_9b, jeretic2025_10a, jeretic2025_10b, jeretic2025_11a, jeretic2025_11b, jeretic2025_11c, jeretic2025_12a, jeretic2025_12b, jeretic2025_12c, jeretic2025_80a, jeretic2025_80b, jeretic2025_81a, jeretic2025_83a, jeretic2025_83b, jeretic2025_85, jeretic2025_36, jeretic2025_25a, jeretic2025_25b]

/-- The quantificational expressions the paper compares across languages. -/
inductive Slot where
  /-- universal: the universal quantifier over a definite plural, *all* and *tous* -/
  | universal
  /-- negative: the negative quantifier, *no* and *aucun* -/
  | negative
  /-- which: the interrogative determiner -/
  | which
  /-- each: the distributive universal -/
  | each
  /-- one: the existential -/
  | one
  /-- always: the universal quantifier over times -/
  | always
  /-- definite: the plural definite description -/
  | definite
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `slot`. -/
def slot (e : Datum) : Option Slot :=
  e.parse? "slot" [("universal", .universal), ("negative", .negative), ("which", .which), ("each", .each),
    ("one", .one), ("always", .always), ("definite", .definite)]

/-- Whether the expression of the slot is the plain one or one that expresses duality. -/
inductive Marking where
  /-- plain: the expression unmarked for the size of its domain -/
  | plain
  /-- dual: a dual item or a phrase with the numeral *two* -/
  | dual
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `marking`. -/
def marking (e : Datum) : Option Marking :=
  e.parse? "marking" [("plain", .plain), ("dual", .dual)]

end JereticEtAl2025.Examples
