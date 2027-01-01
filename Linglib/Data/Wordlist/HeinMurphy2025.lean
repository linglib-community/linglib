module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `HeinMurphy2025`: word forms

Auto-generated from `Linglib/Data/Wordlist/HeinMurphy2025.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
HeinMurphy2025.Wordlist`.
-/

@[expose] public section

namespace HeinMurphy2025.Wordlist

open CLDF.Wordlist

/-- The features of a cell, its Universal Dependencies features. -/
abbrev Features := UD.MorphFeatures

/-- The cells of the source's tables. -/
inductive Cell where
  /-- The NOM cell, `Case=Nom|Number=Sing`. -/
  | nom_sg
  /-- The ACC cell, `Case=Acc|Number=Sing`. -/
  | acc_sg
  /-- The GEN cell, `Case=Gen`. -/
  | gen
  /-- The ACC cell, `Case=Acc`. -/
  | acc
  /-- The DAT cell, `Case=Dat`. -/
  | dat
  deriving DecidableEq, Repr, Fintype

/-- The features of each cell. -/
def Cell.features : Cell → Features
  | .nom_sg => { case := ↑UD.Case.Nom, number := ↑UD.Number.Sing }
  | .acc_sg => { case := ↑UD.Case.Acc, number := ↑UD.Number.Sing }
  | .gen => { case := ↑UD.Case.Gen }
  | .acc => { case := ↑UD.Case.Acc }
  | .dat => { case := ↑UD.Case.Dat }

/-- The cells, in the order of the data. -/
def Cell.all : List Cell := [.nom_sg, .acc_sg, .gen, .acc, .dat]

def Lexemes.bellum : CLDF.Wordlist.Lexeme :=
  { id := "bellum", languageId := "lati1261", parameterId := "war", label := "bellum",
    pos := ↑UD.UPOS.NOUN }

def Lexemes.servus : CLDF.Wordlist.Lexeme :=
  { id := "servus", languageId := "lati1261", parameterId := "slave", label := "servus",
    pos := ↑UD.UPOS.NOUN }

def Lexemes.vulgus : CLDF.Wordlist.Lexeme :=
  { id := "vulgus", languageId := "lati1261", parameterId := "crowd", label := "vulgus",
    pos := ↑UD.UPOS.NOUN }

def Lexemes.house : CLDF.Wordlist.Lexeme :=
  { id := "house", languageId := "bona1250", parameterId := "house", label := "labčoŋ",
    pos := ↑UD.UPOS.NOUN }

def Lexemes.he : CLDF.Wordlist.Lexeme :=
  { id := "he", languageId := "bona1250", parameterId := "he", label := "ndžaŋ",
    pos := ↑UD.UPOS.PRON }

/-- The lexemes of the data. -/
inductive Lexeme where
  | bellum
  | servus
  | vulgus
  | house
  | he
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .bellum => Lexemes.bellum
  | .servus => Lexemes.servus
  | .vulgus => Lexemes.vulgus
  | .house => Lexemes.house
  | .he => Lexemes.he

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.bellum, .servus, .vulgus, .house, .he]

def bellum_nom_sg : Form Cell :=
  { id := "heinMurphy2025_bellum_nom_sg"
    lexeme := Lexemes.bellum
    cell := .nom_sg
    form := "bellum"
    morphs := ["bell", "um"]
    source := [
      ⟨"hein-murphy-2025", "(35)"⟩
    ] }

def bellum_acc_sg : Form Cell :=
  { id := "heinMurphy2025_bellum_acc_sg"
    lexeme := Lexemes.bellum
    cell := .acc_sg
    form := "bellum"
    morphs := ["bell", "um"]
    source := [
      ⟨"hein-murphy-2025", "(35)"⟩
    ] }

def servus_nom_sg : Form Cell :=
  { id := "heinMurphy2025_servus_nom_sg"
    lexeme := Lexemes.servus
    cell := .nom_sg
    form := "servus"
    morphs := ["serv", "us"]
    source := [
      ⟨"hein-murphy-2025", "(35)"⟩
    ] }

def servus_acc_sg : Form Cell :=
  { id := "heinMurphy2025_servus_acc_sg"
    lexeme := Lexemes.servus
    cell := .acc_sg
    form := "servum"
    morphs := ["serv", "um"]
    source := [
      ⟨"hein-murphy-2025", "(35)"⟩
    ] }

def vulgus_nom_sg : Form Cell :=
  { id := "heinMurphy2025_vulgus_nom_sg"
    lexeme := Lexemes.vulgus
    cell := .nom_sg
    form := "vulgus"
    morphs := ["vulg", "us"]
    source := [
      ⟨"hein-murphy-2025", "(35)"⟩
    ] }

def vulgus_acc_sg : Form Cell :=
  { id := "heinMurphy2025_vulgus_acc_sg"
    lexeme := Lexemes.vulgus
    cell := .acc_sg
    form := "vulgus"
    morphs := ["vulg", "us"]
    source := [
      ⟨"hein-murphy-2025", "(35)"⟩
    ] }

def house_gen : Form Cell :=
  { id := "heinMurphy2025_house_gen"
    lexeme := Lexemes.house
    cell := .gen
    form := "labčoŋne"
    morphs := ["labčoŋ", "ne"]
    source := [
      ⟨"hein-murphy-2025", "(20)"⟩
    ] }

def house_acc : Form Cell :=
  { id := "heinMurphy2025_house_acc"
    lexeme := Lexemes.house
    cell := .acc
    form := "labčoŋne"
    morphs := ["labčoŋ", "ne"]
    source := [
      ⟨"hein-murphy-2025", "(20)"⟩
    ] }

def house_dat : Form Cell :=
  { id := "heinMurphy2025_house_dat"
    lexeme := Lexemes.house
    cell := .dat
    form := "labčoŋde"
    morphs := ["labčoŋ", "de"]
    source := [
      ⟨"hein-murphy-2025", "(20)"⟩
    ] }

def he_gen : Form Cell :=
  { id := "heinMurphy2025_he_gen"
    lexeme := Lexemes.he
    cell := .gen
    form := "ndžaŋne"
    morphs := ["ndžaŋ", "ne"]
    source := [
      ⟨"hein-murphy-2025", "(20)"⟩
    ] }

def he_acc : Form Cell :=
  { id := "heinMurphy2025_he_acc"
    lexeme := Lexemes.he
    cell := .acc
    form := "ndžaŋde"
    morphs := ["ndžaŋ", "de"]
    source := [
      ⟨"hein-murphy-2025", "(20)"⟩
    ] }

def he_dat : Form Cell :=
  { id := "heinMurphy2025_he_dat"
    lexeme := Lexemes.he
    cell := .dat
    form := "ndžaŋde"
    morphs := ["ndžaŋ", "de"]
    source := [
      ⟨"hein-murphy-2025", "(20)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .bellum => fun
    | .nom_sg => [Wordlist.bellum_nom_sg]
    | .acc_sg => [Wordlist.bellum_acc_sg]
    | _ => []
  | .servus => fun
    | .nom_sg => [Wordlist.servus_nom_sg]
    | .acc_sg => [Wordlist.servus_acc_sg]
    | _ => []
  | .vulgus => fun
    | .nom_sg => [Wordlist.vulgus_nom_sg]
    | .acc_sg => [Wordlist.vulgus_acc_sg]
    | _ => []
  | .house => fun
    | .gen => [Wordlist.house_gen]
    | .acc => [Wordlist.house_acc]
    | .dat => [Wordlist.house_dat]
    | _ => []
  | .he => fun
    | .gen => [Wordlist.he_gen]
    | .acc => [Wordlist.he_acc]
    | .dat => [Wordlist.he_dat]
    | _ => []

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.bellum, Lexemes.servus, Lexemes.vulgus,
  Lexemes.house, Lexemes.he]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [bellum_nom_sg, bellum_acc_sg, servus_nom_sg, servus_acc_sg,
  vulgus_nom_sg, vulgus_acc_sg, house_gen, house_acc, house_dat, he_gen, he_acc, he_dat]

/-- Every form a source marks, as marginal, questionable, unacceptable, or ungrammatical. -/
def marked : List (Form Cell) := []

end HeinMurphy2025.Wordlist
