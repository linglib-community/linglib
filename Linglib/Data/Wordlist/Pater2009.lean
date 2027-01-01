module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Pater2009`: word forms

Auto-generated from `Linglib/Data/Wordlist/Pater2009.json` by `scripts/gen_wordlist.py`. Do not edit
by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Pater2009.Wordlist`.
-/

@[expose] public section

namespace Pater2009.Wordlist

open CLDF.Wordlist

/-- The source's tables have no cells: a lexeme's forms stand in one unnamed cell. -/
abbrev Cell := Unit

def Lexemes.bagi_ : CLDF.Wordlist.Lexeme :=
  { id := "bagi_", languageId := "nucl1643", parameterId := "bagi_" }

def Lexemes.bogi_ : CLDF.Wordlist.Lexeme :=
  { id := "bogi_", languageId := "nucl1643", parameterId := "bogi_" }

def Lexemes.bobu : CLDF.Wordlist.Lexeme :=
  { id := "bobu", languageId := "nucl1643", parameterId := "bobu" }

def Lexemes.bagu : CLDF.Wordlist.Lexeme :=
  { id := "bagu", languageId := "nucl1643", parameterId := "bagu" }

def Lexemes.dagu : CLDF.Wordlist.Lexeme :=
  { id := "dagu", languageId := "nucl1643", parameterId := "dagu" }

def Lexemes.giga : CLDF.Wordlist.Lexeme :=
  { id := "giga", languageId := "nucl1643", parameterId := "giga" }

def Lexemes.web_u : CLDF.Wordlist.Lexeme :=
  { id := "web_u", languageId := "nucl1643", parameterId := "web_u" }

def Lexemes.wip_u : CLDF.Wordlist.Lexeme :=
  { id := "wip_u", languageId := "nucl1643", parameterId := "wip_u" }

def Lexemes.sunob_u : CLDF.Wordlist.Lexeme :=
  { id := "sunob_u", languageId := "nucl1643", parameterId := "sunob_u" }

def Lexemes.sutop_u : CLDF.Wordlist.Lexeme :=
  { id := "sutop_u", languageId := "nucl1643", parameterId := "sutop_u" }

def Lexemes.hab_uru : CLDF.Wordlist.Lexeme :=
  { id := "hab_uru", languageId := "nucl1643", parameterId := "hab_uru" }

def Lexemes.kap_uru : CLDF.Wordlist.Lexeme :=
  { id := "kap_uru", languageId := "nucl1643", parameterId := "kap_uru" }

def Lexemes.kid_o : CLDF.Wordlist.Lexeme :=
  { id := "kid_o", languageId := "nucl1643", parameterId := "kid_o" }

def Lexemes.kit_o : CLDF.Wordlist.Lexeme :=
  { id := "kit_o", languageId := "nucl1643", parameterId := "kit_o" }

def Lexemes.red_o : CLDF.Wordlist.Lexeme :=
  { id := "red_o", languageId := "nucl1643", parameterId := "red_o" }

def Lexemes.autoret_o : CLDF.Wordlist.Lexeme :=
  { id := "autoret_o", languageId := "nucl1643", parameterId := "autoret_o" }

def Lexemes.hed_o : CLDF.Wordlist.Lexeme :=
  { id := "hed_o", languageId := "nucl1643", parameterId := "hed_o" }

def Lexemes.met_o : CLDF.Wordlist.Lexeme :=
  { id := "met_o", languageId := "nucl1643", parameterId := "met_o" }

def Lexemes.gud_o : CLDF.Wordlist.Lexeme :=
  { id := "gud_o", languageId := "nucl1643", parameterId := "gud_o" }

def Lexemes.gut_o : CLDF.Wordlist.Lexeme :=
  { id := "gut_o", languageId := "nucl1643", parameterId := "gut_o" }

def Lexemes.bed_o : CLDF.Wordlist.Lexeme :=
  { id := "bed_o", languageId := "nucl1643", parameterId := "bed_o" }

def Lexemes.bet_o : CLDF.Wordlist.Lexeme :=
  { id := "bet_o", languageId := "nucl1643", parameterId := "bet_o" }

def Lexemes.dored_o : CLDF.Wordlist.Lexeme :=
  { id := "dored_o", languageId := "nucl1643", parameterId := "dored_o" }

def Lexemes.doret_o : CLDF.Wordlist.Lexeme :=
  { id := "doret_o", languageId := "nucl1643", parameterId := "doret_o" }

def Lexemes.bad_o : CLDF.Wordlist.Lexeme :=
  { id := "bad_o", languageId := "nucl1643", parameterId := "bad_o" }

def Lexemes.bat_o : CLDF.Wordlist.Lexeme :=
  { id := "bat_o", languageId := "nucl1643", parameterId := "bat_o" }

def Lexemes.deibid_o : CLDF.Wordlist.Lexeme :=
  { id := "deibid_o", languageId := "nucl1643", parameterId := "deibid_o" }

def Lexemes.deibit_o : CLDF.Wordlist.Lexeme :=
  { id := "deibit_o", languageId := "nucl1643", parameterId := "deibit_o" }

def Lexemes.dog_u : CLDF.Wordlist.Lexeme :=
  { id := "dog_u", languageId := "nucl1643", parameterId := "dog_u" }

def Lexemes.dok_u : CLDF.Wordlist.Lexeme :=
  { id := "dok_u", languageId := "nucl1643", parameterId := "dok_u" }

def Lexemes.bag_u : CLDF.Wordlist.Lexeme :=
  { id := "bag_u", languageId := "nucl1643", parameterId := "bag_u" }

def Lexemes.bak_u : CLDF.Wordlist.Lexeme :=
  { id := "bak_u", languageId := "nucl1643", parameterId := "bak_u" }

def Lexemes.bud_a : CLDF.Wordlist.Lexeme :=
  { id := "bud_a", languageId := "nucl1643", parameterId := "bud_a" }

def Lexemes.but_a : CLDF.Wordlist.Lexeme :=
  { id := "but_a", languageId := "nucl1643", parameterId := "but_a" }

def Lexemes.dorag_u : CLDF.Wordlist.Lexeme :=
  { id := "dorag_u", languageId := "nucl1643", parameterId := "dorag_u" }

def Lexemes.dorak_u : CLDF.Wordlist.Lexeme :=
  { id := "dorak_u", languageId := "nucl1643", parameterId := "dorak_u" }

def Lexemes.big_u : CLDF.Wordlist.Lexeme :=
  { id := "big_u", languageId := "nucl1643", parameterId := "big_u" }

def Lexemes.bik_u : CLDF.Wordlist.Lexeme :=
  { id := "bik_u", languageId := "nucl1643", parameterId := "bik_u" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | bagi_
  | bogi_
  | bobu
  | bagu
  | dagu
  | giga
  | web_u
  | wip_u
  | sunob_u
  | sutop_u
  | hab_uru
  | kap_uru
  | kid_o
  | kit_o
  | red_o
  | autoret_o
  | hed_o
  | met_o
  | gud_o
  | gut_o
  | bed_o
  | bet_o
  | dored_o
  | doret_o
  | bad_o
  | bat_o
  | deibid_o
  | deibit_o
  | dog_u
  | dok_u
  | bag_u
  | bak_u
  | bud_a
  | but_a
  | dorag_u
  | dorak_u
  | big_u
  | bik_u
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .bagi_ => Lexemes.bagi_
  | .bogi_ => Lexemes.bogi_
  | .bobu => Lexemes.bobu
  | .bagu => Lexemes.bagu
  | .dagu => Lexemes.dagu
  | .giga => Lexemes.giga
  | .web_u => Lexemes.web_u
  | .wip_u => Lexemes.wip_u
  | .sunob_u => Lexemes.sunob_u
  | .sutop_u => Lexemes.sutop_u
  | .hab_uru => Lexemes.hab_uru
  | .kap_uru => Lexemes.kap_uru
  | .kid_o => Lexemes.kid_o
  | .kit_o => Lexemes.kit_o
  | .red_o => Lexemes.red_o
  | .autoret_o => Lexemes.autoret_o
  | .hed_o => Lexemes.hed_o
  | .met_o => Lexemes.met_o
  | .gud_o => Lexemes.gud_o
  | .gut_o => Lexemes.gut_o
  | .bed_o => Lexemes.bed_o
  | .bet_o => Lexemes.bet_o
  | .dored_o => Lexemes.dored_o
  | .doret_o => Lexemes.doret_o
  | .bad_o => Lexemes.bad_o
  | .bat_o => Lexemes.bat_o
  | .deibid_o => Lexemes.deibid_o
  | .deibit_o => Lexemes.deibit_o
  | .dog_u => Lexemes.dog_u
  | .dok_u => Lexemes.dok_u
  | .bag_u => Lexemes.bag_u
  | .bak_u => Lexemes.bak_u
  | .bud_a => Lexemes.bud_a
  | .but_a => Lexemes.but_a
  | .dorag_u => Lexemes.dorag_u
  | .dorak_u => Lexemes.dorak_u
  | .big_u => Lexemes.big_u
  | .bik_u => Lexemes.bik_u

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.bagi_, .bogi_, .bobu, .bagu, .dagu, .giga, .web_u, .wip_u,
  .sunob_u, .sutop_u, .hab_uru, .kap_uru, .kid_o, .kit_o, .red_o, .autoret_o, .hed_o, .met_o,
  .gud_o, .gut_o, .bed_o, .bet_o, .dored_o, .doret_o, .bad_o, .bat_o, .deibid_o, .deibit_o, .dog_u,
  .dok_u, .bag_u, .bak_u, .bud_a, .but_a, .dorag_u, .dorak_u, .big_u, .bik_u]

def bagi_ : Form Cell :=
  { id := "pater2009_bagi_"
    lexeme := Lexemes.bagi_
    cell := ()
    form := "baɡiː"
    segments := ["b", "a", "ɡ", "iː"]
    source := [
      ⟨"pater-2009", "(19)"⟩
    ] }

def bogi_ : Form Cell :=
  { id := "pater2009_bogi_"
    lexeme := Lexemes.bogi_
    cell := ()
    form := "boɡiː"
    segments := ["b", "o", "ɡ", "iː"]
    source := [
      ⟨"pater-2009", "(19)"⟩
    ] }

def bobu : Form Cell :=
  { id := "pater2009_bobu"
    lexeme := Lexemes.bobu
    cell := ()
    form := "bobu"
    segments := ["b", "o", "b", "u"]
    source := [
      ⟨"pater-2009", "(19)"⟩
    ] }

def bagu : Form Cell :=
  { id := "pater2009_bagu"
    lexeme := Lexemes.bagu
    cell := ()
    form := "baɡu"
    segments := ["b", "a", "ɡ", "u"]
    source := [
      ⟨"pater-2009", "(19)"⟩
    ] }

def dagu : Form Cell :=
  { id := "pater2009_dagu"
    lexeme := Lexemes.dagu
    cell := ()
    form := "daɡu"
    segments := ["d", "a", "ɡ", "u"]
    source := [
      ⟨"pater-2009", "(19)"⟩
    ] }

def giga : Form Cell :=
  { id := "pater2009_giga"
    lexeme := Lexemes.giga
    cell := ()
    form := "ɡiɡa"
    segments := ["ɡ", "i", "ɡ", "a"]
    source := [
      ⟨"pater-2009", "(19)"⟩
    ] }

def web_u : Form Cell :=
  { id := "pater2009_web_u"
    lexeme := Lexemes.web_u
    cell := ()
    form := "webːu"
    segments := ["w", "e", "bː", "u"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def wip_u : Form Cell :=
  { id := "pater2009_wip_u"
    lexeme := Lexemes.wip_u
    cell := ()
    form := "wipːu"
    segments := ["w", "i", "pː", "u"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def sunob_u : Form Cell :=
  { id := "pater2009_sunob_u"
    lexeme := Lexemes.sunob_u
    cell := ()
    form := "sunobːu"
    segments := ["s", "u", "n", "o", "bː", "u"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def sutop_u : Form Cell :=
  { id := "pater2009_sutop_u"
    lexeme := Lexemes.sutop_u
    cell := ()
    form := "sutopːu"
    segments := ["s", "u", "t", "o", "pː", "u"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def hab_uru : Form Cell :=
  { id := "pater2009_hab_uru"
    lexeme := Lexemes.hab_uru
    cell := ()
    form := "habːuru"
    segments := ["h", "a", "bː", "u", "r", "u"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def kap_uru : Form Cell :=
  { id := "pater2009_kap_uru"
    lexeme := Lexemes.kap_uru
    cell := ()
    form := "kapːuru"
    segments := ["k", "a", "pː", "u", "r", "u"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def kid_o : Form Cell :=
  { id := "pater2009_kid_o"
    lexeme := Lexemes.kid_o
    cell := ()
    form := "kidːo"
    segments := ["k", "i", "dː", "o"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def kit_o : Form Cell :=
  { id := "pater2009_kit_o"
    lexeme := Lexemes.kit_o
    cell := ()
    form := "kitːo"
    segments := ["k", "i", "tː", "o"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def red_o : Form Cell :=
  { id := "pater2009_red_o"
    lexeme := Lexemes.red_o
    cell := ()
    form := "redːo"
    segments := ["r", "e", "dː", "o"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def autoret_o : Form Cell :=
  { id := "pater2009_autoret_o"
    lexeme := Lexemes.autoret_o
    cell := ()
    form := "autoretːo"
    segments := ["a", "u", "t", "o", "r", "e", "tː", "o"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def hed_o : Form Cell :=
  { id := "pater2009_hed_o"
    lexeme := Lexemes.hed_o
    cell := ()
    form := "hedːo"
    segments := ["h", "e", "dː", "o"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def met_o : Form Cell :=
  { id := "pater2009_met_o"
    lexeme := Lexemes.met_o
    cell := ()
    form := "metːo"
    segments := ["m", "e", "tː", "o"]
    source := [
      ⟨"pater-2009", "(20)"⟩
    ] }

def gud_o : Form Cell :=
  { id := "pater2009_gud_o"
    lexeme := Lexemes.gud_o
    cell := ()
    form := "ɡudːo"
    segments := ["ɡ", "u", "dː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def gut_o : Form Cell :=
  { id := "pater2009_gut_o"
    lexeme := Lexemes.gut_o
    cell := ()
    form := "ɡutːo"
    segments := ["ɡ", "u", "tː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def bed_o : Form Cell :=
  { id := "pater2009_bed_o"
    lexeme := Lexemes.bed_o
    cell := ()
    form := "bedːo"
    segments := ["b", "e", "dː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def bet_o : Form Cell :=
  { id := "pater2009_bet_o"
    lexeme := Lexemes.bet_o
    cell := ()
    form := "betːo"
    segments := ["b", "e", "tː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def dored_o : Form Cell :=
  { id := "pater2009_dored_o"
    lexeme := Lexemes.dored_o
    cell := ()
    form := "doredːo"
    segments := ["d", "o", "r", "e", "dː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def doret_o : Form Cell :=
  { id := "pater2009_doret_o"
    lexeme := Lexemes.doret_o
    cell := ()
    form := "doretːo"
    segments := ["d", "o", "r", "e", "tː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def bad_o : Form Cell :=
  { id := "pater2009_bad_o"
    lexeme := Lexemes.bad_o
    cell := ()
    form := "badːo"
    segments := ["b", "a", "dː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def bat_o : Form Cell :=
  { id := "pater2009_bat_o"
    lexeme := Lexemes.bat_o
    cell := ()
    form := "batːo"
    segments := ["b", "a", "tː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def deibid_o : Form Cell :=
  { id := "pater2009_deibid_o"
    lexeme := Lexemes.deibid_o
    cell := ()
    form := "deibidːo"
    segments := ["d", "e", "i", "b", "i", "dː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def deibit_o : Form Cell :=
  { id := "pater2009_deibit_o"
    lexeme := Lexemes.deibit_o
    cell := ()
    form := "deibitːo"
    segments := ["d", "e", "i", "b", "i", "tː", "o"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def dog_u : Form Cell :=
  { id := "pater2009_dog_u"
    lexeme := Lexemes.dog_u
    cell := ()
    form := "doɡːu"
    segments := ["d", "o", "ɡː", "u"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def dok_u : Form Cell :=
  { id := "pater2009_dok_u"
    lexeme := Lexemes.dok_u
    cell := ()
    form := "dokːu"
    segments := ["d", "o", "kː", "u"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def bag_u : Form Cell :=
  { id := "pater2009_bag_u"
    lexeme := Lexemes.bag_u
    cell := ()
    form := "baɡːu"
    segments := ["b", "a", "ɡː", "u"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def bak_u : Form Cell :=
  { id := "pater2009_bak_u"
    lexeme := Lexemes.bak_u
    cell := ()
    form := "bakːu"
    segments := ["b", "a", "kː", "u"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def bud_a : Form Cell :=
  { id := "pater2009_bud_a"
    lexeme := Lexemes.bud_a
    cell := ()
    form := "budːa"
    segments := ["b", "u", "dː", "a"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def but_a : Form Cell :=
  { id := "pater2009_but_a"
    lexeme := Lexemes.but_a
    cell := ()
    form := "butːa"
    segments := ["b", "u", "tː", "a"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def dorag_u : Form Cell :=
  { id := "pater2009_dorag_u"
    lexeme := Lexemes.dorag_u
    cell := ()
    form := "doraɡːu"
    segments := ["d", "o", "r", "a", "ɡː", "u"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def dorak_u : Form Cell :=
  { id := "pater2009_dorak_u"
    lexeme := Lexemes.dorak_u
    cell := ()
    form := "dorakːu"
    segments := ["d", "o", "r", "a", "kː", "u"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def big_u : Form Cell :=
  { id := "pater2009_big_u"
    lexeme := Lexemes.big_u
    cell := ()
    form := "biɡːu"
    segments := ["b", "i", "ɡː", "u"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

def bik_u : Form Cell :=
  { id := "pater2009_bik_u"
    lexeme := Lexemes.bik_u
    cell := ()
    form := "bikːu"
    segments := ["b", "i", "kː", "u"]
    source := [
      ⟨"pater-2009", "(21)"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .bagi_ => fun _ => [Wordlist.bagi_]
  | .bogi_ => fun _ => [Wordlist.bogi_]
  | .bobu => fun _ => [Wordlist.bobu]
  | .bagu => fun _ => [Wordlist.bagu]
  | .dagu => fun _ => [Wordlist.dagu]
  | .giga => fun _ => [Wordlist.giga]
  | .web_u => fun _ => [Wordlist.web_u]
  | .wip_u => fun _ => [Wordlist.wip_u]
  | .sunob_u => fun _ => [Wordlist.sunob_u]
  | .sutop_u => fun _ => [Wordlist.sutop_u]
  | .hab_uru => fun _ => [Wordlist.hab_uru]
  | .kap_uru => fun _ => [Wordlist.kap_uru]
  | .kid_o => fun _ => [Wordlist.kid_o]
  | .kit_o => fun _ => [Wordlist.kit_o]
  | .red_o => fun _ => [Wordlist.red_o]
  | .autoret_o => fun _ => [Wordlist.autoret_o]
  | .hed_o => fun _ => [Wordlist.hed_o]
  | .met_o => fun _ => [Wordlist.met_o]
  | .gud_o => fun _ => [Wordlist.gud_o]
  | .gut_o => fun _ => [Wordlist.gut_o]
  | .bed_o => fun _ => [Wordlist.bed_o]
  | .bet_o => fun _ => [Wordlist.bet_o]
  | .dored_o => fun _ => [Wordlist.dored_o]
  | .doret_o => fun _ => [Wordlist.doret_o]
  | .bad_o => fun _ => [Wordlist.bad_o]
  | .bat_o => fun _ => [Wordlist.bat_o]
  | .deibid_o => fun _ => [Wordlist.deibid_o]
  | .deibit_o => fun _ => [Wordlist.deibit_o]
  | .dog_u => fun _ => [Wordlist.dog_u]
  | .dok_u => fun _ => [Wordlist.dok_u]
  | .bag_u => fun _ => [Wordlist.bag_u]
  | .bak_u => fun _ => [Wordlist.bak_u]
  | .bud_a => fun _ => [Wordlist.bud_a]
  | .but_a => fun _ => [Wordlist.but_a]
  | .dorag_u => fun _ => [Wordlist.dorag_u]
  | .dorak_u => fun _ => [Wordlist.dorak_u]
  | .big_u => fun _ => [Wordlist.big_u]
  | .bik_u => fun _ => [Wordlist.bik_u]

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | _ => fun _ => []

/-- The relations the sources assert between forms. -/
inductive Relation where
  /-- The relation the source names `devoicing`. -/
  | devoicing
  deriving DecidableEq, Repr, Fintype

/-- The source's name for each relation. -/
def Relation.label : Relation → String
  | .devoicing => "devoicing"

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.bagi_, Lexemes.bogi_, Lexemes.bobu,
  Lexemes.bagu, Lexemes.dagu, Lexemes.giga, Lexemes.web_u, Lexemes.wip_u, Lexemes.sunob_u,
  Lexemes.sutop_u, Lexemes.hab_uru, Lexemes.kap_uru, Lexemes.kid_o, Lexemes.kit_o, Lexemes.red_o,
  Lexemes.autoret_o, Lexemes.hed_o, Lexemes.met_o, Lexemes.gud_o, Lexemes.gut_o, Lexemes.bed_o,
  Lexemes.bet_o, Lexemes.dored_o, Lexemes.doret_o, Lexemes.bad_o, Lexemes.bat_o, Lexemes.deibid_o,
  Lexemes.deibit_o, Lexemes.dog_u, Lexemes.dok_u, Lexemes.bag_u, Lexemes.bak_u, Lexemes.bud_a,
  Lexemes.but_a, Lexemes.dorag_u, Lexemes.dorak_u, Lexemes.big_u, Lexemes.bik_u]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [bagi_, bogi_, bobu, bagu, dagu, giga, web_u, wip_u, sunob_u, sutop_u,
  hab_uru, kap_uru, kid_o, kit_o, red_o, autoret_o, hed_o, met_o, gud_o, gut_o, bed_o, bet_o,
  dored_o, doret_o, bad_o, bat_o, deibid_o, deibit_o, dog_u, dok_u, bag_u, bak_u, bud_a, but_a,
  dorag_u, dorak_u, big_u, bik_u]

/-- Every form a source marks, as marginal, questionable, unacceptable, or ungrammatical. -/
def marked : List (Form Cell) := []

/-- The rows of each relation, in the order of the data. -/
def Relation.rows : Relation → List (FormRelation Relation (Form Cell))
  | .devoicing => [
    { id := "pater2009_gud_o_gut_o", form := Wordlist.gud_o, target := Wordlist.gut_o,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] },
    { id := "pater2009_bed_o_bet_o", form := Wordlist.bed_o, target := Wordlist.bet_o,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] },
    { id := "pater2009_dored_o_doret_o", form := Wordlist.dored_o, target := Wordlist.doret_o,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] },
    { id := "pater2009_bad_o_bat_o", form := Wordlist.bad_o, target := Wordlist.bat_o,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] },
    { id := "pater2009_deibid_o_deibit_o", form := Wordlist.deibid_o, target := Wordlist.deibit_o,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] },
    { id := "pater2009_dog_u_dok_u", form := Wordlist.dog_u, target := Wordlist.dok_u,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] },
    { id := "pater2009_bag_u_bak_u", form := Wordlist.bag_u, target := Wordlist.bak_u,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] },
    { id := "pater2009_bud_a_but_a", form := Wordlist.bud_a, target := Wordlist.but_a,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] },
    { id := "pater2009_dorag_u_dorak_u", form := Wordlist.dorag_u, target := Wordlist.dorak_u,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] },
    { id := "pater2009_big_u_bik_u", form := Wordlist.big_u, target := Wordlist.bik_u,
      relation := .devoicing, source := [
        ⟨"pater-2009", "(21)"⟩
      ] }]

/-- Every relation the sources assert between forms, relation by relation. -/
def relations : List (FormRelation Relation (Form Cell)) :=
  [.devoicing].flatMap Relation.rows

end Pater2009.Wordlist
