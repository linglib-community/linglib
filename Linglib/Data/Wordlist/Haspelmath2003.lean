module

public import Linglib.Data.Wordlist.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Haspelmath2003`: word forms

Auto-generated from `Linglib/Data/Wordlist/Haspelmath2003.json` by `scripts/gen_wordlist.py`. Do not
edit by hand; edit the JSON and re-run the generator. Declarations live in `namespace
Haspelmath2003.Wordlist`.
-/

@[expose] public section

namespace Haspelmath2003.Wordlist

open CLDF.Wordlist

/-- The features of a cell, its Universal Dependencies features. -/
abbrev Features := UD.MorphFeatures

/-- The cells of the source's tables. -/
inductive Cell where
  /-- The direction cell, `∅`. -/
  | direction
  /-- The recipient cell, `∅`. -/
  | recipient
  /-- The purpose cell, `∅`. -/
  | purpose
  /-- The experiencer cell, `∅`. -/
  | experiencer
  /-- The predicative possessor cell, `∅`. -/
  | predicative_possessor
  /-- The external possessor cell, `∅`. -/
  | external_possessor
  /-- The beneficiary cell, `∅`. -/
  | beneficiary
  /-- The judicantis cell, `∅`. -/
  | judicantis
  /-- The co-agent cell, `∅`. -/
  | co_agent
  /-- The comitative cell, `∅`. -/
  | comitative
  /-- The conjunctive cell, `∅`. -/
  | conjunctive
  /-- The instrumental cell, `∅`. -/
  | instrumental
  /-- The passive agent cell, `∅`. -/
  | passive_agent
  /-- The cause cell, `∅`. -/
  | cause
  /-- The source cell, `∅`. -/
  | source
  deriving DecidableEq, Repr, Fintype

/-- The features of each cell. -/
def Cell.features : Cell → Features
  | .direction => {}
  | .recipient => {}
  | .purpose => {}
  | .experiencer => {}
  | .predicative_possessor => {}
  | .external_possessor => {}
  | .beneficiary => {}
  | .judicantis => {}
  | .co_agent => {}
  | .comitative => {}
  | .conjunctive => {}
  | .instrumental => {}
  | .passive_agent => {}
  | .cause => {}
  | .source => {}

/-- The cells, in the order of the data. -/
def Cell.all : List Cell := [.direction, .recipient, .purpose, .experiencer, .predicative_possessor,
  .external_possessor, .beneficiary, .judicantis, .co_agent, .comitative, .conjunctive,
  .instrumental, .passive_agent, .cause, .source]

def Lexemes.eng_to : CLDF.Wordlist.Lexeme :=
  { id := "eng_to", languageId := "stan1293", parameterId := "dat", label := "to" }

def Lexemes.fra_a : CLDF.Wordlist.Lexeme :=
  { id := "fra_a", languageId := "stan1290", parameterId := "dat", label := "à" }

def Lexemes.fra_dative : CLDF.Wordlist.Lexeme :=
  { id := "fra_dative", languageId := "stan1290", parameterId := "dat",
    label := "me, te, lui, nous, vous, leur" }

def Lexemes.deu_zu : CLDF.Wordlist.Lexeme :=
  { id := "deu_zu", languageId := "stan1295", parameterId := "dat", label := "zu" }

def Lexemes.deu_dative : CLDF.Wordlist.Lexeme :=
  { id := "deu_dative", languageId := "stan1295", parameterId := "dat", label := "dative" }

def Lexemes.eng_with : CLDF.Wordlist.Lexeme :=
  { id := "eng_with", languageId := "stan1293", parameterId := "ins", label := "with" }

def Lexemes.fra_par : CLDF.Wordlist.Lexeme :=
  { id := "fra_par", languageId := "stan1290", parameterId := "ins", label := "par" }

def Lexemes.deu_aus : CLDF.Wordlist.Lexeme :=
  { id := "deu_aus", languageId := "stan1295", parameterId := "ins", label := "aus" }

def Lexemes.deu_von : CLDF.Wordlist.Lexeme :=
  { id := "deu_von", languageId := "stan1295", parameterId := "ins", label := "von" }

def Lexemes.eng_for : CLDF.Wordlist.Lexeme :=
  { id := "eng_for", languageId := "stan1293", parameterId := "ins", label := "for" }

def Lexemes.ita_per : CLDF.Wordlist.Lexeme :=
  { id := "ita_per", languageId := "ital1282", parameterId := "ins", label := "per" }

def Lexemes.crs_ek : CLDF.Wordlist.Lexeme :=
  { id := "crs_ek", languageId := "sese1246", parameterId := "ins", label := "ek" }

def Lexemes.rus_s : CLDF.Wordlist.Lexeme :=
  { id := "rus_s", languageId := "russ1263", parameterId := "ins", label := "s" }

def Lexemes.rus_instrumental : CLDF.Wordlist.Lexeme :=
  { id := "rus_instrumental", languageId := "russ1263", parameterId := "ins",
    label := "instrumental" }

/-- The lexemes of the data. -/
inductive Lexeme where
  | eng_to
  | fra_a
  | fra_dative
  | deu_zu
  | deu_dative
  | eng_with
  | fra_par
  | deu_aus
  | deu_von
  | eng_for
  | ita_per
  | crs_ek
  | rus_s
  | rus_instrumental
  deriving DecidableEq, Repr, Fintype

/-- The row of each lexeme. -/
def Lexeme.row : Lexeme → CLDF.Wordlist.Lexeme
  | .eng_to => Lexemes.eng_to
  | .fra_a => Lexemes.fra_a
  | .fra_dative => Lexemes.fra_dative
  | .deu_zu => Lexemes.deu_zu
  | .deu_dative => Lexemes.deu_dative
  | .eng_with => Lexemes.eng_with
  | .fra_par => Lexemes.fra_par
  | .deu_aus => Lexemes.deu_aus
  | .deu_von => Lexemes.deu_von
  | .eng_for => Lexemes.eng_for
  | .ita_per => Lexemes.ita_per
  | .crs_ek => Lexemes.crs_ek
  | .rus_s => Lexemes.rus_s
  | .rus_instrumental => Lexemes.rus_instrumental

/-- The lexemes, in the order of the data. -/
def Lexeme.all : List Lexeme := [.eng_to, .fra_a, .fra_dative, .deu_zu, .deu_dative, .eng_with,
  .fra_par, .deu_aus, .deu_von, .eng_for, .ita_per, .crs_ek, .rus_s, .rus_instrumental]

def eng_to_direction : Form Cell :=
  { id := "haspelmath2003_eng_to_direction"
    lexeme := Lexemes.eng_to
    cell := .direction
    form := "to"
    source := [
      ⟨"haspelmath-2003", "(2a), p. 212"⟩
    ] }

def eng_to_recipient : Form Cell :=
  { id := "haspelmath2003_eng_to_recipient"
    lexeme := Lexemes.eng_to
    cell := .recipient
    form := "to"
    source := [
      ⟨"haspelmath-2003", "(2b), p. 212"⟩
    ] }

def eng_to_experiencer : Form Cell :=
  { id := "haspelmath2003_eng_to_experiencer"
    lexeme := Lexemes.eng_to
    cell := .experiencer
    form := "to"
    source := [
      ⟨"haspelmath-2003", "(2c), p. 212"⟩
    ] }

def eng_to_purpose : Form Cell :=
  { id := "haspelmath2003_eng_to_purpose"
    lexeme := Lexemes.eng_to
    cell := .purpose
    form := "to"
    source := [
      ⟨"haspelmath-2003", "(2d), p. 212"⟩
    ] }

def eng_to_predicative_possessor : Form Cell :=
  { id := "haspelmath2003_eng_to_predicative_possessor"
    lexeme := Lexemes.eng_to
    cell := .predicative_possessor
    form := "to"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "p. 213"⟩
    ] }

def eng_to_beneficiary : Form Cell :=
  { id := "haspelmath2003_eng_to_beneficiary"
    lexeme := Lexemes.eng_to
    cell := .beneficiary
    form := "to"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "p. 213"⟩
    ] }

def eng_to_judicantis : Form Cell :=
  { id := "haspelmath2003_eng_to_judicantis"
    lexeme := Lexemes.eng_to
    cell := .judicantis
    form := "to"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "p. 213"⟩
    ] }

def fra_a_direction : Form Cell :=
  { id := "haspelmath2003_fra_a_direction"
    lexeme := Lexemes.fra_a
    cell := .direction
    form := "à"
    source := [
      ⟨"haspelmath-2003", "p. 217; Fig. 8.2"⟩
    ] }

def fra_a_recipient : Form Cell :=
  { id := "haspelmath2003_fra_a_recipient"
    lexeme := Lexemes.fra_a
    cell := .recipient
    form := "à"
    source := [
      ⟨"haspelmath-2003", "p. 217; Fig. 8.2"⟩
    ] }

def fra_a_experiencer : Form Cell :=
  { id := "haspelmath2003_fra_a_experiencer"
    lexeme := Lexemes.fra_a
    cell := .experiencer
    form := "à"
    source := [
      ⟨"haspelmath-2003", "Fig. 8.2"⟩
    ] }

def fra_a_predicative_possessor : Form Cell :=
  { id := "haspelmath2003_fra_a_predicative_possessor"
    lexeme := Lexemes.fra_a
    cell := .predicative_possessor
    form := "à"
    source := [
      ⟨"haspelmath-2003", "p. 215; Fig. 8.2"⟩
    ] }

def fra_a_purpose : Form Cell :=
  { id := "haspelmath2003_fra_a_purpose"
    lexeme := Lexemes.fra_a
    cell := .purpose
    form := "à"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "p. 215"⟩
    ] }

def fra_a_beneficiary : Form Cell :=
  { id := "haspelmath2003_fra_a_beneficiary"
    lexeme := Lexemes.fra_a
    cell := .beneficiary
    form := "à"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "p. 218"⟩
    ] }

def fra_a_external_possessor : Form Cell :=
  { id := "haspelmath2003_fra_a_external_possessor"
    lexeme := Lexemes.fra_a
    cell := .external_possessor
    form := "à"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "p. 218"⟩
    ] }

def fra_dative_recipient : Form Cell :=
  { id := "haspelmath2003_fra_dative_recipient"
    lexeme := Lexemes.fra_dative
    cell := .recipient
    form := "lui"
    source := [
      ⟨"haspelmath-2003", "Fig. 8.5"⟩
    ] }

def fra_dative_experiencer : Form Cell :=
  { id := "haspelmath2003_fra_dative_experiencer"
    lexeme := Lexemes.fra_dative
    cell := .experiencer
    form := "lui"
    source := [
      ⟨"haspelmath-2003", "Fig. 8.5"⟩
    ] }

def fra_dative_beneficiary : Form Cell :=
  { id := "haspelmath2003_fra_dative_beneficiary"
    lexeme := Lexemes.fra_dative
    cell := .beneficiary
    form := "lui"
    source := [
      ⟨"haspelmath-2003", "p. 218; Fig. 8.5"⟩
    ] }

def fra_dative_external_possessor : Form Cell :=
  { id := "haspelmath2003_fra_dative_external_possessor"
    lexeme := Lexemes.fra_dative
    cell := .external_possessor
    form := "lui"
    source := [
      ⟨"haspelmath-2003", "p. 218; Fig. 8.5"⟩
    ] }

def fra_dative_direction : Form Cell :=
  { id := "haspelmath2003_fra_dative_direction"
    lexeme := Lexemes.fra_dative
    cell := .direction
    form := "lui"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "p. 218"⟩
    ] }

def fra_dative_predicative_possessor : Form Cell :=
  { id := "haspelmath2003_fra_dative_predicative_possessor"
    lexeme := Lexemes.fra_dative
    cell := .predicative_possessor
    form := "m'"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "p. 218"⟩
    ] }

def deu_zu_purpose : Form Cell :=
  { id := "haspelmath2003_deu_zu_purpose"
    lexeme := Lexemes.deu_zu
    cell := .purpose
    form := "zu"
    source := [
      ⟨"haspelmath-2003", "p. 217"⟩
    ] }

def deu_zu_direction : Form Cell :=
  { id := "haspelmath2003_deu_zu_direction"
    lexeme := Lexemes.deu_zu
    cell := .direction
    form := "zu"
    source := [
      ⟨"haspelmath-2003", "p. 217"⟩
    ] }

def deu_zu_recipient : Form Cell :=
  { id := "haspelmath2003_deu_zu_recipient"
    lexeme := Lexemes.deu_zu
    cell := .recipient
    form := "zu"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "p. 217"⟩
    ] }

def deu_dative_recipient : Form Cell :=
  { id := "haspelmath2003_deu_dative_recipient"
    lexeme := Lexemes.deu_dative
    cell := .recipient
    form := "mir"
    source := [
      ⟨"haspelmath-2003", "p. 217"⟩
    ] }

def deu_dative_beneficiary : Form Cell :=
  { id := "haspelmath2003_deu_dative_beneficiary"
    lexeme := Lexemes.deu_dative
    cell := .beneficiary
    form := "mir"
    source := [
      ⟨"haspelmath-2003", "p. 229"⟩
    ] }

def deu_dative_judicantis : Form Cell :=
  { id := "haspelmath2003_deu_dative_judicantis"
    lexeme := Lexemes.deu_dative
    cell := .judicantis
    form := "mir"
    source := [
      ⟨"haspelmath-2003", "p. 213"⟩
    ] }

def eng_with_instrumental : Form Cell :=
  { id := "haspelmath2003_eng_with_instrumental"
    lexeme := Lexemes.eng_with
    cell := .instrumental
    form := "with"
    source := [
      ⟨"haspelmath-2003", "(18a), p. 226; Fig. 8.13"⟩
    ] }

def eng_with_comitative : Form Cell :=
  { id := "haspelmath2003_eng_with_comitative"
    lexeme := Lexemes.eng_with
    cell := .comitative
    form := "with"
    source := [
      ⟨"haspelmath-2003", "(18b), p. 226; Fig. 8.13"⟩
    ] }

def eng_with_co_agent : Form Cell :=
  { id := "haspelmath2003_eng_with_co_agent"
    lexeme := Lexemes.eng_with
    cell := .co_agent
    form := "with"
    source := [
      ⟨"haspelmath-2003", "p. 228; Fig. 8.13"⟩
    ] }

def fra_par_passive_agent : Form Cell :=
  { id := "haspelmath2003_fra_par_passive_agent"
    lexeme := Lexemes.fra_par
    cell := .passive_agent
    form := "par"
    source := [
      ⟨"haspelmath-2003", "p. 228; Fig. 8.13"⟩
    ] }

def fra_par_cause : Form Cell :=
  { id := "haspelmath2003_fra_par_cause"
    lexeme := Lexemes.fra_par
    cell := .cause
    form := "par"
    source := [
      ⟨"haspelmath-2003", "p. 228; Fig. 8.13"⟩
    ] }

def deu_aus_source : Form Cell :=
  { id := "haspelmath2003_deu_aus_source"
    lexeme := Lexemes.deu_aus
    cell := .source
    form := "aus"
    source := [
      ⟨"haspelmath-2003", "p. 228; Fig. 8.13"⟩
    ] }

def deu_aus_cause : Form Cell :=
  { id := "haspelmath2003_deu_aus_cause"
    lexeme := Lexemes.deu_aus
    cell := .cause
    form := "aus"
    source := [
      ⟨"haspelmath-2003", "p. 228; Fig. 8.13"⟩
    ] }

def deu_von_source : Form Cell :=
  { id := "haspelmath2003_deu_von_source"
    lexeme := Lexemes.deu_von
    cell := .source
    form := "von"
    source := [
      ⟨"haspelmath-2003", "(22a), p. 228; Fig. 8.13"⟩
    ] }

def deu_von_passive_agent : Form Cell :=
  { id := "haspelmath2003_deu_von_passive_agent"
    lexeme := Lexemes.deu_von
    cell := .passive_agent
    form := "von"
    source := [
      ⟨"haspelmath-2003", "(22b), p. 228; Fig. 8.13"⟩
    ] }

def eng_for_beneficiary : Form Cell :=
  { id := "haspelmath2003_eng_for_beneficiary"
    lexeme := Lexemes.eng_for
    cell := .beneficiary
    form := "for"
    source := [
      ⟨"haspelmath-2003", "p. 229"⟩
    ] }

def eng_for_cause : Form Cell :=
  { id := "haspelmath2003_eng_for_cause"
    lexeme := Lexemes.eng_for
    cell := .cause
    form := "for"
    source := [
      ⟨"haspelmath-2003", "p. 229"⟩
    ] }

def ita_per_beneficiary : Form Cell :=
  { id := "haspelmath2003_ita_per_beneficiary"
    lexeme := Lexemes.ita_per
    cell := .beneficiary
    form := "per"
    source := [
      ⟨"haspelmath-2003", "p. 229"⟩
    ] }

def ita_per_cause : Form Cell :=
  { id := "haspelmath2003_ita_per_cause"
    lexeme := Lexemes.ita_per
    cell := .cause
    form := "per"
    source := [
      ⟨"haspelmath-2003", "p. 229"⟩
    ] }

def ita_per_passive_agent : Form Cell :=
  { id := "haspelmath2003_ita_per_passive_agent"
    lexeme := Lexemes.ita_per
    cell := .passive_agent
    form := "per"
    source := [
      ⟨"haspelmath-2003", "p. 229"⟩
    ] }

def crs_ek_instrumental : Form Cell :=
  { id := "haspelmath2003_crs_ek_instrumental"
    lexeme := Lexemes.crs_ek
    cell := .instrumental
    form := "ek"
    source := [
      ⟨"haspelmath-2003", "(21a), p. 227; Fig. 8.14"⟩
    ] }

def crs_ek_comitative : Form Cell :=
  { id := "haspelmath2003_crs_ek_comitative"
    lexeme := Lexemes.crs_ek
    cell := .comitative
    form := "ek"
    source := [
      ⟨"haspelmath-2003", "(21b), p. 227; Fig. 8.14"⟩
    ] }

def crs_ek_conjunctive : Form Cell :=
  { id := "haspelmath2003_crs_ek_conjunctive"
    lexeme := Lexemes.crs_ek
    cell := .conjunctive
    form := "ek"
    source := [
      ⟨"haspelmath-2003", "(21c), p. 227; Fig. 8.14"⟩
    ] }

def crs_ek_passive_agent : Form Cell :=
  { id := "haspelmath2003_crs_ek_passive_agent"
    lexeme := Lexemes.crs_ek
    cell := .passive_agent
    form := "ek"
    source := [
      ⟨"haspelmath-2003", "(21d), p. 227; Fig. 8.14"⟩
    ] }

def crs_ek_source : Form Cell :=
  { id := "haspelmath2003_crs_ek_source"
    lexeme := Lexemes.crs_ek
    cell := .source
    form := "ek"
    source := [
      ⟨"haspelmath-2003", "(21e), p. 228; Fig. 8.14"⟩
    ] }

def crs_ek_cause : Form Cell :=
  { id := "haspelmath2003_crs_ek_cause"
    lexeme := Lexemes.crs_ek
    cell := .cause
    form := "ek"
    source := [
      ⟨"haspelmath-2003", "(21f), p. 228; Fig. 8.14"⟩
    ] }

def crs_ek_recipient : Form Cell :=
  { id := "haspelmath2003_crs_ek_recipient"
    lexeme := Lexemes.crs_ek
    cell := .recipient
    form := "ek"
    source := [
      ⟨"haspelmath-2003", "(21g), p. 228; Fig. 8.14"⟩
    ] }

def crs_ek_co_agent : Form Cell :=
  { id := "haspelmath2003_crs_ek_co_agent"
    lexeme := Lexemes.crs_ek
    cell := .co_agent
    form := "ek"
    source := [
      ⟨"haspelmath-2003", "Fig. 8.14"⟩
    ] }

def rus_s_comitative : Form Cell :=
  { id := "haspelmath2003_rus_s_comitative"
    lexeme := Lexemes.rus_s
    cell := .comitative
    form := "s"
    source := [
      ⟨"haspelmath-2003", "(19b), p. 227; Fig. 8.15"⟩
    ] }

def rus_s_conjunctive : Form Cell :=
  { id := "haspelmath2003_rus_s_conjunctive"
    lexeme := Lexemes.rus_s
    cell := .conjunctive
    form := "so"
    source := [
      ⟨"haspelmath-2003", "n. 8, p. 227; Fig. 8.15"⟩
    ] }

def rus_s_co_agent : Form Cell :=
  { id := "haspelmath2003_rus_s_co_agent"
    lexeme := Lexemes.rus_s
    cell := .co_agent
    form := "s"
    source := [
      ⟨"haspelmath-2003", "Fig. 8.15"⟩
    ] }

def rus_instrumental_instrumental : Form Cell :=
  { id := "haspelmath2003_rus_instrumental_instrumental"
    lexeme := Lexemes.rus_instrumental
    cell := .instrumental
    form := "-em"
    source := [
      ⟨"haspelmath-2003", "(19a), p. 227; Fig. 8.15"⟩
    ] }

def rus_instrumental_passive_agent : Form Cell :=
  { id := "haspelmath2003_rus_instrumental_passive_agent"
    lexeme := Lexemes.rus_instrumental
    cell := .passive_agent
    form := "-om"
    source := [
      ⟨"haspelmath-2003", "p. 228; Fig. 8.15"⟩
    ] }

def rus_instrumental_comitative : Form Cell :=
  { id := "haspelmath2003_rus_instrumental_comitative"
    lexeme := Lexemes.rus_instrumental
    cell := .comitative
    form := "-om"
    judgment := .ungrammatical
    source := [
      ⟨"haspelmath-2003", "pp. 226-227"⟩
    ] }

/-- The forms the sources accept of a lexeme in a cell, in the order of the data. -/
def Lexeme.forms : Lexeme → Cell → List (Form Cell)
  | .eng_to => fun
    | .direction => [Wordlist.eng_to_direction]
    | .recipient => [Wordlist.eng_to_recipient]
    | .experiencer => [Wordlist.eng_to_experiencer]
    | .purpose => [Wordlist.eng_to_purpose]
    | _ => []
  | .fra_a => fun
    | .direction => [Wordlist.fra_a_direction]
    | .recipient => [Wordlist.fra_a_recipient]
    | .experiencer => [Wordlist.fra_a_experiencer]
    | .predicative_possessor => [Wordlist.fra_a_predicative_possessor]
    | _ => []
  | .fra_dative => fun
    | .recipient => [Wordlist.fra_dative_recipient]
    | .experiencer => [Wordlist.fra_dative_experiencer]
    | .beneficiary => [Wordlist.fra_dative_beneficiary]
    | .external_possessor => [Wordlist.fra_dative_external_possessor]
    | _ => []
  | .deu_zu => fun
    | .purpose => [Wordlist.deu_zu_purpose]
    | .direction => [Wordlist.deu_zu_direction]
    | _ => []
  | .deu_dative => fun
    | .recipient => [Wordlist.deu_dative_recipient]
    | .beneficiary => [Wordlist.deu_dative_beneficiary]
    | .judicantis => [Wordlist.deu_dative_judicantis]
    | _ => []
  | .eng_with => fun
    | .instrumental => [Wordlist.eng_with_instrumental]
    | .comitative => [Wordlist.eng_with_comitative]
    | .co_agent => [Wordlist.eng_with_co_agent]
    | _ => []
  | .fra_par => fun
    | .passive_agent => [Wordlist.fra_par_passive_agent]
    | .cause => [Wordlist.fra_par_cause]
    | _ => []
  | .deu_aus => fun
    | .source => [Wordlist.deu_aus_source]
    | .cause => [Wordlist.deu_aus_cause]
    | _ => []
  | .deu_von => fun
    | .source => [Wordlist.deu_von_source]
    | .passive_agent => [Wordlist.deu_von_passive_agent]
    | _ => []
  | .eng_for => fun
    | .beneficiary => [Wordlist.eng_for_beneficiary]
    | .cause => [Wordlist.eng_for_cause]
    | _ => []
  | .ita_per => fun
    | .beneficiary => [Wordlist.ita_per_beneficiary]
    | .cause => [Wordlist.ita_per_cause]
    | .passive_agent => [Wordlist.ita_per_passive_agent]
    | _ => []
  | .crs_ek => fun
    | .instrumental => [Wordlist.crs_ek_instrumental]
    | .comitative => [Wordlist.crs_ek_comitative]
    | .conjunctive => [Wordlist.crs_ek_conjunctive]
    | .passive_agent => [Wordlist.crs_ek_passive_agent]
    | .source => [Wordlist.crs_ek_source]
    | .cause => [Wordlist.crs_ek_cause]
    | .recipient => [Wordlist.crs_ek_recipient]
    | .co_agent => [Wordlist.crs_ek_co_agent]
    | _ => []
  | .rus_s => fun
    | .comitative => [Wordlist.rus_s_comitative]
    | .conjunctive => [Wordlist.rus_s_conjunctive]
    | .co_agent => [Wordlist.rus_s_co_agent]
    | _ => []
  | .rus_instrumental => fun
    | .instrumental => [Wordlist.rus_instrumental_instrumental]
    | .passive_agent => [Wordlist.rus_instrumental_passive_agent]
    | _ => []

/-- The forms of a lexeme in a cell that a source marks. -/
def Lexeme.marked : Lexeme → Cell → List (Form Cell)
  | .eng_to => fun
    | .predicative_possessor => [Wordlist.eng_to_predicative_possessor]
    | .beneficiary => [Wordlist.eng_to_beneficiary]
    | .judicantis => [Wordlist.eng_to_judicantis]
    | _ => []
  | .fra_a => fun
    | .purpose => [Wordlist.fra_a_purpose]
    | .beneficiary => [Wordlist.fra_a_beneficiary]
    | .external_possessor => [Wordlist.fra_a_external_possessor]
    | _ => []
  | .fra_dative => fun
    | .direction => [Wordlist.fra_dative_direction]
    | .predicative_possessor => [Wordlist.fra_dative_predicative_possessor]
    | _ => []
  | .deu_zu => fun
    | .recipient => [Wordlist.deu_zu_recipient]
    | _ => []
  | .rus_instrumental => fun
    | .comitative => [Wordlist.rus_instrumental_comitative]
    | _ => []
  | _ => fun _ => []

/-- Every lexeme of the data. -/
def lexemes : List CLDF.Wordlist.Lexeme := [Lexemes.eng_to, Lexemes.fra_a, Lexemes.fra_dative,
  Lexemes.deu_zu, Lexemes.deu_dative, Lexemes.eng_with, Lexemes.fra_par, Lexemes.deu_aus,
  Lexemes.deu_von, Lexemes.eng_for, Lexemes.ita_per, Lexemes.crs_ek, Lexemes.rus_s,
  Lexemes.rus_instrumental]

/-- Every form the sources accept. -/
def all : List (Form Cell) := [eng_to_direction, eng_to_recipient, eng_to_experiencer,
  eng_to_purpose, fra_a_direction, fra_a_recipient, fra_a_experiencer, fra_a_predicative_possessor,
  fra_dative_recipient, fra_dative_experiencer, fra_dative_beneficiary,
  fra_dative_external_possessor, deu_zu_purpose, deu_zu_direction, deu_dative_recipient,
  deu_dative_beneficiary, deu_dative_judicantis, eng_with_instrumental, eng_with_comitative,
  eng_with_co_agent, fra_par_passive_agent, fra_par_cause, deu_aus_source, deu_aus_cause,
  deu_von_source, deu_von_passive_agent, eng_for_beneficiary, eng_for_cause, ita_per_beneficiary,
  ita_per_cause, ita_per_passive_agent, crs_ek_instrumental, crs_ek_comitative, crs_ek_conjunctive,
  crs_ek_passive_agent, crs_ek_source, crs_ek_cause, crs_ek_recipient, crs_ek_co_agent,
  rus_s_comitative, rus_s_conjunctive, rus_s_co_agent, rus_instrumental_instrumental,
  rus_instrumental_passive_agent]

/-- Every form a source marks, as marginal, questionable, unacceptable, or ungrammatical. -/
def marked : List (Form Cell) := [eng_to_predicative_possessor, eng_to_beneficiary,
  eng_to_judicantis, fra_a_purpose, fra_a_beneficiary, fra_a_external_possessor,
  fra_dative_direction, fra_dative_predicative_possessor, deu_zu_recipient,
  rus_instrumental_comitative]

end Haspelmath2003.Wordlist
