module

public import Linglib.Data.Examples.Schema

/-!
# `Anttila1997` — typed example data

Auto-generated from `Linglib/Data/Examples/Anttila1997.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Anttila1997.Examples`.
-/

@[expose] public section

namespace Anttila1997.Examples

def ex_1a_puiden : Datum :=
  { id := "anttila1997_1a_puiden"
    source := ⟨"anttila-1997", "(1a)"⟩
    language := "finn1318"
    primaryText := "pui.den"
    glossedWords := [⟨['p', 'u', 'i', '.', 'd', 'e', 'n'], ['t', 'r', 'e', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['p', 'u', 'i', 'd', 'e', 'n'], ['t', 'r', 'e', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "puu"), ("gloss", "tree"), ("syllables", "1"), ("variant", "strong")] }

def ex_1a_potilaiden : Datum :=
  { id := "anttila1997_1a_potilaiden"
    source := ⟨"anttila-1997", "(1a)"⟩
    language := "finn1318"
    primaryText := "po.ti.lai.den"
    glossedWords := [⟨['p', 'o', '.', 't', 'i', '.', 'l', 'a', 'i', '.', 'd', 'e', 'n'], ['p', 'a', 't', 'i', 'e', 'n', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['p', 'o', 't', 'i', 'l', 'a', 'i', 'd', 'e', 'n'], ['p', 'a', 't', 'i', 'e', 'n', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "potilas"), ("gloss", "patient"), ("syllables", "3"), ("variant", "strong"), ("final_syllable", "heavy")] }

def ex_1b_kalojen : Datum :=
  { id := "anttila1997_1b_kalojen"
    source := ⟨"anttila-1997", "(1b)"⟩
    language := "finn1318"
    primaryText := "ka.lo.jen"
    glossedWords := [⟨['k', 'a', '.', 'l', 'o', '.', 'j', 'e', 'n'], ['f', 'i', 's', 'h', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'a', 'l', 'o', 'j', 'e', 'n'], ['f', 'i', 's', 'h', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "kala"), ("gloss", "fish"), ("syllables", "2"), ("variant", "weak")] }

def ex_1b_margariinien : Datum :=
  { id := "anttila1997_1b_margariinien"
    source := ⟨"anttila-1997", "(1b)"⟩
    language := "finn1318"
    primaryText := "mar.ga.rii.ni.en"
    glossedWords := [⟨['m', 'a', 'r', '.', 'g', 'a', '.', 'r', 'i', 'i', '.', 'n', 'i', '.', 'e', 'n'], ['m', 'a', 'r', 'g', 'a', 'r', 'i', 'n', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'a', 'r', 'g', 'a', 'r', 'i', 'i', 'n', 'i', 'e', 'n'], ['m', 'a', 'r', 'g', 'a', 'r', 'i', 'n', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "margariini"), ("gloss", "margarine"), ("syllables", "4"), ("variant", "weak")] }

def ex_1c_naapureiden : Datum :=
  { id := "anttila1997_1c_naapureiden"
    source := ⟨"anttila-1997", "(1c)"⟩
    language := "finn1318"
    primaryText := "naa.pu.rei.den"
    glossedWords := [⟨['n', 'a', 'a', '.', 'p', 'u', '.', 'r', 'e', 'i', '.', 'd', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['n', 'a', 'a', 'p', 'u', 'r', 'e', 'i', 'd', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("naa.pu.ri.en", .acceptable)]
    paperFeatures := [("stem", "naapuri"), ("gloss", "neighbor"), ("syllables", "3"), ("variant", "strong")] }

def ex_1c_reaganeiden : Datum :=
  { id := "anttila1997_1c_reaganeiden"
    source := ⟨"anttila-1997", "(1c)"⟩
    language := "finn1318"
    primaryText := "Rea.ga.nei.den"
    glossedWords := [⟨['R', 'e', 'a', '.', 'g', 'a', '.', 'n', 'e', 'i', '.', 'd', 'e', 'n'], ['R', 'e', 'a', 'g', 'a', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['R', 'e', 'a', 'g', 'a', 'n', 'e', 'i', 'd', 'e', 'n'], ['R', 'e', 'a', 'g', 'a', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("Rea.ga.ni.en", .acceptable)]
    paperFeatures := [("stem", "Reagani"), ("gloss", "Reagan"), ("syllables", "3"), ("variant", "strong")] }

def ex_1c_moskeijoiden : Datum :=
  { id := "anttila1997_1c_moskeijoiden"
    source := ⟨"anttila-1997", "(1c)"⟩
    language := "finn1318"
    primaryText := "mos.kei.joi.den"
    glossedWords := [⟨['m', 'o', 's', '.', 'k', 'e', 'i', '.', 'j', 'o', 'i', '.', 'd', 'e', 'n'], ['m', 'o', 's', 'q', 'u', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'o', 's', 'k', 'e', 'i', 'j', 'o', 'i', 'd', 'e', 'n'], ['m', 'o', 's', 'q', 'u', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("mos.kei.jo.jen", .acceptable)]
    paperFeatures := [("stem", "moskeija"), ("gloss", "mosque"), ("syllables", "3"), ("variant", "strong")] }

def ex_1c_ministereiden : Datum :=
  { id := "anttila1997_1c_ministereiden"
    source := ⟨"anttila-1997", "(1c)"⟩
    language := "finn1318"
    primaryText := "mi.nis.te.rei.den"
    glossedWords := [⟨['m', 'i', '.', 'n', 'i', 's', '.', 't', 'e', '.', 'r', 'e', 'i', '.', 'd', 'e', 'n'], ['m', 'i', 'n', 'i', 's', 't', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'i', 'n', 'i', 's', 't', 'e', 'r', 'e', 'i', 'd', 'e', 'n'], ['m', 'i', 'n', 'i', 's', 't', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("mi.nis.te.ri.en", .acceptable)]
    paperFeatures := [("stem", "ministeri"), ("gloss", "minister"), ("syllables", "4"), ("variant", "strong")] }

def ex_3a_maiden : Datum :=
  { id := "anttila1997_3a_maiden"
    source := ⟨"anttila-1997", "(3a)"⟩
    language := "finn1318"
    primaryText := "mai.den"
    glossedWords := [⟨['m', 'a', 'i', '.', 'd', 'e', 'n'], ['l', 'a', 'n', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'a', 'i', 'd', 'e', 'n'], ['l', 'a', 'n', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "maa"), ("gloss", "land"), ("syllables", "1"), ("variant", "strong")] }

def ex_3a_teiden : Datum :=
  { id := "anttila1997_3a_teiden"
    source := ⟨"anttila-1997", "(3a)"⟩
    language := "finn1318"
    primaryText := "tei.den"
    glossedWords := [⟨['t', 'e', 'i', '.', 'd', 'e', 'n'], ['r', 'o', 'a', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['t', 'e', 'i', 'd', 'e', 'n'], ['r', 'o', 'a', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "tie"), ("gloss", "road"), ("syllables", "1"), ("variant", "strong")] }

def ex_3b_lasien : Datum :=
  { id := "anttila1997_3b_lasien"
    source := ⟨"anttila-1997", "(3b)"⟩
    language := "finn1318"
    primaryText := "la.si.en"
    glossedWords := [⟨['l', 'a', '.', 's', 'i', '.', 'e', 'n'], ['g', 'l', 'a', 's', 's', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['l', 'a', 's', 'i', 'e', 'n'], ['g', 'l', 'a', 's', 's', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "lasi"), ("gloss", "glass"), ("syllables", "2"), ("variant", "weak")] }

def ex_3c_palttoiden : Datum :=
  { id := "anttila1997_3c_palttoiden"
    source := ⟨"anttila-1997", "(3c)"⟩
    language := "finn1318"
    primaryText := "palt.toi.den"
    glossedWords := [⟨['p', 'a', 'l', 't', '.', 't', 'o', 'i', '.', 'd', 'e', 'n'], ['c', 'o', 'a', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['p', 'a', 'l', 't', 't', 'o', 'i', 'd', 'e', 'n'], ['c', 'o', 'a', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "palttoo"), ("gloss", "coat"), ("syllables", "2"), ("variant", "strong"), ("final_syllable", "heavy")] }

def ex_3c_varkaiden : Datum :=
  { id := "anttila1997_3c_varkaiden"
    source := ⟨"anttila-1997", "(3c)"⟩
    language := "finn1318"
    primaryText := "var.kai.den"
    glossedWords := [⟨['v', 'a', 'r', '.', 'k', 'a', 'i', '.', 'd', 'e', 'n'], ['t', 'h', 'i', 'e', 'f', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['v', 'a', 'r', 'k', 'a', 'i', 'd', 'e', 'n'], ['t', 'h', 'i', 'e', 'f', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "varas"), ("gloss", "thief"), ("syllables", "2"), ("variant", "strong"), ("final_syllable", "heavy")] }

def ex_6a_lemmikkien : Datum :=
  { id := "anttila1997_6a_lemmikkien"
    source := ⟨"anttila-1997", "(6a)"⟩
    language := "finn1318"
    primaryText := "lem.mik.ki.en"
    glossedWords := [⟨['l', 'e', 'm', '.', 'm', 'i', 'k', '.', 'k', 'i', '.', 'e', 'n'], ['p', 'e', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['l', 'e', 'm', 'm', 'i', 'k', 'k', 'i', 'e', 'n'], ['p', 'e', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("lem.mi.kei.den", .acceptable)]
    paperFeatures := [("stem", "lemmikki"), ("gloss", "pet"), ("syllables", "3"), ("variant", "weak")] }

def ex_6a_sihteerien : Datum :=
  { id := "anttila1997_6a_sihteerien"
    source := ⟨"anttila-1997", "(6a)"⟩
    language := "finn1318"
    primaryText := "sih.tee.ri.en"
    glossedWords := [⟨['s', 'i', 'h', '.', 't', 'e', 'e', '.', 'r', 'i', '.', 'e', 'n'], ['s', 'e', 'c', 'r', 'e', 't', 'a', 'r', 'y', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['s', 'i', 'h', 't', 'e', 'e', 'r', 'i', 'e', 'n'], ['s', 'e', 'c', 'r', 'e', 't', 'a', 'r', 'y', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("sih.tee.rei.den", .acceptable)]
    paperFeatures := [("stem", "sihteeri"), ("gloss", "secretary"), ("syllables", "3"), ("variant", "weak")] }

def ex_6a_naapurien : Datum :=
  { id := "anttila1997_6a_naapurien"
    source := ⟨"anttila-1997", "(6a)"⟩
    language := "finn1318"
    primaryText := "naa.pu.ri.en"
    glossedWords := [⟨['n', 'a', 'a', '.', 'p', 'u', '.', 'r', 'i', '.', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['n', 'a', 'a', 'p', 'u', 'r', 'i', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("naa.pu.rei.den", .acceptable)]
    paperFeatures := [("stem", "naapuri"), ("gloss", "neighbor"), ("syllables", "3"), ("variant", "weak")] }

def ex_6b_korjaamojen : Datum :=
  { id := "anttila1997_6b_korjaamojen"
    source := ⟨"anttila-1997", "(6b)"⟩
    language := "finn1318"
    primaryText := "kor.jaa.mo.jen"
    glossedWords := [⟨['k', 'o', 'r', '.', 'j', 'a', 'a', '.', 'm', 'o', '.', 'j', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'o', 'r', 'j', 'a', 'a', 'm', 'o', 'j', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("kor.jaa.moi.den", .acceptable)]
    paperFeatures := [("stem", "korjaamo"), ("gloss", "repair shop"), ("syllables", "3"), ("variant", "weak")] }

def ex_6b_fyysikkojen : Datum :=
  { id := "anttila1997_6b_fyysikkojen"
    source := ⟨"anttila-1997", "(6b)"⟩
    language := "finn1318"
    primaryText := "fyy.sik.ko.jen"
    glossedWords := [⟨['f', 'y', 'y', '.', 's', 'i', 'k', '.', 'k', 'o', '.', 'j', 'e', 'n'], ['p', 'h', 'y', 's', 'i', 'c', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['f', 'y', 'y', 's', 'i', 'k', 'k', 'o', 'j', 'e', 'n'], ['p', 'h', 'y', 's', 'i', 'c', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("fyy.si.koi.den", .acceptable)]
    paperFeatures := [("stem", "fyysikko"), ("gloss", "physicist"), ("syllables", "3"), ("variant", "weak")] }

def ex_6b_lokeroiden : Datum :=
  { id := "anttila1997_6b_lokeroiden"
    source := ⟨"anttila-1997", "(6b)"⟩
    language := "finn1318"
    primaryText := "lo.ke.roi.den"
    glossedWords := [⟨['l', 'o', '.', 'k', 'e', '.', 'r', 'o', 'i', '.', 'd', 'e', 'n'], ['c', 'o', 'm', 'p', 'a', 'r', 't', 'm', 'e', 'n', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['l', 'o', 'k', 'e', 'r', 'o', 'i', 'd', 'e', 'n'], ['c', 'o', 'm', 'p', 'a', 'r', 't', 'm', 'e', 'n', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("lo.ke.ro.jen", .marginal)]
    paperFeatures := [("stem", "lokero"), ("gloss", "compartment"), ("syllables", "3"), ("variant", "strong")] }

def ex_6c_sairaaloiden : Datum :=
  { id := "anttila1997_6c_sairaaloiden"
    source := ⟨"anttila-1997", "(6c)"⟩
    language := "finn1318"
    primaryText := "sai.raa.loi.den"
    glossedWords := [⟨['s', 'a', 'i', '.', 'r', 'a', 'a', '.', 'l', 'o', 'i', '.', 'd', 'e', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['s', 'a', 'i', 'r', 'a', 'a', 'l', 'o', 'i', 'd', 'e', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("sai.raa.lo.jen", .acceptable)]
    paperFeatures := [("stem", "sairaala"), ("gloss", "hospital"), ("syllables", "3"), ("variant", "strong")] }

def ex_6c_kameroiden : Datum :=
  { id := "anttila1997_6c_kameroiden"
    source := ⟨"anttila-1997", "(6c)"⟩
    language := "finn1318"
    primaryText := "ka.me.roi.den"
    glossedWords := [⟨['k', 'a', '.', 'm', 'e', '.', 'r', 'o', 'i', '.', 'd', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'a', 'm', 'e', 'r', 'o', 'i', 'd', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("ka.me.ro.jen", .marginal)]
    paperFeatures := [("stem", "kamera"), ("gloss", "camera"), ("syllables", "3"), ("variant", "strong")] }

def ex_6c_mansikoiden : Datum :=
  { id := "anttila1997_6c_mansikoiden"
    source := ⟨"anttila-1997", "(6c)"⟩
    language := "finn1318"
    primaryText := "man.si.koi.den"
    glossedWords := [⟨['m', 'a', 'n', '.', 's', 'i', '.', 'k', 'o', 'i', '.', 'd', 'e', 'n'], ['s', 't', 'r', 'a', 'w', 'b', 'e', 'r', 'r', 'y', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'a', 'n', 's', 'i', 'k', 'o', 'i', 'd', 'e', 'n'], ['s', 't', 'r', 'a', 'w', 'b', 'e', 'r', 'r', 'y', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("man.sik.ko.jen", .marginal)]
    paperFeatures := [("stem", "mansikka"), ("gloss", "strawberry"), ("syllables", "3"), ("variant", "strong")] }

def ex_33_maiden : Datum :=
  { id := "anttila1997_33_maiden"
    source := ⟨"anttila-1997", "(33)"⟩
    language := "finn1318"
    primaryText := "mai.den"
    glossedWords := [⟨['m', 'a', 'i', '.', 'd', 'e', 'n'], ['l', 'a', 'n', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'a', 'i', 'd', 'e', 'n'], ['l', 'a', 'n', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("ma.jen", .ungrammatical)]
    paperFeatures := [("stem", "maa"), ("gloss", "land"), ("syllables", "1"), ("variant", "strong")] }

def ex_35_kalojen : Datum :=
  { id := "anttila1997_35_kalojen"
    source := ⟨"anttila-1997", "(35)"⟩
    language := "finn1318"
    primaryText := "ka.lo.jen"
    glossedWords := [⟨['k', 'a', '.', 'l', 'o', '.', 'j', 'e', 'n'], ['f', 'i', 's', 'h', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'a', 'l', 'o', 'j', 'e', 'n'], ['f', 'i', 's', 'h', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("ka.loi.den", .ungrammatical)]
    paperFeatures := [("stem", "kala"), ("gloss", "fish"), ("syllables", "2"), ("variant", "weak")] }

def ex_37_maailmoiden : Datum :=
  { id := "anttila1997_37_maailmoiden"
    source := ⟨"anttila-1997", "(37)"⟩
    language := "finn1318"
    primaryText := "maa.il.moi.den"
    glossedWords := [⟨['m', 'a', 'a', '.', 'i', 'l', '.', 'm', 'o', 'i', '.', 'd', 'e', 'n'], ['w', 'o', 'r', 'l', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'a', 'a', 'i', 'l', 'm', 'o', 'i', 'd', 'e', 'n'], ['w', 'o', 'r', 'l', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("maa.il.mo.jen", .acceptable)]
    paperFeatures := [("stem", "maailma"), ("gloss", "world"), ("syllables", "3"), ("variant", "strong")] }

def ex_39_ministerien : Datum :=
  { id := "anttila1997_39_ministerien"
    source := ⟨"anttila-1997", "(39)"⟩
    language := "finn1318"
    primaryText := "mi.nis.te.ri.en"
    glossedWords := [⟨['m', 'i', '.', 'n', 'i', 's', '.', 't', 'e', '.', 'r', 'i', '.', 'e', 'n'], ['m', 'i', 'n', 'i', 's', 't', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'i', 'n', 'i', 's', 't', 'e', 'r', 'i', 'e', 'n'], ['m', 'i', 'n', 'i', 's', 't', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("mi.nis.te.rei.den", .acceptable)]
    paperFeatures := [("stem", "ministeri"), ("gloss", "minister"), ("syllables", "4"), ("variant", "weak")] }

def ex_40_margariinien : Datum :=
  { id := "anttila1997_40_margariinien"
    source := ⟨"anttila-1997", "(40)"⟩
    language := "finn1318"
    primaryText := "mar.ga.rii.ni.en"
    glossedWords := [⟨['m', 'a', 'r', '.', 'g', 'a', '.', 'r', 'i', 'i', '.', 'n', 'i', '.', 'e', 'n'], ['m', 'a', 'r', 'g', 'a', 'r', 'i', 'n', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'a', 'r', 'g', 'a', 'r', 'i', 'i', 'n', 'i', 'e', 'n'], ['m', 'a', 'r', 'g', 'a', 'r', 'i', 'n', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("mar.ga.rii.nei.den", .ungrammatical)]
    paperFeatures := [("stem", "margariini"), ("gloss", "margarine"), ("syllables", "4"), ("variant", "weak")] }

def ex_42_aleksantereiden : Datum :=
  { id := "anttila1997_42_aleksantereiden"
    source := ⟨"anttila-1997", "(42)"⟩
    language := "finn1318"
    primaryText := "A.lek.san.te.rei.den"
    glossedWords := [⟨['A', '.', 'l', 'e', 'k', '.', 's', 'a', 'n', '.', 't', 'e', '.', 'r', 'e', 'i', '.', 'd', 'e', 'n'], ['A', 'l', 'e', 'x', 'a', 'n', 'd', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['A', 'l', 'e', 'k', 's', 'a', 'n', 't', 'e', 'r', 'e', 'i', 'd', 'e', 'n'], ['A', 'l', 'e', 'x', 'a', 'n', 'd', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("A.lek.san.te.ri.en", .acceptable)]
    paperFeatures := [("stem", "Aleksanteri"), ("gloss", "Alexander"), ("syllables", "5"), ("variant", "strong")] }

def ex_43_koordinaatistoiden : Datum :=
  { id := "anttila1997_43_koordinaatistoiden"
    source := ⟨"anttila-1997", "(43)"⟩
    language := "finn1318"
    primaryText := "koor.di.naa.tis.toi.den"
    glossedWords := [⟨['k', 'o', 'o', 'r', '.', 'd', 'i', '.', 'n', 'a', 'a', '.', 't', 'i', 's', '.', 't', 'o', 'i', '.', 'd', 'e', 'n'], ['c', 'o', 'o', 'r', 'd', 'i', 'n', 'a', 't', 'e', ' ', 'g', 'r', 'i', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'o', 'o', 'r', 'd', 'i', 'n', 'a', 'a', 't', 'i', 's', 't', 'o', 'i', 'd', 'e', 'n'], ['c', 'o', 'o', 'r', 'd', 'i', 'n', 'a', 't', 'e', ' ', 'g', 'r', 'i', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("koor.di.naa.tis.to.jen", .acceptable)]
    paperFeatures := [("stem", "koordinaatisto"), ("gloss", "coordinate grid"), ("syllables", "5"), ("variant", "strong")] }

def ex_44_italiaanojen : Datum :=
  { id := "anttila1997_44_italiaanojen"
    source := ⟨"anttila-1997", "(44)"⟩
    language := "finn1318"
    primaryText := "i.ta.li.aa.no.jen"
    glossedWords := [⟨['i', '.', 't', 'a', '.', 'l', 'i', '.', 'a', 'a', '.', 'n', 'o', '.', 'j', 'e', 'n'], ['I', 't', 'a', 'l', 'i', 'a', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['i', 't', 'a', 'l', 'i', 'a', 'a', 'n', 'o', 'j', 'e', 'n'], ['I', 't', 'a', 'l', 'i', 'a', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("i.ta.li.aa.noi.den", .ungrammatical)]
    paperFeatures := [("stem", "italiaano"), ("gloss", "Italian"), ("syllables", "5"), ("variant", "weak")] }

def ex_46_intellektuellien : Datum :=
  { id := "anttila1997_46_intellektuellien"
    source := ⟨"anttila-1997", "(46)"⟩
    language := "finn1318"
    primaryText := "in.tel.lek.tu.el.li.en"
    glossedWords := [⟨['i', 'n', '.', 't', 'e', 'l', '.', 'l', 'e', 'k', '.', 't', 'u', '.', 'e', 'l', '.', 'l', 'i', '.', 'e', 'n'], ['i', 'n', 't', 'e', 'l', 'l', 'e', 'c', 't', 'u', 'a', 'l', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['i', 'n', 't', 'e', 'l', 'l', 'e', 'k', 't', 'u', 'e', 'l', 'l', 'i', 'e', 'n'], ['i', 'n', 't', 'e', 'l', 'l', 'e', 'c', 't', 'u', 'a', 'l', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("in.tel.lek.tu.el.lei.den", .ungrammatical)]
    paperFeatures := [("stem", "intellektuelli"), ("gloss", "intellectual"), ("syllables", "6"), ("variant", "weak")] }

def ex_47_eksistentialistien : Datum :=
  { id := "anttila1997_47_eksistentialistien"
    source := ⟨"anttila-1997", "(47)"⟩
    language := "finn1318"
    primaryText := "ek.sis.ten.ti.a.lis.ti.en"
    glossedWords := [⟨['e', 'k', '.', 's', 'i', 's', '.', 't', 'e', 'n', '.', 't', 'i', '.', 'a', '.', 'l', 'i', 's', '.', 't', 'i', '.', 'e', 'n'], ['e', 'x', 'i', 's', 't', 'e', 'n', 't', 'i', 'a', 'l', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['e', 'k', 's', 'i', 's', 't', 'e', 'n', 't', 'i', 'a', 'l', 'i', 's', 't', 'i', 'e', 'n'], ['e', 'x', 'i', 's', 't', 'e', 'n', 't', 'i', 'a', 'l', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("ek.sis.ten.ti.a.lis.tei.den", .ungrammatical)]
    paperFeatures := [("stem", "eksistentialisti"), ("gloss", "existentialist"), ("syllables", "7"), ("variant", "weak")] }

def ex_48a_kamerojen : Datum :=
  { id := "anttila1997_48a_kamerojen"
    source := ⟨"anttila-1997", "(48a)"⟩
    method := some .corpus
    language := "finn1318"
    primaryText := "ka.me.ro.jen"
    glossedWords := [⟨['k', 'a', '.', 'm', 'e', '.', 'r', 'o', '.', 'j', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'a', 'm', 'e', 'r', 'o', 'j', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .marginal
    paperFeatures := [("stem", "kamera"), ("gloss", "camera"), ("syllables", "3"), ("variant", "weak"), ("motif", "l.ta"), ("obs_pct", "0.6")] }

def ex_48a_kameroiden : Datum :=
  { id := "anttila1997_48a_kameroiden"
    source := ⟨"anttila-1997", "(48a)"⟩
    method := some .corpus
    language := "finn1318"
    primaryText := "ka.me.roi.den"
    glossedWords := [⟨['k', 'a', '.', 'm', 'e', '.', 'r', 'o', 'i', '.', 'd', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'a', 'm', 'e', 'r', 'o', 'i', 'd', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "kamera"), ("gloss", "camera"), ("syllables", "3"), ("variant", "strong"), ("motif", "l.taa"), ("obs_pct", "99.4")] }

def ex_48b_sairaalojen : Datum :=
  { id := "anttila1997_48b_sairaalojen"
    source := ⟨"anttila-1997", "(48b)"⟩
    method := some .corpus
    language := "finn1318"
    primaryText := "sai.raa.lo.jen"
    glossedWords := [⟨['s', 'a', 'i', '.', 'r', 'a', 'a', '.', 'l', 'o', '.', 'j', 'e', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['s', 'a', 'i', 'r', 'a', 'a', 'l', 'o', 'j', 'e', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "sairaala"), ("gloss", "hospital"), ("syllables", "3"), ("variant", "weak"), ("motif", "h.ta"), ("obs_pct", "49.5")] }

def ex_48b_sairaaloiden : Datum :=
  { id := "anttila1997_48b_sairaaloiden"
    source := ⟨"anttila-1997", "(48b)"⟩
    method := some .corpus
    language := "finn1318"
    primaryText := "sai.raa.loi.den"
    glossedWords := [⟨['s', 'a', 'i', '.', 'r', 'a', 'a', '.', 'l', 'o', 'i', '.', 'd', 'e', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['s', 'a', 'i', 'r', 'a', 'a', 'l', 'o', 'i', 'd', 'e', 'n'], ['h', 'o', 's', 'p', 'i', 't', 'a', 'l', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "sairaala"), ("gloss", "hospital"), ("syllables", "3"), ("variant", "strong"), ("motif", "h.taa"), ("obs_pct", "50.5")] }

def ex_48c_naapurien : Datum :=
  { id := "anttila1997_48c_naapurien"
    source := ⟨"anttila-1997", "(48c)"⟩
    method := some .corpus
    language := "finn1318"
    primaryText := "naa.pu.ri.en"
    glossedWords := [⟨['n', 'a', 'a', '.', 'p', 'u', '.', 'r', 'i', '.', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['n', 'a', 'a', 'p', 'u', 'r', 'i', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "naapuri"), ("gloss", "neighbor"), ("syllables", "3"), ("variant", "weak"), ("motif", "l.ti"), ("obs_pct", "63.1")] }

def ex_48c_naapureiden : Datum :=
  { id := "anttila1997_48c_naapureiden"
    source := ⟨"anttila-1997", "(48c)"⟩
    method := some .corpus
    language := "finn1318"
    primaryText := "naa.pu.rei.den"
    glossedWords := [⟨['n', 'a', 'a', '.', 'p', 'u', '.', 'r', 'e', 'i', '.', 'd', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['n', 'a', 'a', 'p', 'u', 'r', 'e', 'i', 'd', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "naapuri"), ("gloss", "neighbor"), ("syllables", "3"), ("variant", "strong"), ("motif", "l.tii"), ("obs_pct", "36.9")] }

def ex_48d_korjaamojen : Datum :=
  { id := "anttila1997_48d_korjaamojen"
    source := ⟨"anttila-1997", "(48d)"⟩
    method := some .corpus
    language := "finn1318"
    primaryText := "kor.jaa.mo.jen"
    glossedWords := [⟨['k', 'o', 'r', '.', 'j', 'a', 'a', '.', 'm', 'o', '.', 'j', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'o', 'r', 'j', 'a', 'a', 'm', 'o', 'j', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "korjaamo"), ("gloss", "repair shop"), ("syllables", "3"), ("variant", "weak"), ("motif", "h.to"), ("obs_pct", "82.2")] }

def ex_48d_korjaamoiden : Datum :=
  { id := "anttila1997_48d_korjaamoiden"
    source := ⟨"anttila-1997", "(48d)"⟩
    method := some .corpus
    language := "finn1318"
    primaryText := "kor.jaa.moi.den"
    glossedWords := [⟨['k', 'o', 'r', '.', 'j', 'a', 'a', '.', 'm', 'o', 'i', '.', 'd', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'o', 'r', 'j', 'a', 'a', 'm', 'o', 'i', 'd', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "korjaamo"), ("gloss", "repair shop"), ("syllables", "3"), ("variant", "strong"), ("motif", "h.too"), ("obs_pct", "17.8")] }

def ex_531a_kameroiden : Datum :=
  { id := "anttila1997_531a_kameroiden"
    source := ⟨"anttila-1997", "(53) 1a"⟩
    language := "finn1318"
    primaryText := "ka.me.roi.den"
    glossedWords := [⟨['k', 'a', '.', 'm', 'e', '.', 'r', 'o', 'i', '.', 'd', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'a', 'm', 'e', 'r', 'o', 'i', 'd', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "kamera"), ("gloss", "camera"), ("syllables", "3"), ("variant", "strong"), ("motif", "l.taa"), ("pred_pct", "100"), ("obs_pct", "99.4"), ("count", "720")] }

def ex_531b_kamerojen : Datum :=
  { id := "anttila1997_531b_kamerojen"
    source := ⟨"anttila-1997", "(53) 1b"⟩
    language := "finn1318"
    primaryText := "ka.me.ro.jen"
    glossedWords := [⟨['k', 'a', '.', 'm', 'e', '.', 'r', 'o', '.', 'j', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'a', 'm', 'e', 'r', 'o', 'j', 'e', 'n'], ['c', 'a', 'm', 'e', 'r', 'a', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "kamera"), ("gloss", "camera"), ("syllables", "3"), ("variant", "weak"), ("motif", "l.ta"), ("pred_pct", "0"), ("obs_pct", "0.6"), ("count", "4")] }

def ex_532a_heteroiden : Datum :=
  { id := "anttila1997_532a_heteroiden"
    source := ⟨"anttila-1997", "(53) 2a"⟩
    language := "finn1318"
    primaryText := "he.te.roi.den"
    glossedWords := [⟨['h', 'e', '.', 't', 'e', '.', 'r', 'o', 'i', '.', 'd', 'e', 'n'], ['h', 'e', 't', 'e', 'r', 'o', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['h', 'e', 't', 'e', 'r', 'o', 'i', 'd', 'e', 'n'], ['h', 'e', 't', 'e', 'r', 'o', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "hetero"), ("gloss", "hetero"), ("syllables", "3"), ("variant", "strong"), ("motif", "l.too"), ("pred_pct", "100"), ("obs_pct", "99.5"), ("count", "389")] }

def ex_532b_heterojen : Datum :=
  { id := "anttila1997_532b_heterojen"
    source := ⟨"anttila-1997", "(53) 2b"⟩
    language := "finn1318"
    primaryText := "he.te.ro.jen"
    glossedWords := [⟨['h', 'e', '.', 't', 'e', '.', 'r', 'o', '.', 'j', 'e', 'n'], ['h', 'e', 't', 'e', 'r', 'o', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['h', 'e', 't', 'e', 'r', 'o', 'j', 'e', 'n'], ['h', 'e', 't', 'e', 'r', 'o', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "hetero"), ("gloss", "hetero"), ("syllables", "3"), ("variant", "weak"), ("motif", "l.to"), ("pred_pct", "0"), ("obs_pct", "0.5"), ("count", "2")] }

def ex_533a_naapureiden : Datum :=
  { id := "anttila1997_533a_naapureiden"
    source := ⟨"anttila-1997", "(53) 3a"⟩
    language := "finn1318"
    primaryText := "naa.pu.rei.den"
    glossedWords := [⟨['n', 'a', 'a', '.', 'p', 'u', '.', 'r', 'e', 'i', '.', 'd', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['n', 'a', 'a', 'p', 'u', 'r', 'e', 'i', 'd', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "naapuri"), ("gloss", "neighbor"), ("syllables", "3"), ("variant", "strong"), ("motif", "l.tii"), ("pred_pct", "33"), ("obs_pct", "36.9"), ("count", "215")] }

def ex_533b_naapurien : Datum :=
  { id := "anttila1997_533b_naapurien"
    source := ⟨"anttila-1997", "(53) 3b"⟩
    language := "finn1318"
    primaryText := "naa.pu.ri.en"
    glossedWords := [⟨['n', 'a', 'a', '.', 'p', 'u', '.', 'r', 'i', '.', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['n', 'a', 'a', 'p', 'u', 'r', 'i', 'e', 'n'], ['n', 'e', 'i', 'g', 'h', 'b', 'o', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "naapuri"), ("gloss", "neighbor"), ("syllables", "3"), ("variant", "weak"), ("motif", "l.ti"), ("pred_pct", "67"), ("obs_pct", "63.1"), ("count", "368")] }

def ex_534a_maailmoiden : Datum :=
  { id := "anttila1997_534a_maailmoiden"
    source := ⟨"anttila-1997", "(53) 4a"⟩
    language := "finn1318"
    primaryText := "maa.il.moi.den"
    glossedWords := [⟨['m', 'a', 'a', '.', 'i', 'l', '.', 'm', 'o', 'i', '.', 'd', 'e', 'n'], ['w', 'o', 'r', 'l', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'a', 'a', 'i', 'l', 'm', 'o', 'i', 'd', 'e', 'n'], ['w', 'o', 'r', 'l', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "maailma"), ("gloss", "world"), ("syllables", "3"), ("variant", "strong"), ("motif", "h.taa"), ("pred_pct", "50"), ("obs_pct", "50.5"), ("count", "46")] }

def ex_534b_maailmojen : Datum :=
  { id := "anttila1997_534b_maailmojen"
    source := ⟨"anttila-1997", "(53) 4b"⟩
    language := "finn1318"
    primaryText := "maa.il.mo.jen"
    glossedWords := [⟨['m', 'a', 'a', '.', 'i', 'l', '.', 'm', 'o', '.', 'j', 'e', 'n'], ['w', 'o', 'r', 'l', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'a', 'a', 'i', 'l', 'm', 'o', 'j', 'e', 'n'], ['w', 'o', 'r', 'l', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "maailma"), ("gloss", "world"), ("syllables", "3"), ("variant", "weak"), ("motif", "h.ta"), ("pred_pct", "50"), ("obs_pct", "49.5"), ("count", "45")] }

def ex_535a_korjaamoiden : Datum :=
  { id := "anttila1997_535a_korjaamoiden"
    source := ⟨"anttila-1997", "(53) 5a"⟩
    language := "finn1318"
    primaryText := "kor.jaa.moi.den"
    glossedWords := [⟨['k', 'o', 'r', '.', 'j', 'a', 'a', '.', 'm', 'o', 'i', '.', 'd', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'o', 'r', 'j', 'a', 'a', 'm', 'o', 'i', 'd', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "korjaamo"), ("gloss", "repair shop"), ("syllables", "3"), ("variant", "strong"), ("motif", "h.too"), ("pred_pct", "20"), ("obs_pct", "17.8"), ("count", "76")] }

def ex_535b_korjaamojen : Datum :=
  { id := "anttila1997_535b_korjaamojen"
    source := ⟨"anttila-1997", "(53) 5b"⟩
    language := "finn1318"
    primaryText := "kor.jaa.mo.jen"
    glossedWords := [⟨['k', 'o', 'r', '.', 'j', 'a', 'a', '.', 'm', 'o', '.', 'j', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'o', 'r', 'j', 'a', 'a', 'm', 'o', 'j', 'e', 'n'], ['r', 'e', 'p', 'a', 'i', 'r', ' ', 's', 'h', 'o', 'p', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "korjaamo"), ("gloss", "repair shop"), ("syllables", "3"), ("variant", "weak"), ("motif", "h.to"), ("pred_pct", "80"), ("obs_pct", "82.2"), ("count", "350")] }

def ex_536a_poliiseiden : Datum :=
  { id := "anttila1997_536a_poliiseiden"
    source := ⟨"anttila-1997", "(53) 6a"⟩
    language := "finn1318"
    primaryText := "po.lii.sei.den"
    glossedWords := [⟨['p', 'o', '.', 'l', 'i', 'i', '.', 's', 'e', 'i', '.', 'd', 'e', 'n'], ['p', 'o', 'l', 'i', 'c', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['p', 'o', 'l', 'i', 'i', 's', 'e', 'i', 'd', 'e', 'n'], ['p', 'o', 'l', 'i', 'c', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "poliisi"), ("gloss", "police"), ("syllables", "3"), ("variant", "strong"), ("motif", "h.tii"), ("pred_pct", "0"), ("obs_pct", "1.6"), ("count", "13")] }

def ex_536b_poliisien : Datum :=
  { id := "anttila1997_536b_poliisien"
    source := ⟨"anttila-1997", "(53) 6b"⟩
    language := "finn1318"
    primaryText := "po.lii.si.en"
    glossedWords := [⟨['p', 'o', '.', 'l', 'i', 'i', '.', 's', 'i', '.', 'e', 'n'], ['p', 'o', 'l', 'i', 'c', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['p', 'o', 'l', 'i', 'i', 's', 'i', 'e', 'n'], ['p', 'o', 'l', 'i', 'c', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "poliisi"), ("gloss", "police"), ("syllables", "3"), ("variant", "weak"), ("motif", "h.ti"), ("pred_pct", "100"), ("obs_pct", "98.4"), ("count", "806")] }

def ex_541a_taiteilijoiden : Datum :=
  { id := "anttila1997_541a_taiteilijoiden"
    source := ⟨"anttila-1997", "(54) 1a"⟩
    language := "finn1318"
    primaryText := "tai.tei.li.joi.den"
    glossedWords := [⟨['t', 'a', 'i', '.', 't', 'e', 'i', '.', 'l', 'i', '.', 'j', 'o', 'i', '.', 'd', 'e', 'n'], ['a', 'r', 't', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['t', 'a', 'i', 't', 'e', 'i', 'l', 'i', 'j', 'o', 'i', 'd', 'e', 'n'], ['a', 'r', 't', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "taiteilija"), ("gloss", "artist"), ("syllables", "4"), ("variant", "strong"), ("motif", "l.taa"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "276")] }

def ex_542a_luetteloiden : Datum :=
  { id := "anttila1997_542a_luetteloiden"
    source := ⟨"anttila-1997", "(54) 2a"⟩
    language := "finn1318"
    primaryText := "lu.et.te.loi.den"
    glossedWords := [⟨['l', 'u', '.', 'e', 't', '.', 't', 'e', '.', 'l', 'o', 'i', '.', 'd', 'e', 'n'], ['c', 'a', 't', 'a', 'l', 'o', 'g', 'u', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['l', 'u', 'e', 't', 't', 'e', 'l', 'o', 'i', 'd', 'e', 'n'], ['c', 'a', 't', 'a', 'l', 'o', 'g', 'u', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "luettelo"), ("gloss", "catalogue"), ("syllables", "4"), ("variant", "strong"), ("motif", "l.too"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "25")] }

def ex_543a_ministereiden : Datum :=
  { id := "anttila1997_543a_ministereiden"
    source := ⟨"anttila-1997", "(54) 3a"⟩
    language := "finn1318"
    primaryText := "mi.nis.te.rei.den"
    glossedWords := [⟨['m', 'i', '.', 'n', 'i', 's', '.', 't', 'e', '.', 'r', 'e', 'i', '.', 'd', 'e', 'n'], ['m', 'i', 'n', 'i', 's', 't', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'i', 'n', 'i', 's', 't', 'e', 'r', 'e', 'i', 'd', 'e', 'n'], ['m', 'i', 'n', 'i', 's', 't', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "ministeri"), ("gloss", "minister"), ("syllables", "4"), ("variant", "strong"), ("motif", "l.tii"), ("pred_pct", "33"), ("obs_pct", "14.3"), ("count", "39")] }

def ex_543b_ministerien : Datum :=
  { id := "anttila1997_543b_ministerien"
    source := ⟨"anttila-1997", "(54) 3b"⟩
    language := "finn1318"
    primaryText := "mi.nis.te.ri.en"
    glossedWords := [⟨['m', 'i', '.', 'n', 'i', 's', '.', 't', 'e', '.', 'r', 'i', '.', 'e', 'n'], ['m', 'i', 'n', 'i', 's', 't', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'i', 'n', 'i', 's', 't', 'e', 'r', 'i', 'e', 'n'], ['m', 'i', 'n', 'i', 's', 't', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "ministeri"), ("gloss", "minister"), ("syllables", "4"), ("variant", "weak"), ("motif", "l.ti"), ("pred_pct", "67"), ("obs_pct", "85.7"), ("count", "234")] }

def ex_544b_luonnehdintojen : Datum :=
  { id := "anttila1997_544b_luonnehdintojen"
    source := ⟨"anttila-1997", "(54) 4b"⟩
    language := "finn1318"
    primaryText := "luon.neh.din.to.jen"
    glossedWords := [⟨['l', 'u', 'o', 'n', '.', 'n', 'e', 'h', '.', 'd', 'i', 'n', '.', 't', 'o', '.', 'j', 'e', 'n'], ['c', 'h', 'a', 'r', 'a', 'c', 't', 'e', 'r', 'i', 'z', 'a', 't', 'i', 'o', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['l', 'u', 'o', 'n', 'n', 'e', 'h', 'd', 'i', 'n', 't', 'o', 'j', 'e', 'n'], ['c', 'h', 'a', 'r', 'a', 'c', 't', 'e', 'r', 'i', 'z', 'a', 't', 'i', 'o', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "luonnehdinto"), ("gloss", "characterization"), ("syllables", "4"), ("variant", "weak"), ("motif", "h.ta"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "1")] }

def ex_545b_edustustojen : Datum :=
  { id := "anttila1997_545b_edustustojen"
    source := ⟨"anttila-1997", "(54) 5b"⟩
    language := "finn1318"
    primaryText := "e.dus.tus.to.jen"
    glossedWords := [⟨['e', '.', 'd', 'u', 's', '.', 't', 'u', 's', '.', 't', 'o', '.', 'j', 'e', 'n'], ['d', 'e', 'l', 'e', 'g', 'a', 't', 'i', 'o', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['e', 'd', 'u', 's', 't', 'u', 's', 't', 'o', 'j', 'e', 'n'], ['d', 'e', 'l', 'e', 'g', 'a', 't', 'i', 'o', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "edustusto"), ("gloss", "delegation"), ("syllables", "4"), ("variant", "weak"), ("motif", "h.to"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "84")] }

def ex_546b_margariinien : Datum :=
  { id := "anttila1997_546b_margariinien"
    source := ⟨"anttila-1997", "(54) 6b"⟩
    language := "finn1318"
    primaryText := "mar.ga.rii.ni.en"
    glossedWords := [⟨['m', 'a', 'r', '.', 'g', 'a', '.', 'r', 'i', 'i', '.', 'n', 'i', '.', 'e', 'n'], ['m', 'a', 'r', 'g', 'a', 'r', 'i', 'n', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['m', 'a', 'r', 'g', 'a', 'r', 'i', 'i', 'n', 'i', 'e', 'n'], ['m', 'a', 'r', 'g', 'a', 'r', 'i', 'n', 'e', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "margariini"), ("gloss", "margarine"), ("syllables", "4"), ("variant", "weak"), ("motif", "h.ti"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "736")] }

def ex_551a_ajattelijoiden : Datum :=
  { id := "anttila1997_551a_ajattelijoiden"
    source := ⟨"anttila-1997", "(55) 1a"⟩
    language := "finn1318"
    primaryText := "a.jat.te.li.joi.den"
    glossedWords := [⟨['a', '.', 'j', 'a', 't', '.', 't', 'e', '.', 'l', 'i', '.', 'j', 'o', 'i', '.', 'd', 'e', 'n'], ['t', 'h', 'i', 'n', 'k', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['a', 'j', 'a', 't', 't', 'e', 'l', 'i', 'j', 'o', 'i', 'd', 'e', 'n'], ['t', 'h', 'i', 'n', 'k', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "ajattelija"), ("gloss", "thinker"), ("syllables", "5"), ("variant", "strong"), ("motif", "l.taa"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "101")] }

def ex_552a_televisioiden : Datum :=
  { id := "anttila1997_552a_televisioiden"
    source := ⟨"anttila-1997", "(55) 2a"⟩
    language := "finn1318"
    primaryText := "te.le.vi.si.oi.den"
    glossedWords := [⟨['t', 'e', '.', 'l', 'e', '.', 'v', 'i', '.', 's', 'i', '.', 'o', 'i', '.', 'd', 'e', 'n'], ['t', 'e', 'l', 'e', 'v', 'i', 's', 'i', 'o', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['t', 'e', 'l', 'e', 'v', 'i', 's', 'i', 'o', 'i', 'd', 'e', 'n'], ['t', 'e', 'l', 'e', 'v', 'i', 's', 'i', 'o', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "televisio"), ("gloss", "television"), ("syllables", "5"), ("variant", "strong"), ("motif", "l.too"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "41")] }

def ex_553a_aleksantereiden : Datum :=
  { id := "anttila1997_553a_aleksantereiden"
    source := ⟨"anttila-1997", "(55) 3a"⟩
    language := "finn1318"
    primaryText := "A.lek.san.te.rei.den"
    glossedWords := [⟨['A', '.', 'l', 'e', 'k', '.', 's', 'a', 'n', '.', 't', 'e', '.', 'r', 'e', 'i', '.', 'd', 'e', 'n'], ['A', 'l', 'e', 'x', 'a', 'n', 'd', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['A', 'l', 'e', 'k', 's', 'a', 'n', 't', 'e', 'r', 'e', 'i', 'd', 'e', 'n'], ['A', 'l', 'e', 'x', 'a', 'n', 'd', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "Aleksanteri"), ("gloss", "Alexander"), ("syllables", "5"), ("variant", "strong"), ("motif", "l.tii"), ("pred_pct", "33"), ("obs_pct", "11.8"), ("count", "2")] }

def ex_553b_aleksanterien : Datum :=
  { id := "anttila1997_553b_aleksanterien"
    source := ⟨"anttila-1997", "(55) 3b"⟩
    language := "finn1318"
    primaryText := "A.lek.san.te.ri.en"
    glossedWords := [⟨['A', '.', 'l', 'e', 'k', '.', 's', 'a', 'n', '.', 't', 'e', '.', 'r', 'i', '.', 'e', 'n'], ['A', 'l', 'e', 'x', 'a', 'n', 'd', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['A', 'l', 'e', 'k', 's', 'a', 'n', 't', 'e', 'r', 'i', 'e', 'n'], ['A', 'l', 'e', 'x', 'a', 'n', 'd', 'e', 'r', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "Aleksanteri"), ("gloss", "Alexander"), ("syllables", "5"), ("variant", "weak"), ("motif", "l.ti"), ("pred_pct", "67"), ("obs_pct", "88.2"), ("count", "15")] }

def ex_554b_evankelistojen : Datum :=
  { id := "anttila1997_554b_evankelistojen"
    source := ⟨"anttila-1997", "(55) 4b"⟩
    language := "finn1318"
    primaryText := "e.van.ke.lis.to.jen"
    glossedWords := [⟨['e', '.', 'v', 'a', 'n', '.', 'k', 'e', '.', 'l', 'i', 's', '.', 't', 'o', '.', 'j', 'e', 'n'], ['e', 'v', 'a', 'n', 'g', 'e', 'l', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['e', 'v', 'a', 'n', 'k', 'e', 'l', 'i', 's', 't', 'o', 'j', 'e', 'n'], ['e', 'v', 'a', 'n', 'g', 'e', 'l', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "evankelisto"), ("gloss", "evangelist"), ("syllables", "5"), ("variant", "weak"), ("motif", "l.h.ta"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "2")] }

def ex_555b_italiaanojen : Datum :=
  { id := "anttila1997_555b_italiaanojen"
    source := ⟨"anttila-1997", "(55) 5b"⟩
    language := "finn1318"
    primaryText := "i.ta.li.aa.no.jen"
    glossedWords := [⟨['i', '.', 't', 'a', '.', 'l', 'i', '.', 'a', 'a', '.', 'n', 'o', '.', 'j', 'e', 'n'], ['I', 't', 'a', 'l', 'i', 'a', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['i', 't', 'a', 'l', 'i', 'a', 'a', 'n', 'o', 'j', 'e', 'n'], ['I', 't', 'a', 'l', 'i', 'a', 'n', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "italiaano"), ("gloss", "Italian"), ("syllables", "5"), ("variant", "weak"), ("motif", "l.h.to"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "1")] }

def ex_555c_koordinaatistoiden : Datum :=
  { id := "anttila1997_555c_koordinaatistoiden"
    source := ⟨"anttila-1997", "(55) 5c"⟩
    language := "finn1318"
    primaryText := "koor.di.naa.tis.toi.den"
    glossedWords := [⟨['k', 'o', 'o', 'r', '.', 'd', 'i', '.', 'n', 'a', 'a', '.', 't', 'i', 's', '.', 't', 'o', 'i', '.', 'd', 'e', 'n'], ['c', 'o', 'o', 'r', 'd', 'i', 'n', 'a', 't', 'e', ' ', 'g', 'r', 'i', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'o', 'o', 'r', 'd', 'i', 'n', 'a', 'a', 't', 'i', 's', 't', 'o', 'i', 'd', 'e', 'n'], ['c', 'o', 'o', 'r', 'd', 'i', 'n', 'a', 't', 'e', ' ', 'g', 'r', 'i', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "koordinaatisto"), ("gloss", "coordinate grid"), ("syllables", "5"), ("variant", "strong"), ("motif", "h.h.too"), ("pred_pct", "20"), ("obs_pct", "20"), ("count", "2")] }

def ex_555d_koordinaatistojen : Datum :=
  { id := "anttila1997_555d_koordinaatistojen"
    source := ⟨"anttila-1997", "(55) 5d"⟩
    language := "finn1318"
    primaryText := "koor.di.naa.tis.to.jen"
    glossedWords := [⟨['k', 'o', 'o', 'r', '.', 'd', 'i', '.', 'n', 'a', 'a', '.', 't', 'i', 's', '.', 't', 'o', '.', 'j', 'e', 'n'], ['c', 'o', 'o', 'r', 'd', 'i', 'n', 'a', 't', 'e', ' ', 'g', 'r', 'i', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['k', 'o', 'o', 'r', 'd', 'i', 'n', 'a', 'a', 't', 'i', 's', 't', 'o', 'j', 'e', 'n'], ['c', 'o', 'o', 'r', 'd', 'i', 'n', 'a', 't', 'e', ' ', 'g', 'r', 'i', 'd', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "koordinaatisto"), ("gloss", "coordinate grid"), ("syllables", "5"), ("variant", "weak"), ("motif", "h.h.to"), ("pred_pct", "80"), ("obs_pct", "80"), ("count", "8")] }

def ex_556b_sosialistien : Datum :=
  { id := "anttila1997_556b_sosialistien"
    source := ⟨"anttila-1997", "(55) 6b"⟩
    language := "finn1318"
    primaryText := "so.si.a.lis.ti.en"
    glossedWords := [⟨['s', 'o', '.', 's', 'i', '.', 'a', '.', 'l', 'i', 's', '.', 't', 'i', '.', 'e', 'n'], ['s', 'o', 'c', 'i', 'a', 'l', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], [⟨['s', 'o', 's', 'i', 'a', 'l', 'i', 's', 't', 'i', 'e', 'n'], ['s', 'o', 'c', 'i', 'a', 'l', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "sosialisti"), ("gloss", "socialist"), ("syllables", "5"), ("variant", "weak"), ("motif", "l.h.ti"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "99")] }

def ex_556d_avantgardistien : Datum :=
  { id := "anttila1997_556d_avantgardistien"
    source := ⟨"anttila-1997", "(55) 6d"⟩
    language := "finn1318"
    primaryText := "a.vant.gar.dis.ti.en"
    glossedWords := [⟨['a', '.', 'v', 'a', 'n', 't', '.', 'g', 'a', 'r', '.', 'd', 'i', 's', '.', 't', 'i', '.', 'e', 'n'], ['a', 'v', 'a', 'n', 't', '-', 'g', 'a', 'r', 'd', 'i', 's', 't', '.', 'G', 'E', 'N', '.', 'P', 'L'], []⟩]
    judgment := .acceptable
    paperFeatures := [("stem", "avantgardisti"), ("gloss", "avant-gardist"), ("syllables", "5"), ("variant", "weak"), ("motif", "h.h.ti"), ("pred_pct", "100"), ("obs_pct", "100"), ("count", "2")] }

def all : List Datum := [ex_1a_puiden, ex_1a_potilaiden, ex_1b_kalojen, ex_1b_margariinien, ex_1c_naapureiden, ex_1c_reaganeiden, ex_1c_moskeijoiden, ex_1c_ministereiden, ex_3a_maiden, ex_3a_teiden, ex_3b_lasien, ex_3c_palttoiden, ex_3c_varkaiden, ex_6a_lemmikkien, ex_6a_sihteerien, ex_6a_naapurien, ex_6b_korjaamojen, ex_6b_fyysikkojen, ex_6b_lokeroiden, ex_6c_sairaaloiden, ex_6c_kameroiden, ex_6c_mansikoiden, ex_33_maiden, ex_35_kalojen, ex_37_maailmoiden, ex_39_ministerien, ex_40_margariinien, ex_42_aleksantereiden, ex_43_koordinaatistoiden, ex_44_italiaanojen, ex_46_intellektuellien, ex_47_eksistentialistien, ex_48a_kamerojen, ex_48a_kameroiden, ex_48b_sairaalojen, ex_48b_sairaaloiden, ex_48c_naapurien, ex_48c_naapureiden, ex_48d_korjaamojen, ex_48d_korjaamoiden, ex_531a_kameroiden, ex_531b_kamerojen, ex_532a_heteroiden, ex_532b_heterojen, ex_533a_naapureiden, ex_533b_naapurien, ex_534a_maailmoiden, ex_534b_maailmojen, ex_535a_korjaamoiden, ex_535b_korjaamojen, ex_536a_poliiseiden, ex_536b_poliisien, ex_541a_taiteilijoiden, ex_542a_luetteloiden, ex_543a_ministereiden, ex_543b_ministerien, ex_544b_luonnehdintojen, ex_545b_edustustojen, ex_546b_margariinien, ex_551a_ajattelijoiden, ex_552a_televisioiden, ex_553a_aleksantereiden, ex_553b_aleksanterien, ex_554b_evankelistojen, ex_555b_italiaanojen, ex_555c_koordinaatistoiden, ex_555d_koordinaatistojen, ex_556b_sosialistien, ex_556d_avantgardistien]

end Anttila1997.Examples
