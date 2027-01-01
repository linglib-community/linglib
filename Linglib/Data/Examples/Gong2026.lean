module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Gong2026` — typed example data

Auto-generated from `Linglib/Data/Examples/Gong2026.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Gong2026.Examples`.
-/

@[expose] public section

namespace Gong2026.Examples

def ex_2b : Datum :=
  { id := "gong2026_2b"
    source := ⟨"gong-2026", "(2b)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ene em-iig emč-∅ namaig uu-san gej khel-sen."
    glossedWords := [⟨['E', 'n', 'e'], ['t', 'h', 'i', 's'], [⟨['E', 'n', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['e', 'm', '-', 'i', 'i', 'g'], ['m', 'e', 'd', 'i', 'c', 'i', 'n', 'e', '-', 'A', 'C', 'C'], [⟨['e', 'm'], ['m', 'e', 'd', 'i', 'c', 'i', 'n', 'e'], none⟩, ⟨['i', 'i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['e', 'm', 'č', '-', '∅'], ['d', 'o', 'c', 't', 'o', 'r', '-', 'N', 'O', 'M'], [⟨['e', 'm', 'č'], ['d', 'o', 'c', 't', 'o', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['n', 'a', 'm', 'a', 'i', 'g'], ['1', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['n', 'a', 'm', 'a', 'i', 'g'], ['1', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['u', 'u', '-', 's', 'a', 'n'], ['d', 'r', 'i', 'n', 'k', '-', 'P', 'S', 'T'], [⟨['u', 'u'], ['d', 'r', 'i', 'n', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['k', 'h', 'e', 'l', '-', 's', 'e', 'n', '.'], ['s', 'a', 'y', '-', 'P', 'S', 'T'], [⟨['k', 'h', 'e', 'l'], ['s', 'a', 'y'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "argument"), ("domain", "declarative clause"), ("landing", "matrix clause")] }

def ex_3 : Datum :=
  { id := "gong2026_3"
    source := ⟨"gong-2026", "(3)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Süütei tsai-g Bat-∅ bidniig uu-kh gej bai-kh-a-d öröö-n-d or-j ir-sen."
    glossedWords := [⟨['S', 'ü', 'ü', 't', 'e', 'i'], ['m', 'i', 'l', 'k'], [⟨['S', 'ü', 'ü', 't', 'e', 'i'], ['m', 'i', 'l', 'k'], none⟩]⟩, ⟨['t', 's', 'a', 'i', '-', 'g'], ['t', 'e', 'a', '-', 'A', 'C', 'C'], [⟨['t', 's', 'a', 'i'], ['t', 'e', 'a'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['B', 'a', 't', '-', '∅'], ['B', 'a', 't', '-', 'N', 'O', 'M'], [⟨['B', 'a', 't'], ['B', 'a', 't'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['b', 'i', 'd', 'n', 'i', 'i', 'g'], ['1', 'P', 'L', '.', 'A', 'C', 'C'], [⟨['b', 'i', 'd', 'n', 'i', 'i', 'g'], ['1', 'P', 'L', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['u', 'u', '-', 'k', 'h'], ['d', 'r', 'i', 'n', 'k', '-', 'N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['u', 'u'], ['d', 'r', 'i', 'n', 'k'], none⟩, ⟨['k', 'h'], ['N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['b', 'a', 'i', '-', 'k', 'h', '-', 'a', '-', 'd'], ['C', 'O', 'P', '-', 'N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P', '-', 'E', 'P', '-', 'D', 'A', 'T'], [⟨['b', 'a', 'i'], ['C', 'O', 'P'], none⟩, ⟨['k', 'h'], ['N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩, ⟨['a'], ['E', 'P'], some '-'⟩, ⟨['d'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['ö', 'r', 'ö', 'ö', '-', 'n', '-', 'd'], ['r', 'o', 'o', 'm', '-', 'E', 'P', '-', 'D', 'A', 'T'], [⟨['ö', 'r', 'ö', 'ö'], ['r', 'o', 'o', 'm'], none⟩, ⟨['n'], ['E', 'P'], some '-'⟩, ⟨['d'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['o', 'r', '-', 'j'], ['e', 'n', 't', 'e', 'r', '-', 'C', 'V', 'B'], [⟨['o', 'r'], ['e', 'n', 't', 'e', 'r'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['i', 'r', '-', 's', 'e', 'n', '.'], ['c', 'o', 'm', 'e', '-', 'P', 'S', 'T'], [⟨['i', 'r'], ['c', 'o', 'm', 'e'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "argument"), ("domain", "adjunct clause"), ("landing", "matrix clause")] }

def ex_4 : Datum :=
  { id := "gong2026_4"
    source := ⟨"gong-2026", "(4)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ter nom-ig Bat-∅ öčigdör khudalda-j aw-san khün-iig khai-j bai-na."
    glossedWords := [⟨['T', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['T', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['B', 'a', 't', '-', '∅'], ['B', 'a', 't', '-', 'N', 'O', 'M'], [⟨['B', 'a', 't'], ['B', 'a', 't'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['k', 'h', 'u', 'd', 'a', 'l', 'd', 'a', '-', 'j'], ['d', 'e', 'a', 'l', '-', 'C', 'V', 'B'], [⟨['k', 'h', 'u', 'd', 'a', 'l', 'd', 'a'], ['d', 'e', 'a', 'l'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['a', 'w', '-', 's', 'a', 'n'], ['b', 'u', 'y', '-', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['a', 'w'], ['b', 'u', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['k', 'h', 'ü', 'n', '-', 'i', 'i', 'g'], ['p', 'e', 'r', 's', 'o', 'n', '-', 'A', 'C', 'C'], [⟨['k', 'h', 'ü', 'n'], ['p', 'e', 'r', 's', 'o', 'n'], none⟩, ⟨['i', 'i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['k', 'h', 'a', 'i', '-', 'j'], ['s', 'e', 'a', 'r', 'c', 'h', '-', 'C', 'V', 'B'], [⟨['k', 'h', 'a', 'i'], ['s', 'e', 'a', 'r', 'c', 'h'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 'n', 'a', '.'], ['C', 'O', 'P', '-', 'N', 'P', 'S', 'T'], [⟨['b', 'a', 'i'], ['C', 'O', 'P'], none⟩, ⟨['n', 'a'], ['N', 'P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "argument"), ("domain", "complex noun phrase"), ("landing", "matrix clause")] }

def ex_5 : Datum :=
  { id := "gong2026_5"
    source := ⟨"gong-2026", "(5)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Myagmar garig-t Bayar-∅ Dulmaa-g ir-ne gej bodo-j bai-na."
    glossedWords := [⟨['M', 'y', 'a', 'g', 'm', 'a', 'r'], ['T', 'u', 'e', 's', 'd', 'a', 'y'], [⟨['M', 'y', 'a', 'g', 'm', 'a', 'r'], ['T', 'u', 'e', 's', 'd', 'a', 'y'], none⟩]⟩, ⟨['g', 'a', 'r', 'i', 'g', '-', 't'], ['d', 'a', 'y', '-', 'D', 'A', 'T'], [⟨['g', 'a', 'r', 'i', 'g'], ['d', 'a', 'y'], none⟩, ⟨['t'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['B', 'a', 'y', 'a', 'r', '-', '∅'], ['B', 'a', 'y', 'a', 'r', '-', 'N', 'O', 'M'], [⟨['B', 'a', 'y', 'a', 'r'], ['B', 'a', 'y', 'a', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['D', 'u', 'l', 'm', 'a', 'a', '-', 'g'], ['D', 'u', 'l', 'm', 'a', 'a', '-', 'A', 'C', 'C'], [⟨['D', 'u', 'l', 'm', 'a', 'a'], ['D', 'u', 'l', 'm', 'a', 'a'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['i', 'r', '-', 'n', 'e'], ['c', 'o', 'm', 'e', '-', 'N', 'P', 'S', 'T'], [⟨['i', 'r'], ['c', 'o', 'm', 'e'], none⟩, ⟨['n', 'e'], ['N', 'P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['b', 'o', 'd', 'o', '-', 'j'], ['t', 'h', 'i', 'n', 'k', '-', 'C', 'V', 'B'], [⟨['b', 'o', 'd', 'o'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 'n', 'a', '.'], ['C', 'O', 'P', '-', 'N', 'P', 'S', 'T'], [⟨['b', 'a', 'i'], ['C', 'O', 'P'], none⟩, ⟨['n', 'a'], ['N', 'P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "adverbial"), ("domain", "declarative clause"), ("landing", "matrix clause")] }

def ex_6 : Datum :=
  { id := "gong2026_6"
    source := ⟨"gong-2026", "(6)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Gowi-d Bayar-∅ Čingis khaan-ig oršuul-san gej bod-dog."
    glossedWords := [⟨['G', 'o', 'w', 'i', '-', 'd'], ['G', 'o', 'b', 'i', '-', 'D', 'A', 'T'], [⟨['G', 'o', 'w', 'i'], ['G', 'o', 'b', 'i'], none⟩, ⟨['d'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['B', 'a', 'y', 'a', 'r', '-', '∅'], ['B', 'a', 'y', 'a', 'r', '-', 'N', 'O', 'M'], [⟨['B', 'a', 'y', 'a', 'r'], ['B', 'a', 'y', 'a', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], [⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], none⟩]⟩, ⟨['k', 'h', 'a', 'a', 'n', '-', 'i', 'g'], ['K', 'h', 'a', 'n', '-', 'A', 'C', 'C'], [⟨['k', 'h', 'a', 'a', 'n'], ['K', 'h', 'a', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['o', 'r', 'š', 'u', 'u', 'l', '-', 's', 'a', 'n'], ['b', 'u', 'r', 'y', '-', 'P', 'S', 'T'], [⟨['o', 'r', 'š', 'u', 'u', 'l'], ['b', 'u', 'r', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['b', 'o', 'd', '-', 'd', 'o', 'g', '.'], ['t', 'h', 'i', 'n', 'k', '-', 'H', 'A', 'B', 'I', 'T'], [⟨['b', 'o', 'd'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['d', 'o', 'g'], ['H', 'A', 'B', 'I', 'T'], some '-'⟩]⟩]
    judgment := .marginal
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "adverbial"), ("domain", "declarative clause"), ("landing", "matrix clause")] }

def ex_7 : Datum :=
  { id := "gong2026_7"
    source := ⟨"gong-2026", "(7)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ulaanbaatar zočid buudl-in ömnö Dorj-∅ Tuya-g ter khun-tei ünseltse-j bai-san gej bodo-j bai-na."
    glossedWords := [⟨['U', 'l', 'a', 'a', 'n', 'b', 'a', 'a', 't', 'a', 'r', ' ', 'z', 'o', 'č', 'i', 'd', ' ', 'b', 'u', 'u', 'd', 'l', '-', 'i', 'n'], ['U', 'l', 'a', 'a', 'n', 'b', 'a', 'a', 't', 'a', 'r', ' ', 'H', 'o', 't', 'e', 'l', '-', 'G', 'E', 'N'], [⟨['U', 'l', 'a', 'a', 'n', 'b', 'a', 'a', 't', 'a', 'r', ' ', 'z', 'o', 'č', 'i', 'd', ' ', 'b', 'u', 'u', 'd', 'l'], ['U', 'l', 'a', 'a', 'n', 'b', 'a', 'a', 't', 'a', 'r', ' ', 'H', 'o', 't', 'e', 'l'], none⟩, ⟨['i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['ö', 'm', 'n', 'ö'], ['f', 'r', 'o', 'n', 't'], [⟨['ö', 'm', 'n', 'ö'], ['f', 'r', 'o', 'n', 't'], none⟩]⟩, ⟨['D', 'o', 'r', 'j', '-', '∅'], ['D', 'o', 'r', 'j', '-', 'N', 'O', 'M'], [⟨['D', 'o', 'r', 'j'], ['D', 'o', 'r', 'j'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['T', 'u', 'y', 'a', '-', 'g'], ['T', 'u', 'y', 'a', '-', 'A', 'C', 'C'], [⟨['T', 'u', 'y', 'a'], ['T', 'u', 'y', 'a'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'h', 'u', 'n', '-', 't', 'e', 'i'], ['p', 'e', 'r', 's', 'o', 'n', '-', 'C', 'O', 'M', 'I', 'T'], [⟨['k', 'h', 'u', 'n'], ['p', 'e', 'r', 's', 'o', 'n'], none⟩, ⟨['t', 'e', 'i'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩]⟩, ⟨['ü', 'n', 's', 'e', 'l', 't', 's', 'e', '-', 'j'], ['k', 'i', 's', 's', '-', 'C', 'V', 'B'], [⟨['ü', 'n', 's', 'e', 'l', 't', 's', 'e'], ['k', 'i', 's', 's'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 's', 'a', 'n'], ['C', 'O', 'P', '-', 'P', 'S', 'T'], [⟨['b', 'a', 'i'], ['C', 'O', 'P'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['b', 'o', 'd', 'o', '-', 'j'], ['t', 'h', 'i', 'n', 'k', '-', 'C', 'V', 'B'], [⟨['b', 'o', 'd', 'o'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 'n', 'a', '.'], ['C', 'O', 'P', '-', 'N', 'P', 'S', 'T'], [⟨['b', 'a', 'i'], ['C', 'O', 'P'], none⟩, ⟨['n', 'a'], ['N', 'P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "adverbial"), ("domain", "declarative clause"), ("landing", "matrix clause")] }

def ex_10 : Datum :=
  { id := "gong2026_10"
    source := ⟨"gong-2026", "(10)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ter nom-ig Bat-∅ khen-∅ öčigdör aw-san be gej nad-aas asuu-san."
    glossedWords := [⟨['T', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['T', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['B', 'a', 't', '-', '∅'], ['B', 'a', 't', '-', 'N', 'O', 'M'], [⟨['B', 'a', 't'], ['B', 'a', 't'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['k', 'h', 'e', 'n', '-', '∅'], ['w', 'h', 'o', '-', 'N', 'O', 'M'], [⟨['k', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['a', 'w', '-', 's', 'a', 'n'], ['b', 'u', 'y', '-', 'P', 'S', 'T'], [⟨['a', 'w'], ['b', 'u', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['n', 'a', 'd', '-', 'a', 'a', 's'], ['1', 'S', 'G', '-', 'A', 'B', 'L'], [⟨['n', 'a', 'd'], ['1', 'S', 'G'], none⟩, ⟨['a', 'a', 's'], ['A', 'B', 'L'], some '-'⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n', '.'], ['a', 's', 'k', '-', 'P', 'S', 'T'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "argument"), ("domain", "interrogative clause"), ("landing", "matrix clause")] }

def ex_11 : Datum :=
  { id := "gong2026_11"
    source := ⟨"gong-2026", "(11)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ter nom-ig Jon-∅ Meri-g öčigdör unši-j duus-san esekh-iig med-meer bai-na."
    glossedWords := [⟨['T', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['T', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['J', 'o', 'n', '-', '∅'], ['J', 'o', 'h', 'n', '-', 'N', 'O', 'M'], [⟨['J', 'o', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'e', 'r', 'i', '-', 'g'], ['M', 'a', 'r', 'y', '-', 'A', 'C', 'C'], [⟨['M', 'e', 'r', 'i'], ['M', 'a', 'r', 'y'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['u', 'n', 'š', 'i', '-', 'j'], ['r', 'e', 'a', 'd', '-', 'C', 'V', 'B'], [⟨['u', 'n', 'š', 'i'], ['r', 'e', 'a', 'd'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['d', 'u', 'u', 's', '-', 's', 'a', 'n'], ['f', 'i', 'n', 'i', 's', 'h', '-', 'P', 'S', 'T'], [⟨['d', 'u', 'u', 's'], ['f', 'i', 'n', 'i', 's', 'h'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['e', 's', 'e', 'k', 'h', '-', 'i', 'i', 'g'], ['w', 'h', 'e', 't', 'h', 'e', 'r', '-', 'A', 'C', 'C'], [⟨['e', 's', 'e', 'k', 'h'], ['w', 'h', 'e', 't', 'h', 'e', 'r'], none⟩, ⟨['i', 'i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['m', 'e', 'd', '-', 'm', 'e', 'e', 'r'], ['k', 'n', 'o', 'w', '-', 'w', 'i', 's', 'h'], [⟨['m', 'e', 'd'], ['k', 'n', 'o', 'w'], none⟩, ⟨['m', 'e', 'e', 'r'], ['w', 'i', 's', 'h'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 'n', 'a', '.'], ['C', 'O', 'P', '-', 'N', 'P', 'S', 'T'], [⟨['b', 'a', 'i'], ['C', 'O', 'P'], none⟩, ⟨['n', 'a'], ['N', 'P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "argument"), ("domain", "interrogative clause"), ("landing", "matrix clause")] }

def ex_12 : Datum :=
  { id := "gong2026_12"
    source := ⟨"gong-2026", "(12)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ulaanbaatar zočid buudl-in ömnö Dorj-∅ Tuyaa-g khen-tei ünseltse-j bai-san be gej (khuwiin mördögč-öös-öö) asuu-san."
    glossedWords := [⟨['U', 'l', 'a', 'a', 'n', 'b', 'a', 'a', 't', 'a', 'r', ' ', 'z', 'o', 'č', 'i', 'd', ' ', 'b', 'u', 'u', 'd', 'l', '-', 'i', 'n'], ['U', 'l', 'a', 'a', 'n', 'b', 'a', 'a', 't', 'a', 'r', ' ', 'H', 'o', 't', 'e', 'l', '-', 'G', 'E', 'N'], [⟨['U', 'l', 'a', 'a', 'n', 'b', 'a', 'a', 't', 'a', 'r', ' ', 'z', 'o', 'č', 'i', 'd', ' ', 'b', 'u', 'u', 'd', 'l'], ['U', 'l', 'a', 'a', 'n', 'b', 'a', 'a', 't', 'a', 'r', ' ', 'H', 'o', 't', 'e', 'l'], none⟩, ⟨['i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['ö', 'm', 'n', 'ö'], ['f', 'r', 'o', 'n', 't'], [⟨['ö', 'm', 'n', 'ö'], ['f', 'r', 'o', 'n', 't'], none⟩]⟩, ⟨['D', 'o', 'r', 'j', '-', '∅'], ['D', 'o', 'r', 'j', '-', 'N', 'O', 'M'], [⟨['D', 'o', 'r', 'j'], ['D', 'o', 'r', 'j'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['T', 'u', 'y', 'a', 'a', '-', 'g'], ['T', 'u', 'y', 'a', 'a', '-', 'A', 'C', 'C'], [⟨['T', 'u', 'y', 'a', 'a'], ['T', 'u', 'y', 'a', 'a'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['k', 'h', 'e', 'n', '-', 't', 'e', 'i'], ['w', 'h', 'o', '-', 'C', 'O', 'M', 'I', 'T'], [⟨['k', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩, ⟨['t', 'e', 'i'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩]⟩, ⟨['ü', 'n', 's', 'e', 'l', 't', 's', 'e', '-', 'j'], ['k', 'i', 's', 's', '-', 'C', 'V', 'B'], [⟨['ü', 'n', 's', 'e', 'l', 't', 's', 'e'], ['k', 'i', 's', 's'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 's', 'a', 'n'], ['C', 'O', 'P', '-', 'P', 'S', 'T'], [⟨['b', 'a', 'i'], ['C', 'O', 'P'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['(', 'k', 'h', 'u', 'w', 'i', 'i', 'n'], ['p', 'r', 'i', 'v', 'a', 't', 'e'], [⟨['k', 'h', 'u', 'w', 'i', 'i', 'n'], ['p', 'r', 'i', 'v', 'a', 't', 'e'], none⟩]⟩, ⟨['m', 'ö', 'r', 'd', 'ö', 'g', 'č', '-', 'ö', 'ö', 's', '-', 'ö', 'ö', ')'], ['d', 'e', 't', 'e', 'c', 't', 'i', 'v', 'e', '-', 'A', 'B', 'L', '-', 'R', 'E', 'F', 'L', '.', 'P', 'O', 'S', 'S'], [⟨['m', 'ö', 'r', 'd', 'ö', 'g', 'č'], ['d', 'e', 't', 'e', 'c', 't', 'i', 'v', 'e'], none⟩, ⟨['ö', 'ö', 's'], ['A', 'B', 'L'], some '-'⟩, ⟨['ö', 'ö'], ['R', 'E', 'F', 'L', '.', 'P', 'O', 'S', 'S'], some '-'⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n', '.'], ['a', 's', 'k', '-', 'P', 'S', 'T'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .marginal
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "adverbial"), ("domain", "interrogative clause"), ("landing", "matrix clause")] }

def ex_13 : Datum :=
  { id := "gong2026_13"
    source := ⟨"gong-2026", "(13)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Irekh jil Bayar-∅ khen-∅ tögsö-kh we gej nad-aas asuu-san."
    glossedWords := [⟨['I', 'r', 'e', 'k', 'h'], ['n', 'e', 'x', 't'], [⟨['I', 'r', 'e', 'k', 'h'], ['n', 'e', 'x', 't'], none⟩]⟩, ⟨['j', 'i', 'l'], ['y', 'e', 'a', 'r'], [⟨['j', 'i', 'l'], ['y', 'e', 'a', 'r'], none⟩]⟩, ⟨['B', 'a', 'y', 'a', 'r', '-', '∅'], ['B', 'a', 'y', 'a', 'r', '-', 'N', 'O', 'M'], [⟨['B', 'a', 'y', 'a', 'r'], ['B', 'a', 'y', 'a', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['k', 'h', 'e', 'n', '-', '∅'], ['w', 'h', 'o', '-', 'N', 'O', 'M'], [⟨['k', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['t', 'ö', 'g', 's', 'ö', '-', 'k', 'h'], ['g', 'r', 'a', 'd', 'u', 'a', 't', 'e', '-', 'N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['t', 'ö', 'g', 's', 'ö'], ['g', 'r', 'a', 'd', 'u', 'a', 't', 'e'], none⟩, ⟨['k', 'h'], ['N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['w', 'e'], ['Q'], [⟨['w', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['n', 'a', 'd', '-', 'a', 'a', 's'], ['1', 'S', 'G', '-', 'A', 'B', 'L'], [⟨['n', 'a', 'd'], ['1', 'S', 'G'], none⟩, ⟨['a', 'a', 's'], ['A', 'B', 'L'], some '-'⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n', '.'], ['a', 's', 'k', '-', 'P', 'S', 'T'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .marginal
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "adverbial"), ("domain", "interrogative clause"), ("landing", "matrix clause")] }

def ex_14 : Datum :=
  { id := "gong2026_14"
    source := ⟨"gong-2026", "(14)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Yamar nom-ig Bold-∅ Zayaa-g aw-san be gej asuu-san."
    glossedWords := [⟨['Y', 'a', 'm', 'a', 'r'], ['w', 'h', 'a', 't', '.', 'k', 'i', 'n', 'd', '.', 'o', 'f'], [⟨['Y', 'a', 'm', 'a', 'r'], ['w', 'h', 'a', 't', '.', 'k', 'i', 'n', 'd', '.', 'o', 'f'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['B', 'o', 'l', 'd', '-', '∅'], ['B', 'o', 'l', 'd', '-', 'N', 'O', 'M'], [⟨['B', 'o', 'l', 'd'], ['B', 'o', 'l', 'd'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['Z', 'a', 'y', 'a', 'a', '-', 'g'], ['Z', 'a', 'y', 'a', 'a', '-', 'A', 'C', 'C'], [⟨['Z', 'a', 'y', 'a', 'a'], ['Z', 'a', 'y', 'a', 'a'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['a', 'w', '-', 's', 'a', 'n'], ['b', 'u', 'y', '-', 'P', 'S', 'T'], [⟨['a', 'w'], ['b', 'u', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n', '.'], ['a', 's', 'k', '-', 'P', 'S', 'T'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "wh LDS"), ("moved", "argument"), ("domain", "interrogative clause"), ("landing", "matrix clause")] }

def fn8i : Datum :=
  { id := "gong2026_fn8i"
    source := ⟨"gong-2026", "fn. 8 (i)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ali nom-ig Bayar-∅ Dulmaa-g öčigdör nom-in delgüür-ees aw-san be gej nadaas asuu-san."
    glossedWords := [⟨['A', 'l', 'i'], ['w', 'h', 'i', 'c', 'h'], [⟨['A', 'l', 'i'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['B', 'a', 'y', 'a', 'r', '-', '∅'], ['B', 'a', 'y', 'a', 'r', '-', 'N', 'O', 'M'], [⟨['B', 'a', 'y', 'a', 'r'], ['B', 'a', 'y', 'a', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['D', 'u', 'l', 'm', 'a', 'a', '-', 'g'], ['D', 'u', 'l', 'm', 'a', 'a', '-', 'A', 'C', 'C'], [⟨['D', 'u', 'l', 'm', 'a', 'a'], ['D', 'u', 'l', 'm', 'a', 'a'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'n'], ['b', 'o', 'o', 'k', '-', 'G', 'E', 'N'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['d', 'e', 'l', 'g', 'ü', 'ü', 'r', '-', 'e', 'e', 's'], ['s', 't', 'o', 'r', 'e', '-', 'A', 'B', 'L'], [⟨['d', 'e', 'l', 'g', 'ü', 'ü', 'r'], ['s', 't', 'o', 'r', 'e'], none⟩, ⟨['e', 'e', 's'], ['A', 'B', 'L'], some '-'⟩]⟩, ⟨['a', 'w', '-', 's', 'a', 'n'], ['b', 'u', 'y', '-', 'P', 'S', 'T'], [⟨['a', 'w'], ['b', 'u', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['n', 'a', 'd', 'a', 'a', 's'], ['1', 'S', 'G', '.', 'A', 'B', 'L'], [⟨['n', 'a', 'd', 'a', 'a', 's'], ['1', 'S', 'G', '.', 'A', 'B', 'L'], none⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n', '.'], ['a', 's', 'k', '-', 'P', 'S', 'T'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .marginal
    alsoJudged := [.acceptable]
    paperFeatures := [("movement", "wh LDS"), ("moved", "argument"), ("domain", "interrogative clause"), ("landing", "matrix clause")] }

def ex_15b : Datum :=
  { id := "gong2026_15b"
    source := ⟨"gong-2026", "(15b)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Yamar nom-ig či Dorj-iig öčigdör unš-san gej khel-sen be?"
    glossedWords := [⟨['Y', 'a', 'm', 'a', 'r'], ['w', 'h', 'a', 't', '.', 'k', 'i', 'n', 'd', '.', 'o', 'f'], [⟨['Y', 'a', 'm', 'a', 'r'], ['w', 'h', 'a', 't', '.', 'k', 'i', 'n', 'd', '.', 'o', 'f'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['č', 'i'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['č', 'i'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['D', 'o', 'r', 'j', '-', 'i', 'i', 'g'], ['D', 'o', 'r', 'j', '-', 'A', 'C', 'C'], [⟨['D', 'o', 'r', 'j'], ['D', 'o', 'r', 'j'], none⟩, ⟨['i', 'i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['u', 'n', 'š', '-', 's', 'a', 'n'], ['r', 'e', 'a', 'd', '-', 'P', 'S', 'T'], [⟨['u', 'n', 'š'], ['r', 'e', 'a', 'd'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['k', 'h', 'e', 'l', '-', 's', 'e', 'n'], ['s', 'a', 'y', '-', 'P', 'S', 'T'], [⟨['k', 'h', 'e', 'l'], ['s', 'a', 'y'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e', '?'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("movement", "wh LDS"), ("moved", "argument"), ("domain", "declarative clause"), ("landing", "matrix clause")] }

def ex_16 : Datum :=
  { id := "gong2026_16"
    source := ⟨"gong-2026", "(16)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khaana suragčid-∅ Čingis khaan-ig oršuul-san be gej bagš-aas asuu-san."
    glossedWords := [⟨['K', 'h', 'a', 'a', 'n', 'a'], ['w', 'h', 'e', 'r', 'e'], [⟨['K', 'h', 'a', 'a', 'n', 'a'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['s', 'u', 'r', 'a', 'g', 'č', 'i', 'd', '-', '∅'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's', '-', 'N', 'O', 'M'], [⟨['s', 'u', 'r', 'a', 'g', 'č', 'i', 'd'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], [⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], none⟩]⟩, ⟨['k', 'h', 'a', 'a', 'n', '-', 'i', 'g'], ['K', 'h', 'a', 'n', '-', 'A', 'C', 'C'], [⟨['k', 'h', 'a', 'a', 'n'], ['K', 'h', 'a', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['o', 'r', 'š', 'u', 'u', 'l', '-', 's', 'a', 'n'], ['b', 'u', 'r', 'y', '-', 'P', 'S', 'T'], [⟨['o', 'r', 'š', 'u', 'u', 'l'], ['b', 'u', 'r', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['b', 'a', 'g', 'š', '-', 'a', 'a', 's'], ['t', 'e', 'a', 'c', 'h', 'e', 'r', '-', 'A', 'B', 'L'], [⟨['b', 'a', 'g', 'š'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], none⟩, ⟨['a', 'a', 's'], ['A', 'B', 'L'], some '-'⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n', '.'], ['a', 's', 'k', '-', 'P', 'S', 'T'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "wh LDS"), ("moved", "adverbial"), ("domain", "interrogative clause"), ("landing", "matrix clause")] }

def ex_17 : Datum :=
  { id := "gong2026_17"
    source := ⟨"gong-2026", "(17)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khezee suragčid-∅ Čingis khaan-ig tör-sön be gej bagš-aas asuu-san."
    glossedWords := [⟨['K', 'h', 'e', 'z', 'e', 'e'], ['w', 'h', 'e', 'n'], [⟨['K', 'h', 'e', 'z', 'e', 'e'], ['w', 'h', 'e', 'n'], none⟩]⟩, ⟨['s', 'u', 'r', 'a', 'g', 'č', 'i', 'd', '-', '∅'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's', '-', 'N', 'O', 'M'], [⟨['s', 'u', 'r', 'a', 'g', 'č', 'i', 'd'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], [⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], none⟩]⟩, ⟨['k', 'h', 'a', 'a', 'n', '-', 'i', 'g'], ['K', 'h', 'a', 'n', '-', 'A', 'C', 'C'], [⟨['k', 'h', 'a', 'a', 'n'], ['K', 'h', 'a', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['t', 'ö', 'r', '-', 's', 'ö', 'n'], ['b', 'o', 'r', 'n', '-', 'P', 'S', 'T'], [⟨['t', 'ö', 'r'], ['b', 'o', 'r', 'n'], none⟩, ⟨['s', 'ö', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['b', 'a', 'g', 'š', '-', 'a', 'a', 's'], ['t', 'e', 'a', 'c', 'h', 'e', 'r', '-', 'A', 'B', 'L'], [⟨['b', 'a', 'g', 'š'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], none⟩, ⟨['a', 'a', 's'], ['A', 'B', 'L'], some '-'⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n', '.'], ['a', 's', 'k', '-', 'P', 'S', 'T'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "wh LDS"), ("moved", "adverbial"), ("domain", "interrogative clause"), ("landing", "matrix clause")] }

def ex_19 : Datum :=
  { id := "gong2026_19"
    source := ⟨"gong-2026", "(19)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khaana bagš-∅ Čingis khaan-ig oršuul-san gej khel-sen be?"
    glossedWords := [⟨['K', 'h', 'a', 'a', 'n', 'a'], ['w', 'h', 'e', 'r', 'e'], [⟨['K', 'h', 'a', 'a', 'n', 'a'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['b', 'a', 'g', 'š', '-', '∅'], ['t', 'e', 'a', 'c', 'h', 'e', 'r', '-', 'N', 'O', 'M'], [⟨['b', 'a', 'g', 'š'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], [⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], none⟩]⟩, ⟨['k', 'h', 'a', 'a', 'n', '-', 'i', 'g'], ['K', 'h', 'a', 'n', '-', 'A', 'C', 'C'], [⟨['k', 'h', 'a', 'a', 'n'], ['K', 'h', 'a', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['o', 'r', 'š', 'u', 'u', 'l', '-', 's', 'a', 'n'], ['b', 'u', 'r', 'y', '-', 'P', 'S', 'T'], [⟨['o', 'r', 'š', 'u', 'u', 'l'], ['b', 'u', 'r', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['k', 'h', 'e', 'l', '-', 's', 'e', 'n'], ['s', 'a', 'y', '-', 'P', 'S', 'T'], [⟨['k', 'h', 'e', 'l'], ['s', 'a', 'y'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e', '?'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩]
    judgment := .marginal
    paperFeatures := [("movement", "wh LDS"), ("moved", "adverbial"), ("domain", "declarative clause"), ("landing", "matrix clause")] }

def ex_20 : Datum :=
  { id := "gong2026_20"
    source := ⟨"gong-2026", "(20)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khezee bagš-∅ Čingis khaan-ig tör-sön gej khel-sen be?"
    glossedWords := [⟨['K', 'h', 'e', 'z', 'e', 'e'], ['w', 'h', 'e', 'n'], [⟨['K', 'h', 'e', 'z', 'e', 'e'], ['w', 'h', 'e', 'n'], none⟩]⟩, ⟨['b', 'a', 'g', 'š', '-', '∅'], ['t', 'e', 'a', 'c', 'h', 'e', 'r', '-', 'N', 'O', 'M'], [⟨['b', 'a', 'g', 'š'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], [⟨['Č', 'i', 'n', 'g', 'i', 's'], ['C', 'h', 'i', 'n', 'g', 'g', 'i', 's'], none⟩]⟩, ⟨['k', 'h', 'a', 'a', 'n', '-', 'i', 'g'], ['K', 'h', 'a', 'n', '-', 'A', 'C', 'C'], [⟨['k', 'h', 'a', 'a', 'n'], ['K', 'h', 'a', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['t', 'ö', 'r', '-', 's', 'ö', 'n'], ['b', 'o', 'r', 'n', '-', 'P', 'S', 'T'], [⟨['t', 'ö', 'r'], ['b', 'o', 'r', 'n'], none⟩, ⟨['s', 'ö', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['k', 'h', 'e', 'l', '-', 's', 'e', 'n'], ['s', 'a', 'y', '-', 'P', 'S', 'T'], [⟨['k', 'h', 'e', 'l'], ['s', 'a', 'y'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e', '?'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩]
    judgment := .marginal
    paperFeatures := [("movement", "wh LDS"), ("moved", "adverbial"), ("domain", "declarative clause"), ("landing", "matrix clause")] }

def ex_21 : Datum :=
  { id := "gong2026_21"
    source := ⟨"gong-2026", "(21)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Paris-t yerönkhiilögč-∅ Meri-g delgüür khes-č bai-kh-a-d (ni) ogtsro-son."
    glossedWords := [⟨['P', 'a', 'r', 'i', 's', '-', 't'], ['P', 'a', 'r', 'i', 's', '-', 'D', 'A', 'T'], [⟨['P', 'a', 'r', 'i', 's'], ['P', 'a', 'r', 'i', 's'], none⟩, ⟨['t'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['y', 'e', 'r', 'ö', 'n', 'k', 'h', 'i', 'i', 'l', 'ö', 'g', 'č', '-', '∅'], ['p', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't', '-', 'N', 'O', 'M'], [⟨['y', 'e', 'r', 'ö', 'n', 'k', 'h', 'i', 'i', 'l', 'ö', 'g', 'č'], ['p', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'e', 'r', 'i', '-', 'g'], ['M', 'a', 'r', 'y', '-', 'A', 'C', 'C'], [⟨['M', 'e', 'r', 'i'], ['M', 'a', 'r', 'y'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['d', 'e', 'l', 'g', 'ü', 'ü', 'r'], ['s', 'h', 'o', 'p'], [⟨['d', 'e', 'l', 'g', 'ü', 'ü', 'r'], ['s', 'h', 'o', 'p'], none⟩]⟩, ⟨['k', 'h', 'e', 's', '-', 'č'], ['w', 'a', 'n', 'd', 'e', 'r', '-', 'C', 'V', 'B'], [⟨['k', 'h', 'e', 's'], ['w', 'a', 'n', 'd', 'e', 'r'], none⟩, ⟨['č'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 'k', 'h', '-', 'a', '-', 'd'], ['C', 'O', 'P', '-', 'N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P', '-', 'E', 'P', '-', 'D', 'A', 'T'], [⟨['b', 'a', 'i'], ['C', 'O', 'P'], none⟩, ⟨['k', 'h'], ['N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩, ⟨['a'], ['E', 'P'], some '-'⟩, ⟨['d'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['(', 'n', 'i', ')'], ['3', '.', 'P', 'O', 'S', 'S'], [⟨['n', 'i'], ['3', '.', 'P', 'O', 'S', 'S'], none⟩]⟩, ⟨['o', 'g', 't', 's', 'r', 'o', '-', 's', 'o', 'n', '.'], ['r', 'e', 's', 'i', 'g', 'n', '-', 'P', 'S', 'T'], [⟨['o', 'g', 't', 's', 'r', 'o'], ['r', 'e', 's', 'i', 'g', 'n'], none⟩, ⟨['s', 'o', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "adverbial"), ("domain", "adjunct clause"), ("landing", "matrix clause")] }

def ex_23 : Datum :=
  { id := "gong2026_23"
    source := ⟨"gong-2026", "(23)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Öčigdör Bat-∅ ter nom-ig khudalda-j aw-san khün-iig khai-j bai-na."
    glossedWords := [⟨['Ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['Ö', 'č', 'i', 'g', 'd', 'ö', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['B', 'a', 't', '-', '∅'], ['B', 'a', 't', '-', 'N', 'O', 'M'], [⟨['B', 'a', 't'], ['B', 'a', 't'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['k', 'h', 'u', 'd', 'a', 'l', 'd', 'a', '-', 'j'], ['d', 'e', 'a', 'l', '-', 'C', 'V', 'B'], [⟨['k', 'h', 'u', 'd', 'a', 'l', 'd', 'a'], ['d', 'e', 'a', 'l'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['a', 'w', '-', 's', 'a', 'n'], ['b', 'u', 'y', '-', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['a', 'w'], ['b', 'u', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['k', 'h', 'ü', 'n', '-', 'i', 'i', 'g'], ['p', 'e', 'r', 's', 'o', 'n', '-', 'A', 'C', 'C'], [⟨['k', 'h', 'ü', 'n'], ['p', 'e', 'r', 's', 'o', 'n'], none⟩, ⟨['i', 'i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['k', 'h', 'a', 'i', '-', 'j'], ['s', 'e', 'a', 'r', 'c', 'h', '-', 'C', 'V', 'B'], [⟨['k', 'h', 'a', 'i'], ['s', 'e', 'a', 'r', 'c', 'h'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 'n', 'a', '.'], ['C', 'O', 'P', '-', 'N', 'P', 'S', 'T'], [⟨['b', 'a', 'i'], ['C', 'O', 'P'], none⟩, ⟨['n', 'a'], ['N', 'P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "adverbial"), ("domain", "complex noun phrase"), ("landing", "matrix clause")] }

def ex_26a : Datum :=
  { id := "gong2026_26a"
    source := ⟨"gong-2026", "(26a)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khen-tei tsagdaa-g-iin gazr-in darga-∅ Jon-ig uulza-j bai-kh-a-d öröön-d or-j ir-sen be?"
    glossedWords := [⟨['K', 'h', 'e', 'n', '-', 't', 'e', 'i'], ['w', 'h', 'o', '-', 'C', 'O', 'M', 'I', 'T'], [⟨['K', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩, ⟨['t', 'e', 'i'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩]⟩, ⟨['t', 's', 'a', 'g', 'd', 'a', 'a', '-', 'g', '-', 'i', 'i', 'n'], ['p', 'o', 'l', 'i', 'c', 'e', '-', 'E', 'P', '-', 'G', 'E', 'N'], [⟨['t', 's', 'a', 'g', 'd', 'a', 'a'], ['p', 'o', 'l', 'i', 'c', 'e'], none⟩, ⟨['g'], ['E', 'P'], some '-'⟩, ⟨['i', 'i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['g', 'a', 'z', 'r', '-', 'i', 'n'], ['p', 'l', 'a', 'c', 'e', '-', 'G', 'E', 'N'], [⟨['g', 'a', 'z', 'r'], ['p', 'l', 'a', 'c', 'e'], none⟩, ⟨['i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['d', 'a', 'r', 'g', 'a', '-', '∅'], ['c', 'h', 'i', 'e', 'f', '-', 'N', 'O', 'M'], [⟨['d', 'a', 'r', 'g', 'a'], ['c', 'h', 'i', 'e', 'f'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['J', 'o', 'n', '-', 'i', 'g'], ['J', 'o', 'h', 'n', '-', 'A', 'C', 'C'], [⟨['J', 'o', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['u', 'u', 'l', 'z', 'a', '-', 'j'], ['m', 'e', 'e', 't', '-', 'C', 'V', 'B'], [⟨['u', 'u', 'l', 'z', 'a'], ['m', 'e', 'e', 't'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 'k', 'h', '-', 'a', '-', 'd'], ['b', 'e', '-', 'E', 'P', '-', 'N', 'P', 'S', 'T', '-', 'D', 'A', 'T'], [⟨['b', 'a', 'i'], ['b', 'e'], none⟩, ⟨['k', 'h'], ['E', 'P'], some '-'⟩, ⟨['a'], ['N', 'P', 'S', 'T'], some '-'⟩, ⟨['d'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['ö', 'r', 'ö', 'ö', 'n', '-', 'd'], ['r', 'o', 'o', 'm', '-', 'D', 'A', 'T'], [⟨['ö', 'r', 'ö', 'ö', 'n'], ['r', 'o', 'o', 'm'], none⟩, ⟨['d'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['o', 'r', '-', 'j'], ['e', 'n', 't', 'e', 'r', '-', 'C', 'V', 'B'], [⟨['o', 'r'], ['e', 'n', 't', 'e', 'r'], none⟩, ⟨['j'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['i', 'r', '-', 's', 'e', 'n'], ['c', 'o', 'm', 'e', '-', 'P', 'S', 'T'], [⟨['i', 'r'], ['c', 'o', 'm', 'e'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e', '?'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "wh LDS"), ("moved", "argument"), ("domain", "adjunct clause"), ("landing", "matrix clause")] }

def ex_26b : Datum :=
  { id := "gong2026_26b"
    source := ⟨"gong-2026", "(26b)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khaana yerönkhiilögč-∅ Meri-g delgüür khes-č bai-kha-d (ni) ogtsro-son be?"
    glossedWords := [⟨['K', 'h', 'a', 'a', 'n', 'a'], ['w', 'h', 'e', 'r', 'e'], [⟨['K', 'h', 'a', 'a', 'n', 'a'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['y', 'e', 'r', 'ö', 'n', 'k', 'h', 'i', 'i', 'l', 'ö', 'g', 'č', '-', '∅'], ['p', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't', '-', 'N', 'O', 'M'], [⟨['y', 'e', 'r', 'ö', 'n', 'k', 'h', 'i', 'i', 'l', 'ö', 'g', 'č'], ['p', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'e', 'r', 'i', '-', 'g'], ['M', 'a', 'r', 'y', '-', 'A', 'C', 'C'], [⟨['M', 'e', 'r', 'i'], ['M', 'a', 'r', 'y'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['d', 'e', 'l', 'g', 'ü', 'ü', 'r'], ['s', 'h', 'o', 'p'], [⟨['d', 'e', 'l', 'g', 'ü', 'ü', 'r'], ['s', 'h', 'o', 'p'], none⟩]⟩, ⟨['k', 'h', 'e', 's', '-', 'č'], ['w', 'a', 'n', 'd', 'e', 'r', '-', 'C', 'V', 'B'], [⟨['k', 'h', 'e', 's'], ['w', 'a', 'n', 'd', 'e', 'r'], none⟩, ⟨['č'], ['C', 'V', 'B'], some '-'⟩]⟩, ⟨['b', 'a', 'i', '-', 'k', 'h', 'a', '-', 'd'], ['b', 'e', '-', 'N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P', '-', 'D', 'A', 'T'], [⟨['b', 'a', 'i'], ['b', 'e'], none⟩, ⟨['k', 'h', 'a'], ['N', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩, ⟨['d'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['(', 'n', 'i', ')'], ['3', '.', 'P', 'O', 'S', 'S'], [⟨['n', 'i'], ['3', '.', 'P', 'O', 'S', 'S'], none⟩]⟩, ⟨['o', 'g', 't', 's', 'r', 'o', '-', 's', 'o', 'n'], ['r', 'e', 's', 'i', 'g', 'n', '-', 'P', 'S', 'T'], [⟨['o', 'g', 't', 's', 'r', 'o'], ['r', 'e', 's', 'i', 'g', 'n'], none⟩, ⟨['s', 'o', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e', '?'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "wh LDS"), ("moved", "adverbial"), ("domain", "adjunct clause"), ("landing", "matrix clause")] }

def ex_27a : Datum :=
  { id := "gong2026_27a"
    source := ⟨"gong-2026", "(27a)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khen-tei či yerönkhiilögč-∅ uulz-san gekh yaria-g sons-son be?"
    glossedWords := [⟨['K', 'h', 'e', 'n', '-', 't', 'e', 'i'], ['w', 'h', 'o', '-', 'C', 'O', 'M', 'I', 'T'], [⟨['K', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩, ⟨['t', 'e', 'i'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩]⟩, ⟨['č', 'i'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['č', 'i'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['y', 'e', 'r', 'ö', 'n', 'k', 'h', 'i', 'i', 'l', 'ö', 'g', 'č', '-', '∅'], ['p', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't', '-', 'N', 'O', 'M'], [⟨['y', 'e', 'r', 'ö', 'n', 'k', 'h', 'i', 'i', 'l', 'ö', 'g', 'č'], ['p', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['u', 'u', 'l', 'z', '-', 's', 'a', 'n'], ['m', 'e', 'e', 't', '-', 'P', 'S', 'T'], [⟨['u', 'u', 'l', 'z'], ['m', 'e', 'e', 't'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'k', 'h'], ['C'], [⟨['g', 'e', 'k', 'h'], ['C'], none⟩]⟩, ⟨['y', 'a', 'r', 'i', 'a', '-', 'g'], ['r', 'u', 'm', 'o', 'r', '-', 'A', 'C', 'C'], [⟨['y', 'a', 'r', 'i', 'a'], ['r', 'u', 'm', 'o', 'r'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['s', 'o', 'n', 's', '-', 's', 'o', 'n'], ['h', 'e', 'a', 'r', '-', 'P', 'S', 'T'], [⟨['s', 'o', 'n', 's'], ['h', 'e', 'a', 'r'], none⟩, ⟨['s', 'o', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e', '?'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "wh LDS"), ("moved", "argument"), ("domain", "complex noun phrase"), ("landing", "matrix clause")] }

def ex_27b : Datum :=
  { id := "gong2026_27b"
    source := ⟨"gong-2026", "(27b)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khezee či yerönkhiilögč-∅ ogtsor-no gekh yaria-g sons-son be?"
    glossedWords := [⟨['K', 'h', 'e', 'z', 'e', 'e'], ['w', 'h', 'e', 'n'], [⟨['K', 'h', 'e', 'z', 'e', 'e'], ['w', 'h', 'e', 'n'], none⟩]⟩, ⟨['č', 'i'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['č', 'i'], ['2', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['y', 'e', 'r', 'ö', 'n', 'k', 'h', 'i', 'i', 'l', 'ö', 'g', 'č', '-', '∅'], ['p', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't', '-', 'N', 'O', 'M'], [⟨['y', 'e', 'r', 'ö', 'n', 'k', 'h', 'i', 'i', 'l', 'ö', 'g', 'č'], ['p', 'r', 'e', 's', 'i', 'd', 'e', 'n', 't'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['o', 'g', 't', 's', 'o', 'r', '-', 'n', 'o'], ['r', 'e', 's', 'i', 'g', 'n', '-', 'N', 'P', 'S', 'T'], [⟨['o', 'g', 't', 's', 'o', 'r'], ['r', 'e', 's', 'i', 'g', 'n'], none⟩, ⟨['n', 'o'], ['N', 'P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'k', 'h'], ['C'], [⟨['g', 'e', 'k', 'h'], ['C'], none⟩]⟩, ⟨['y', 'a', 'r', 'i', 'a', '-', 'g'], ['r', 'u', 'm', 'o', 'r', '-', 'A', 'C', 'C'], [⟨['y', 'a', 'r', 'i', 'a'], ['r', 'u', 'm', 'o', 'r'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['s', 'o', 'n', 's', '-', 's', 'o', 'n'], ['h', 'e', 'a', 'r', '-', 'P', 'S', 'T'], [⟨['s', 'o', 'n', 's'], ['h', 'e', 'a', 'r'], none⟩, ⟨['s', 'o', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e', '?'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "wh LDS"), ("moved", "adverbial"), ("domain", "complex noun phrase"), ("landing", "matrix clause")] }

def ex_28 : Datum :=
  { id := "gong2026_28"
    source := ⟨"gong-2026", "(28)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ene nögöö bagš-iin ter nom-ig khen aw-san be gej asuu-san gazar."
    glossedWords := [⟨['E', 'n', 'e'], ['t', 'h', 'i', 's'], [⟨['E', 'n', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['n', 'ö', 'g', 'ö', 'ö'], ['o', 'n', 'e'], [⟨['n', 'ö', 'g', 'ö', 'ö'], ['o', 'n', 'e'], none⟩]⟩, ⟨['b', 'a', 'g', 'š', '-', 'i', 'i', 'n'], ['t', 'e', 'a', 'c', 'h', 'e', 'r', '-', 'G', 'E', 'N'], [⟨['b', 'a', 'g', 'š'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], none⟩, ⟨['i', 'i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['k', 'h', 'e', 'n'], ['w', 'h', 'o'], [⟨['k', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩]⟩, ⟨['a', 'w', '-', 's', 'a', 'n'], ['b', 'u', 'y', '-', 'P', 'S', 'T'], [⟨['a', 'w'], ['b', 'u', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n'], ['a', 's', 'k', '-', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['g', 'a', 'z', 'a', 'r', '.'], ['p', 'l', 'a', 'c', 'e'], [⟨['g', 'a', 'z', 'a', 'r'], ['p', 'l', 'a', 'c', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "relativization"), ("moved", "adverbial"), ("domain", "interrogative clause")] }

def ex_29 : Datum :=
  { id := "gong2026_29"
    source := ⟨"gong-2026", "(29)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ene nögöö bagš-iin ter nom-ig khen aw-san be gej asuu-san ödör."
    glossedWords := [⟨['E', 'n', 'e'], ['t', 'h', 'i', 's'], [⟨['E', 'n', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['n', 'ö', 'g', 'ö', 'ö'], ['o', 'n', 'e'], [⟨['n', 'ö', 'g', 'ö', 'ö'], ['o', 'n', 'e'], none⟩]⟩, ⟨['b', 'a', 'g', 'š', '-', 'i', 'i', 'n'], ['t', 'e', 'a', 'c', 'h', 'e', 'r', '-', 'G', 'E', 'N'], [⟨['b', 'a', 'g', 'š'], ['t', 'e', 'a', 'c', 'h', 'e', 'r'], none⟩, ⟨['i', 'i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['k', 'h', 'e', 'n'], ['w', 'h', 'o'], [⟨['k', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩]⟩, ⟨['a', 'w', '-', 's', 'a', 'n'], ['b', 'u', 'y', '-', 'P', 'S', 'T'], [⟨['a', 'w'], ['b', 'u', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n'], ['a', 's', 'k', '-', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['ö', 'd', 'ö', 'r', '.'], ['d', 'a', 'y'], [⟨['ö', 'd', 'ö', 'r'], ['d', 'a', 'y'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "relativization"), ("moved", "adverbial"), ("domain", "interrogative clause")] }

def ex_30 : Datum :=
  { id := "gong2026_30"
    source := ⟨"gong-2026", "(30)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Ene nögöö minii Dorj-iig yaagaad aw-san be gej asuu-san nom."
    glossedWords := [⟨['E', 'n', 'e'], ['t', 'h', 'i', 's'], [⟨['E', 'n', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['n', 'ö', 'g', 'ö', 'ö'], ['o', 'n', 'e'], [⟨['n', 'ö', 'g', 'ö', 'ö'], ['o', 'n', 'e'], none⟩]⟩, ⟨['m', 'i', 'n', 'i', 'i'], ['1', 'S', 'G', '.', 'G', 'E', 'N'], [⟨['m', 'i', 'n', 'i', 'i'], ['1', 'S', 'G', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['D', 'o', 'r', 'j', '-', 'i', 'i', 'g'], ['D', 'o', 'r', 'j', '-', 'A', 'C', 'C'], [⟨['D', 'o', 'r', 'j'], ['D', 'o', 'r', 'j'], none⟩, ⟨['i', 'i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['y', 'a', 'a', 'g', 'a', 'a', 'd'], ['w', 'h', 'y'], [⟨['y', 'a', 'a', 'g', 'a', 'a', 'd'], ['w', 'h', 'y'], none⟩]⟩, ⟨['a', 'w', '-', 's', 'a', 'n'], ['b', 'u', 'y', '-', 'P', 'S', 'T'], [⟨['a', 'w'], ['b', 'u', 'y'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n'], ['a', 's', 'k', '-', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['n', 'o', 'm', '.'], ['b', 'o', 'o', 'k'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩]⟩]
    judgment := .marginal
    paperFeatures := [("movement", "relativization"), ("moved", "argument"), ("domain", "interrogative clause")] }

def ex_41 : Datum :=
  { id := "gong2026_41"
    source := ⟨"gong-2026", "(41)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Samar-t Yör-∅ bol nadad Anya-g maš durtai gej ürgelj khel-deg."
    glossedWords := [⟨['S', 'a', 'm', 'a', 'r', '-', 't'], ['p', 'e', 'a', 'n', 'u', 't', '-', 'D', 'A', 'T'], [⟨['S', 'a', 'm', 'a', 'r'], ['p', 'e', 'a', 'n', 'u', 't'], none⟩, ⟨['t'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['Y', 'ö', 'r', '-', '∅'], ['Y', 'o', 'r', '-', 'N', 'O', 'M'], [⟨['Y', 'ö', 'r'], ['Y', 'o', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['b', 'o', 'l'], ['T', 'O', 'P'], [⟨['b', 'o', 'l'], ['T', 'O', 'P'], none⟩]⟩, ⟨['n', 'a', 'd', 'a', 'd'], ['1', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['n', 'a', 'd', 'a', 'd'], ['1', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['A', 'n', 'y', 'a', '-', 'g'], ['A', 'n', 'y', 'a', '-', 'A', 'C', 'C'], [⟨['A', 'n', 'y', 'a'], ['A', 'n', 'y', 'a'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['m', 'a', 'š'], ['v', 'e', 'r', 'y'], [⟨['m', 'a', 'š'], ['v', 'e', 'r', 'y'], none⟩]⟩, ⟨['d', 'u', 'r', 't', 'a', 'i'], ['l', 'i', 'k', 'e'], [⟨['d', 'u', 'r', 't', 'a', 'i'], ['l', 'i', 'k', 'e'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['ü', 'r', 'g', 'e', 'l', 'j'], ['o', 'f', 't', 'e', 'n'], [⟨['ü', 'r', 'g', 'e', 'l', 'j'], ['o', 'f', 't', 'e', 'n'], none⟩]⟩, ⟨['k', 'h', 'e', 'l', '-', 'd', 'e', 'g', '.'], ['s', 'a', 'y', '-', 'H', 'A', 'B', 'I', 'T'], [⟨['k', 'h', 'e', 'l'], ['s', 'a', 'y'], none⟩, ⟨['d', 'e', 'g'], ['H', 'A', 'B', 'I', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "argument"), ("domain", "declarative clause"), ("landing", "above a thematic topic")] }

def ex_42 : Datum :=
  { id := "gong2026_42"
    source := ⟨"gong-2026", "(42)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Yör-∅ bol, samar-t, nadad Anya-g maš durtai gej ürgelj khel-deg."
    glossedWords := [⟨['Y', 'ö', 'r', '-', '∅'], ['Y', 'o', 'r', '-', 'N', 'O', 'M'], [⟨['Y', 'ö', 'r'], ['Y', 'o', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['b', 'o', 'l', ','], ['T', 'O', 'P'], [⟨['b', 'o', 'l'], ['T', 'O', 'P'], none⟩]⟩, ⟨['s', 'a', 'm', 'a', 'r', '-', 't', ','], ['p', 'e', 'a', 'n', 'u', 't', '-', 'D', 'A', 'T'], [⟨['s', 'a', 'm', 'a', 'r'], ['p', 'e', 'a', 'n', 'u', 't'], none⟩, ⟨['t'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['n', 'a', 'd', 'a', 'd'], ['1', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['n', 'a', 'd', 'a', 'd'], ['1', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['A', 'n', 'y', 'a', '-', 'g'], ['A', 'n', 'y', 'a', '-', 'A', 'C', 'C'], [⟨['A', 'n', 'y', 'a'], ['A', 'n', 'y', 'a'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['m', 'a', 'š'], ['v', 'e', 'r', 'y'], [⟨['m', 'a', 'š'], ['v', 'e', 'r', 'y'], none⟩]⟩, ⟨['d', 'u', 'r', 't', 'a', 'i'], ['l', 'i', 'k', 'e'], [⟨['d', 'u', 'r', 't', 'a', 'i'], ['l', 'i', 'k', 'e'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['ü', 'r', 'g', 'e', 'l', 'j'], ['o', 'f', 't', 'e', 'n'], [⟨['ü', 'r', 'g', 'e', 'l', 'j'], ['o', 'f', 't', 'e', 'n'], none⟩]⟩, ⟨['k', 'h', 'e', 'l', '-', 'd', 'e', 'g', '.'], ['s', 'a', 'y', '-', 'H', 'A', 'B', 'I', 'T'], [⟨['k', 'h', 'e', 'l'], ['s', 'a', 'y'], none⟩, ⟨['d', 'e', 'g'], ['H', 'A', 'B', 'I', 'T'], some '-'⟩]⟩]
    judgment := .questionable
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "argument"), ("domain", "declarative clause"), ("landing", "below a thematic topic")] }

def ex_50 : Datum :=
  { id := "gong2026_50"
    source := ⟨"gong-2026", "(50)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Meri-tei, Bill-∅ Jon-ig gerle-sen gej khel-sen gazar-∅ bol ter baar yum."
    glossedWords := [⟨['M', 'e', 'r', 'i', '-', 't', 'e', 'i', ','], ['M', 'a', 'r', 'y', '-', 'C', 'O', 'M', 'I', 'T'], [⟨['M', 'e', 'r', 'i'], ['M', 'a', 'r', 'y'], none⟩, ⟨['t', 'e', 'i'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩]⟩, ⟨['B', 'i', 'l', 'l', '-', '∅'], ['B', 'i', 'l', 'l', '-', 'N', 'O', 'M'], [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['J', 'o', 'n', '-', 'i', 'g'], ['J', 'o', 'h', 'n', '-', 'A', 'C', 'C'], [⟨['J', 'o', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['g', 'e', 'r', 'l', 'e', '-', 's', 'e', 'n'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd', '-', 'P', 'S', 'T'], [⟨['g', 'e', 'r', 'l', 'e'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['k', 'h', 'e', 'l', '-', 's', 'e', 'n'], ['s', 'a', 'y', '-', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['k', 'h', 'e', 'l'], ['s', 'a', 'y'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['g', 'a', 'z', 'a', 'r', '-', '∅'], ['p', 'l', 'a', 'c', 'e', '-', 'N', 'O', 'M'], [⟨['g', 'a', 'z', 'a', 'r'], ['p', 'l', 'a', 'c', 'e'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['b', 'o', 'l'], ['T', 'O', 'P'], [⟨['b', 'o', 'l'], ['T', 'O', 'P'], none⟩]⟩, ⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'a', 'a', 'r'], ['b', 'a', 'r'], [⟨['b', 'a', 'a', 'r'], ['b', 'a', 'r'], none⟩]⟩, ⟨['y', 'u', 'm', '.'], ['P', 'A', 'R', 'T'], [⟨['y', 'u', 'm'], ['P', 'A', 'R', 'T'], none⟩]⟩]
    judgment := .marginal
    alsoJudged := [.questionable]
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "argument"), ("domain", "declarative clause"), ("landing", "relative clause, nominative subject")] }

def ex_51 : Datum :=
  { id := "gong2026_51"
    source := ⟨"gong-2026", "(51)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Meri-tei, Bill-iin Jon-ig gerle-sen gej khel-sen gazar-∅ bol ter baar yum."
    glossedWords := [⟨['M', 'e', 'r', 'i', '-', 't', 'e', 'i', ','], ['M', 'a', 'r', 'y', '-', 'C', 'O', 'M', 'I', 'T'], [⟨['M', 'e', 'r', 'i'], ['M', 'a', 'r', 'y'], none⟩, ⟨['t', 'e', 'i'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩]⟩, ⟨['B', 'i', 'l', 'l', '-', 'i', 'i', 'n'], ['B', 'i', 'l', 'l', '-', 'G', 'E', 'N'], [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], none⟩, ⟨['i', 'i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['J', 'o', 'n', '-', 'i', 'g'], ['J', 'o', 'h', 'n', '-', 'A', 'C', 'C'], [⟨['J', 'o', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['g', 'e', 'r', 'l', 'e', '-', 's', 'e', 'n'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd', '-', 'P', 'S', 'T'], [⟨['g', 'e', 'r', 'l', 'e'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['k', 'h', 'e', 'l', '-', 's', 'e', 'n'], ['s', 'a', 'y', '-', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['k', 'h', 'e', 'l'], ['s', 'a', 'y'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['g', 'a', 'z', 'a', 'r', '-', '∅'], ['p', 'l', 'a', 'c', 'e', '-', 'N', 'O', 'M'], [⟨['g', 'a', 'z', 'a', 'r'], ['p', 'l', 'a', 'c', 'e'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['b', 'o', 'l'], ['T', 'O', 'P'], [⟨['b', 'o', 'l'], ['T', 'O', 'P'], none⟩]⟩, ⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'a', 'a', 'r'], ['b', 'a', 'r'], [⟨['b', 'a', 'a', 'r'], ['b', 'a', 'r'], none⟩]⟩, ⟨['y', 'u', 'm', '.'], ['P', 'A', 'R', 'T'], [⟨['y', 'u', 'm'], ['P', 'A', 'R', 'T'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "ordinary LDS"), ("moved", "argument"), ("domain", "declarative clause"), ("landing", "relative clause, genitive subject")] }

def ex_54nom : Datum :=
  { id := "gong2026_54nom"
    source := ⟨"gong-2026", "(54)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khen-tei Bayar-∅ Jon-ig gerle-sen be gej asuu-san gazar-∅ bol ter baar yum."
    glossedWords := [⟨['K', 'h', 'e', 'n', '-', 't', 'e', 'i'], ['w', 'h', 'o', '-', 'C', 'O', 'M', 'I', 'T'], [⟨['K', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩, ⟨['t', 'e', 'i'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩]⟩, ⟨['B', 'a', 'y', 'a', 'r', '-', '∅'], ['B', 'a', 'y', 'a', 'r', '-', 'N', 'O', 'M'], [⟨['B', 'a', 'y', 'a', 'r'], ['B', 'a', 'y', 'a', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['J', 'o', 'n', '-', 'i', 'g'], ['J', 'o', 'h', 'n', '-', 'A', 'C', 'C'], [⟨['J', 'o', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['g', 'e', 'r', 'l', 'e', '-', 's', 'e', 'n'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd', '-', 'P', 'S', 'T'], [⟨['g', 'e', 'r', 'l', 'e'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n'], ['a', 's', 'k', '-', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['g', 'a', 'z', 'a', 'r', '-', '∅'], ['p', 'l', 'a', 'c', 'e', '-', 'N', 'O', 'M'], [⟨['g', 'a', 'z', 'a', 'r'], ['p', 'l', 'a', 'c', 'e'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['b', 'o', 'l'], ['T', 'O', 'P'], [⟨['b', 'o', 'l'], ['T', 'O', 'P'], none⟩]⟩, ⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'a', 'a', 'r'], ['b', 'a', 'r'], [⟨['b', 'a', 'a', 'r'], ['b', 'a', 'r'], none⟩]⟩, ⟨['y', 'u', 'm', '.'], ['P', 'A', 'R', 'T'], [⟨['y', 'u', 'm'], ['P', 'A', 'R', 'T'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "wh LDS"), ("moved", "argument"), ("domain", "interrogative clause"), ("landing", "relative clause, nominative subject")] }

def ex_54gen : Datum :=
  { id := "gong2026_54gen"
    source := ⟨"gong-2026", "(54)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khen-tei Bayar-iin Jon-ig gerle-sen be gej asuu-san gazar-∅ bol ter baar yum."
    glossedWords := [⟨['K', 'h', 'e', 'n', '-', 't', 'e', 'i'], ['w', 'h', 'o', '-', 'C', 'O', 'M', 'I', 'T'], [⟨['K', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩, ⟨['t', 'e', 'i'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩]⟩, ⟨['B', 'a', 'y', 'a', 'r', '-', 'i', 'i', 'n'], ['B', 'a', 'y', 'a', 'r', '-', 'G', 'E', 'N'], [⟨['B', 'a', 'y', 'a', 'r'], ['B', 'a', 'y', 'a', 'r'], none⟩, ⟨['i', 'i', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['J', 'o', 'n', '-', 'i', 'g'], ['J', 'o', 'h', 'n', '-', 'A', 'C', 'C'], [⟨['J', 'o', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['g', 'e', 'r', 'l', 'e', '-', 's', 'e', 'n'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd', '-', 'P', 'S', 'T'], [⟨['g', 'e', 'r', 'l', 'e'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n'], ['a', 's', 'k', '-', 'P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T', '.', 'P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['g', 'a', 'z', 'a', 'r', '-', '∅'], ['p', 'l', 'a', 'c', 'e', '-', 'N', 'O', 'M'], [⟨['g', 'a', 'z', 'a', 'r'], ['p', 'l', 'a', 'c', 'e'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['b', 'o', 'l'], ['T', 'O', 'P'], [⟨['b', 'o', 'l'], ['T', 'O', 'P'], none⟩]⟩, ⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'a', 'a', 'r'], ['b', 'a', 'r'], [⟨['b', 'a', 'a', 'r'], ['b', 'a', 'r'], none⟩]⟩, ⟨['y', 'u', 'm', '.'], ['P', 'A', 'R', 'T'], [⟨['y', 'u', 'm'], ['P', 'A', 'R', 'T'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("movement", "wh LDS"), ("moved", "argument"), ("domain", "interrogative clause"), ("landing", "relative clause, genitive subject")] }

def ex_55 : Datum :=
  { id := "gong2026_55"
    source := ⟨"gong-2026", "(55)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khen-tei Bayar-∅ Jon-ig gerle-sen be gej asuu-san."
    glossedWords := [⟨['K', 'h', 'e', 'n', '-', 't', 'e', 'i'], ['w', 'h', 'o', '-', 'C', 'O', 'M', 'I', 'T'], [⟨['K', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩, ⟨['t', 'e', 'i'], ['C', 'O', 'M', 'I', 'T'], some '-'⟩]⟩, ⟨['B', 'a', 'y', 'a', 'r', '-', '∅'], ['B', 'a', 'y', 'a', 'r', '-', 'N', 'O', 'M'], [⟨['B', 'a', 'y', 'a', 'r'], ['B', 'a', 'y', 'a', 'r'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['J', 'o', 'n', '-', 'i', 'g'], ['J', 'o', 'h', 'n', '-', 'A', 'C', 'C'], [⟨['J', 'o', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['g', 'e', 'r', 'l', 'e', '-', 's', 'e', 'n'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd', '-', 'P', 'S', 'T'], [⟨['g', 'e', 'r', 'l', 'e'], ['g', 'e', 't', '.', 'm', 'a', 'r', 'r', 'i', 'e', 'd'], none⟩, ⟨['s', 'e', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n', '.'], ['a', 's', 'k', '-', 'P', 'S', 'T'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .marginal
    paperFeatures := [("movement", "wh LDS"), ("moved", "argument"), ("domain", "interrogative clause"), ("landing", "matrix clause")] }

def ex_72 : Datum :=
  { id := "gong2026_72"
    source := ⟨"gong-2026", "(72)"⟩
    method := some .elicitation
    language := "halh1238"
    primaryText := "Khen-∅ Zayaa-g ter nom-ig unš-san be gej asuu-san."
    glossedWords := [⟨['K', 'h', 'e', 'n', '-', '∅'], ['w', 'h', 'o', '-', 'N', 'O', 'M'], [⟨['K', 'h', 'e', 'n'], ['w', 'h', 'o'], none⟩, ⟨['∅'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['Z', 'a', 'y', 'a', 'a', '-', 'g'], ['Z', 'a', 'y', 'a', 'a', '-', 'A', 'C', 'C'], [⟨['Z', 'a', 'y', 'a', 'a'], ['Z', 'a', 'y', 'a', 'a'], none⟩, ⟨['g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], [⟨['t', 'e', 'r'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['n', 'o', 'm', '-', 'i', 'g'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['n', 'o', 'm'], ['b', 'o', 'o', 'k'], none⟩, ⟨['i', 'g'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['u', 'n', 'š', '-', 's', 'a', 'n'], ['r', 'e', 'a', 'd', '-', 'P', 'S', 'T'], [⟨['u', 'n', 'š'], ['r', 'e', 'a', 'd'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩, ⟨['b', 'e'], ['Q'], [⟨['b', 'e'], ['Q'], none⟩]⟩, ⟨['g', 'e', 'j'], ['C'], [⟨['g', 'e', 'j'], ['C'], none⟩]⟩, ⟨['a', 's', 'u', 'u', '-', 's', 'a', 'n', '.'], ['a', 's', 'k', '-', 'P', 'S', 'T'], [⟨['a', 's', 'u', 'u'], ['a', 's', 'k'], none⟩, ⟨['s', 'a', 'n'], ['P', 'S', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical }

def all : List Datum := [ex_2b, ex_3, ex_4, ex_5, ex_6, ex_7, ex_10, ex_11, ex_12, ex_13, ex_14, fn8i, ex_15b, ex_16, ex_17, ex_19, ex_20, ex_21, ex_23, ex_26a, ex_26b, ex_27a, ex_27b, ex_28, ex_29, ex_30, ex_41, ex_42, ex_50, ex_51, ex_54nom, ex_54gen, ex_55, ex_72]

/-- The movements across a clause boundary that the paper compares. -/
inductive Movement where
  /-- ordinary LDS: long-distance scrambling of a phrase that is not a *wh*-phrase -/
  | ordinary
  /-- wh LDS: long-distance scrambling of a *wh*-phrase -/
  | wh
  /-- relativization: long-distance relativization -/
  | relative
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `movement`. -/
def movement (e : Datum) : Option Movement :=
  e.parse? "movement" [("ordinary LDS", .ordinary), ("wh LDS", .wh), ("relativization", .relative)]

/-- What moves. -/
inductive Role where
  /-- argument: an argument -/
  | argument
  /-- adverbial: an adverbial of time or place -/
  | adverbial
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `moved`. -/
def role (e : Datum) : Option Role :=
  e.parse? "moved" [("argument", .argument), ("adverbial", .adverbial)]

/-- The constituent that the movement leaves. -/
inductive Domain where
  /-- declarative clause: a declarative complement clause -/
  | declarative
  /-- interrogative clause: an interrogative complement clause -/
  | interrogative
  /-- adjunct clause: an adjunct clause -/
  | adjunct
  /-- complex noun phrase: a noun phrase with a clause inside it -/
  | complexNP
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `domain`. -/
def domain (e : Datum) : Option Domain :=
  e.parse? "domain" [("declarative clause", .declarative), ("interrogative clause", .interrogative),
    ("adjunct clause", .adjunct), ("complex noun phrase", .complexNP)]

/-- The clause in which a scrambled phrase lands, and its place beside a thematic topic. -/
inductive Landing where
  /-- matrix clause: a matrix clause without a thematic topic -/
  | matrix
  /-- above a thematic topic: a matrix clause, before its thematic topic -/
  | aboveTopic
  /-- below a thematic topic: a matrix clause, after its thematic topic -/
  | belowTopic
  /-- relative clause, nominative subject: a relative clause with a nominative subject -/
  | relativeNominative
  /-- relative clause, genitive subject: a relative clause with a genitive subject -/
  | relativeGenitive
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `landing`. -/
def landing (e : Datum) : Option Landing :=
  e.parse? "landing" [("matrix clause", .matrix), ("above a thematic topic", .aboveTopic),
    ("below a thematic topic", .belowTopic),
    ("relative clause, nominative subject", .relativeNominative),
    ("relative clause, genitive subject", .relativeGenitive)]

/-- The paper's sentences with movement out of a clause, and one *wh*-question without it. -/
inductive Example where
  | ex_2b
  | ex_3
  | ex_4
  | ex_5
  | ex_6
  | ex_7
  | ex_10
  | ex_11
  | ex_12
  | ex_13
  | ex_14
  | fn8i
  | ex_15b
  | ex_16
  | ex_17
  | ex_19
  | ex_20
  | ex_21
  | ex_23
  | ex_26a
  | ex_26b
  | ex_27a
  | ex_27b
  | ex_28
  | ex_29
  | ex_30
  | ex_41
  | ex_42
  | ex_50
  | ex_51
  | ex_54nom
  | ex_54gen
  | ex_55
  | ex_72
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_2b, .ex_3, .ex_4, .ex_5, .ex_6, .ex_7, .ex_10, .ex_11, .ex_12, .ex_13, .ex_14, .fn8i,
    .ex_15b, .ex_16, .ex_17, .ex_19, .ex_20, .ex_21, .ex_23, .ex_26a, .ex_26b, .ex_27a, .ex_27b,
    .ex_28, .ex_29, .ex_30, .ex_41, .ex_42, .ex_50, .ex_51, .ex_54nom, .ex_54gen, .ex_55, .ex_72]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_2b => _root_.Gong2026.Examples.ex_2b
  | .ex_3 => _root_.Gong2026.Examples.ex_3
  | .ex_4 => _root_.Gong2026.Examples.ex_4
  | .ex_5 => _root_.Gong2026.Examples.ex_5
  | .ex_6 => _root_.Gong2026.Examples.ex_6
  | .ex_7 => _root_.Gong2026.Examples.ex_7
  | .ex_10 => _root_.Gong2026.Examples.ex_10
  | .ex_11 => _root_.Gong2026.Examples.ex_11
  | .ex_12 => _root_.Gong2026.Examples.ex_12
  | .ex_13 => _root_.Gong2026.Examples.ex_13
  | .ex_14 => _root_.Gong2026.Examples.ex_14
  | .fn8i => _root_.Gong2026.Examples.fn8i
  | .ex_15b => _root_.Gong2026.Examples.ex_15b
  | .ex_16 => _root_.Gong2026.Examples.ex_16
  | .ex_17 => _root_.Gong2026.Examples.ex_17
  | .ex_19 => _root_.Gong2026.Examples.ex_19
  | .ex_20 => _root_.Gong2026.Examples.ex_20
  | .ex_21 => _root_.Gong2026.Examples.ex_21
  | .ex_23 => _root_.Gong2026.Examples.ex_23
  | .ex_26a => _root_.Gong2026.Examples.ex_26a
  | .ex_26b => _root_.Gong2026.Examples.ex_26b
  | .ex_27a => _root_.Gong2026.Examples.ex_27a
  | .ex_27b => _root_.Gong2026.Examples.ex_27b
  | .ex_28 => _root_.Gong2026.Examples.ex_28
  | .ex_29 => _root_.Gong2026.Examples.ex_29
  | .ex_30 => _root_.Gong2026.Examples.ex_30
  | .ex_41 => _root_.Gong2026.Examples.ex_41
  | .ex_42 => _root_.Gong2026.Examples.ex_42
  | .ex_50 => _root_.Gong2026.Examples.ex_50
  | .ex_51 => _root_.Gong2026.Examples.ex_51
  | .ex_54nom => _root_.Gong2026.Examples.ex_54nom
  | .ex_54gen => _root_.Gong2026.Examples.ex_54gen
  | .ex_55 => _root_.Gong2026.Examples.ex_55
  | .ex_72 => _root_.Gong2026.Examples.ex_72

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Gong2026.Examples.all := rfl

/-- The value the example records under `movement`. -/
def Example.movement : Example → Option Movement
  | .ex_2b => some .ordinary
  | .ex_3 => some .ordinary
  | .ex_4 => some .ordinary
  | .ex_5 => some .ordinary
  | .ex_6 => some .ordinary
  | .ex_7 => some .ordinary
  | .ex_10 => some .ordinary
  | .ex_11 => some .ordinary
  | .ex_12 => some .ordinary
  | .ex_13 => some .ordinary
  | .ex_14 => some .wh
  | .fn8i => some .wh
  | .ex_15b => some .wh
  | .ex_16 => some .wh
  | .ex_17 => some .wh
  | .ex_19 => some .wh
  | .ex_20 => some .wh
  | .ex_21 => some .ordinary
  | .ex_23 => some .ordinary
  | .ex_26a => some .wh
  | .ex_26b => some .wh
  | .ex_27a => some .wh
  | .ex_27b => some .wh
  | .ex_28 => some .relative
  | .ex_29 => some .relative
  | .ex_30 => some .relative
  | .ex_41 => some .ordinary
  | .ex_42 => some .ordinary
  | .ex_50 => some .ordinary
  | .ex_51 => some .ordinary
  | .ex_54nom => some .wh
  | .ex_54gen => some .wh
  | .ex_55 => some .wh
  | .ex_72 => none

theorem Example.movement_datum :
    ∀ x : Example, _root_.Gong2026.Examples.movement x.datum = x.movement := by
  decide +kernel

/-- The value the example records under `moved`. -/
def Example.role : Example → Option Role
  | .ex_2b => some .argument
  | .ex_3 => some .argument
  | .ex_4 => some .argument
  | .ex_5 => some .adverbial
  | .ex_6 => some .adverbial
  | .ex_7 => some .adverbial
  | .ex_10 => some .argument
  | .ex_11 => some .argument
  | .ex_12 => some .adverbial
  | .ex_13 => some .adverbial
  | .ex_14 => some .argument
  | .fn8i => some .argument
  | .ex_15b => some .argument
  | .ex_16 => some .adverbial
  | .ex_17 => some .adverbial
  | .ex_19 => some .adverbial
  | .ex_20 => some .adverbial
  | .ex_21 => some .adverbial
  | .ex_23 => some .adverbial
  | .ex_26a => some .argument
  | .ex_26b => some .adverbial
  | .ex_27a => some .argument
  | .ex_27b => some .adverbial
  | .ex_28 => some .adverbial
  | .ex_29 => some .adverbial
  | .ex_30 => some .argument
  | .ex_41 => some .argument
  | .ex_42 => some .argument
  | .ex_50 => some .argument
  | .ex_51 => some .argument
  | .ex_54nom => some .argument
  | .ex_54gen => some .argument
  | .ex_55 => some .argument
  | .ex_72 => none

theorem Example.role_datum :
    ∀ x : Example, _root_.Gong2026.Examples.role x.datum = x.role := by
  decide +kernel

/-- The value the example records under `domain`. -/
def Example.domain : Example → Option Domain
  | .ex_2b => some .declarative
  | .ex_3 => some .adjunct
  | .ex_4 => some .complexNP
  | .ex_5 => some .declarative
  | .ex_6 => some .declarative
  | .ex_7 => some .declarative
  | .ex_10 => some .interrogative
  | .ex_11 => some .interrogative
  | .ex_12 => some .interrogative
  | .ex_13 => some .interrogative
  | .ex_14 => some .interrogative
  | .fn8i => some .interrogative
  | .ex_15b => some .declarative
  | .ex_16 => some .interrogative
  | .ex_17 => some .interrogative
  | .ex_19 => some .declarative
  | .ex_20 => some .declarative
  | .ex_21 => some .adjunct
  | .ex_23 => some .complexNP
  | .ex_26a => some .adjunct
  | .ex_26b => some .adjunct
  | .ex_27a => some .complexNP
  | .ex_27b => some .complexNP
  | .ex_28 => some .interrogative
  | .ex_29 => some .interrogative
  | .ex_30 => some .interrogative
  | .ex_41 => some .declarative
  | .ex_42 => some .declarative
  | .ex_50 => some .declarative
  | .ex_51 => some .declarative
  | .ex_54nom => some .interrogative
  | .ex_54gen => some .interrogative
  | .ex_55 => some .interrogative
  | .ex_72 => none

theorem Example.domain_datum :
    ∀ x : Example, _root_.Gong2026.Examples.domain x.datum = x.domain := by
  decide +kernel

/-- The value the example records under `landing`. -/
def Example.landing : Example → Option Landing
  | .ex_2b => some .matrix
  | .ex_3 => some .matrix
  | .ex_4 => some .matrix
  | .ex_5 => some .matrix
  | .ex_6 => some .matrix
  | .ex_7 => some .matrix
  | .ex_10 => some .matrix
  | .ex_11 => some .matrix
  | .ex_12 => some .matrix
  | .ex_13 => some .matrix
  | .ex_14 => some .matrix
  | .fn8i => some .matrix
  | .ex_15b => some .matrix
  | .ex_16 => some .matrix
  | .ex_17 => some .matrix
  | .ex_19 => some .matrix
  | .ex_20 => some .matrix
  | .ex_21 => some .matrix
  | .ex_23 => some .matrix
  | .ex_26a => some .matrix
  | .ex_26b => some .matrix
  | .ex_27a => some .matrix
  | .ex_27b => some .matrix
  | .ex_28 => none
  | .ex_29 => none
  | .ex_30 => none
  | .ex_41 => some .aboveTopic
  | .ex_42 => some .belowTopic
  | .ex_50 => some .relativeNominative
  | .ex_51 => some .relativeGenitive
  | .ex_54nom => some .relativeNominative
  | .ex_54gen => some .relativeGenitive
  | .ex_55 => some .matrix
  | .ex_72 => none

theorem Example.landing_datum :
    ∀ x : Example, _root_.Gong2026.Examples.landing x.datum = x.landing := by
  decide +kernel

end Gong2026.Examples
