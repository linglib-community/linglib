module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `ZaenenMalingThrainsson1985` — typed example data

Auto-generated from `Linglib/Data/Examples/ZaenenMalingThrainsson1985.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace ZaenenMalingThrainsson1985.Examples`.
-/

@[expose] public section

namespace ZaenenMalingThrainsson1985.Examples

def zmt1985_8a : Datum :=
  { id := "zmt1985_8a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(8a)"⟩
    language := "icel1247"
    primaryText := "Ég hjálpaði honum."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð', 'i'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð', 'i'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩, ⟨['h', 'o', 'n', 'u', 'm'], ['h', 'i', 'm', '.', 'D', 'A', 'T'], [⟨['h', 'o', 'n', 'u', 'm'], ['h', 'i', 'm', '.', 'D', 'A', 'T'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "hjálpa"), ("voice", "active"), ("cases", "nom dat")] }

def zmt1985_8b : Datum :=
  { id := "zmt1985_8b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(8b)"⟩
    language := "icel1247"
    primaryText := "Ég mun sakna hans."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['m', 'u', 'n'], ['w', 'i', 'l', 'l'], [⟨['m', 'u', 'n'], ['w', 'i', 'l', 'l'], none⟩]⟩, ⟨['s', 'a', 'k', 'n', 'a'], ['m', 'i', 's', 's'], [⟨['s', 'a', 'k', 'n', 'a'], ['m', 'i', 's', 's'], none⟩]⟩, ⟨['h', 'a', 'n', 's'], ['h', 'i', 'm', '.', 'G', 'E', 'N'], [⟨['h', 'a', 'n', 's'], ['h', 'i', 'm', '.', 'G', 'E', 'N'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "sakna"), ("voice", "active"), ("cases", "nom gen")] }

def zmt1985_9a : Datum :=
  { id := "zmt1985_9a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(9a)"⟩
    language := "icel1247"
    primaryText := "Það var dansað í gær."
    glossedWords := [⟨['Þ', 'a', 'ð'], ['t', 'h', 'e', 'r', 'e'], [⟨['Þ', 'a', 'ð'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['v', 'a', 'r'], ['w', 'a', 's'], [⟨['v', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩, ⟨['d', 'a', 'n', 's', 'a', 'ð'], ['d', 'a', 'n', 'c', 'e', 'd'], [⟨['d', 'a', 'n', 's', 'a', 'ð'], ['d', 'a', 'n', 'c', 'e', 'd'], none⟩]⟩, ⟨['í', ' ', 'g', 'æ', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['í', ' ', 'g', 'æ', 'r'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "dansa"), ("voice", "passive"), ("cases", "")] }

def zmt1985_11a : Datum :=
  { id := "zmt1985_11a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(11a)"⟩
    language := "icel1247"
    primaryText := "Þeim var hjálpað."
    glossedWords := [⟨['Þ', 'e', 'i', 'm'], ['t', 'h', 'e', 'm', '.', 'D', 'A', 'T'], [⟨['Þ', 'e', 'i', 'm'], ['t', 'h', 'e', 'm', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['v', 'a', 'r'], ['w', 'a', 's'], [⟨['v', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩, ⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "hjálpa"), ("voice", "passive"), ("cases", "dat")] }

def zmt1985_11b : Datum :=
  { id := "zmt1985_11b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(11b)"⟩
    language := "icel1247"
    primaryText := "Hennar var saknað."
    glossedWords := [⟨['H', 'e', 'n', 'n', 'a', 'r'], ['h', 'e', 'r', '.', 'G', 'E', 'N'], [⟨['H', 'e', 'n', 'n', 'a', 'r'], ['h', 'e', 'r', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['v', 'a', 'r'], ['w', 'a', 's'], [⟨['v', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩, ⟨['s', 'a', 'k', 'n', 'a', 'ð'], ['m', 'i', 's', 's', 'e', 'd'], [⟨['s', 'a', 'k', 'n', 'a', 'ð'], ['m', 'i', 's', 's', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "sakna"), ("voice", "passive"), ("cases", "gen")] }

def zmt1985_13 : Datum :=
  { id := "zmt1985_13"
    source := ⟨"zaenen-maling-thrainsson-1985", "(13)"⟩
    language := "icel1247"
    primaryText := "Henni hefur alltaf þótt Ólafur leiðinlegur."
    glossedWords := [⟨['H', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], [⟨['H', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], [⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['a', 'l', 'l', 't', 'a', 'f'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'a', 'f'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g', '.', 'N', 'O', 'M'], [⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "þykja"), ("voice", "active"), ("cases", "dat nom")] }

def zmt1985_29a : Datum :=
  { id := "zmt1985_29a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(29a)"⟩
    language := "icel1247"
    primaryText := "Mig vantar peninga."
    glossedWords := [⟨['M', 'i', 'g'], ['m', 'e', '.', 'A', 'C', 'C'], [⟨['M', 'i', 'g'], ['m', 'e', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['v', 'a', 'n', 't', 'a', 'r'], ['l', 'a', 'c', 'k', 's'], [⟨['v', 'a', 'n', 't', 'a', 'r'], ['l', 'a', 'c', 'k', 's'], none⟩]⟩, ⟨['p', 'e', 'n', 'i', 'n', 'g', 'a'], ['m', 'o', 'n', 'e', 'y', '.', 'A', 'C', 'C'], [⟨['p', 'e', 'n', 'i', 'n', 'g', 'a'], ['m', 'o', 'n', 'e', 'y', '.', 'A', 'C', 'C'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "vanta"), ("voice", "active"), ("cases", "acc acc")] }

def zmt1985_37a : Datum :=
  { id := "zmt1985_37a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(37a)"⟩
    language := "icel1247"
    primaryText := "Þeir leyndu Ólaf sannleikanum."
    glossedWords := [⟨['Þ', 'e', 'i', 'r'], ['t', 'h', 'e', 'y'], [⟨['Þ', 'e', 'i', 'r'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['l', 'e', 'y', 'n', 'd', 'u'], ['c', 'o', 'n', 'c', 'e', 'a', 'l', 'e', 'd'], [⟨['l', 'e', 'y', 'n', 'd', 'u'], ['c', 'o', 'n', 'c', 'e', 'a', 'l', 'e', 'd'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f'], ['[', 'f', 'r', 'o', 'm', ']', '-', 'O', 'l', 'a', 'f', '.', 'A', 'C', 'C'], []⟩, ⟨['s', 'a', 'n', 'n', 'l', 'e', 'i', 'k', 'a', 'n', 'u', 'm'], ['t', 'h', 'e', '-', 't', 'r', 'u', 't', 'h', '.', 'D', 'A', 'T'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "leyna"), ("voice", "active"), ("cases", "nom acc dat")] }

def zmt1985_37b : Datum :=
  { id := "zmt1985_37b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(37b)"⟩
    language := "icel1247"
    primaryText := "Jón bað mig bónar."
    glossedWords := [⟨['J', 'ó', 'n'], ['J', 'o', 'n'], [⟨['J', 'ó', 'n'], ['J', 'o', 'n'], none⟩]⟩, ⟨['b', 'a', 'ð'], ['a', 's', 'k', 'e', 'd'], [⟨['b', 'a', 'ð'], ['a', 's', 'k', 'e', 'd'], none⟩]⟩, ⟨['m', 'i', 'g'], ['m', 'e', '.', 'A', 'C', 'C'], [⟨['m', 'i', 'g'], ['m', 'e', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['b', 'ó', 'n', 'a', 'r'], ['a', '-', 'f', 'a', 'v', 'o', 'r', '.', 'G', 'E', 'N'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "biðja"), ("voice", "active"), ("cases", "nom acc gen")] }

def zmt1985_37c : Datum :=
  { id := "zmt1985_37c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(37c)"⟩
    language := "icel1247"
    primaryText := "Ég sagði þér söguna."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['s', 'a', 'g', 'ð', 'i'], ['t', 'o', 'l', 'd'], [⟨['s', 'a', 'g', 'ð', 'i'], ['t', 'o', 'l', 'd'], none⟩]⟩, ⟨['þ', 'é', 'r'], ['y', 'o', 'u', '.', 'D', 'A', 'T'], [⟨['þ', 'é', 'r'], ['y', 'o', 'u', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['s', 'ö', 'g', 'u', 'n', 'a'], ['a', '-', 's', 't', 'o', 'r', 'y', '.', 'A', 'C', 'C'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "segja"), ("voice", "active"), ("cases", "nom dat acc")] }

def zmt1985_37d : Datum :=
  { id := "zmt1985_37d"
    source := ⟨"zaenen-maling-thrainsson-1985", "(37d)"⟩
    language := "icel1247"
    primaryText := "Ólafur lofaði Maríu þessum hring."
    glossedWords := [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['l', 'o', 'f', 'a', 'ð', 'i'], ['p', 'r', 'o', 'm', 'i', 's', 'e', 'd'], [⟨['l', 'o', 'f', 'a', 'ð', 'i'], ['p', 'r', 'o', 'm', 'i', 's', 'e', 'd'], none⟩]⟩, ⟨['M', 'a', 'r', 'í', 'u'], ['M', 'a', 'r', 'y', '.', 'D', 'A', 'T'], [⟨['M', 'a', 'r', 'í', 'u'], ['M', 'a', 'r', 'y', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['þ', 'e', 's', 's', 'u', 'm'], ['t', 'h', 'i', 's', '.', 'D', 'A', 'T'], [⟨['þ', 'e', 's', 's', 'u', 'm'], ['t', 'h', 'i', 's', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['h', 'r', 'i', 'n', 'g'], ['r', 'i', 'n', 'g', '.', 'D', 'A', 'T'], [⟨['h', 'r', 'i', 'n', 'g'], ['r', 'i', 'n', 'g', '.', 'D', 'A', 'T'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "lofa"), ("voice", "active"), ("cases", "nom dat dat")] }

def zmt1985_37e : Datum :=
  { id := "zmt1985_37e"
    source := ⟨"zaenen-maling-thrainsson-1985", "(37e)"⟩
    language := "icel1247"
    primaryText := "María óskaði Ólafi alls góðs."
    glossedWords := [⟨['M', 'a', 'r', 'í', 'a'], ['M', 'a', 'r', 'y'], [⟨['M', 'a', 'r', 'í', 'a'], ['M', 'a', 'r', 'y'], none⟩]⟩, ⟨['ó', 's', 'k', 'a', 'ð', 'i'], ['w', 'i', 's', 'h', 'e', 'd'], [⟨['ó', 's', 'k', 'a', 'ð', 'i'], ['w', 'i', 's', 'h', 'e', 'd'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f', 'i'], ['O', 'l', 'a', 'f', '.', 'D', 'A', 'T'], [⟨['Ó', 'l', 'a', 'f', 'i'], ['O', 'l', 'a', 'f', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['a', 'l', 'l', 's'], ['e', 'v', 'e', 'r', 'y', 't', 'h', 'i', 'n', 'g', '.', 'G', 'E', 'N'], [⟨['a', 'l', 'l', 's'], ['e', 'v', 'e', 'r', 'y', 't', 'h', 'i', 'n', 'g', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['g', 'ó', 'ð', 's'], ['g', 'o', 'o', 'd', '.', 'G', 'E', 'N'], [⟨['g', 'ó', 'ð', 's'], ['g', 'o', 'o', 'd', '.', 'G', 'E', 'N'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "óska"), ("voice", "active"), ("cases", "nom dat gen")] }

def zmt1985_42a : Datum :=
  { id := "zmt1985_42a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(42a)"⟩
    language := "icel1247"
    primaryText := "Ég skilaði henni peningunum."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['s', 'k', 'i', 'l', 'a', 'ð', 'i'], ['r', 'e', 't', 'u', 'r', 'n', 'e', 'd'], [⟨['s', 'k', 'i', 'l', 'a', 'ð', 'i'], ['r', 'e', 't', 'u', 'r', 'n', 'e', 'd'], none⟩]⟩, ⟨['h', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], [⟨['h', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['p', 'e', 'n', 'i', 'n', 'g', 'u', 'n', 'u', 'm'], ['t', 'h', 'e', '-', 'm', 'o', 'n', 'e', 'y', '.', 'D', 'A', 'T'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "skila"), ("voice", "active"), ("cases", "nom dat dat")] }

def zmt1985_42b : Datum :=
  { id := "zmt1985_42b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(42b)"⟩
    language := "icel1247"
    primaryText := "Henni var skilað peningunum."
    glossedWords := [⟨['H', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], [⟨['H', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['v', 'a', 'r'], ['w', 'a', 's'], [⟨['v', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩, ⟨['s', 'k', 'i', 'l', 'a', 'ð'], ['r', 'e', 't', 'u', 'r', 'n', 'e', 'd'], [⟨['s', 'k', 'i', 'l', 'a', 'ð'], ['r', 'e', 't', 'u', 'r', 'n', 'e', 'd'], none⟩]⟩, ⟨['p', 'e', 'n', 'i', 'n', 'g', 'u', 'n', 'u', 'm'], ['t', 'h', 'e', '-', 'm', 'o', 'n', 'e', 'y', '.', 'D', 'A', 'T'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "skila"), ("voice", "passive"), ("cases", "dat dat"), ("test", "passive"), ("tested", "goal")] }

def zmt1985_42c : Datum :=
  { id := "zmt1985_42c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(42c)"⟩
    language := "icel1247"
    primaryText := "Peningunum var skilað henni."
    judgment := .ungrammatical
    paperFeatures := [("verb", "skila"), ("voice", "passive"), ("test", "passive"), ("tested", "theme")] }

def zmt1985_44a : Datum :=
  { id := "zmt1985_44a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(44a)"⟩
    language := "icel1247"
    primaryText := "Konunginum voru gefnar ambáttir."
    glossedWords := [⟨['K', 'o', 'n', 'u', 'n', 'g', 'i', 'n', 'u', 'm'], ['t', 'h', 'e', '-', 'k', 'i', 'n', 'g', '.', 'D', 'A', 'T'], []⟩, ⟨['v', 'o', 'r', 'u'], ['w', 'e', 'r', 'e'], [⟨['v', 'o', 'r', 'u'], ['w', 'e', 'r', 'e'], none⟩]⟩, ⟨['g', 'e', 'f', 'n', 'a', 'r'], ['g', 'i', 'v', 'e', 'n', '.', 'F', '.', 'P', 'L'], [⟨['g', 'e', 'f', 'n', 'a', 'r'], ['g', 'i', 'v', 'e', 'n', '.', 'F', '.', 'P', 'L'], none⟩]⟩, ⟨['a', 'm', 'b', 'á', 't', 't', 'i', 'r'], ['m', 'a', 'i', 'd', 's', 'e', 'r', 'v', 'a', 'n', 't', 's', '.', 'N', 'O', 'M', '.', 'F', '.', 'P', 'L'], [⟨['a', 'm', 'b', 'á', 't', 't', 'i', 'r'], ['m', 'a', 'i', 'd', 's', 'e', 'r', 'v', 'a', 'n', 't', 's', '.', 'N', 'O', 'M', '.', 'F', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "gefa"), ("voice", "passive"), ("cases", "dat nom"), ("test", "passive"), ("tested", "goal")] }

def zmt1985_44b : Datum :=
  { id := "zmt1985_44b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(44b)"⟩
    language := "icel1247"
    primaryText := "Ambáttin var gefin konunginum."
    glossedWords := [⟨['A', 'm', 'b', 'á', 't', 't', 'i', 'n'], ['t', 'h', 'e', '-', 'm', 'a', 'i', 'd', 's', 'e', 'r', 'v', 'a', 'n', 't', '.', 'N', 'O', 'M', '.', 'S', 'G'], []⟩, ⟨['v', 'a', 'r'], ['w', 'a', 's'], [⟨['v', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩, ⟨['g', 'e', 'f', 'i', 'n'], ['g', 'i', 'v', 'e', 'n', '.', 'F', '.', 'S', 'G'], [⟨['g', 'e', 'f', 'i', 'n'], ['g', 'i', 'v', 'e', 'n', '.', 'F', '.', 'S', 'G'], none⟩]⟩, ⟨['k', 'o', 'n', 'u', 'n', 'g', 'i', 'n', 'u', 'm'], ['t', 'h', 'e', '-', 'k', 'i', 'n', 'g', '.', 'D', 'A', 'T'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "gefa"), ("voice", "passive"), ("cases", "nom dat"), ("test", "passive"), ("tested", "theme")] }

def zmt1985_64a : Datum :=
  { id := "zmt1985_64a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(64a)"⟩
    language := "icel1247"
    primaryText := "Sjórinn svipti hana manni sínum."
    glossedWords := [⟨['S', 'j', 'ó', 'r', 'i', 'n', 'n'], ['t', 'h', 'e', '-', 's', 'e', 'a'], []⟩, ⟨['s', 'v', 'i', 'p', 't', 'i'], ['d', 'e', 'p', 'r', 'i', 'v', 'e', 'd'], [⟨['s', 'v', 'i', 'p', 't', 'i'], ['d', 'e', 'p', 'r', 'i', 'v', 'e', 'd'], none⟩]⟩, ⟨['h', 'a', 'n', 'a'], ['h', 'e', 'r', '.', 'A', 'C', 'C'], [⟨['h', 'a', 'n', 'a'], ['h', 'e', 'r', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['m', 'a', 'n', 'n', 'i'], ['h', 'u', 's', 'b', 'a', 'n', 'd', '.', 'D', 'A', 'T'], [⟨['m', 'a', 'n', 'n', 'i'], ['h', 'u', 's', 'b', 'a', 'n', 'd', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['s', 'í', 'n', 'u', 'm'], ['h', 'e', 'r', '.', 'R', 'E', 'F', 'L'], [⟨['s', 'í', 'n', 'u', 'm'], ['h', 'e', 'r', '.', 'R', 'E', 'F', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "svipta"), ("voice", "active"), ("cases", "nom acc dat")] }

def zmt1985_66b : Datum :=
  { id := "zmt1985_66b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(66b)"⟩
    language := "icel1247"
    primaryText := "Þú hefur óskað þess."
    judgment := .acceptable
    paperFeatures := [("verb", "óska (transitive)"), ("voice", "active"), ("cases", "nom gen")] }

def zmt1985_66c : Datum :=
  { id := "zmt1985_66c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(66c)"⟩
    language := "icel1247"
    primaryText := "Þú hefur óskað henni."
    judgment := .ungrammatical
    paperFeatures := [("verb", "óska"), ("voice", "active")] }

def zmt1985_14b : Datum :=
  { id := "zmt1985_14b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(14b)"⟩
    language := "icel1247"
    primaryText := "Ég taldi Guðrúnu í barnaskap mínum sakna Haraldar."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['t', 'a', 'l', 'd', 'i'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd'], [⟨['t', 'a', 'l', 'd', 'i'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd'], none⟩]⟩, ⟨['G', 'u', 'ð', 'r', 'ú', 'n', 'u'], ['G', 'u', 'd', 'r', 'u', 'n', '.', 'A', 'C', 'C'], [⟨['G', 'u', 'ð', 'r', 'ú', 'n', 'u'], ['G', 'u', 'd', 'r', 'u', 'n', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['í'], ['i', 'n'], [⟨['í'], ['i', 'n'], none⟩]⟩, ⟨['b', 'a', 'r', 'n', 'a', 's', 'k', 'a', 'p'], ['f', 'o', 'o', 'l', 'i', 's', 'h', 'n', 'e', 's', 's'], [⟨['b', 'a', 'r', 'n', 'a', 's', 'k', 'a', 'p'], ['f', 'o', 'o', 'l', 'i', 's', 'h', 'n', 'e', 's', 's'], none⟩]⟩, ⟨['m', 'í', 'n', 'u', 'm'], ['m', 'y'], [⟨['m', 'í', 'n', 'u', 'm'], ['m', 'y'], none⟩]⟩, ⟨['s', 'a', 'k', 'n', 'a'], ['t', 'o', '-', 'm', 'i', 's', 's'], []⟩, ⟨['H', 'a', 'r', 'a', 'l', 'd', 'a', 'r'], ['H', 'a', 'r', 'o', 'l', 'd', '.', 'G', 'E', 'N'], [⟨['H', 'a', 'r', 'a', 'l', 'd', 'a', 'r'], ['H', 'a', 'r', 'o', 'l', 'd', '.', 'G', 'E', 'N'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "sakna"), ("voice", "active"), ("test", "raising"), ("tested", "experiencer")] }

def zmt1985_14d : Datum :=
  { id := "zmt1985_14d"
    source := ⟨"zaenen-maling-thrainsson-1985", "(14d)"⟩
    language := "icel1247"
    primaryText := "Ég taldi Haraldar sakna Guðrún."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['t', 'a', 'l', 'd', 'i'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd'], [⟨['t', 'a', 'l', 'd', 'i'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 'd'], none⟩]⟩, ⟨['H', 'a', 'r', 'a', 'l', 'd', 'a', 'r'], ['H', 'a', 'r', 'o', 'l', 'd', '.', 'G', 'E', 'N'], [⟨['H', 'a', 'r', 'a', 'l', 'd', 'a', 'r'], ['H', 'a', 'r', 'o', 'l', 'd', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['s', 'a', 'k', 'n', 'a'], ['t', 'o', '-', 'm', 'i', 's', 's'], []⟩, ⟨['G', 'u', 'ð', 'r', 'ú', 'n'], ['G', 'u', 'd', 'r', 'u', 'n', '.', 'N', 'O', 'M'], [⟨['G', 'u', 'ð', 'r', 'ú', 'n'], ['G', 'u', 'd', 'r', 'u', 'n', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "sakna"), ("voice", "active"), ("test", "raising"), ("tested", "theme")] }

def zmt1985_16 : Datum :=
  { id := "zmt1985_16"
    source := ⟨"zaenen-maling-thrainsson-1985", "(16)"⟩
    language := "icel1247"
    primaryText := "Ég tel henni hafa alltaf þótt Ólafur leiðinlegur."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['t', 'e', 'l'], ['b', 'e', 'l', 'i', 'e', 'v', 'e'], [⟨['t', 'e', 'l'], ['b', 'e', 'l', 'i', 'e', 'v', 'e'], none⟩]⟩, ⟨['h', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], [⟨['h', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['h', 'a', 'f', 'a'], ['t', 'o', '-', 'h', 'a', 'v', 'e'], []⟩, ⟨['a', 'l', 'l', 't', 'a', 'f'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'a', 'f'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g', '.', 'N', 'O', 'M'], [⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "þykja"), ("voice", "active"), ("test", "raising"), ("tested", "experiencer")] }

def zmt1985_18a : Datum :=
  { id := "zmt1985_18a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(18a)"⟩
    language := "icel1247"
    primaryText := "Henni þykir bróðir sinn leiðinlegur."
    glossedWords := [⟨['H', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], [⟨['H', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['þ', 'y', 'k', 'i', 'r'], ['t', 'h', 'i', 'n', 'k', 's'], [⟨['þ', 'y', 'k', 'i', 'r'], ['t', 'h', 'i', 'n', 'k', 's'], none⟩]⟩, ⟨['b', 'r', 'ó', 'ð', 'i', 'r'], ['b', 'r', 'o', 't', 'h', 'e', 'r', '.', 'N', 'O', 'M'], [⟨['b', 'r', 'ó', 'ð', 'i', 'r'], ['b', 'r', 'o', 't', 'h', 'e', 'r', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'i', 'n', 'n'], ['h', 'e', 'r', '.', 'R', 'E', 'F', 'L'], [⟨['s', 'i', 'n', 'n'], ['h', 'e', 'r', '.', 'R', 'E', 'F', 'L'], none⟩]⟩, ⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], [⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "þykja"), ("voice", "active"), ("test", "reflexivization"), ("tested", "experiencer")] }

def zmt1985_21a : Datum :=
  { id := "zmt1985_21a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(21a)"⟩
    language := "icel1247"
    primaryText := "Hefur henni alltaf þótt Ólafur leiðinlegur?"
    glossedWords := [⟨['H', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], [⟨['H', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], [⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['a', 'l', 'l', 't', 'a', 'f'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'a', 'f'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g', '.', 'N', 'O', 'M'], [⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "þykja"), ("voice", "active"), ("test", "inversion"), ("tested", "experiencer")] }

def zmt1985_21c : Datum :=
  { id := "zmt1985_21c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(21c)"⟩
    language := "icel1247"
    primaryText := "Hefur Ólafur henni alltaf þótt leiðinlegur?"
    glossedWords := [⟨['H', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], [⟨['H', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], [⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['a', 'l', 'l', 't', 'a', 'f'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'a', 'f'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], [⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "þykja"), ("voice", "active"), ("test", "inversion"), ("tested", "theme")] }

def zmt1985_23b : Datum :=
  { id := "zmt1985_23b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(23b)"⟩
    language := "icel1247"
    primaryText := "Hvenær telur Jón að henni hafi þótt Ólafur leiðinlegur?"
    glossedWords := [⟨['H', 'v', 'e', 'n', 'æ', 'r'], ['w', 'h', 'e', 'n'], [⟨['H', 'v', 'e', 'n', 'æ', 'r'], ['w', 'h', 'e', 'n'], none⟩]⟩, ⟨['t', 'e', 'l', 'u', 'r'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 's'], [⟨['t', 'e', 'l', 'u', 'r'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 's'], none⟩]⟩, ⟨['J', 'ó', 'n'], ['J', 'o', 'n', '.', 'N', 'O', 'M'], [⟨['J', 'ó', 'n'], ['J', 'o', 'n', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['a', 'ð'], ['t', 'h', 'a', 't'], [⟨['a', 'ð'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], [⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['h', 'a', 'f', 'i'], ['h', 'a', 's'], [⟨['h', 'a', 'f', 'i'], ['h', 'a', 's'], none⟩]⟩, ⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f'], [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f'], none⟩]⟩, ⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], [⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "þykja"), ("voice", "active"), ("test", "extraction"), ("tested", "experiencer")] }

def zmt1985_23d : Datum :=
  { id := "zmt1985_23d"
    source := ⟨"zaenen-maling-thrainsson-1985", "(23d)"⟩
    language := "icel1247"
    primaryText := "Hvenær telur Jón að Ólafur hafi henni þótt leiðinlegur?"
    glossedWords := [⟨['H', 'v', 'e', 'n', 'æ', 'r'], ['w', 'h', 'e', 'n'], [⟨['H', 'v', 'e', 'n', 'æ', 'r'], ['w', 'h', 'e', 'n'], none⟩]⟩, ⟨['t', 'e', 'l', 'u', 'r'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 's'], [⟨['t', 'e', 'l', 'u', 'r'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 's'], none⟩]⟩, ⟨['J', 'ó', 'n'], ['J', 'o', 'n', '.', 'N', 'O', 'M'], [⟨['J', 'ó', 'n'], ['J', 'o', 'n', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['a', 'ð'], ['t', 'h', 'a', 't'], [⟨['a', 'ð'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['h', 'a', 'f', 'i'], ['h', 'a', 's'], [⟨['h', 'a', 'f', 'i'], ['h', 'a', 's'], none⟩]⟩, ⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], [⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], [⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "þykja"), ("voice", "active"), ("test", "extraction"), ("tested", "theme")] }

def zmt1985_25a : Datum :=
  { id := "zmt1985_25a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(25a)"⟩
    language := "icel1247"
    primaryText := "Það hefur einhverjum þótt Ólafur leiðinlegur."
    glossedWords := [⟨['Þ', 'a', 'ð'], ['t', 'h', 'e', 'r', 'e'], [⟨['Þ', 'a', 'ð'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], [⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['e', 'i', 'n', 'h', 'v', 'e', 'r', 'j', 'u', 'm'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'D', 'A', 'T'], [⟨['e', 'i', 'n', 'h', 'v', 'e', 'r', 'j', 'u', 'm'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g', '.', 'N', 'O', 'M'], [⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "þykja"), ("voice", "active"), ("test", "postposing"), ("tested", "experiencer")] }

def zmt1985_25c : Datum :=
  { id := "zmt1985_25c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(25c)"⟩
    language := "icel1247"
    primaryText := "Það hefur Ólafur einhverjum þótt leiðinlegur."
    glossedWords := [⟨['Þ', 'a', 'ð'], ['t', 'h', 'e', 'r', 'e'], [⟨['Þ', 'a', 'ð'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], [⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], [⟨['Ó', 'l', 'a', 'f', 'u', 'r'], ['O', 'l', 'a', 'f', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['e', 'i', 'n', 'h', 'v', 'e', 'r', 'j', 'u', 'm'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'D', 'A', 'T'], [⟨['e', 'i', 'n', 'h', 'v', 'e', 'r', 'j', 'u', 'm'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['þ', 'ó', 't', 't'], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], [⟨['l', 'e', 'i', 'ð', 'i', 'n', 'l', 'e', 'g', 'u', 'r'], ['b', 'o', 'r', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "þykja"), ("voice", "active"), ("test", "postposing"), ("tested", "theme")] }

def zmt1985_27a : Datum :=
  { id := "zmt1985_27a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(27a)"⟩
    language := "icel1247"
    primaryText := "Hann segist vera duglegur, en finnst verkefnið of þungt."
    glossedWords := [⟨['H', 'a', 'n', 'n'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['H', 'a', 'n', 'n'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'e', 'g', 'i', 's', 't'], ['s', 'a', 'y', 's', '-', 's', 'e', 'l', 'f'], []⟩, ⟨['v', 'e', 'r', 'a'], ['t', 'o', '-', 'b', 'e'], []⟩, ⟨['d', 'u', 'g', 'l', 'e', 'g', 'u', 'r', ','], ['d', 'i', 'l', 'i', 'g', 'e', 'n', 't'], [⟨['d', 'u', 'g', 'l', 'e', 'g', 'u', 'r'], ['d', 'i', 'l', 'i', 'g', 'e', 'n', 't'], none⟩]⟩, ⟨['e', 'n'], ['b', 'u', 't'], [⟨['e', 'n'], ['b', 'u', 't'], none⟩]⟩, ⟨['f', 'i', 'n', 'n', 's', 't'], ['f', 'i', 'n', 'd', 's'], [⟨['f', 'i', 'n', 'n', 's', 't'], ['f', 'i', 'n', 'd', 's'], none⟩]⟩, ⟨['v', 'e', 'r', 'k', 'e', 'f', 'n', 'i', 'ð'], ['t', 'h', 'e', '-', 'h', 'o', 'm', 'e', 'w', 'o', 'r', 'k'], []⟩, ⟨['o', 'f'], ['t', 'o', 'o'], [⟨['o', 'f'], ['t', 'o', 'o'], none⟩]⟩, ⟨['þ', 'u', 'n', 'g', 't'], ['h', 'a', 'r', 'd'], [⟨['þ', 'u', 'n', 'g', 't'], ['h', 'a', 'r', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "finnast"), ("voice", "active"), ("test", "ellipsis"), ("tested", "experiencer")] }

def zmt1985_27b : Datum :=
  { id := "zmt1985_27b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(27b)"⟩
    language := "icel1247"
    primaryText := "Hann segist vera duglegur, en mér finnst latur."
    glossedWords := [⟨['H', 'a', 'n', 'n'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['H', 'a', 'n', 'n'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'e', 'g', 'i', 's', 't'], ['s', 'a', 'y', 's', '-', 's', 'e', 'l', 'f'], []⟩, ⟨['v', 'e', 'r', 'a'], ['t', 'o', '-', 'b', 'e'], []⟩, ⟨['d', 'u', 'g', 'l', 'e', 'g', 'u', 'r', ','], ['d', 'i', 'l', 'i', 'g', 'e', 'n', 't'], [⟨['d', 'u', 'g', 'l', 'e', 'g', 'u', 'r'], ['d', 'i', 'l', 'i', 'g', 'e', 'n', 't'], none⟩]⟩, ⟨['e', 'n'], ['b', 'u', 't'], [⟨['e', 'n'], ['b', 'u', 't'], none⟩]⟩, ⟨['m', 'é', 'r'], ['I', '.', 'D', 'A', 'T'], [⟨['m', 'é', 'r'], ['I', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['f', 'i', 'n', 'n', 's', 't'], ['f', 'i', 'n', 'd'], [⟨['f', 'i', 'n', 'n', 's', 't'], ['f', 'i', 'n', 'd'], none⟩]⟩, ⟨['l', 'a', 't', 'u', 'r'], ['l', 'a', 'z', 'y'], [⟨['l', 'a', 't', 'u', 'r'], ['l', 'a', 'z', 'y'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "finnast"), ("voice", "active"), ("test", "ellipsis"), ("tested", "theme")] }

def zmt1985_29b : Datum :=
  { id := "zmt1985_29b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(29b)"⟩
    language := "icel1247"
    primaryText := "Ég vonast til að vanta ekki peninga."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['v', 'o', 'n', 'a', 's', 't'], ['h', 'o', 'p', 'e'], [⟨['v', 'o', 'n', 'a', 's', 't'], ['h', 'o', 'p', 'e'], none⟩]⟩, ⟨['t', 'i', 'l'], ['f', 'o', 'r'], [⟨['t', 'i', 'l'], ['f', 'o', 'r'], none⟩]⟩, ⟨['a', 'ð'], ['t', 'o'], [⟨['a', 'ð'], ['t', 'o'], none⟩]⟩, ⟨['v', 'a', 'n', 't', 'a'], ['l', 'a', 'c', 'k'], [⟨['v', 'a', 'n', 't', 'a'], ['l', 'a', 'c', 'k'], none⟩]⟩, ⟨['e', 'k', 'k', 'i'], ['n', 'o', 't'], [⟨['e', 'k', 'k', 'i'], ['n', 'o', 't'], none⟩]⟩, ⟨['p', 'e', 'n', 'i', 'n', 'g', 'a'], ['m', 'o', 'n', 'e', 'y', '.', 'A', 'C', 'C'], [⟨['p', 'e', 'n', 'i', 'n', 'g', 'a'], ['m', 'o', 'n', 'e', 'y', '.', 'A', 'C', 'C'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "vanta"), ("voice", "active"), ("test", "control"), ("tested", "experiencer")] }

def zmt1985_30 : Datum :=
  { id := "zmt1985_30"
    source := ⟨"zaenen-maling-thrainsson-1985", "(30)"⟩
    language := "icel1247"
    primaryText := "Ég tel þeim hafa verið hjálpað í prófinu."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['t', 'e', 'l'], ['b', 'e', 'l', 'i', 'e', 'v', 'e'], [⟨['t', 'e', 'l'], ['b', 'e', 'l', 'i', 'e', 'v', 'e'], none⟩]⟩, ⟨['þ', 'e', 'i', 'm'], ['t', 'h', 'e', 'm', '.', 'D', 'A', 'T'], [⟨['þ', 'e', 'i', 'm'], ['t', 'h', 'e', 'm', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['h', 'a', 'f', 'a'], ['t', 'o', '-', 'h', 'a', 'v', 'e'], []⟩, ⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], [⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], none⟩]⟩, ⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩, ⟨['í'], ['i', 'n'], [⟨['í'], ['i', 'n'], none⟩]⟩, ⟨['p', 'r', 'ó', 'f', 'i', 'n', 'u'], ['t', 'h', 'e', '-', 'e', 'x', 'a', 'm'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "hjálpa"), ("voice", "passive"), ("test", "raising"), ("tested", "theme")] }

def zmt1985_31 : Datum :=
  { id := "zmt1985_31"
    source := ⟨"zaenen-maling-thrainsson-1985", "(31)"⟩
    language := "icel1247"
    primaryText := "Honum var oft hjálpað af foreldrum sínum."
    glossedWords := [⟨['H', 'o', 'n', 'u', 'm'], ['h', 'e', '.', 'D', 'A', 'T'], [⟨['H', 'o', 'n', 'u', 'm'], ['h', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['v', 'a', 'r'], ['w', 'a', 's'], [⟨['v', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩, ⟨['o', 'f', 't'], ['o', 'f', 't', 'e', 'n'], [⟨['o', 'f', 't'], ['o', 'f', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩, ⟨['a', 'f'], ['b', 'y'], [⟨['a', 'f'], ['b', 'y'], none⟩]⟩, ⟨['f', 'o', 'r', 'e', 'l', 'd', 'r', 'u', 'm'], ['p', 'a', 'r', 'e', 'n', 't', 's'], [⟨['f', 'o', 'r', 'e', 'l', 'd', 'r', 'u', 'm'], ['p', 'a', 'r', 'e', 'n', 't', 's'], none⟩]⟩, ⟨['s', 'í', 'n', 'u', 'm'], ['h', 'i', 's', '.', 'R', 'E', 'F', 'L'], [⟨['s', 'í', 'n', 'u', 'm'], ['h', 'i', 's', '.', 'R', 'E', 'F', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "hjálpa"), ("voice", "passive"), ("test", "reflexivization"), ("tested", "theme")] }

def zmt1985_32a : Datum :=
  { id := "zmt1985_32a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(32a)"⟩
    language := "icel1247"
    primaryText := "Var honum aldrei hjálpað af foreldrum sínum?"
    glossedWords := [⟨['V', 'a', 'r'], ['w', 'a', 's'], [⟨['V', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩, ⟨['h', 'o', 'n', 'u', 'm'], ['h', 'e', '.', 'D', 'A', 'T'], [⟨['h', 'o', 'n', 'u', 'm'], ['h', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['a', 'l', 'd', 'r', 'e', 'i'], ['n', 'e', 'v', 'e', 'r'], [⟨['a', 'l', 'd', 'r', 'e', 'i'], ['n', 'e', 'v', 'e', 'r'], none⟩]⟩, ⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩, ⟨['a', 'f'], ['b', 'y'], [⟨['a', 'f'], ['b', 'y'], none⟩]⟩, ⟨['f', 'o', 'r', 'e', 'l', 'd', 'r', 'u', 'm'], ['p', 'a', 'r', 'e', 'n', 't', 's'], [⟨['f', 'o', 'r', 'e', 'l', 'd', 'r', 'u', 'm'], ['p', 'a', 'r', 'e', 'n', 't', 's'], none⟩]⟩, ⟨['s', 'í', 'n', 'u', 'm'], ['h', 'i', 's'], [⟨['s', 'í', 'n', 'u', 'm'], ['h', 'i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "hjálpa"), ("voice", "passive"), ("test", "inversion"), ("tested", "theme")] }

def zmt1985_33b : Datum :=
  { id := "zmt1985_33b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(33b)"⟩
    language := "icel1247"
    primaryText := "Hvenær telur hann að henni hafi verið hjálpað?"
    glossedWords := [⟨['H', 'v', 'e', 'n', 'æ', 'r'], ['w', 'h', 'e', 'n'], [⟨['H', 'v', 'e', 'n', 'æ', 'r'], ['w', 'h', 'e', 'n'], none⟩]⟩, ⟨['t', 'e', 'l', 'u', 'r'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 's'], [⟨['t', 'e', 'l', 'u', 'r'], ['b', 'e', 'l', 'i', 'e', 'v', 'e', 's'], none⟩]⟩, ⟨['h', 'a', 'n', 'n'], ['h', 'e'], [⟨['h', 'a', 'n', 'n'], ['h', 'e'], none⟩]⟩, ⟨['a', 'ð'], ['t', 'h', 'a', 't'], [⟨['a', 'ð'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], [⟨['h', 'e', 'n', 'n', 'i'], ['s', 'h', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['h', 'a', 'f', 'i'], ['h', 'a', 's'], [⟨['h', 'a', 'f', 'i'], ['h', 'a', 's'], none⟩]⟩, ⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], [⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], none⟩]⟩, ⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "hjálpa"), ("voice", "passive"), ("test", "extraction"), ("tested", "theme")] }

def zmt1985_34 : Datum :=
  { id := "zmt1985_34"
    source := ⟨"zaenen-maling-thrainsson-1985", "(34)"⟩
    language := "icel1247"
    primaryText := "Það hefur mörgum stúdentum verið hjálpað í prófinu."
    glossedWords := [⟨['Þ', 'a', 'ð'], ['t', 'h', 'e', 'r', 'e'], [⟨['Þ', 'a', 'ð'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], [⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['m', 'ö', 'r', 'g', 'u', 'm'], ['m', 'a', 'n', 'y', '.', 'D', 'A', 'T'], [⟨['m', 'ö', 'r', 'g', 'u', 'm'], ['m', 'a', 'n', 'y', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['s', 't', 'ú', 'd', 'e', 'n', 't', 'u', 'm'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's', '.', 'D', 'A', 'T'], [⟨['s', 't', 'ú', 'd', 'e', 'n', 't', 'u', 'm'], ['s', 't', 'u', 'd', 'e', 'n', 't', 's', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], [⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], none⟩]⟩, ⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩, ⟨['í'], ['o', 'n'], [⟨['í'], ['o', 'n'], none⟩]⟩, ⟨['p', 'r', 'ó', 'f', 'i', 'n', 'u'], ['t', 'h', 'e', '-', 'e', 'x', 'a', 'm'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "hjálpa"), ("voice", "passive"), ("test", "postposing"), ("tested", "theme")] }

def zmt1985_35 : Datum :=
  { id := "zmt1985_35"
    source := ⟨"zaenen-maling-thrainsson-1985", "(35)"⟩
    language := "icel1247"
    primaryText := "Hann segist vera saklaus en hefur víst verið hjálpað í prófinu."
    glossedWords := [⟨['H', 'a', 'n', 'n'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['H', 'a', 'n', 'n'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'e', 'g', 'i', 's', 't'], ['s', 'a', 'y', 's', '-', 's', 'e', 'l', 'f'], []⟩, ⟨['v', 'e', 'r', 'a'], ['t', 'o', '-', 'b', 'e'], []⟩, ⟨['s', 'a', 'k', 'l', 'a', 'u', 's'], ['i', 'n', 'n', 'o', 'c', 'e', 'n', 't'], [⟨['s', 'a', 'k', 'l', 'a', 'u', 's'], ['i', 'n', 'n', 'o', 'c', 'e', 'n', 't'], none⟩]⟩, ⟨['e', 'n'], ['b', 'u', 't'], [⟨['e', 'n'], ['b', 'u', 't'], none⟩]⟩, ⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], [⟨['h', 'e', 'f', 'u', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['v', 'í', 's', 't'], ['a', 'p', 'p', 'a', 'r', 'e', 'n', 't', 'l', 'y'], [⟨['v', 'í', 's', 't'], ['a', 'p', 'p', 'a', 'r', 'e', 'n', 't', 'l', 'y'], none⟩]⟩, ⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], [⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], none⟩]⟩, ⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩, ⟨['í'], ['o', 'n'], [⟨['í'], ['o', 'n'], none⟩]⟩, ⟨['p', 'r', 'ó', 'f', 'i', 'n', 'u'], ['t', 'h', 'e', '-', 'e', 'x', 'a', 'm'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "hjálpa"), ("voice", "passive"), ("test", "ellipsis"), ("tested", "theme")] }

def zmt1985_36a : Datum :=
  { id := "zmt1985_36a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(36a)"⟩
    language := "icel1247"
    primaryText := "Ég vonast til að verða hjálpað."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['v', 'o', 'n', 'a', 's', 't'], ['h', 'o', 'p', 'e'], [⟨['v', 'o', 'n', 'a', 's', 't'], ['h', 'o', 'p', 'e'], none⟩]⟩, ⟨['t', 'i', 'l'], ['f', 'o', 'r'], [⟨['t', 'i', 'l'], ['f', 'o', 'r'], none⟩]⟩, ⟨['a', 'ð'], ['t', 'o'], [⟨['a', 'ð'], ['t', 'o'], none⟩]⟩, ⟨['v', 'e', 'r', 'ð', 'a'], ['b', 'e'], [⟨['v', 'e', 'r', 'ð', 'a'], ['b', 'e'], none⟩]⟩, ⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['h', 'j', 'á', 'l', 'p', 'a', 'ð'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "hjálpa"), ("voice", "passive"), ("test", "control"), ("tested", "theme")] }

def zmt1985_45a : Datum :=
  { id := "zmt1985_45a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(45a)"⟩
    language := "icel1247"
    primaryText := "Ég tel konunginum hafa verið gefnar ambáttir."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['t', 'e', 'l'], ['b', 'e', 'l', 'i', 'e', 'v', 'e'], [⟨['t', 'e', 'l'], ['b', 'e', 'l', 'i', 'e', 'v', 'e'], none⟩]⟩, ⟨['k', 'o', 'n', 'u', 'n', 'g', 'i', 'n', 'u', 'm'], ['t', 'h', 'e', '-', 'k', 'i', 'n', 'g', '.', 'D', 'A', 'T'], []⟩, ⟨['h', 'a', 'f', 'a'], ['h', 'a', 'v', 'e'], [⟨['h', 'a', 'f', 'a'], ['h', 'a', 'v', 'e'], none⟩]⟩, ⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], [⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], none⟩]⟩, ⟨['g', 'e', 'f', 'n', 'a', 'r'], ['g', 'i', 'v', 'e', 'n', '.', 'F', '.', 'P', 'L'], [⟨['g', 'e', 'f', 'n', 'a', 'r'], ['g', 'i', 'v', 'e', 'n', '.', 'F', '.', 'P', 'L'], none⟩]⟩, ⟨['a', 'm', 'b', 'á', 't', 't', 'i', 'r'], ['s', 'l', 'a', 'v', 'e', 's', '.', 'N', 'O', 'M'], [⟨['a', 'm', 'b', 'á', 't', 't', 'i', 'r'], ['s', 'l', 'a', 'v', 'e', 's', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "gefa"), ("voice", "passive"), ("test", "raising"), ("tested", "goal")] }

def zmt1985_45b : Datum :=
  { id := "zmt1985_45b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(45b)"⟩
    language := "icel1247"
    primaryText := "Ég tel ambáttina hafa verið gefna konunginum."
    glossedWords := [⟨['É', 'g'], ['I'], [⟨['É', 'g'], ['I'], none⟩]⟩, ⟨['t', 'e', 'l'], ['b', 'e', 'l', 'i', 'e', 'v', 'e'], [⟨['t', 'e', 'l'], ['b', 'e', 'l', 'i', 'e', 'v', 'e'], none⟩]⟩, ⟨['a', 'm', 'b', 'á', 't', 't', 'i', 'n', 'a'], ['t', 'h', 'e', '-', 's', 'l', 'a', 'v', 'e', '.', 'A', 'C', 'C'], []⟩, ⟨['h', 'a', 'f', 'a'], ['h', 'a', 'v', 'e'], [⟨['h', 'a', 'f', 'a'], ['h', 'a', 'v', 'e'], none⟩]⟩, ⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], [⟨['v', 'e', 'r', 'i', 'ð'], ['b', 'e', 'e', 'n'], none⟩]⟩, ⟨['g', 'e', 'f', 'n', 'a'], ['g', 'i', 'v', 'e', 'n', '.', 'A', 'C', 'C'], [⟨['g', 'e', 'f', 'n', 'a'], ['g', 'i', 'v', 'e', 'n', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['k', 'o', 'n', 'u', 'n', 'g', 'i', 'n', 'u', 'm'], ['t', 'h', 'e', '-', 'k', 'i', 'n', 'g', '.', 'D', 'A', 'T'], []⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "gefa"), ("voice", "passive"), ("test", "raising"), ("tested", "theme")] }

def zmt1985_68a : Datum :=
  { id := "zmt1985_68a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(68a)"⟩
    language := "icel1247"
    primaryText := "Þess var óskað."
    glossedWords := [⟨['Þ', 'e', 's', 's'], ['t', 'h', 'i', 's', '.', 'G', 'E', 'N'], [⟨['Þ', 'e', 's', 's'], ['t', 'h', 'i', 's', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['v', 'a', 'r'], ['w', 'a', 's'], [⟨['v', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩, ⟨['ó', 's', 'k', 'a', 'ð'], ['w', 'i', 's', 'h', 'e', 'd'], [⟨['ó', 's', 'k', 'a', 'ð'], ['w', 'i', 's', 'h', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "óska (transitive)"), ("voice", "passive"), ("cases", "gen"), ("test", "passive"), ("tested", "theme")] }

def zmt1985_68a_prime : Datum :=
  { id := "zmt1985_68a_prime"
    source := ⟨"zaenen-maling-thrainsson-1985", "(68a)"⟩
    language := "icel1247"
    primaryText := "Þess var óskað henni."
    glossedWords := [⟨['Þ', 'e', 's', 's'], ['t', 'h', 'i', 's', '.', 'G', 'E', 'N'], [⟨['Þ', 'e', 's', 's'], ['t', 'h', 'i', 's', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['v', 'a', 'r'], ['w', 'a', 's'], [⟨['v', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩, ⟨['ó', 's', 'k', 'a', 'ð'], ['w', 'i', 's', 'h', 'e', 'd'], [⟨['ó', 's', 'k', 'a', 'ð'], ['w', 'i', 's', 'h', 'e', 'd'], none⟩]⟩, ⟨['h', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], [⟨['h', 'e', 'n', 'n', 'i'], ['h', 'e', 'r', '.', 'D', 'A', 'T'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "óska"), ("voice", "passive"), ("test", "passive"), ("tested", "theme")] }

def zmt1985_68c : Datum :=
  { id := "zmt1985_68c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(68c)"⟩
    language := "icel1247"
    primaryText := "Henni var óskað þess."
    judgment := .acceptable
    paperFeatures := [("verb", "óska"), ("voice", "passive"), ("cases", "dat gen"), ("test", "passive"), ("tested", "goal")] }

def zmt1985_78 : Datum :=
  { id := "zmt1985_78"
    source := ⟨"zaenen-maling-thrainsson-1985", "(78)"⟩
    language := "stan1295"
    primaryText := "Ihm wurde geholfen."
    glossedWords := [⟨['I', 'h', 'm'], ['h', 'i', 'm', '.', 'D', 'A', 'T'], [⟨['I', 'h', 'm'], ['h', 'i', 'm', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['g', 'e', 'h', 'o', 'l', 'f', 'e', 'n'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['g', 'e', 'h', 'o', 'l', 'f', 'e', 'n'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "helfen"), ("voice", "passive"), ("cases", "dat")] }

def zmt1985_79b : Datum :=
  { id := "zmt1985_79b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(79b)"⟩
    language := "stan1295"
    primaryText := "Geholfen zu werden ist angenehm."
    glossedWords := [⟨['G', 'e', 'h', 'o', 'l', 'f', 'e', 'n'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['G', 'e', 'h', 'o', 'l', 'f', 'e', 'n'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩, ⟨['z', 'u'], ['t', 'o'], [⟨['z', 'u'], ['t', 'o'], none⟩]⟩, ⟨['w', 'e', 'r', 'd', 'e', 'n'], ['b', 'e'], [⟨['w', 'e', 'r', 'd', 'e', 'n'], ['b', 'e'], none⟩]⟩, ⟨['i', 's', 't'], ['i', 's'], [⟨['i', 's', 't'], ['i', 's'], none⟩]⟩, ⟨['a', 'n', 'g', 'e', 'n', 'e', 'h', 'm'], ['a', 'g', 'r', 'e', 'e', 'a', 'b', 'l', 'e'], [⟨['a', 'n', 'g', 'e', 'n', 'e', 'h', 'm'], ['a', 'g', 'r', 'e', 'e', 'a', 'b', 'l', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "helfen"), ("voice", "passive"), ("test", "control"), ("tested", "theme")] }

def zmt1985_79c : Datum :=
  { id := "zmt1985_79c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(79c)"⟩
    language := "stan1295"
    primaryText := "Aufgenommen zu werden ist angenehm."
    glossedWords := [⟨['A', 'u', 'f', 'g', 'e', 'n', 'o', 'm', 'm', 'e', 'n'], ['a', 'd', 'm', 'i', 't', 't', 'e', 'd'], [⟨['A', 'u', 'f', 'g', 'e', 'n', 'o', 'm', 'm', 'e', 'n'], ['a', 'd', 'm', 'i', 't', 't', 'e', 'd'], none⟩]⟩, ⟨['z', 'u'], ['t', 'o'], [⟨['z', 'u'], ['t', 'o'], none⟩]⟩, ⟨['w', 'e', 'r', 'd', 'e', 'n'], ['b', 'e'], [⟨['w', 'e', 'r', 'd', 'e', 'n'], ['b', 'e'], none⟩]⟩, ⟨['i', 's', 't'], ['i', 's'], [⟨['i', 's', 't'], ['i', 's'], none⟩]⟩, ⟨['a', 'n', 'g', 'e', 'n', 'e', 'h', 'm'], ['a', 'g', 'r', 'e', 'e', 'a', 'b', 'l', 'e'], [⟨['a', 'n', 'g', 'e', 'n', 'e', 'h', 'm'], ['a', 'g', 'r', 'e', 'e', 'a', 'b', 'l', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "aufnehmen"), ("voice", "passive"), ("test", "control"), ("tested", "theme")] }

def zmt1985_81a : Datum :=
  { id := "zmt1985_81a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(81a)"⟩
    language := "stan1295"
    primaryText := "Er hofft aufgenommen zu werden."
    glossedWords := [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['h', 'o', 'f', 'f', 't'], ['h', 'o', 'p', 'e', 's'], [⟨['h', 'o', 'f', 'f', 't'], ['h', 'o', 'p', 'e', 's'], none⟩]⟩, ⟨['a', 'u', 'f', 'g', 'e', 'n', 'o', 'm', 'm', 'e', 'n'], ['a', 'd', 'm', 'i', 't', 't', 'e', 'd'], [⟨['a', 'u', 'f', 'g', 'e', 'n', 'o', 'm', 'm', 'e', 'n'], ['a', 'd', 'm', 'i', 't', 't', 'e', 'd'], none⟩]⟩, ⟨['z', 'u'], ['t', 'o'], [⟨['z', 'u'], ['t', 'o'], none⟩]⟩, ⟨['w', 'e', 'r', 'd', 'e', 'n'], ['b', 'e'], [⟨['w', 'e', 'r', 'd', 'e', 'n'], ['b', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "aufnehmen"), ("voice", "passive"), ("test", "control"), ("tested", "theme")] }

def zmt1985_81b : Datum :=
  { id := "zmt1985_81b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(81b)"⟩
    language := "stan1295"
    primaryText := "Er hofft geholfen zu werden."
    glossedWords := [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['h', 'o', 'f', 'f', 't'], ['h', 'o', 'p', 'e', 's'], [⟨['h', 'o', 'f', 'f', 't'], ['h', 'o', 'p', 'e', 's'], none⟩]⟩, ⟨['g', 'e', 'h', 'o', 'l', 'f', 'e', 'n'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['g', 'e', 'h', 'o', 'l', 'f', 'e', 'n'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩, ⟨['z', 'u'], ['t', 'o'], [⟨['z', 'u'], ['t', 'o'], none⟩]⟩, ⟨['w', 'e', 'r', 'd', 'e', 'n'], ['b', 'e'], [⟨['w', 'e', 'r', 'd', 'e', 'n'], ['b', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "helfen"), ("voice", "passive"), ("test", "control"), ("tested", "theme")] }

def zmt1985_82b : Datum :=
  { id := "zmt1985_82b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(82b)"⟩
    language := "stan1295"
    primaryText := "Er kam und wurde verhaftet."
    glossedWords := [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['k', 'a', 'm'], ['c', 'a', 'm', 'e'], [⟨['k', 'a', 'm'], ['c', 'a', 'm', 'e'], none⟩]⟩, ⟨['u', 'n', 'd'], ['a', 'n', 'd'], [⟨['u', 'n', 'd'], ['a', 'n', 'd'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['v', 'e', 'r', 'h', 'a', 'f', 't', 'e', 't'], ['a', 'r', 'r', 'e', 's', 't', 'e', 'd'], [⟨['v', 'e', 'r', 'h', 'a', 'f', 't', 'e', 't'], ['a', 'r', 'r', 'e', 's', 't', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "verhaften"), ("voice", "passive"), ("test", "ellipsis"), ("tested", "theme")] }

def zmt1985_82c : Datum :=
  { id := "zmt1985_82c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(82c)"⟩
    language := "stan1295"
    primaryText := "Er kam und wurde geholfen."
    glossedWords := [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['k', 'a', 'm'], ['c', 'a', 'm', 'e'], [⟨['k', 'a', 'm'], ['c', 'a', 'm', 'e'], none⟩]⟩, ⟨['u', 'n', 'd'], ['a', 'n', 'd'], [⟨['u', 'n', 'd'], ['a', 'n', 'd'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['g', 'e', 'h', 'o', 'l', 'f', 'e', 'n'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['g', 'e', 'h', 'o', 'l', 'f', 'e', 'n'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "helfen"), ("voice", "passive"), ("test", "ellipsis"), ("tested", "theme")] }

def zmt1985_82d : Datum :=
  { id := "zmt1985_82d"
    source := ⟨"zaenen-maling-thrainsson-1985", "(82d)"⟩
    language := "stan1295"
    primaryText := "Er sah die Damen und gefielen sie."
    glossedWords := [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'a', 'h'], ['s', 'a', 'w'], [⟨['s', 'a', 'h'], ['s', 'a', 'w'], none⟩]⟩, ⟨['d', 'i', 'e', ' ', 'D', 'a', 'm', 'e', 'n'], ['t', 'h', 'e', ' ', 'l', 'a', 'd', 'i', 'e', 's'], [⟨['d', 'i', 'e', ' ', 'D', 'a', 'm', 'e', 'n'], ['t', 'h', 'e', ' ', 'l', 'a', 'd', 'i', 'e', 's'], none⟩]⟩, ⟨['u', 'n', 'd'], ['a', 'n', 'd'], [⟨['u', 'n', 'd'], ['a', 'n', 'd'], none⟩]⟩, ⟨['g', 'e', 'f', 'i', 'e', 'l', 'e', 'n'], ['p', 'l', 'e', 'a', 's', 'e', 'd'], [⟨['g', 'e', 'f', 'i', 'e', 'l', 'e', 'n'], ['p', 'l', 'e', 'a', 's', 'e', 'd'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y', '.', 'N', 'O', 'M'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "gefallen"), ("voice", "active"), ("test", "ellipsis"), ("tested", "experiencer")] }

def zmt1985_82e : Datum :=
  { id := "zmt1985_82e"
    source := ⟨"zaenen-maling-thrainsson-1985", "(82e)"⟩
    language := "stan1295"
    primaryText := "Er sah die Damen und sie gefielen."
    glossedWords := [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'a', 'h'], ['s', 'a', 'w'], [⟨['s', 'a', 'h'], ['s', 'a', 'w'], none⟩]⟩, ⟨['d', 'i', 'e', ' ', 'D', 'a', 'm', 'e', 'n'], ['t', 'h', 'e', ' ', 'l', 'a', 'd', 'i', 'e', 's'], [⟨['d', 'i', 'e', ' ', 'D', 'a', 'm', 'e', 'n'], ['t', 'h', 'e', ' ', 'l', 'a', 'd', 'i', 'e', 's'], none⟩]⟩, ⟨['u', 'n', 'd'], ['a', 'n', 'd'], [⟨['u', 'n', 'd'], ['a', 'n', 'd'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y', '.', 'N', 'O', 'M'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['g', 'e', 'f', 'i', 'e', 'l', 'e', 'n'], ['p', 'l', 'e', 'a', 's', 'e', 'd'], [⟨['g', 'e', 'f', 'i', 'e', 'l', 'e', 'n'], ['p', 'l', 'e', 'a', 's', 'e', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "gefallen"), ("voice", "active"), ("test", "ellipsis"), ("tested", "experiencer")] }

def zmt1985_83a : Datum :=
  { id := "zmt1985_83a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(83a)"⟩
    language := "stan1295"
    primaryText := "Der das Buch lesende Junge heisst Wilhelm."
    glossedWords := [⟨['D', 'e', 'r'], ['t', 'h', 'e'], [⟨['D', 'e', 'r'], ['t', 'h', 'e'], none⟩]⟩, ⟨['d', 'a', 's', ' ', 'B', 'u', 'c', 'h'], ['t', 'h', 'e', ' ', 'b', 'o', 'o', 'k'], [⟨['d', 'a', 's', ' ', 'B', 'u', 'c', 'h'], ['t', 'h', 'e', ' ', 'b', 'o', 'o', 'k'], none⟩]⟩, ⟨['l', 'e', 's', 'e', 'n', 'd', 'e'], ['r', 'e', 'a', 'd', 'i', 'n', 'g'], [⟨['l', 'e', 's', 'e', 'n', 'd', 'e'], ['r', 'e', 'a', 'd', 'i', 'n', 'g'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], [⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], none⟩]⟩, ⟨['h', 'e', 'i', 's', 's', 't'], ['i', 's', '-', 'n', 'a', 'm', 'e', 'd'], []⟩, ⟨['W', 'i', 'l', 'h', 'e', 'l', 'm'], ['W', 'i', 'l', 'h', 'e', 'l', 'm'], [⟨['W', 'i', 'l', 'h', 'e', 'l', 'm'], ['W', 'i', 'l', 'h', 'e', 'l', 'm'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "lesen"), ("voice", "active"), ("test", "relative reduction"), ("tested", "agent")] }

def zmt1985_83b : Datum :=
  { id := "zmt1985_83b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(83b)"⟩
    language := "stan1295"
    primaryText := "Das der Junge lesende Buch heisst Sieben Legenden."
    glossedWords := [⟨['D', 'a', 's'], ['t', 'h', 'e'], [⟨['D', 'a', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['d', 'e', 'r', ' ', 'J', 'u', 'n', 'g', 'e'], ['t', 'h', 'e', ' ', 'b', 'o', 'y'], [⟨['d', 'e', 'r', ' ', 'J', 'u', 'n', 'g', 'e'], ['t', 'h', 'e', ' ', 'b', 'o', 'y'], none⟩]⟩, ⟨['l', 'e', 's', 'e', 'n', 'd', 'e'], ['r', 'e', 'a', 'd', 'i', 'n', 'g'], [⟨['l', 'e', 's', 'e', 'n', 'd', 'e'], ['r', 'e', 'a', 'd', 'i', 'n', 'g'], none⟩]⟩, ⟨['B', 'u', 'c', 'h'], ['b', 'o', 'o', 'k'], [⟨['B', 'u', 'c', 'h'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['h', 'e', 'i', 's', 's', 't'], ['i', 's', '-', 'n', 'a', 'm', 'e', 'd'], []⟩, ⟨['S', 'i', 'e', 'b', 'e', 'n', ' ', 'L', 'e', 'g', 'e', 'n', 'd', 'e', 'n'], ['S', 'e', 'v', 'e', 'n', ' ', 'L', 'e', 'g', 'e', 'n', 'd', 's'], [⟨['S', 'i', 'e', 'b', 'e', 'n', ' ', 'L', 'e', 'g', 'e', 'n', 'd', 'e', 'n'], ['S', 'e', 'v', 'e', 'n', ' ', 'L', 'e', 'g', 'e', 'n', 'd', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "lesen"), ("voice", "active"), ("test", "relative reduction"), ("tested", "theme")] }

def zmt1985_83c : Datum :=
  { id := "zmt1985_83c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(83c)"⟩
    language := "stan1295"
    primaryText := "Das vom Jungen gelesene Buch heisst Sieben Legenden."
    glossedWords := [⟨['D', 'a', 's'], ['t', 'h', 'e'], [⟨['D', 'a', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['v', 'o', 'm', ' ', 'J', 'u', 'n', 'g', 'e', 'n'], ['b', 'y', '-', 't', 'h', 'e', ' ', 'b', 'o', 'y'], []⟩, ⟨['g', 'e', 'l', 'e', 's', 'e', 'n', 'e'], ['r', 'e', 'a', 'd'], [⟨['g', 'e', 'l', 'e', 's', 'e', 'n', 'e'], ['r', 'e', 'a', 'd'], none⟩]⟩, ⟨['B', 'u', 'c', 'h'], ['b', 'o', 'o', 'k'], [⟨['B', 'u', 'c', 'h'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['h', 'e', 'i', 's', 's', 't'], ['i', 's', '-', 'n', 'a', 'm', 'e', 'd'], []⟩, ⟨['S', 'i', 'e', 'b', 'e', 'n', ' ', 'L', 'e', 'g', 'e', 'n', 'd', 'e', 'n'], ['S', 'e', 'v', 'e', 'n', ' ', 'L', 'e', 'g', 'e', 'n', 'd', 's'], [⟨['S', 'i', 'e', 'b', 'e', 'n', ' ', 'L', 'e', 'g', 'e', 'n', 'd', 'e', 'n'], ['S', 'e', 'v', 'e', 'n', ' ', 'L', 'e', 'g', 'e', 'n', 'd', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "lesen"), ("voice", "passive"), ("test", "relative reduction"), ("tested", "theme")] }

def zmt1985_83d : Datum :=
  { id := "zmt1985_83d"
    source := ⟨"zaenen-maling-thrainsson-1985", "(83d)"⟩
    language := "stan1295"
    primaryText := "Der vom Lehrer geholfene Junge bekam eine gute Note."
    glossedWords := [⟨['D', 'e', 'r'], ['t', 'h', 'e'], [⟨['D', 'e', 'r'], ['t', 'h', 'e'], none⟩]⟩, ⟨['v', 'o', 'm', ' ', 'L', 'e', 'h', 'r', 'e', 'r'], ['b', 'y', '-', 't', 'h', 'e', ' ', 't', 'e', 'a', 'c', 'h', 'e', 'r'], []⟩, ⟨['g', 'e', 'h', 'o', 'l', 'f', 'e', 'n', 'e'], ['h', 'e', 'l', 'p', 'e', 'd'], [⟨['g', 'e', 'h', 'o', 'l', 'f', 'e', 'n', 'e'], ['h', 'e', 'l', 'p', 'e', 'd'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], [⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], none⟩]⟩, ⟨['b', 'e', 'k', 'a', 'm'], ['g', 'o', 't'], [⟨['b', 'e', 'k', 'a', 'm'], ['g', 'o', 't'], none⟩]⟩, ⟨['e', 'i', 'n', 'e', ' ', 'g', 'u', 't', 'e', ' ', 'N', 'o', 't', 'e'], ['a', ' ', 'g', 'o', 'o', 'd', ' ', 'g', 'r', 'a', 'd', 'e'], [⟨['e', 'i', 'n', 'e', ' ', 'g', 'u', 't', 'e', ' ', 'N', 'o', 't', 'e'], ['a', ' ', 'g', 'o', 'o', 'd', ' ', 'g', 'r', 'a', 'd', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "helfen"), ("voice", "passive"), ("test", "relative reduction"), ("tested", "theme")] }

def zmt1985_83e : Datum :=
  { id := "zmt1985_83e"
    source := ⟨"zaenen-maling-thrainsson-1985", "(83c)"⟩
    language := "stan1295"
    primaryText := "Der das Buch gefallende Junge sitzt da in der Ecke."
    glossedWords := [⟨['D', 'e', 'r'], ['t', 'h', 'e'], [⟨['D', 'e', 'r'], ['t', 'h', 'e'], none⟩]⟩, ⟨['d', 'a', 's', ' ', 'B', 'u', 'c', 'h'], ['t', 'h', 'e', ' ', 'b', 'o', 'o', 'k'], [⟨['d', 'a', 's', ' ', 'B', 'u', 'c', 'h'], ['t', 'h', 'e', ' ', 'b', 'o', 'o', 'k'], none⟩]⟩, ⟨['g', 'e', 'f', 'a', 'l', 'l', 'e', 'n', 'd', 'e'], ['p', 'l', 'e', 'a', 's', 'i', 'n', 'g'], [⟨['g', 'e', 'f', 'a', 'l', 'l', 'e', 'n', 'd', 'e'], ['p', 'l', 'e', 'a', 's', 'i', 'n', 'g'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], [⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], none⟩]⟩, ⟨['s', 'i', 't', 'z', 't'], ['s', 'i', 't', 's'], [⟨['s', 'i', 't', 'z', 't'], ['s', 'i', 't', 's'], none⟩]⟩, ⟨['d', 'a'], ['t', 'h', 'e', 'r', 'e'], [⟨['d', 'a'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['i', 'n', ' ', 'd', 'e', 'r', ' ', 'E', 'c', 'k', 'e'], ['i', 'n', ' ', 't', 'h', 'e', ' ', 'c', 'o', 'r', 'n', 'e', 'r'], [⟨['i', 'n', ' ', 'd', 'e', 'r', ' ', 'E', 'c', 'k', 'e'], ['i', 'n', ' ', 't', 'h', 'e', ' ', 'c', 'o', 'r', 'n', 'e', 'r'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "gefallen"), ("voice", "active"), ("test", "relative reduction"), ("tested", "experiencer")] }

def zmt1985_84 : Datum :=
  { id := "zmt1985_84"
    source := ⟨"zaenen-maling-thrainsson-1985", "(84)"⟩
    language := "stan1295"
    primaryText := "Mir ist übel."
    glossedWords := [⟨['M', 'i', 'r'], ['m', 'e', '.', 'D', 'A', 'T'], [⟨['M', 'i', 'r'], ['m', 'e', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['i', 's', 't'], ['i', 's'], [⟨['i', 's', 't'], ['i', 's'], none⟩]⟩, ⟨['ü', 'b', 'e', 'l'], ['n', 'a', 's', 't', 'y'], [⟨['ü', 'b', 'e', 'l'], ['n', 'a', 's', 't', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "übel sein"), ("voice", "active"), ("cases", "dat")] }

def zmt1985_85a : Datum :=
  { id := "zmt1985_85a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(85a)"⟩
    language := "stan1295"
    primaryText := "Ich hoffe übel zu sein."
    glossedWords := [⟨['I', 'c', 'h'], ['I', '.', 'N', 'O', 'M'], [⟨['I', 'c', 'h'], ['I', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['h', 'o', 'f', 'f', 'e'], ['h', 'o', 'p', 'e'], [⟨['h', 'o', 'f', 'f', 'e'], ['h', 'o', 'p', 'e'], none⟩]⟩, ⟨['ü', 'b', 'e', 'l'], ['n', 'a', 'u', 's', 'e', 'a', 't', 'e', 'd'], [⟨['ü', 'b', 'e', 'l'], ['n', 'a', 'u', 's', 'e', 'a', 't', 'e', 'd'], none⟩]⟩, ⟨['z', 'u'], ['t', 'o'], [⟨['z', 'u'], ['t', 'o'], none⟩]⟩, ⟨['s', 'e', 'i', 'n'], ['b', 'e'], [⟨['s', 'e', 'i', 'n'], ['b', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "übel sein"), ("voice", "active"), ("test", "control"), ("tested", "experiencer")] }

def zmt1985_85b : Datum :=
  { id := "zmt1985_85b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(85b)"⟩
    language := "stan1295"
    primaryText := "Übel zu sein ist unangenehm."
    glossedWords := [⟨['Ü', 'b', 'e', 'l'], ['n', 'a', 'u', 's', 'e', 'a', 't', 'e', 'd'], [⟨['Ü', 'b', 'e', 'l'], ['n', 'a', 'u', 's', 'e', 'a', 't', 'e', 'd'], none⟩]⟩, ⟨['z', 'u'], ['t', 'o'], [⟨['z', 'u'], ['t', 'o'], none⟩]⟩, ⟨['s', 'e', 'i', 'n'], ['b', 'e'], [⟨['s', 'e', 'i', 'n'], ['b', 'e'], none⟩]⟩, ⟨['i', 's', 't'], ['i', 's'], [⟨['i', 's', 't'], ['i', 's'], none⟩]⟩, ⟨['u', 'n', 'a', 'n', 'g', 'e', 'n', 'e', 'h', 'm'], ['d', 'i', 's', 'a', 'g', 'r', 'e', 'e', 'a', 'b', 'l', 'e'], [⟨['u', 'n', 'a', 'n', 'g', 'e', 'n', 'e', 'h', 'm'], ['d', 'i', 's', 'a', 'g', 'r', 'e', 'e', 'a', 'b', 'l', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "übel sein"), ("voice", "active"), ("test", "control"), ("tested", "experiencer")] }

def zmt1985_88a : Datum :=
  { id := "zmt1985_88a"
    source := ⟨"zaenen-maling-thrainsson-1985", "(88a)"⟩
    language := "stan1295"
    primaryText := "Ich habe ihn das Gedicht abgehört."
    glossedWords := [⟨['I', 'c', 'h'], ['I'], [⟨['I', 'c', 'h'], ['I'], none⟩]⟩, ⟨['h', 'a', 'b', 'e'], ['h', 'a', 'v', 'e'], [⟨['h', 'a', 'b', 'e'], ['h', 'a', 'v', 'e'], none⟩]⟩, ⟨['i', 'h', 'n'], ['h', 'i', 'm', '.', 'A', 'C', 'C'], [⟨['i', 'h', 'n'], ['h', 'i', 'm', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['d', 'a', 's', ' ', 'G', 'e', 'd', 'i', 'c', 'h', 't'], ['t', 'h', 'e', ' ', 'p', 'o', 'e', 'm', '.', 'A', 'C', 'C'], [⟨['d', 'a', 's', ' ', 'G', 'e', 'd', 'i', 'c', 'h', 't'], ['t', 'h', 'e', ' ', 'p', 'o', 'e', 'm', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'b', 'g', 'e', 'h', 'ö', 'r', 't'], ['h', 'e', 'a', 'r', 'd'], [⟨['a', 'b', 'g', 'e', 'h', 'ö', 'r', 't'], ['h', 'e', 'a', 'r', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "abhören"), ("voice", "active"), ("cases", "nom acc acc")] }

def zmt1985_88b : Datum :=
  { id := "zmt1985_88b"
    source := ⟨"zaenen-maling-thrainsson-1985", "(88b)"⟩
    language := "stan1295"
    primaryText := "Er ist das Gedicht abgehört."
    glossedWords := [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], [⟨['E', 'r'], ['h', 'e', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['i', 's', 't'], ['i', 's'], [⟨['i', 's', 't'], ['i', 's'], none⟩]⟩, ⟨['d', 'a', 's', ' ', 'G', 'e', 'd', 'i', 'c', 'h', 't'], ['t', 'h', 'e', ' ', 'p', 'o', 'e', 'm', '.', 'A', 'C', 'C'], [⟨['d', 'a', 's', ' ', 'G', 'e', 'd', 'i', 'c', 'h', 't'], ['t', 'h', 'e', ' ', 'p', 'o', 'e', 'm', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'b', 'g', 'e', 'h', 'ö', 'r', 't'], ['h', 'e', 'a', 'r', 'd'], [⟨['a', 'b', 'g', 'e', 'h', 'ö', 'r', 't'], ['h', 'e', 'a', 'r', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "abhören"), ("voice", "passive"), ("cases", "nom acc"), ("test", "passive"), ("tested", "goal")] }

def zmt1985_88c : Datum :=
  { id := "zmt1985_88c"
    source := ⟨"zaenen-maling-thrainsson-1985", "(88c)"⟩
    language := "stan1295"
    primaryText := "Das Gedicht ist ihn abgehört."
    glossedWords := [⟨['D', 'a', 's', ' ', 'G', 'e', 'd', 'i', 'c', 'h', 't'], ['t', 'h', 'e', ' ', 'p', 'o', 'e', 'm', '.', 'N', 'O', 'M'], [⟨['D', 'a', 's', ' ', 'G', 'e', 'd', 'i', 'c', 'h', 't'], ['t', 'h', 'e', ' ', 'p', 'o', 'e', 'm', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['i', 's', 't'], ['i', 's'], [⟨['i', 's', 't'], ['i', 's'], none⟩]⟩, ⟨['i', 'h', 'n'], ['h', 'i', 'm', '.', 'A', 'C', 'C'], [⟨['i', 'h', 'n'], ['h', 'i', 'm', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'b', 'g', 'e', 'h', 'ö', 'r', 't'], ['h', 'e', 'a', 'r', 'd'], [⟨['a', 'b', 'g', 'e', 'h', 'ö', 'r', 't'], ['h', 'e', 'a', 'r', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("verb", "abhören"), ("voice", "passive"), ("test", "passive"), ("tested", "theme")] }

def all : List Datum := [zmt1985_8a, zmt1985_8b, zmt1985_9a, zmt1985_11a, zmt1985_11b, zmt1985_13, zmt1985_29a, zmt1985_37a, zmt1985_37b, zmt1985_37c, zmt1985_37d, zmt1985_37e, zmt1985_42a, zmt1985_42b, zmt1985_42c, zmt1985_44a, zmt1985_44b, zmt1985_64a, zmt1985_66b, zmt1985_66c, zmt1985_14b, zmt1985_14d, zmt1985_16, zmt1985_18a, zmt1985_21a, zmt1985_21c, zmt1985_23b, zmt1985_23d, zmt1985_25a, zmt1985_25c, zmt1985_27a, zmt1985_27b, zmt1985_29b, zmt1985_30, zmt1985_31, zmt1985_32a, zmt1985_33b, zmt1985_34, zmt1985_35, zmt1985_36a, zmt1985_45a, zmt1985_45b, zmt1985_68a, zmt1985_68a_prime, zmt1985_68c, zmt1985_78, zmt1985_79b, zmt1985_79c, zmt1985_81a, zmt1985_81b, zmt1985_82b, zmt1985_82c, zmt1985_82d, zmt1985_82e, zmt1985_83a, zmt1985_83b, zmt1985_83c, zmt1985_83d, zmt1985_83e, zmt1985_84, zmt1985_85a, zmt1985_85b, zmt1985_88a, zmt1985_88b, zmt1985_88c]

/-- The voice of the clause. -/
inductive Voice where
  /-- active: active -/
  | active
  /-- passive: passive -/
  | passive
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `voice`. -/
def voice (e : Datum) : Option Voice :=
  e.parse? "voice" [("active", .active), ("passive", .passive)]

/-- The thematic role of the argument a subjecthood test applies to. -/
inductive Tested where
  /-- agent: agent -/
  | agent
  /-- theme: theme -/
  | theme
  /-- goal: goal -/
  | goal
  /-- source: source -/
  | source
  /-- experiencer: experiencer -/
  | experiencer
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `tested`. -/
def tested (e : Datum) : Option Tested :=
  e.parse? "tested" [("agent", .agent), ("theme", .theme), ("goal", .goal), ("source", .source),
    ("experiencer", .experiencer)]

end ZaenenMalingThrainsson1985.Examples
