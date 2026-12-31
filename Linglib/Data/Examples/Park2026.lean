module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Park2026` — typed example data

Auto-generated from `Linglib/Data/Examples/Park2026.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Park2026.Examples`.
-/

@[expose] public section

namespace Park2026.Examples

def ex_7B : Datum :=
  { id := "park2026_7B"
    source := ⟨"park-2026", "(7B)"⟩
    language := "kore1280"
    primaryText := "Nayil-un onul-pota te-i-l ke-ya."
    glossedWords := [⟨['N', 'a', 'y', 'i', 'l', '-', 'u', 'n'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w', '-', 'C', 'O', 'N', 'T'], [⟨['N', 'a', 'y', 'i', 'l'], ['t', 'o', 'm', 'o', 'r', 'r', 'o', 'w'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['o', 'n', 'u', 'l', '-', 'p', 'o', 't', 'a'], ['t', 'o', 'd', 'a', 'y', '-', 't', 'h', 'a', 'n'], [⟨['o', 'n', 'u', 'l'], ['t', 'o', 'd', 'a', 'y'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e', '-', 'i', '-', 'l'], ['m', 'o', 'r', 'e', '-', 'C', 'O', 'P', '-', 'F', 'U', 'T', '-', 'D'], []⟩, ⟨['k', 'e', '-', 'y', 'a', '.'], [], [⟨['k', 'e'], [], none⟩, ⟨['y', 'a'], [], some '-'⟩]⟩]
    context := "Onul-un tewu-n nal-i-ess-e. 'Today was a hot day.'"
    judgment := .acceptable
    paperFeatures := [("adjective", "hot"), ("noun", "day"), ("polarity", "affirmative"), ("form", "ellipsis"), ("reading", "superior")] }

def ex_25b_equal : Datum :=
  { id := "park2026_25b_equal"
    source := ⟨"park-2026", "(25b)"⟩
    language := "kore1280"
    primaryText := "John-i Mary-pota te khu-n kes-i ani-ess-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'i'], ['J', 'o', 'h', 'n', '-', 'N', 'O', 'M'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'p', 'o', 't', 'a'], ['M', 'a', 'r', 'y', '-', 't', 'h', 'a', 'n'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['k', 'h', 'u', '-', 'n'], ['t', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T'], [⟨['k', 'h', 'u'], ['t', 'a', 'l', 'l'], none⟩, ⟨['n'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['k', 'e', 's', '-', 'i'], ['C', '-', 'F', 'O', 'C'], [⟨['k', 'e', 's'], ['C'], none⟩, ⟨['i'], ['F', 'O', 'C'], some '-'⟩]⟩, ⟨['a', 'n', 'i', '-', 'e', 's', 's', '-', 't', 'a', '.'], ['N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("adjective", "tall"), ("polarity", "negative"), ("form", "in situ"), ("reading", "equal")] }

def ex_25b_inferior : Datum :=
  { id := "park2026_25b_inferior"
    source := ⟨"park-2026", "(25b)"⟩
    language := "kore1280"
    primaryText := "John-i Mary-pota te khu-n kes-i ani-ess-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'i'], ['J', 'o', 'h', 'n', '-', 'N', 'O', 'M'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'p', 'o', 't', 'a'], ['M', 'a', 'r', 'y', '-', 't', 'h', 'a', 'n'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['k', 'h', 'u', '-', 'n'], ['t', 'a', 'l', 'l', '-', 'P', 'A', 'S', 'T'], [⟨['k', 'h', 'u'], ['t', 'a', 'l', 'l'], none⟩, ⟨['n'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['k', 'e', 's', '-', 'i'], ['C', '-', 'F', 'O', 'C'], [⟨['k', 'e', 's'], ['C'], none⟩, ⟨['i'], ['F', 'O', 'C'], some '-'⟩]⟩, ⟨['a', 'n', 'i', '-', 'e', 's', 's', '-', 't', 'a', '.'], ['N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("adjective", "tall"), ("polarity", "negative"), ("form", "in situ"), ("reading", "inferior")] }

def ex_27_equal : Datum :=
  { id := "park2026_27_equal"
    source := ⟨"park-2026", "(27)"⟩
    language := "kore1280"
    primaryText := "John-i Mary-pota te khu-ci-nun ani-ha-ess-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'i'], ['J', 'o', 'h', 'n', '-', 'N', 'O', 'M'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'p', 'o', 't', 'a'], ['M', 'a', 'r', 'y', '-', 't', 'h', 'a', 'n'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['k', 'h', 'u', '-', 'c', 'i', '-', 'n', 'u', 'n'], ['t', 'a', 'l', 'l', '-', 'C', 'I', '-', 'C', 'O', 'N', 'T'], [⟨['k', 'h', 'u'], ['t', 'a', 'l', 'l'], none⟩, ⟨['c', 'i'], ['C', 'I'], some '-'⟩, ⟨['n', 'u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['a', 'n', 'i', '-', 'h', 'a', '-', 'e', 's', 's', '-', 't', 'a', '.'], ['N', 'E', 'G', '-', 'd', 'o', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['h', 'a'], ['d', 'o'], some '-'⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("adjective", "tall"), ("polarity", "negative"), ("form", "in situ"), ("reading", "equal")] }

def ex_27_inferior : Datum :=
  { id := "park2026_27_inferior"
    source := ⟨"park-2026", "(27)"⟩
    language := "kore1280"
    primaryText := "John-i Mary-pota te khu-ci-nun ani-ha-ess-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'i'], ['J', 'o', 'h', 'n', '-', 'N', 'O', 'M'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'p', 'o', 't', 'a'], ['M', 'a', 'r', 'y', '-', 't', 'h', 'a', 'n'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['k', 'h', 'u', '-', 'c', 'i', '-', 'n', 'u', 'n'], ['t', 'a', 'l', 'l', '-', 'C', 'I', '-', 'C', 'O', 'N', 'T'], [⟨['k', 'h', 'u'], ['t', 'a', 'l', 'l'], none⟩, ⟨['c', 'i'], ['C', 'I'], some '-'⟩, ⟨['n', 'u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['a', 'n', 'i', '-', 'h', 'a', '-', 'e', 's', 's', '-', 't', 'a', '.'], ['N', 'E', 'G', '-', 'd', 'o', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['h', 'a'], ['d', 'o'], some '-'⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("adjective", "tall"), ("polarity", "negative"), ("form", "in situ"), ("reading", "inferior")] }

def ex_28a_equal : Datum :=
  { id := "park2026_28a_equal"
    source := ⟨"park-2026", "(28a)"⟩
    language := "kore1280"
    primaryText := "twupenccay cip-un cheum cip-pota te nelp-ci anh-ass-e."
    glossedWords := [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'c', 'i'], ['b', 'i', 'g', '-', 'C', 'I'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['c', 'i'], ['C', 'I'], some '-'⟩]⟩, ⟨['a', 'n', 'h', '-', 'a', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '.', 'd', 'o', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'h'], ['N', 'E', 'G', '.', 'd', 'o'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "The speaker saw two houses. The first was not big, and the speaker expected the second to be bigger."
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("polarity", "negative"), ("form", "in situ"), ("reading", "equal")] }

def ex_28a_inferior : Datum :=
  { id := "park2026_28a_inferior"
    source := ⟨"park-2026", "(28a)"⟩
    language := "kore1280"
    primaryText := "twupenccay cip-un cheum cip-pota te nelp-ci anh-ass-e."
    glossedWords := [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'c', 'i'], ['b', 'i', 'g', '-', 'C', 'I'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['c', 'i'], ['C', 'I'], some '-'⟩]⟩, ⟨['a', 'n', 'h', '-', 'a', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '.', 'd', 'o', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'h'], ['N', 'E', 'G', '.', 'd', 'o'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "The speaker saw two houses. The first was not big, and the speaker expected the second to be bigger."
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("polarity", "negative"), ("form", "in situ"), ("reading", "inferior")] }

def ex_28b_equal : Datum :=
  { id := "park2026_28b_equal"
    source := ⟨"park-2026", "(28b)"⟩
    language := "kore1280"
    primaryText := "cheum cip-pota TE twupenccay cip-un nelp-ci anh-ass-e."
    glossedWords := [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['T', 'E'], ['m', 'o', 'r', 'e'], [⟨['T', 'E'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'c', 'i'], ['b', 'i', 'g', '-', 'C', 'I'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['c', 'i'], ['C', 'I'], some '-'⟩]⟩, ⟨['a', 'n', 'h', '-', 'a', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '.', 'd', 'o', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'h'], ['N', 'E', 'G', '.', 'd', 'o'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "The speaker saw two houses. The first was not big, and the speaker expected the second to be bigger."
    judgment := .ungrammatical
    paperFeatures := [("adjective", "big"), ("polarity", "negative"), ("form", "fronted"), ("reading", "equal")] }

def ex_28b_inferior : Datum :=
  { id := "park2026_28b_inferior"
    source := ⟨"park-2026", "(28b)"⟩
    language := "kore1280"
    primaryText := "cheum cip-pota TE twupenccay cip-un nelp-ci anh-ass-e."
    glossedWords := [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['T', 'E'], ['m', 'o', 'r', 'e'], [⟨['T', 'E'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'c', 'i'], ['b', 'i', 'g', '-', 'C', 'I'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['c', 'i'], ['C', 'I'], some '-'⟩]⟩, ⟨['a', 'n', 'h', '-', 'a', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '.', 'd', 'o', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'h'], ['N', 'E', 'G', '.', 'd', 'o'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "The speaker saw two houses. The first was not big, and the speaker expected the second to be bigger."
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("polarity", "negative"), ("form", "fronted"), ("reading", "inferior")] }

def ex_31 : Datum :=
  { id := "park2026_31"
    source := ⟨"park-2026", "(31)"⟩
    language := "kore1280"
    primaryText := "Twupenccay cip-i cheum cip-pota te nelp-ess-ta."
    glossedWords := [⟨['T', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['T', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'i'], ['h', 'o', 'u', 's', 'e', '-', 'N', 'O', 'M'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'e', 's', 's', '-', 't', 'a', '.'], ['b', 'i', 'g', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("polarity", "affirmative"), ("form", "in situ"), ("reading", "superior")] }

def ex_35 : Datum :=
  { id := "park2026_35"
    source := ⟨"park-2026", "(35)"⟩
    language := "kore1280"
    primaryText := "Cheum cip-pota TE twupenccay cip-i nelp-ess-ta."
    glossedWords := [⟨['C', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['C', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['T', 'E'], ['m', 'o', 'r', 'e'], [⟨['T', 'E'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'i'], ['h', 'o', 'u', 's', 'e', '-', 'N', 'O', 'M'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'e', 's', 's', '-', 't', 'a', '.'], ['b', 'i', 'g', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("polarity", "affirmative"), ("form", "fronted"), ("reading", "superior")] }

def ex_45B : Datum :=
  { id := "park2026_45B"
    source := ⟨"park-2026", "(45B)"⟩
    language := "kore1280"
    primaryText := "Caknyen-un ol hay-pota te chwuwu-n hay-i-ess-e."
    glossedWords := [⟨['C', 'a', 'k', 'n', 'y', 'e', 'n', '-', 'u', 'n'], ['l', 'a', 's', 't', '.', 'y', 'e', 'a', 'r', '-', 'C', 'O', 'N', 'T'], [⟨['C', 'a', 'k', 'n', 'y', 'e', 'n'], ['l', 'a', 's', 't', '.', 'y', 'e', 'a', 'r'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['o', 'l'], ['t', 'h', 'i', 's'], [⟨['o', 'l'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['h', 'a', 'y', '-', 'p', 'o', 't', 'a'], ['y', 'e', 'a', 'r', '-', 't', 'h', 'a', 'n'], [⟨['h', 'a', 'y'], ['y', 'e', 'a', 'r'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['c', 'h', 'w', 'u', 'w', 'u', '-', 'n'], ['c', 'o', 'l', 'd', '-', 'A', 'D', 'N'], [⟨['c', 'h', 'w', 'u', 'w', 'u'], ['c', 'o', 'l', 'd'], none⟩, ⟨['n'], ['A', 'D', 'N'], some '-'⟩]⟩, ⟨['h', 'a', 'y', '-', 'i', '-', 'e', 's', 's', '-', 'e', '.'], ['y', 'e', 'a', 'r', '-', 'C', 'O', 'P', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['h', 'a', 'y'], ['y', 'e', 'a', 'r'], none⟩, ⟨['i'], ['C', 'O', 'P'], some '-'⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Ol hay-nun chwuwu-n hay-i-ess-e. 'This year was a cold year.'"
    judgment := .acceptable
    paperFeatures := [("adjective", "cold"), ("noun", "year"), ("polarity", "affirmative"), ("form", "in situ"), ("reading", "superior")] }

def ex_45Bp : Datum :=
  { id := "park2026_45Bp"
    source := ⟨"park-2026", "(45B')"⟩
    language := "kore1280"
    primaryText := "Caknyen-un ol hay-pota te-i-ess-e."
    glossedWords := [⟨['C', 'a', 'k', 'n', 'y', 'e', 'n', '-', 'u', 'n'], ['l', 'a', 's', 't', '.', 'y', 'e', 'a', 'r', '-', 'C', 'O', 'N', 'T'], [⟨['C', 'a', 'k', 'n', 'y', 'e', 'n'], ['l', 'a', 's', 't', '.', 'y', 'e', 'a', 'r'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['o', 'l'], ['t', 'h', 'i', 's'], [⟨['o', 'l'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['h', 'a', 'y', '-', 'p', 'o', 't', 'a'], ['y', 'e', 'a', 'r', '-', 't', 'h', 'a', 'n'], [⟨['h', 'a', 'y'], ['y', 'e', 'a', 'r'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e', '-', 'i', '-', 'e', 's', 's', '-', 'e', '.'], ['m', 'o', 'r', 'e', '-', 'C', 'O', 'P', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩, ⟨['i'], ['C', 'O', 'P'], some '-'⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Ol hay-nun chwuwu-n hay-i-ess-e. 'This year was a cold year.'"
    judgment := .acceptable
    paperFeatures := [("adjective", "cold"), ("noun", "year"), ("polarity", "affirmative"), ("form", "ellipsis"), ("reading", "superior")] }

def ex_46a_equal : Datum :=
  { id := "park2026_46a_equal"
    source := ⟨"park-2026", "(46a)"⟩
    language := "kore1280"
    primaryText := "twupenccay cip-un cheum cip-pota te nelp-un cip-i ani-ess-e."
    glossedWords := [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'u', 'n'], ['b', 'i', 'g', '-', 'A', 'D', 'N'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['u', 'n'], ['A', 'D', 'N'], some '-'⟩]⟩, ⟨['c', 'i', 'p', '-', 'i'], ['h', 'o', 'u', 's', 'e', '-', 'F', 'O', 'C'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['i'], ['F', 'O', 'C'], some '-'⟩]⟩, ⟨['a', 'n', 'i', '-', 'e', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Cheum cip-un nelp-un cip-i ani-ess-e. 'The first house was not a big house.' The speaker was told that there was a bigger house and went to see it."
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("noun", "house"), ("polarity", "negative"), ("form", "in situ"), ("reading", "equal")] }

def ex_46a_inferior : Datum :=
  { id := "park2026_46a_inferior"
    source := ⟨"park-2026", "(46a)"⟩
    language := "kore1280"
    primaryText := "twupenccay cip-un cheum cip-pota te nelp-un cip-i ani-ess-e."
    glossedWords := [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'u', 'n'], ['b', 'i', 'g', '-', 'A', 'D', 'N'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['u', 'n'], ['A', 'D', 'N'], some '-'⟩]⟩, ⟨['c', 'i', 'p', '-', 'i'], ['h', 'o', 'u', 's', 'e', '-', 'F', 'O', 'C'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['i'], ['F', 'O', 'C'], some '-'⟩]⟩, ⟨['a', 'n', 'i', '-', 'e', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Cheum cip-un nelp-un cip-i ani-ess-e. 'The first house was not a big house.' The speaker was told that there was a bigger house and went to see it."
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("noun", "house"), ("polarity", "negative"), ("form", "in situ"), ("reading", "inferior")] }

def ex_46b_equal : Datum :=
  { id := "park2026_46b_equal"
    source := ⟨"park-2026", "(46b)"⟩
    language := "kore1280"
    primaryText := "twupenccay cip-un cheum cip-pota te ani-ess-e."
    glossedWords := [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['a', 'n', 'i', '-', 'e', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Cheum cip-un nelp-un cip-i ani-ess-e. 'The first house was not a big house.' The speaker was told that there was a bigger house and went to see it."
    judgment := .ungrammatical
    paperFeatures := [("adjective", "big"), ("noun", "house"), ("polarity", "negative"), ("form", "ellipsis"), ("reading", "equal")] }

def ex_46b_inferior : Datum :=
  { id := "park2026_46b_inferior"
    source := ⟨"park-2026", "(46b)"⟩
    language := "kore1280"
    primaryText := "twupenccay cip-un cheum cip-pota te ani-ess-e."
    glossedWords := [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['a', 'n', 'i', '-', 'e', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Cheum cip-un nelp-un cip-i ani-ess-e. 'The first house was not a big house.' The speaker was told that there was a bigger house and went to see it."
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("noun", "house"), ("polarity", "negative"), ("form", "ellipsis"), ("reading", "inferior")] }

def ex_49_equal : Datum :=
  { id := "park2026_49_equal"
    source := ⟨"park-2026", "(49)"⟩
    language := "kore1280"
    primaryText := "Cheum cip-pota TE twupenccay cip-un nelp-un cip-i ani-ess-e."
    glossedWords := [⟨['C', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['C', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['T', 'E'], ['m', 'o', 'r', 'e'], [⟨['T', 'E'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'u', 'n'], ['b', 'i', 'g', '-', 'A', 'D', 'N'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['u', 'n'], ['A', 'D', 'N'], some '-'⟩]⟩, ⟨['c', 'i', 'p', '-', 'i'], ['h', 'o', 'u', 's', 'e', '-', 'F', 'O', 'C'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['i'], ['F', 'O', 'C'], some '-'⟩]⟩, ⟨['a', 'n', 'i', '-', 'e', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Cheum cip-un nelp-un cip-i ani-ess-e. 'The first house was not a big house.' The speaker was told that there was a bigger house and went to see it."
    judgment := .ungrammatical
    paperFeatures := [("adjective", "big"), ("noun", "house"), ("polarity", "negative"), ("form", "fronted"), ("reading", "equal")] }

def ex_49_inferior : Datum :=
  { id := "park2026_49_inferior"
    source := ⟨"park-2026", "(49)"⟩
    language := "kore1280"
    primaryText := "Cheum cip-pota TE twupenccay cip-un nelp-un cip-i ani-ess-e."
    glossedWords := [⟨['C', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['C', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['T', 'E'], ['m', 'o', 'r', 'e'], [⟨['T', 'E'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'C', 'O', 'N', 'T'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['C', 'O', 'N', 'T'], some '-'⟩]⟩, ⟨['n', 'e', 'l', 'p', '-', 'u', 'n'], ['b', 'i', 'g', '-', 'A', 'D', 'N'], [⟨['n', 'e', 'l', 'p'], ['b', 'i', 'g'], none⟩, ⟨['u', 'n'], ['A', 'D', 'N'], some '-'⟩]⟩, ⟨['c', 'i', 'p', '-', 'i'], ['h', 'o', 'u', 's', 'e', '-', 'F', 'O', 'C'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['i'], ['F', 'O', 'C'], some '-'⟩]⟩, ⟨['a', 'n', 'i', '-', 'e', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'i'], ['N', 'E', 'G'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Cheum cip-un nelp-un cip-i ani-ess-e. 'The first house was not a big house.' The speaker was told that there was a bigger house and went to see it."
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("noun", "house"), ("polarity", "negative"), ("form", "fronted"), ("reading", "inferior")] }

def ex_53_equal : Datum :=
  { id := "park2026_53_equal"
    source := ⟨"park-2026", "(53)"⟩
    language := "kore1280"
    primaryText := "twupenccay cip-un cheum cip-pota te kuleh-ci anh-ass-e."
    glossedWords := [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'T', 'O', 'P'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['k', 'u', 'l', 'e', 'h', '-', 'c', 'i'], ['s', 'o', '-', 'C', 'I'], [⟨['k', 'u', 'l', 'e', 'h'], ['s', 'o'], none⟩, ⟨['c', 'i'], ['C', 'I'], some '-'⟩]⟩, ⟨['a', 'n', 'h', '-', 'a', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '.', 'd', 'o', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'h'], ['N', 'E', 'G', '.', 'd', 'o'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Cheum cip-un nelp-un cip-i ani-ess-e. 'The first house was not a big house.' The speaker was told that there was a bigger house and went to see it."
    judgment := .ungrammatical
    paperFeatures := [("adjective", "big"), ("noun", "house"), ("polarity", "negative"), ("form", "proform"), ("reading", "equal")] }

def ex_53_inferior : Datum :=
  { id := "park2026_53_inferior"
    source := ⟨"park-2026", "(53)"⟩
    language := "kore1280"
    primaryText := "twupenccay cip-un cheum cip-pota te kuleh-ci anh-ass-e."
    glossedWords := [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], [⟨['t', 'w', 'u', 'p', 'e', 'n', 'c', 'c', 'a', 'y'], ['s', 'e', 'c', 'o', 'n', 'd'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'u', 'n'], ['h', 'o', 'u', 's', 'e', '-', 'T', 'O', 'P'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['u', 'n'], ['T', 'O', 'P'], some '-'⟩]⟩, ⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], [⟨['c', 'h', 'e', 'u', 'm'], ['f', 'i', 'r', 's', 't'], none⟩]⟩, ⟨['c', 'i', 'p', '-', 'p', 'o', 't', 'a'], ['h', 'o', 'u', 's', 'e', '-', 't', 'h', 'a', 'n'], [⟨['c', 'i', 'p'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['p', 'o', 't', 'a'], ['t', 'h', 'a', 'n'], some '-'⟩]⟩, ⟨['t', 'e'], ['m', 'o', 'r', 'e'], [⟨['t', 'e'], ['m', 'o', 'r', 'e'], none⟩]⟩, ⟨['k', 'u', 'l', 'e', 'h', '-', 'c', 'i'], ['s', 'o', '-', 'C', 'I'], [⟨['k', 'u', 'l', 'e', 'h'], ['s', 'o'], none⟩, ⟨['c', 'i'], ['C', 'I'], some '-'⟩]⟩, ⟨['a', 'n', 'h', '-', 'a', 's', 's', '-', 'e', '.'], ['N', 'E', 'G', '.', 'd', 'o', '-', 'P', 'A', 'S', 'T', '-', 'D'], [⟨['a', 'n', 'h'], ['N', 'E', 'G', '.', 'd', 'o'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['e'], ['D'], some '-'⟩]⟩]
    context := "Cheum cip-un nelp-un cip-i ani-ess-e. 'The first house was not a big house.' The speaker was told that there was a bigger house and went to see it."
    judgment := .acceptable
    paperFeatures := [("adjective", "big"), ("noun", "house"), ("polarity", "negative"), ("form", "proform"), ("reading", "inferior")] }

def all : List Datum := [ex_7B, ex_25b_equal, ex_25b_inferior, ex_27_equal, ex_27_inferior, ex_28a_equal, ex_28a_inferior, ex_28b_equal, ex_28b_inferior, ex_31, ex_35, ex_45B, ex_45Bp, ex_46a_equal, ex_46a_inferior, ex_46b_equal, ex_46b_inferior, ex_49_equal, ex_49_inferior, ex_53_equal, ex_53_inferior]

/-- The gradable adjective, that of the antecedent where it is silent. -/
inductive Adjective where
  /-- big: *big* -/
  | big
  /-- tall: *tall* -/
  | tall
  /-- cold: *cold* -/
  | cold
  /-- hot: *hot* -/
  | hot
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `adjective`. -/
def adjective (e : Datum) : Option Adjective :=
  e.parse? "adjective" [("big", .big), ("tall", .tall), ("cold", .cold), ("hot", .hot)]

/-- The noun the adjective modifies, that of the antecedent where it is silent. -/
inductive Noun where
  /-- house: *house* -/
  | house
  /-- year: *year* -/
  | year
  /-- day: *day* -/
  | day
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `noun`. -/
def noun (e : Datum) : Option Noun :=
  e.parse? "noun" [("house", .house), ("year", .year), ("day", .day)]

/-- The polarity of the sentence. -/
inductive Polarity where
  /-- affirmative: no negation -/
  | affirmative
  /-- negative: the negation *ani* or its contraction *anh* -/
  | negative
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `polarity`. -/
def polarity (e : Datum) : Option Polarity :=
  e.parse? "polarity" [("affirmative", .affirmative), ("negative", .negative)]

/-- What becomes of the degree phrase and of the predicate. -/
inductive Form where
  /-- in situ: the degree phrase before its adjective, and nothing silent -/
  | inSitu
  /-- fronted: the degree phrase before the subject, and nothing silent -/
  | fronted
  /-- ellipsis: the degree phrase pronounced and the rest of the predicate silent -/
  | ellipsis
  /-- proform: the degree phrase pronounced and the rest of the predicate replaced by *kule(h)* -/
  | proform
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `form`. -/
def form (e : Datum) : Option Form :=
  e.parse? "form" [("in situ", .inSitu), ("fronted", .fronted), ("ellipsis", .ellipsis), ("proform", .proform)]

/-- How the subject compares with the standard in the situation judged. -/
inductive Reading where
  /-- superior: the subject has more of the property -/
  | superior
  /-- equal: the two are equal -/
  | equal
  /-- inferior: the subject has less of the property -/
  | inferior
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `reading`. -/
def reading (e : Datum) : Option Reading :=
  e.parse? "reading" [("superior", .superior), ("equal", .equal), ("inferior", .inferior)]

/-- The comparatives with a reading, in sections 1 to 4. -/
inductive Example where
  | ex_7B
  | ex_25b_equal
  | ex_25b_inferior
  | ex_27_equal
  | ex_27_inferior
  | ex_28a_equal
  | ex_28a_inferior
  | ex_28b_equal
  | ex_28b_inferior
  | ex_31
  | ex_35
  | ex_45B
  | ex_45Bp
  | ex_46a_equal
  | ex_46a_inferior
  | ex_46b_equal
  | ex_46b_inferior
  | ex_49_equal
  | ex_49_inferior
  | ex_53_equal
  | ex_53_inferior
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_7B, .ex_25b_equal, .ex_25b_inferior, .ex_27_equal, .ex_27_inferior, .ex_28a_equal,
    .ex_28a_inferior, .ex_28b_equal, .ex_28b_inferior, .ex_31, .ex_35, .ex_45B, .ex_45Bp,
    .ex_46a_equal, .ex_46a_inferior, .ex_46b_equal, .ex_46b_inferior, .ex_49_equal,
    .ex_49_inferior, .ex_53_equal, .ex_53_inferior]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_7B => _root_.Park2026.Examples.ex_7B
  | .ex_25b_equal => _root_.Park2026.Examples.ex_25b_equal
  | .ex_25b_inferior => _root_.Park2026.Examples.ex_25b_inferior
  | .ex_27_equal => _root_.Park2026.Examples.ex_27_equal
  | .ex_27_inferior => _root_.Park2026.Examples.ex_27_inferior
  | .ex_28a_equal => _root_.Park2026.Examples.ex_28a_equal
  | .ex_28a_inferior => _root_.Park2026.Examples.ex_28a_inferior
  | .ex_28b_equal => _root_.Park2026.Examples.ex_28b_equal
  | .ex_28b_inferior => _root_.Park2026.Examples.ex_28b_inferior
  | .ex_31 => _root_.Park2026.Examples.ex_31
  | .ex_35 => _root_.Park2026.Examples.ex_35
  | .ex_45B => _root_.Park2026.Examples.ex_45B
  | .ex_45Bp => _root_.Park2026.Examples.ex_45Bp
  | .ex_46a_equal => _root_.Park2026.Examples.ex_46a_equal
  | .ex_46a_inferior => _root_.Park2026.Examples.ex_46a_inferior
  | .ex_46b_equal => _root_.Park2026.Examples.ex_46b_equal
  | .ex_46b_inferior => _root_.Park2026.Examples.ex_46b_inferior
  | .ex_49_equal => _root_.Park2026.Examples.ex_49_equal
  | .ex_49_inferior => _root_.Park2026.Examples.ex_49_inferior
  | .ex_53_equal => _root_.Park2026.Examples.ex_53_equal
  | .ex_53_inferior => _root_.Park2026.Examples.ex_53_inferior

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Park2026.Examples.all := rfl

/-- The value the example records under `adjective`. -/
def Example.adjective : Example → Option Adjective
  | .ex_7B => some .hot
  | .ex_25b_equal => some .tall
  | .ex_25b_inferior => some .tall
  | .ex_27_equal => some .tall
  | .ex_27_inferior => some .tall
  | .ex_28a_equal => some .big
  | .ex_28a_inferior => some .big
  | .ex_28b_equal => some .big
  | .ex_28b_inferior => some .big
  | .ex_31 => some .big
  | .ex_35 => some .big
  | .ex_45B => some .cold
  | .ex_45Bp => some .cold
  | .ex_46a_equal => some .big
  | .ex_46a_inferior => some .big
  | .ex_46b_equal => some .big
  | .ex_46b_inferior => some .big
  | .ex_49_equal => some .big
  | .ex_49_inferior => some .big
  | .ex_53_equal => some .big
  | .ex_53_inferior => some .big

theorem Example.adjective_datum :
    ∀ x : Example, _root_.Park2026.Examples.adjective x.datum = x.adjective := by
  decide +kernel

/-- The value the example records under `noun`. -/
def Example.noun : Example → Option Noun
  | .ex_7B => some .day
  | .ex_25b_equal => none
  | .ex_25b_inferior => none
  | .ex_27_equal => none
  | .ex_27_inferior => none
  | .ex_28a_equal => none
  | .ex_28a_inferior => none
  | .ex_28b_equal => none
  | .ex_28b_inferior => none
  | .ex_31 => none
  | .ex_35 => none
  | .ex_45B => some .year
  | .ex_45Bp => some .year
  | .ex_46a_equal => some .house
  | .ex_46a_inferior => some .house
  | .ex_46b_equal => some .house
  | .ex_46b_inferior => some .house
  | .ex_49_equal => some .house
  | .ex_49_inferior => some .house
  | .ex_53_equal => some .house
  | .ex_53_inferior => some .house

theorem Example.noun_datum :
    ∀ x : Example, _root_.Park2026.Examples.noun x.datum = x.noun := by
  decide +kernel

/-- The value the example records under `polarity`. -/
def Example.polarity : Example → Option Polarity
  | .ex_7B => some .affirmative
  | .ex_25b_equal => some .negative
  | .ex_25b_inferior => some .negative
  | .ex_27_equal => some .negative
  | .ex_27_inferior => some .negative
  | .ex_28a_equal => some .negative
  | .ex_28a_inferior => some .negative
  | .ex_28b_equal => some .negative
  | .ex_28b_inferior => some .negative
  | .ex_31 => some .affirmative
  | .ex_35 => some .affirmative
  | .ex_45B => some .affirmative
  | .ex_45Bp => some .affirmative
  | .ex_46a_equal => some .negative
  | .ex_46a_inferior => some .negative
  | .ex_46b_equal => some .negative
  | .ex_46b_inferior => some .negative
  | .ex_49_equal => some .negative
  | .ex_49_inferior => some .negative
  | .ex_53_equal => some .negative
  | .ex_53_inferior => some .negative

theorem Example.polarity_datum :
    ∀ x : Example, _root_.Park2026.Examples.polarity x.datum = x.polarity := by
  decide +kernel

/-- The value the example records under `form`. -/
def Example.form : Example → Option Form
  | .ex_7B => some .ellipsis
  | .ex_25b_equal => some .inSitu
  | .ex_25b_inferior => some .inSitu
  | .ex_27_equal => some .inSitu
  | .ex_27_inferior => some .inSitu
  | .ex_28a_equal => some .inSitu
  | .ex_28a_inferior => some .inSitu
  | .ex_28b_equal => some .fronted
  | .ex_28b_inferior => some .fronted
  | .ex_31 => some .inSitu
  | .ex_35 => some .fronted
  | .ex_45B => some .inSitu
  | .ex_45Bp => some .ellipsis
  | .ex_46a_equal => some .inSitu
  | .ex_46a_inferior => some .inSitu
  | .ex_46b_equal => some .ellipsis
  | .ex_46b_inferior => some .ellipsis
  | .ex_49_equal => some .fronted
  | .ex_49_inferior => some .fronted
  | .ex_53_equal => some .proform
  | .ex_53_inferior => some .proform

theorem Example.form_datum :
    ∀ x : Example, _root_.Park2026.Examples.form x.datum = x.form := by
  decide +kernel

/-- The value the example records under `reading`. -/
def Example.reading : Example → Option Reading
  | .ex_7B => some .superior
  | .ex_25b_equal => some .equal
  | .ex_25b_inferior => some .inferior
  | .ex_27_equal => some .equal
  | .ex_27_inferior => some .inferior
  | .ex_28a_equal => some .equal
  | .ex_28a_inferior => some .inferior
  | .ex_28b_equal => some .equal
  | .ex_28b_inferior => some .inferior
  | .ex_31 => some .superior
  | .ex_35 => some .superior
  | .ex_45B => some .superior
  | .ex_45Bp => some .superior
  | .ex_46a_equal => some .equal
  | .ex_46a_inferior => some .inferior
  | .ex_46b_equal => some .equal
  | .ex_46b_inferior => some .inferior
  | .ex_49_equal => some .equal
  | .ex_49_inferior => some .inferior
  | .ex_53_equal => some .equal
  | .ex_53_inferior => some .inferior

theorem Example.reading_datum :
    ∀ x : Example, _root_.Park2026.Examples.reading x.datum = x.reading := by
  decide +kernel

end Park2026.Examples
