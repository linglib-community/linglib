module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Kiparsky1998` — typed example data

Auto-generated from `Linglib/Data/Examples/Kiparsky1998.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Kiparsky1998.Examples`.
-/

@[expose] public section

namespace Kiparsky1998.Examples

def ex_1a_singular : Datum :=
  { id := "kiparsky1998_1a_singular"
    source := ⟨"kiparsky-1998", "(1a)"⟩
    language := "finn1318"
    primaryText := "Ammuin karhua"
    glossedWords := [⟨['A', 'm', 'm', 'u', '-', 'i', '-', 'n'], ['s', 'h', 'o', 'o', 't', '-', 'P', 's', 't', '-', '1', 'S', 'g'], [⟨['A', 'm', 'm', 'u'], ['s', 'h', 'o', 'o', 't'], none⟩, ⟨['i'], ['P', 's', 't'], some '-'⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "ampua"), ("object", "singular"), ("case", "part")] }

def ex_1a_numeral : Datum :=
  { id := "kiparsky1998_1a_numeral"
    source := ⟨"kiparsky-1998", "(1a)"⟩
    language := "finn1318"
    primaryText := "Ammuin kahta karhua"
    glossedWords := [⟨['A', 'm', 'm', 'u', '-', 'i', '-', 'n'], ['s', 'h', 'o', 'o', 't', '-', 'P', 's', 't', '-', '1', 'S', 'g'], [⟨['A', 'm', 'm', 'u'], ['s', 'h', 'o', 'o', 't'], none⟩, ⟨['i'], ['P', 's', 't'], some '-'⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'h', '-', 't', 'a'], ['t', 'w', 'o', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'h'], ['t', 'w', 'o'], none⟩, ⟨['t', 'a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "ampua"), ("object", "numeral"), ("case", "part")] }

def ex_1a_plural : Datum :=
  { id := "kiparsky1998_1a_plural"
    source := ⟨"kiparsky-1998", "(1a)"⟩
    language := "finn1318"
    primaryText := "Ammuin karhuja"
    glossedWords := [⟨['A', 'm', 'm', 'u', '-', 'i', '-', 'n'], ['s', 'h', 'o', 'o', 't', '-', 'P', 's', 't', '-', '1', 'S', 'g'], [⟨['A', 'm', 'm', 'u'], ['s', 'h', 'o', 'o', 't'], none⟩, ⟨['i'], ['P', 's', 't'], some '-'⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'j', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'l', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['j'], ['P', 'l'], some '-'⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "ampua"), ("object", "plural"), ("case", "part")] }

def ex_1b_singular : Datum :=
  { id := "kiparsky1998_1b_singular"
    source := ⟨"kiparsky-1998", "(1b)"⟩
    language := "finn1318"
    primaryText := "Ammuin karhun"
    glossedWords := [⟨['A', 'm', 'm', 'u', '-', 'i', '-', 'n'], ['s', 'h', 'o', 'o', 't', '-', 'P', 's', 't', '-', '1', 'S', 'g'], [⟨['A', 'm', 'm', 'u'], ['s', 'h', 'o', 'o', 't'], none⟩, ⟨['i'], ['P', 's', 't'], some '-'⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'n'], ['b', 'e', 'a', 'r', '-', 'A', 'c', 'c'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['n'], ['A', 'c', 'c'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "ampua"), ("object", "singular"), ("case", "acc")] }

def ex_1b_numeral : Datum :=
  { id := "kiparsky1998_1b_numeral"
    source := ⟨"kiparsky-1998", "(1b)"⟩
    language := "finn1318"
    primaryText := "Ammuin kaksi karhua"
    glossedWords := [⟨['A', 'm', 'm', 'u', '-', 'i', '-', 'n'], ['s', 'h', 'o', 'o', 't', '-', 'P', 's', 't', '-', '1', 'S', 'g'], [⟨['A', 'm', 'm', 'u'], ['s', 'h', 'o', 'o', 't'], none⟩, ⟨['i'], ['P', 's', 't'], some '-'⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'k', 's', 'i'], ['t', 'w', 'o', '-', 'A', 'c', 'c'], []⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "ampua"), ("object", "numeral"), ("case", "acc")] }

def ex_1b_plural : Datum :=
  { id := "kiparsky1998_1b_plural"
    source := ⟨"kiparsky-1998", "(1b)"⟩
    language := "finn1318"
    primaryText := "Ammuin karhut"
    glossedWords := [⟨['A', 'm', 'm', 'u', '-', 'i', '-', 'n'], ['s', 'h', 'o', 'o', 't', '-', 'P', 's', 't', '-', '1', 'S', 'g'], [⟨['A', 'm', 'm', 'u'], ['s', 'h', 'o', 'o', 't'], none⟩, ⟨['i'], ['P', 's', 't'], some '-'⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 't'], ['b', 'e', 'a', 'r', '-', 'P', 'l', 'A', 'c', 'c'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['t'], ['P', 'l', 'A', 'c', 'c'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "ampua"), ("object", "plural"), ("case", "acc")] }

def ex_2a_singular : Datum :=
  { id := "kiparsky1998_2a_singular"
    source := ⟨"kiparsky-1998", "(2a)"⟩
    language := "finn1318"
    primaryText := "saan karhua"
    glossedWords := [⟨['s', 'a', 'a', '-', 'n'], ['g', 'e', 't', '-', '1', 'S', 'g'], [⟨['s', 'a', 'a'], ['g', 'e', 't'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("verb", "saada"), ("object", "singular"), ("case", "part")] }

def ex_2a_numeral : Datum :=
  { id := "kiparsky1998_2a_numeral"
    source := ⟨"kiparsky-1998", "(2a)"⟩
    language := "finn1318"
    primaryText := "saan kahta karhua"
    glossedWords := [⟨['s', 'a', 'a', '-', 'n'], ['g', 'e', 't', '-', '1', 'S', 'g'], [⟨['s', 'a', 'a'], ['g', 'e', 't'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'h', '-', 't', 'a'], ['t', 'w', 'o', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'h'], ['t', 'w', 'o'], none⟩, ⟨['t', 'a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("verb", "saada"), ("object", "numeral"), ("case", "part")] }

def ex_2a_plural : Datum :=
  { id := "kiparsky1998_2a_plural"
    source := ⟨"kiparsky-1998", "(2a)"⟩
    language := "finn1318"
    primaryText := "saan karhuja"
    glossedWords := [⟨['s', 'a', 'a', '-', 'n'], ['g', 'e', 't', '-', '1', 'S', 'g'], [⟨['s', 'a', 'a'], ['g', 'e', 't'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'j', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'l', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['j'], ['P', 'l'], some '-'⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "saada"), ("object", "plural"), ("case", "part")] }

def ex_2b_singular : Datum :=
  { id := "kiparsky1998_2b_singular"
    source := ⟨"kiparsky-1998", "(2b)"⟩
    language := "finn1318"
    primaryText := "saan karhun"
    glossedWords := [⟨['s', 'a', 'a', '-', 'n'], ['g', 'e', 't', '-', '1', 'S', 'g'], [⟨['s', 'a', 'a'], ['g', 'e', 't'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'n'], ['b', 'e', 'a', 'r', '-', 'A', 'c', 'c'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['n'], ['A', 'c', 'c'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "saada"), ("object", "singular"), ("case", "acc")] }

def ex_2b_numeral : Datum :=
  { id := "kiparsky1998_2b_numeral"
    source := ⟨"kiparsky-1998", "(2b)"⟩
    language := "finn1318"
    primaryText := "saan kaksi karhua"
    glossedWords := [⟨['s', 'a', 'a', '-', 'n'], ['g', 'e', 't', '-', '1', 'S', 'g'], [⟨['s', 'a', 'a'], ['g', 'e', 't'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'k', 's', 'i'], ['t', 'w', 'o', '-', 'A', 'c', 'c'], []⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "saada"), ("object", "numeral"), ("case", "acc")] }

def ex_2b_plural : Datum :=
  { id := "kiparsky1998_2b_plural"
    source := ⟨"kiparsky-1998", "(2b)"⟩
    language := "finn1318"
    primaryText := "saan karhut"
    glossedWords := [⟨['s', 'a', 'a', '-', 'n'], ['g', 'e', 't', '-', '1', 'S', 'g'], [⟨['s', 'a', 'a'], ['g', 'e', 't'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 't'], ['b', 'e', 'a', 'r', '-', 'P', 'l', 'A', 'c', 'c'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['t'], ['P', 'l', 'A', 'c', 'c'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "saada"), ("object", "plural"), ("case", "acc")] }

def ex_3a_singular : Datum :=
  { id := "kiparsky1998_3a_singular"
    source := ⟨"kiparsky-1998", "(3a)"⟩
    language := "finn1318"
    primaryText := "etsin karhua"
    glossedWords := [⟨['e', 't', 's', 'i', '-', 'n'], ['s', 'e', 'e', 'k', '-', '1', 'S', 'g'], [⟨['e', 't', 's', 'i'], ['s', 'e', 'e', 'k'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "etsiä"), ("object", "singular"), ("case", "part")] }

def ex_3a_numeral : Datum :=
  { id := "kiparsky1998_3a_numeral"
    source := ⟨"kiparsky-1998", "(3a)"⟩
    language := "finn1318"
    primaryText := "etsin kahta karhua"
    glossedWords := [⟨['e', 't', 's', 'i', '-', 'n'], ['s', 'e', 'e', 'k', '-', '1', 'S', 'g'], [⟨['e', 't', 's', 'i'], ['s', 'e', 'e', 'k'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'h', '-', 't', 'a'], ['t', 'w', 'o', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'h'], ['t', 'w', 'o'], none⟩, ⟨['t', 'a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "etsiä"), ("object", "numeral"), ("case", "part")] }

def ex_3a_plural : Datum :=
  { id := "kiparsky1998_3a_plural"
    source := ⟨"kiparsky-1998", "(3a)"⟩
    language := "finn1318"
    primaryText := "etsin karhuja"
    glossedWords := [⟨['e', 't', 's', 'i', '-', 'n'], ['s', 'e', 'e', 'k', '-', '1', 'S', 'g'], [⟨['e', 't', 's', 'i'], ['s', 'e', 'e', 'k'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'j', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'l', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['j'], ['P', 'l'], some '-'⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "etsiä"), ("object", "plural"), ("case", "part")] }

def ex_3b_singular : Datum :=
  { id := "kiparsky1998_3b_singular"
    source := ⟨"kiparsky-1998", "(3b)"⟩
    language := "finn1318"
    primaryText := "etsin karhun"
    glossedWords := [⟨['e', 't', 's', 'i', '-', 'n'], ['s', 'e', 'e', 'k', '-', '1', 'S', 'g'], [⟨['e', 't', 's', 'i'], ['s', 'e', 'e', 'k'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'n'], ['b', 'e', 'a', 'r', '-', 'A', 'c', 'c'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['n'], ['A', 'c', 'c'], some '-'⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("verb", "etsiä"), ("object", "singular"), ("case", "acc")] }

def ex_3b_numeral : Datum :=
  { id := "kiparsky1998_3b_numeral"
    source := ⟨"kiparsky-1998", "(3b)"⟩
    language := "finn1318"
    primaryText := "etsin kaksi karhua"
    glossedWords := [⟨['e', 't', 's', 'i', '-', 'n'], ['s', 'e', 'e', 'k', '-', '1', 'S', 'g'], [⟨['e', 't', 's', 'i'], ['s', 'e', 'e', 'k'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'k', 's', 'i'], ['t', 'w', 'o', '-', 'A', 'c', 'c'], []⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("verb", "etsiä"), ("object", "numeral"), ("case", "acc")] }

def ex_3b_plural : Datum :=
  { id := "kiparsky1998_3b_plural"
    source := ⟨"kiparsky-1998", "(3b)"⟩
    language := "finn1318"
    primaryText := "etsin karhut"
    glossedWords := [⟨['e', 't', 's', 'i', '-', 'n'], ['s', 'e', 'e', 'k', '-', '1', 'S', 'g'], [⟨['e', 't', 's', 'i'], ['s', 'e', 'e', 'k'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 't'], ['b', 'e', 'a', 'r', '-', 'P', 'l', 'A', 'c', 'c'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['t'], ['P', 'l', 'A', 'c', 'c'], some '-'⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("verb", "etsiä"), ("object", "plural"), ("case", "acc")] }

def ex_4a_singular : Datum :=
  { id := "kiparsky1998_4a_singular"
    source := ⟨"kiparsky-1998", "(4a)"⟩
    language := "finn1318"
    primaryText := "omistan karhua"
    glossedWords := [⟨['o', 'm', 'i', 's', 't', 'a', '-', 'n'], ['o', 'w', 'n', '-', '1', 'S', 'g'], [⟨['o', 'm', 'i', 's', 't', 'a'], ['o', 'w', 'n'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("verb", "omistaa"), ("object", "singular"), ("case", "part")] }

def ex_4a_numeral : Datum :=
  { id := "kiparsky1998_4a_numeral"
    source := ⟨"kiparsky-1998", "(4a)"⟩
    language := "finn1318"
    primaryText := "omistan kahta karhua"
    glossedWords := [⟨['o', 'm', 'i', 's', 't', 'a', '-', 'n'], ['o', 'w', 'n', '-', '1', 'S', 'g'], [⟨['o', 'm', 'i', 's', 't', 'a'], ['o', 'w', 'n'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'h', '-', 't', 'a'], ['t', 'w', 'o', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'h'], ['t', 'w', 'o'], none⟩, ⟨['t', 'a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("verb", "omistaa"), ("object", "numeral"), ("case", "part")] }

def ex_4a_plural : Datum :=
  { id := "kiparsky1998_4a_plural"
    source := ⟨"kiparsky-1998", "(4a)"⟩
    language := "finn1318"
    primaryText := "omistan karhuja"
    glossedWords := [⟨['o', 'm', 'i', 's', 't', 'a', '-', 'n'], ['o', 'w', 'n', '-', '1', 'S', 'g'], [⟨['o', 'm', 'i', 's', 't', 'a'], ['o', 'w', 'n'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'j', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'l', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['j'], ['P', 'l'], some '-'⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "omistaa"), ("object", "plural"), ("case", "part")] }

def ex_4b_singular : Datum :=
  { id := "kiparsky1998_4b_singular"
    source := ⟨"kiparsky-1998", "(4b)"⟩
    language := "finn1318"
    primaryText := "omistan karhun"
    glossedWords := [⟨['o', 'm', 'i', 's', 't', 'a', '-', 'n'], ['o', 'w', 'n', '-', '1', 'S', 'g'], [⟨['o', 'm', 'i', 's', 't', 'a'], ['o', 'w', 'n'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'n'], ['b', 'e', 'a', 'r', '-', 'A', 'c', 'c'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['n'], ['A', 'c', 'c'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "omistaa"), ("object", "singular"), ("case", "acc")] }

def ex_4b_numeral : Datum :=
  { id := "kiparsky1998_4b_numeral"
    source := ⟨"kiparsky-1998", "(4b)"⟩
    language := "finn1318"
    primaryText := "omistan kaksi karhua"
    glossedWords := [⟨['o', 'm', 'i', 's', 't', 'a', '-', 'n'], ['o', 'w', 'n', '-', '1', 'S', 'g'], [⟨['o', 'm', 'i', 's', 't', 'a'], ['o', 'w', 'n'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'k', 's', 'i'], ['t', 'w', 'o', '-', 'A', 'c', 'c'], []⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 'a'], ['b', 'e', 'a', 'r', '-', 'P', 'a', 'r', 't'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['a'], ['P', 'a', 'r', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "omistaa"), ("object", "numeral"), ("case", "acc")] }

def ex_4b_plural : Datum :=
  { id := "kiparsky1998_4b_plural"
    source := ⟨"kiparsky-1998", "(4b)"⟩
    language := "finn1318"
    primaryText := "omistan karhut"
    glossedWords := [⟨['o', 'm', 'i', 's', 't', 'a', '-', 'n'], ['o', 'w', 'n', '-', '1', 'S', 'g'], [⟨['o', 'm', 'i', 's', 't', 'a'], ['o', 'w', 'n'], none⟩, ⟨['n'], ['1', 'S', 'g'], some '-'⟩]⟩, ⟨['k', 'a', 'r', 'h', 'u', '-', 't'], ['b', 'e', 'a', 'r', '-', 'P', 'l', 'A', 'c', 'c'], [⟨['k', 'a', 'r', 'h', 'u'], ['b', 'e', 'a', 'r'], none⟩, ⟨['t'], ['P', 'l', 'A', 'c', 'c'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("verb", "omistaa"), ("object", "plural"), ("case", "acc")] }

def all : List Datum := [ex_1a_singular, ex_1a_numeral, ex_1a_plural, ex_1b_singular, ex_1b_numeral, ex_1b_plural, ex_2a_singular, ex_2a_numeral, ex_2a_plural, ex_2b_singular, ex_2b_numeral, ex_2b_plural, ex_3a_singular, ex_3a_numeral, ex_3a_plural, ex_3b_singular, ex_3b_numeral, ex_3b_plural, ex_4a_singular, ex_4a_numeral, ex_4a_plural, ex_4b_singular, ex_4b_numeral, ex_4b_plural]

/-- The verb of the paradigm (1)-(4). -/
inductive Verb where
  /-- ampua: *ampua* 'shoot (dead), shoot at' -/
  | ampua
  /-- saada: *saada* 'get' -/
  | saada
  /-- etsiä: *etsiä* 'seek' -/
  | etsia
  /-- omistaa: *omistaa* 'own' -/
  | omistaa
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `verb`. -/
def verb (e : Datum) : Option Verb :=
  e.parse? "verb" [("ampua", .ampua), ("saada", .saada), ("etsiä", .etsia), ("omistaa", .omistaa)]

/-- The object noun phrase of a row. -/
inductive Object where
  /-- singular: *karhu* 'bear' in the singular -/
  | singular
  /-- numeral: *kaksi karhua* 'two bears' -/
  | numeral
  /-- plural: *karhu* in the plural -/
  | plural
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `object`. -/
def object (e : Datum) : Option Object :=
  e.parse? "object" [("singular", .singular), ("numeral", .numeral), ("plural", .plural)]

/-- The case of the object, marked on its head (the numeral in a numeral phrase). -/
inductive ObjectCase where
  /-- part: partitive -/
  | part
  /-- acc: accusative -/
  | acc
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `case`. -/
def objectCase (e : Datum) : Option ObjectCase :=
  e.parse? "case" [("part", .part), ("acc", .acc)]

end Kiparsky1998.Examples
