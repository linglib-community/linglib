module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `NewmanBranan2026` — typed example data

Auto-generated from `Linglib/Data/Examples/NewmanBranan2026.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace NewmanBranan2026.Examples`.
-/

@[expose] public section

namespace NewmanBranan2026.Examples

def ex_3a : Datum :=
  { id := "newmanbranan2026_3a"
    source := ⟨"newman-branan-2026", "(3a)"⟩
    language := "stan1293"
    primaryText := "The flower is open to attract passing pollinators."
    judgment := .acceptable
    paperFeatures := [("control", "obligatory"), ("dependency", "none"), ("nounPhrase", "absent")] }

def ex_3b : Datum :=
  { id := "newmanbranan2026_3b"
    source := ⟨"newman-branan-2026", "(3b)"⟩
    language := "stan1293"
    primaryText := "The door is open to listen to confessions."
    judgment := .acceptable
    paperFeatures := [("control", "non-obligatory"), ("dependency", "none"), ("nounPhrase", "absent")] }

def ex_4a : Datum :=
  { id := "newmanbranan2026_4a"
    source := ⟨"newman-branan-2026", "(4a)"⟩
    language := "stan1293"
    primaryText := "What is the flower open to attract?"
    judgment := .acceptable
    paperFeatures := [("control", "obligatory"), ("dependency", "wh movement"), ("nounPhrase", "absent")] }

def ex_4b : Datum :=
  { id := "newmanbranan2026_4b"
    source := ⟨"newman-branan-2026", "(4b)"⟩
    language := "stan1293"
    primaryText := "What is the door open to listen to?"
    judgment := .ungrammatical
    paperFeatures := [("control", "non-obligatory"), ("dependency", "wh movement"), ("nounPhrase", "absent")] }

def ex_6a : Datum :=
  { id := "newmanbranan2026_6a"
    source := ⟨"newman-branan-2026", "(6a)"⟩
    language := "stan1293"
    primaryText := "What direction was the flower opened to in order to attract passing pollinators from?"
    judgment := .acceptable
    paperFeatures := [("control", "obligatory"), ("dependency", "parasitic gap"), ("nounPhrase", "present")] }

def ex_6b : Datum :=
  { id := "newmanbranan2026_6b"
    source := ⟨"newman-branan-2026", "(6b)"⟩
    language := "stan1293"
    primaryText := "What sort of person was the door opened to in order to listen to confessions from?"
    judgment := .ungrammatical
    paperFeatures := [("control", "non-obligatory"), ("dependency", "parasitic gap"), ("nounPhrase", "present")] }

def ex_12 : Datum :=
  { id := "newmanbranan2026_12"
    source := ⟨"newman-branan-2026", "(12)"⟩
    language := "stan1293"
    primaryText := "What did Sue throw out without eating?"
    judgment := .acceptable
    paperFeatures := [("control", "obligatory"), ("dependency", "parasitic gap"), ("nounPhrase", "present")] }

def ex_39 : Datum :=
  { id := "newmanbranan2026_39"
    source := ⟨"newman-branan-2026", "(39)"⟩
    language := "stan1293"
    primaryText := "The bus has a seat belt to wear."
    judgment := .acceptable
    paperFeatures := [("control", "non-obligatory"), ("dependency", "none"), ("nounPhrase", "present")] }

def ex_8a : Datum :=
  { id := "newmanbranan2026_8a"
    source := ⟨"newman-branan-2026", "(8a)"⟩
    language := "stan1295"
    primaryText := "Was haben für Bücher den Fritz beeindruckt?"
    glossedWords := [⟨['W', 'a', 's'], ['w', 'h', 'a', 't'], [⟨['W', 'a', 's'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['h', 'a', 'b', 'e', 'n'], ['h', 'a', 'v', 'e'], [⟨['h', 'a', 'b', 'e', 'n'], ['h', 'a', 'v', 'e'], none⟩]⟩, ⟨['f', 'ü', 'r'], ['f', 'o', 'r'], [⟨['f', 'ü', 'r'], ['f', 'o', 'r'], none⟩]⟩, ⟨['B', 'ü', 'c', 'h', 'e', 'r'], ['b', 'o', 'o', 'k', 's', '.', 'n', 'o', 'm'], [⟨['B', 'ü', 'c', 'h', 'e', 'r'], ['b', 'o', 'o', 'k', 's', '.', 'n', 'o', 'm'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z', '.', 'a', 'c', 'c'], [⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z', '.', 'a', 'c', 'c'], none⟩]⟩, ⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't', '?'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], [⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("object", "in situ")] }

def ex_8b : Datum :=
  { id := "newmanbranan2026_8b"
    source := ⟨"newman-branan-2026", "(8b)"⟩
    language := "stan1295"
    primaryText := "Was haben den Fritz für Bücher beeindruckt?"
    glossedWords := [⟨['W', 'a', 's'], ['w', 'h', 'a', 't'], [⟨['W', 'a', 's'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['h', 'a', 'b', 'e', 'n'], ['h', 'a', 'v', 'e'], [⟨['h', 'a', 'b', 'e', 'n'], ['h', 'a', 'v', 'e'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z', '.', 'a', 'c', 'c'], [⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z', '.', 'a', 'c', 'c'], none⟩]⟩, ⟨['f', 'ü', 'r'], ['f', 'o', 'r'], [⟨['f', 'ü', 'r'], ['f', 'o', 'r'], none⟩]⟩, ⟨['B', 'ü', 'c', 'h', 'e', 'r'], ['b', 'o', 'o', 'k', 's', '.', 'n', 'o', 'm'], [⟨['B', 'ü', 'c', 'h', 'e', 'r'], ['b', 'o', 'o', 'k', 's', '.', 'n', 'o', 'm'], none⟩]⟩, ⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't', '?'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], [⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("object", "scrambled")] }

def ex_9a : Datum :=
  { id := "newmanbranan2026_9a"
    source := ⟨"newman-branan-2026", "(9a)"⟩
    language := "czec1258"
    primaryText := "Stará neudeřila žádná Petra."
    glossedWords := [⟨['S', 't', 'a', 'r', 'á'], ['o', 'l', 'd', '.', 'n', 'o', 'm'], [⟨['S', 't', 'a', 'r', 'á'], ['o', 'l', 'd', '.', 'n', 'o', 'm'], none⟩]⟩, ⟨['n', 'e', 'u', 'd', 'e', 'ř', 'i', 'l', 'a'], ['h', 'i', 't'], [⟨['n', 'e', 'u', 'd', 'e', 'ř', 'i', 'l', 'a'], ['h', 'i', 't'], none⟩]⟩, ⟨['ž', 'á', 'd', 'n', 'á'], ['n', 'o', '.', 'n', 'o', 'm'], [⟨['ž', 'á', 'd', 'n', 'á'], ['n', 'o', '.', 'n', 'o', 'm'], none⟩]⟩, ⟨['P', 'e', 't', 'r', 'a', '.'], ['P', 'e', 't', 'r', '.', 'a', 'c', 'c'], [⟨['P', 'e', 't', 'r', 'a'], ['P', 'e', 't', 'r', '.', 'a', 'c', 'c'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("object", "in situ")] }

def ex_9b : Datum :=
  { id := "newmanbranan2026_9b"
    source := ⟨"newman-branan-2026", "(9b)"⟩
    language := "czec1258"
    primaryText := "Stará neudeřila Petra žádná."
    glossedWords := [⟨['S', 't', 'a', 'r', 'á'], ['o', 'l', 'd', '.', 'n', 'o', 'm'], [⟨['S', 't', 'a', 'r', 'á'], ['o', 'l', 'd', '.', 'n', 'o', 'm'], none⟩]⟩, ⟨['n', 'e', 'u', 'd', 'e', 'ř', 'i', 'l', 'a'], ['h', 'i', 't'], [⟨['n', 'e', 'u', 'd', 'e', 'ř', 'i', 'l', 'a'], ['h', 'i', 't'], none⟩]⟩, ⟨['P', 'e', 't', 'r', 'a'], ['P', 'e', 't', 'r', '.', 'a', 'c', 'c'], [⟨['P', 'e', 't', 'r', 'a'], ['P', 'e', 't', 'r', '.', 'a', 'c', 'c'], none⟩]⟩, ⟨['ž', 'á', 'd', 'n', 'á', '.'], ['n', 'o', '.', 'n', 'o', 'm'], [⟨['ž', 'á', 'd', 'n', 'á'], ['n', 'o', '.', 'n', 'o', 'm'], none⟩]⟩]
    judgment := .marginal
    paperFeatures := [("object", "scrambled")] }

def fn2_i_a : Datum :=
  { id := "newmanbranan2026_fn2_i_a"
    source := ⟨"newman-branan-2026", "fn. 2 (i-a)"⟩
    language := "stan1295"
    primaryText := "Über wen hat ein Buch den Fritz beeindruckt?"
    glossedWords := [⟨['Ü', 'b', 'e', 'r'], ['a', 'b', 'o', 'u', 't'], [⟨['Ü', 'b', 'e', 'r'], ['a', 'b', 'o', 'u', 't'], none⟩]⟩, ⟨['w', 'e', 'n'], ['w', 'h', 'o', 'm'], [⟨['w', 'e', 'n'], ['w', 'h', 'o', 'm'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['e', 'i', 'n'], ['a'], [⟨['e', 'i', 'n'], ['a'], none⟩]⟩, ⟨['B', 'u', 'c', 'h'], ['b', 'o', 'o', 'k', '.', 'n', 'o', 'm'], [⟨['B', 'u', 'c', 'h'], ['b', 'o', 'o', 'k', '.', 'n', 'o', 'm'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z', '.', 'a', 'c', 'c'], [⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z', '.', 'a', 'c', 'c'], none⟩]⟩, ⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't', '?'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], [⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("object", "in situ")] }

def fn2_i_b : Datum :=
  { id := "newmanbranan2026_fn2_i_b"
    source := ⟨"newman-branan-2026", "fn. 2 (i-b)"⟩
    language := "stan1295"
    primaryText := "Über wen hat den Fritz ein Buch beeindruckt?"
    glossedWords := [⟨['Ü', 'b', 'e', 'r'], ['a', 'b', 'o', 'u', 't'], [⟨['Ü', 'b', 'e', 'r'], ['a', 'b', 'o', 'u', 't'], none⟩]⟩, ⟨['w', 'e', 'n'], ['w', 'h', 'o', 'm'], [⟨['w', 'e', 'n'], ['w', 'h', 'o', 'm'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z', '.', 'a', 'c', 'c'], [⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z', '.', 'a', 'c', 'c'], none⟩]⟩, ⟨['e', 'i', 'n'], ['a'], [⟨['e', 'i', 'n'], ['a'], none⟩]⟩, ⟨['B', 'u', 'c', 'h'], ['b', 'o', 'o', 'k', '.', 'n', 'o', 'm'], [⟨['B', 'u', 'c', 'h'], ['b', 'o', 'o', 'k', '.', 'n', 'o', 'm'], none⟩]⟩, ⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't', '?'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], [⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("object", "scrambled")] }

def fn2_ii_a : Datum :=
  { id := "newmanbranan2026_fn2_ii_a"
    source := ⟨"newman-branan-2026", "fn. 2 (ii-a)"⟩
    language := "czec1258"
    primaryText := "O starých autech oslovila kniha Petra."
    glossedWords := [⟨['O'], ['a', 'b', 'o', 'u', 't'], [⟨['O'], ['a', 'b', 'o', 'u', 't'], none⟩]⟩, ⟨['s', 't', 'a', 'r', 'ý', 'c', 'h'], ['o', 'l', 'd'], [⟨['s', 't', 'a', 'r', 'ý', 'c', 'h'], ['o', 'l', 'd'], none⟩]⟩, ⟨['a', 'u', 't', 'e', 'c', 'h'], ['c', 'a', 'r', 's'], [⟨['a', 'u', 't', 'e', 'c', 'h'], ['c', 'a', 'r', 's'], none⟩]⟩, ⟨['o', 's', 'l', 'o', 'v', 'i', 'l', 'a'], ['f', 'a', 's', 'c', 'i', 'n', 'a', 't', 'e', 'd'], [⟨['o', 's', 'l', 'o', 'v', 'i', 'l', 'a'], ['f', 'a', 's', 'c', 'i', 'n', 'a', 't', 'e', 'd'], none⟩]⟩, ⟨['k', 'n', 'i', 'h', 'a'], ['b', 'o', 'o', 'k', '.', 'n', 'o', 'm'], [⟨['k', 'n', 'i', 'h', 'a'], ['b', 'o', 'o', 'k', '.', 'n', 'o', 'm'], none⟩]⟩, ⟨['P', 'e', 't', 'r', 'a', '.'], ['P', 'e', 't', 'r', '.', 'a', 'c', 'c'], [⟨['P', 'e', 't', 'r', 'a'], ['P', 'e', 't', 'r', '.', 'a', 'c', 'c'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("object", "in situ")] }

def fn2_ii_b : Datum :=
  { id := "newmanbranan2026_fn2_ii_b"
    source := ⟨"newman-branan-2026", "fn. 2 (ii-b)"⟩
    language := "czec1258"
    primaryText := "O starých autech oslovila Petra kniha."
    glossedWords := [⟨['O'], ['a', 'b', 'o', 'u', 't'], [⟨['O'], ['a', 'b', 'o', 'u', 't'], none⟩]⟩, ⟨['s', 't', 'a', 'r', 'ý', 'c', 'h'], ['o', 'l', 'd'], [⟨['s', 't', 'a', 'r', 'ý', 'c', 'h'], ['o', 'l', 'd'], none⟩]⟩, ⟨['a', 'u', 't', 'e', 'c', 'h'], ['c', 'a', 'r', 's'], [⟨['a', 'u', 't', 'e', 'c', 'h'], ['c', 'a', 'r', 's'], none⟩]⟩, ⟨['o', 's', 'l', 'o', 'v', 'i', 'l', 'a'], ['f', 'a', 's', 'c', 'i', 'n', 'a', 't', 'e', 'd'], [⟨['o', 's', 'l', 'o', 'v', 'i', 'l', 'a'], ['f', 'a', 's', 'c', 'i', 'n', 'a', 't', 'e', 'd'], none⟩]⟩, ⟨['P', 'e', 't', 'r', 'a'], ['P', 'e', 't', 'r', '.', 'a', 'c', 'c'], [⟨['P', 'e', 't', 'r', 'a'], ['P', 'e', 't', 'r', '.', 'a', 'c', 'c'], none⟩]⟩, ⟨['k', 'n', 'i', 'h', 'a', '.'], ['b', 'o', 'o', 'k', '.', 'n', 'o', 'm'], [⟨['k', 'n', 'i', 'h', 'a'], ['b', 'o', 'o', 'k', '.', 'n', 'o', 'm'], none⟩]⟩]
    judgment := .marginal
    paperFeatures := [("object", "scrambled")] }

def ex_45a : Datum :=
  { id := "newmanbranan2026_45a"
    source := ⟨"newman-branan-2026", "(45a)"⟩
    language := "stan1295"
    primaryText := "Was haben den Fritz denn für Bücher beeindruckt?"
    glossedWords := [⟨['W', 'a', 's'], ['w', 'h', 'a', 't'], [⟨['W', 'a', 's'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['h', 'a', 'b', 'e', 'n'], ['h', 'a', 'v', 'e'], [⟨['h', 'a', 'b', 'e', 'n'], ['h', 'a', 'v', 'e'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z'], [⟨['F', 'r', 'i', 't', 'z'], ['F', 'r', 'i', 't', 'z'], none⟩]⟩, ⟨['d', 'e', 'n', 'n'], ['p', 'r', 't'], [⟨['d', 'e', 'n', 'n'], ['p', 'r', 't'], none⟩]⟩, ⟨['f', 'ü', 'r'], ['f', 'o', 'r'], [⟨['f', 'ü', 'r'], ['f', 'o', 'r'], none⟩]⟩, ⟨['B', 'ü', 'c', 'h', 'e', 'r'], ['b', 'o', 'o', 'k', 's'], [⟨['B', 'ü', 'c', 'h', 'e', 'r'], ['b', 'o', 'o', 'k', 's'], none⟩]⟩, ⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't', '?'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], [⟨['b', 'e', 'e', 'i', 'n', 'd', 'r', 'u', 'c', 'k', 't'], ['i', 'm', 'p', 'r', 'e', 's', 's', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("object", "scrambled")] }

def ex_40 : Datum :=
  { id := "newmanbranan2026_40"
    source := ⟨"newman-branan-2026", "(40)"⟩
    language := "stan1293"
    primaryText := "Who will you hire after interviewing if they recommend strongly?"
    judgment := .acceptable
    paperFeatures := [("adjuncts", "gap, gap")] }

def ex_43a : Datum :=
  { id := "newmanbranan2026_43a"
    source := ⟨"newman-branan-2026", "(43a)"⟩
    language := "stan1293"
    primaryText := "Who will you hire after interviewing someone else if they recommend?"
    judgment := .ungrammatical
    paperFeatures := [("adjuncts", "none, gap")] }

def ex_43b : Datum :=
  { id := "newmanbranan2026_43b"
    source := ⟨"newman-branan-2026", "(43b)"⟩
    language := "stan1293"
    primaryText := "Who will you hire after interviewing if they recommend someone else?"
    judgment := .acceptable
    paperFeatures := [("adjuncts", "gap, none")] }

def fn18 : Datum :=
  { id := "newmanbranan2026_fn18"
    source := ⟨"newman-branan-2026", "fn. 18 (i)"⟩
    language := "stan1293"
    primaryText := "Who will you hire without interviewing if John recommends him despite criticizing?"
    judgment := .acceptable
    paperFeatures := [("adjuncts", "gap, none, gap")] }

def all : List Datum := [ex_3a, ex_3b, ex_4a, ex_4b, ex_6a, ex_6b, ex_12, ex_39, ex_8a, ex_8b, ex_9a, ex_9b, fn2_i_a, fn2_i_b, fn2_ii_a, fn2_ii_b, ex_45a, ex_40, ex_43a, ex_43b, fn18]

/-- The reading of the silent subject of the adjunct clause. -/
inductive Control where
  /-- obligatory: controlled by the matrix subject -/
  | obligatory
  /-- non-obligatory: referring to an arbitrary person or group -/
  | nonobligatory
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `control`. -/
def control (e : Datum) : Option Control :=
  e.parse? "control" [("obligatory", .obligatory), ("non-obligatory", .nonobligatory)]

/-- The dependency into the adjunct clause other than control. -/
inductive Dependency where
  /-- none: no other dependency -/
  | none
  /-- wh movement: movement of a *wh*-phrase out of the clause -/
  | wh
  /-- parasitic gap: binding of the operator that leaves a parasitic gap -/
  | parasiticGap
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `dependency`. -/
def dependency (e : Datum) : Option Dependency :=
  e.parse? "dependency" [("none", .none), ("wh movement", .wh), ("parasitic gap", .parasiticGap)]

/-- Whether the matrix verb phrase has a noun phrase besides the matrix subject. -/
inductive NounPhrase where
  /-- absent: it has none -/
  | absent
  /-- present: it has one -/
  | present
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `nounPhrase`. -/
def nounPhrase (e : Datum) : Option NounPhrase :=
  e.parse? "nounPhrase" [("absent", .absent), ("present", .present)]

/-- The position of the object in a clause with movement out of the subject. -/
inductive ObjectPosition where
  /-- in situ: after the subject -/
  | inSitu
  /-- scrambled: before the subject -/
  | scrambled
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `object`. -/
def object (e : Datum) : Option ObjectPosition :=
  e.parse? "object" [("in situ", .inSitu), ("scrambled", .scrambled)]

/-- The adjunct clauses of a sentence with several, from the innermost, by whether each has a parasitic gap. -/
inductive Adjuncts where
  /-- gap, gap: a gap in both -/
  | gapGap
  /-- none, gap: a gap in the outer one -/
  | noneGap
  /-- gap, none: a gap in the inner one -/
  | gapNone
  /-- gap, none, gap: a gap in the innermost and the outermost of three -/
  | gapNoneGap
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `adjuncts`. -/
def adjuncts (e : Datum) : Option Adjuncts :=
  e.parse? "adjuncts" [("gap, gap", .gapGap), ("none, gap", .noneGap), ("gap, none", .gapNone),
    ("gap, none, gap", .gapNoneGap)]

/-- The paper's sentences with dependencies into adjunct clauses and subjects. -/
inductive Example where
  | ex_3a
  | ex_3b
  | ex_4a
  | ex_4b
  | ex_6a
  | ex_6b
  | ex_12
  | ex_39
  | ex_8a
  | ex_8b
  | ex_9a
  | ex_9b
  | fn2_i_a
  | fn2_i_b
  | fn2_ii_a
  | fn2_ii_b
  | ex_45a
  | ex_40
  | ex_43a
  | ex_43b
  | fn18
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_3a, .ex_3b, .ex_4a, .ex_4b, .ex_6a, .ex_6b, .ex_12, .ex_39, .ex_8a, .ex_8b, .ex_9a,
    .ex_9b, .fn2_i_a, .fn2_i_b, .fn2_ii_a, .fn2_ii_b, .ex_45a, .ex_40, .ex_43a, .ex_43b, .fn18]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_3a => _root_.NewmanBranan2026.Examples.ex_3a
  | .ex_3b => _root_.NewmanBranan2026.Examples.ex_3b
  | .ex_4a => _root_.NewmanBranan2026.Examples.ex_4a
  | .ex_4b => _root_.NewmanBranan2026.Examples.ex_4b
  | .ex_6a => _root_.NewmanBranan2026.Examples.ex_6a
  | .ex_6b => _root_.NewmanBranan2026.Examples.ex_6b
  | .ex_12 => _root_.NewmanBranan2026.Examples.ex_12
  | .ex_39 => _root_.NewmanBranan2026.Examples.ex_39
  | .ex_8a => _root_.NewmanBranan2026.Examples.ex_8a
  | .ex_8b => _root_.NewmanBranan2026.Examples.ex_8b
  | .ex_9a => _root_.NewmanBranan2026.Examples.ex_9a
  | .ex_9b => _root_.NewmanBranan2026.Examples.ex_9b
  | .fn2_i_a => _root_.NewmanBranan2026.Examples.fn2_i_a
  | .fn2_i_b => _root_.NewmanBranan2026.Examples.fn2_i_b
  | .fn2_ii_a => _root_.NewmanBranan2026.Examples.fn2_ii_a
  | .fn2_ii_b => _root_.NewmanBranan2026.Examples.fn2_ii_b
  | .ex_45a => _root_.NewmanBranan2026.Examples.ex_45a
  | .ex_40 => _root_.NewmanBranan2026.Examples.ex_40
  | .ex_43a => _root_.NewmanBranan2026.Examples.ex_43a
  | .ex_43b => _root_.NewmanBranan2026.Examples.ex_43b
  | .fn18 => _root_.NewmanBranan2026.Examples.fn18

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.NewmanBranan2026.Examples.all := rfl

/-- The value the example records under `control`. -/
def Example.control : Example → Option Control
  | .ex_3a => some .obligatory
  | .ex_3b => some .nonobligatory
  | .ex_4a => some .obligatory
  | .ex_4b => some .nonobligatory
  | .ex_6a => some .obligatory
  | .ex_6b => some .nonobligatory
  | .ex_12 => some .obligatory
  | .ex_39 => some .nonobligatory
  | .ex_8a => none
  | .ex_8b => none
  | .ex_9a => none
  | .ex_9b => none
  | .fn2_i_a => none
  | .fn2_i_b => none
  | .fn2_ii_a => none
  | .fn2_ii_b => none
  | .ex_45a => none
  | .ex_40 => none
  | .ex_43a => none
  | .ex_43b => none
  | .fn18 => none

theorem Example.control_datum :
    ∀ x : Example, _root_.NewmanBranan2026.Examples.control x.datum = x.control := by
  decide +kernel

/-- The value the example records under `dependency`. -/
def Example.dependency : Example → Option Dependency
  | .ex_3a => some .none
  | .ex_3b => some .none
  | .ex_4a => some .wh
  | .ex_4b => some .wh
  | .ex_6a => some .parasiticGap
  | .ex_6b => some .parasiticGap
  | .ex_12 => some .parasiticGap
  | .ex_39 => some .none
  | .ex_8a => none
  | .ex_8b => none
  | .ex_9a => none
  | .ex_9b => none
  | .fn2_i_a => none
  | .fn2_i_b => none
  | .fn2_ii_a => none
  | .fn2_ii_b => none
  | .ex_45a => none
  | .ex_40 => none
  | .ex_43a => none
  | .ex_43b => none
  | .fn18 => none

theorem Example.dependency_datum :
    ∀ x : Example, _root_.NewmanBranan2026.Examples.dependency x.datum = x.dependency := by
  decide +kernel

/-- The value the example records under `nounPhrase`. -/
def Example.nounPhrase : Example → Option NounPhrase
  | .ex_3a => some .absent
  | .ex_3b => some .absent
  | .ex_4a => some .absent
  | .ex_4b => some .absent
  | .ex_6a => some .present
  | .ex_6b => some .present
  | .ex_12 => some .present
  | .ex_39 => some .present
  | .ex_8a => none
  | .ex_8b => none
  | .ex_9a => none
  | .ex_9b => none
  | .fn2_i_a => none
  | .fn2_i_b => none
  | .fn2_ii_a => none
  | .fn2_ii_b => none
  | .ex_45a => none
  | .ex_40 => none
  | .ex_43a => none
  | .ex_43b => none
  | .fn18 => none

theorem Example.nounPhrase_datum :
    ∀ x : Example, _root_.NewmanBranan2026.Examples.nounPhrase x.datum = x.nounPhrase := by
  decide +kernel

/-- The value the example records under `object`. -/
def Example.object : Example → Option ObjectPosition
  | .ex_3a => none
  | .ex_3b => none
  | .ex_4a => none
  | .ex_4b => none
  | .ex_6a => none
  | .ex_6b => none
  | .ex_12 => none
  | .ex_39 => none
  | .ex_8a => some .inSitu
  | .ex_8b => some .scrambled
  | .ex_9a => some .inSitu
  | .ex_9b => some .scrambled
  | .fn2_i_a => some .inSitu
  | .fn2_i_b => some .scrambled
  | .fn2_ii_a => some .inSitu
  | .fn2_ii_b => some .scrambled
  | .ex_45a => some .scrambled
  | .ex_40 => none
  | .ex_43a => none
  | .ex_43b => none
  | .fn18 => none

theorem Example.object_datum :
    ∀ x : Example, _root_.NewmanBranan2026.Examples.object x.datum = x.object := by
  decide +kernel

/-- The value the example records under `adjuncts`. -/
def Example.adjuncts : Example → Option Adjuncts
  | .ex_3a => none
  | .ex_3b => none
  | .ex_4a => none
  | .ex_4b => none
  | .ex_6a => none
  | .ex_6b => none
  | .ex_12 => none
  | .ex_39 => none
  | .ex_8a => none
  | .ex_8b => none
  | .ex_9a => none
  | .ex_9b => none
  | .fn2_i_a => none
  | .fn2_i_b => none
  | .fn2_ii_a => none
  | .fn2_ii_b => none
  | .ex_45a => none
  | .ex_40 => some .gapGap
  | .ex_43a => some .noneGap
  | .ex_43b => some .gapNone
  | .fn18 => some .gapNoneGap

theorem Example.adjuncts_datum :
    ∀ x : Example, _root_.NewmanBranan2026.Examples.adjuncts x.datum = x.adjuncts := by
  decide +kernel

end NewmanBranan2026.Examples
