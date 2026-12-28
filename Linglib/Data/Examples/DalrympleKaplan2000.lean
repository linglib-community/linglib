module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `DalrympleKaplan2000` — typed example data

Auto-generated from `Linglib/Data/Examples/DalrympleKaplan2000.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace DalrympleKaplan2000.Examples`.
-/

@[expose] public section

namespace DalrympleKaplan2000.Examples

def ex_17 : Datum :=
  { id := "dalrymplekaplan2000_17"
    source := ⟨"dalrymple-kaplan-2000", "(17)"⟩
    language := "stan1295"
    primaryText := "Ich habe gegessen was übrig war."
    glossedWords := [⟨['I', 'c', 'h'], ['I'], [⟨['I', 'c', 'h'], ['I'], none⟩]⟩, ⟨['h', 'a', 'b', 'e'], ['h', 'a', 'v', 'e'], [⟨['h', 'a', 'b', 'e'], ['h', 'a', 'v', 'e'], none⟩]⟩, ⟨['g', 'e', 'g', 'e', 's', 's', 'e', 'n'], ['e', 'a', 't', 'e', 'n'], [⟨['g', 'e', 'g', 'e', 's', 's', 'e', 'n'], ['e', 'a', 't', 'e', 'n'], none⟩]⟩, ⟨['w', 'a', 's'], ['w', 'h', 'a', 't'], [⟨['w', 'a', 's'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['ü', 'b', 'r', 'i', 'g'], ['l', 'e', 'f', 't'], [⟨['ü', 'b', 'r', 'i', 'g'], ['l', 'e', 'f', 't'], none⟩]⟩, ⟨['w', 'a', 'r'], ['w', 'a', 's'], [⟨['w', 'a', 'r'], ['w', 'a', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "3"), ("requirements", "ACC by gegessen, NOM by übrig war")] }

def ex_32 : Datum :=
  { id := "dalrymplekaplan2000_32"
    source := ⟨"dalrymple-kaplan-2000", "(32)"⟩
    language := "stan1295"
    primaryText := "Wem du vertraust muss klug sein."
    glossedWords := [⟨['W', 'e', 'm'], ['w', 'h', 'o'], [⟨['W', 'e', 'm'], ['w', 'h', 'o'], none⟩]⟩, ⟨['d', 'u'], ['y', 'o', 'u'], [⟨['d', 'u'], ['y', 'o', 'u'], none⟩]⟩, ⟨['v', 'e', 'r', 't', 'r', 'a', 'u', 's', 't'], ['t', 'r', 'u', 's', 't'], [⟨['v', 'e', 'r', 't', 'r', 'a', 'u', 's', 't'], ['t', 'r', 'u', 's', 't'], none⟩]⟩, ⟨['m', 'u', 's', 's'], ['m', 'u', 's', 't'], [⟨['m', 'u', 's', 's'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['k', 'l', 'u', 'g'], ['c', 'l', 'e', 'v', 'e', 'r'], [⟨['k', 'l', 'u', 'g'], ['c', 'l', 'e', 'v', 'e', 'r'], none⟩]⟩, ⟨['s', 'e', 'i', 'n'], ['b', 'e'], [⟨['s', 'e', 'i', 'n'], ['b', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "4.1"), ("requirements", "DAT by vertraust, NOM by muss")] }

def ex_40 : Datum :=
  { id := "dalrymplekaplan2000_40"
    source := ⟨"dyla-1984", "p. 701"⟩
    language := "poli1260"
    primaryText := "Kogo Janek lubi a Jerzy nienawidzi?"
    glossedWords := [⟨['K', 'o', 'g', 'o'], ['w', 'h', 'o'], [⟨['K', 'o', 'g', 'o'], ['w', 'h', 'o'], none⟩]⟩, ⟨['J', 'a', 'n', 'e', 'k'], ['J', 'a', 'n', 'e', 'k'], [⟨['J', 'a', 'n', 'e', 'k'], ['J', 'a', 'n', 'e', 'k'], none⟩]⟩, ⟨['l', 'u', 'b', 'i'], ['l', 'i', 'k', 'e', 's'], [⟨['l', 'u', 'b', 'i'], ['l', 'i', 'k', 'e', 's'], none⟩]⟩, ⟨['a'], ['a', 'n', 'd'], [⟨['a'], ['a', 'n', 'd'], none⟩]⟩, ⟨['J', 'e', 'r', 'z', 'y'], ['J', 'e', 'r', 'z', 'y'], [⟨['J', 'e', 'r', 'z', 'y'], ['J', 'e', 'r', 'z', 'y'], none⟩]⟩, ⟨['n', 'i', 'e', 'n', 'a', 'w', 'i', 'd', 'z', 'i'], ['h', 'a', 't', 'e', 's'], [⟨['n', 'i', 'e', 'n', 'a', 'w', 'i', 'd', 'z', 'i'], ['h', 'a', 't', 'e', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.3"), ("requirements", "ACC by lubi, GEN by nienawidzi")] }

def ex_41 : Datum :=
  { id := "dalrymplekaplan2000_41"
    source := ⟨"dalrymple-kaplan-2000", "(41)"⟩
    language := "poli1260"
    primaryText := "Co Janek lubi a Jerzy nienawidzi?"
    glossedWords := [⟨['C', 'o'], ['w', 'h', 'a', 't'], [⟨['C', 'o'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'a', 'n', 'e', 'k'], ['J', 'a', 'n', 'e', 'k'], [⟨['J', 'a', 'n', 'e', 'k'], ['J', 'a', 'n', 'e', 'k'], none⟩]⟩, ⟨['l', 'u', 'b', 'i'], ['l', 'i', 'k', 'e', 's'], [⟨['l', 'u', 'b', 'i'], ['l', 'i', 'k', 'e', 's'], none⟩]⟩, ⟨['a'], ['a', 'n', 'd'], [⟨['a'], ['a', 'n', 'd'], none⟩]⟩, ⟨['J', 'e', 'r', 'z', 'y'], ['J', 'e', 'r', 'z', 'y'], [⟨['J', 'e', 'r', 'z', 'y'], ['J', 'e', 'r', 'z', 'y'], none⟩]⟩, ⟨['n', 'i', 'e', 'n', 'a', 'w', 'i', 'd', 'z', 'i'], ['h', 'a', 't', 'e', 's'], [⟨['n', 'i', 'e', 'n', 'a', 'w', 'i', 'd', 'z', 'i'], ['h', 'a', 't', 'e', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "4.3"), ("requirements", "ACC by lubi, GEN by nienawidzi")] }

def ex_47 : Datum :=
  { id := "dalrymplekaplan2000_47"
    source := ⟨"pullum-zwicky-1986", "p. 761"⟩
    language := "stan1293"
    primaryText := "I certainly will, and you already have, clarify the situation with respect to the budget."
    judgment := .ungrammatical
    paperFeatures := [("section", "4.3"), ("requirements", "BASE by will, PPART by have")] }

def ex_48 : Datum :=
  { id := "dalrymplekaplan2000_48"
    source := ⟨"pullum-zwicky-1986", "p. 761"⟩
    language := "stan1293"
    primaryText := "I certainly will, and you already have, clarified the situation with respect to the budget."
    judgment := .ungrammatical
    paperFeatures := [("section", "4.3"), ("requirements", "BASE by will, PPART by have")] }

def ex_49 : Datum :=
  { id := "dalrymplekaplan2000_49"
    source := ⟨"dalrymple-kaplan-2000", "(49)"⟩
    language := "stan1293"
    primaryText := "I certainly will, and you already have, set the record straight with respect to the budget."
    judgment := .acceptable
    paperFeatures := [("section", "4.3"), ("requirements", "BASE by will, PPART by have")] }

def ex_53a : Datum :=
  { id := "dalrymplekaplan2000_53a"
    source := ⟨"voeltz-1971", "Xhosa coordination"⟩
    language := "xhos1239"
    primaryText := "Igqira nesanuse ayagoduka."
    glossedWords := [⟨['I', 'g', 'q', 'i', 'r', 'a'], ['d', 'o', 'c', 't', 'o', 'r'], [⟨['I', 'g', 'q', 'i', 'r', 'a'], ['d', 'o', 'c', 't', 'o', 'r'], none⟩]⟩, ⟨['n', 'e', 's', 'a', 'n', 'u', 's', 'e'], ['a', 'n', 'd', '.', 'd', 'i', 'v', 'i', 'n', 'e', 'r'], [⟨['n', 'e', 's', 'a', 'n', 'u', 's', 'e'], ['a', 'n', 'd', '.', 'd', 'i', 'v', 'i', 'n', 'e', 'r'], none⟩]⟩, ⟨['a', 'y', 'a', 'g', 'o', 'd', 'u', 'k', 'a'], ['g', 'o', '.', 'h', 'o', 'm', 'e'], [⟨['a', 'y', 'a', 'g', 'o', 'd', 'u', 'k', 'a'], ['g', 'o', '.', 'h', 'o', 'm', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "4.4"), ("classes", "5/6 and 7/8"), ("requirement", "class 5/6")] }

def ex_53b : Datum :=
  { id := "dalrymplekaplan2000_53b"
    source := ⟨"voeltz-1971", "Xhosa coordination"⟩
    language := "xhos1239"
    primaryText := "Igqira nesanuse ziyagoduka."
    glossedWords := [⟨['I', 'g', 'q', 'i', 'r', 'a'], ['d', 'o', 'c', 't', 'o', 'r'], [⟨['I', 'g', 'q', 'i', 'r', 'a'], ['d', 'o', 'c', 't', 'o', 'r'], none⟩]⟩, ⟨['n', 'e', 's', 'a', 'n', 'u', 's', 'e'], ['a', 'n', 'd', '.', 'd', 'i', 'v', 'i', 'n', 'e', 'r'], [⟨['n', 'e', 's', 'a', 'n', 'u', 's', 'e'], ['a', 'n', 'd', '.', 'd', 'i', 'v', 'i', 'n', 'e', 'r'], none⟩]⟩, ⟨['z', 'i', 'y', 'a', 'g', 'o', 'd', 'u', 'k', 'a'], ['g', 'o', '.', 'h', 'o', 'm', 'e'], [⟨['z', 'i', 'y', 'a', 'g', 'o', 'd', 'u', 'k', 'a'], ['g', 'o', '.', 'h', 'o', 'm', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "4.4"), ("classes", "5/6 and 7/8"), ("requirement", "class 7/8")] }

def ex_54 : Datum :=
  { id := "dalrymplekaplan2000_54"
    source := ⟨"voeltz-1971", "Xhosa coordination"⟩
    language := "xhos1239"
    primaryText := "Izandla neendlebe zibomvu."
    glossedWords := [⟨['I', 'z', 'a', 'n', 'd', 'l', 'a'], ['h', 'a', 'n', 'd', 's'], [⟨['I', 'z', 'a', 'n', 'd', 'l', 'a'], ['h', 'a', 'n', 'd', 's'], none⟩]⟩, ⟨['n', 'e', 'e', 'n', 'd', 'l', 'e', 'b', 'e'], ['a', 'n', 'd', '.', 'e', 'a', 'r', 's'], [⟨['n', 'e', 'e', 'n', 'd', 'l', 'e', 'b', 'e'], ['a', 'n', 'd', '.', 'e', 'a', 'r', 's'], none⟩]⟩, ⟨['z', 'i', 'b', 'o', 'm', 'v', 'u'], ['a', 'r', 'e', '.', 'r', 'e', 'd'], [⟨['z', 'i', 'b', 'o', 'm', 'v', 'u'], ['a', 'r', 'e', '.', 'r', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.4"), ("classes", "7/8 and 9/10"), ("requirement", "class in {7/8, 9/10}")] }

def ex_57 : Datum :=
  { id := "dalrymplekaplan2000_57"
    source := ⟨"corbett-1991", "pp. 276ff."⟩
    language := "nyan1308"
    primaryText := "ma-lalanje ndi ma-samba a-kubvunda."
    glossedWords := [⟨['m', 'a', '-', 'l', 'a', 'l', 'a', 'n', 'j', 'e'], ['o', 'r', 'a', 'n', 'g', 'e'], []⟩, ⟨['n', 'd', 'i'], ['a', 'n', 'd'], [⟨['n', 'd', 'i'], ['a', 'n', 'd'], none⟩]⟩, ⟨['m', 'a', '-', 's', 'a', 'm', 'b', 'a'], ['l', 'e', 'a', 'f'], []⟩, ⟨['a', '-', 'k', 'u', 'b', 'v', 'u', 'n', 'd', 'a'], ['a', 'r', 'e', '.', 'r', 'o', 't', 't', 'i', 'n', 'g'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.4"), ("classes", "6 and 6"), ("requirement", "class in {2, 6}")] }

def ex_58 : Datum :=
  { id := "dalrymplekaplan2000_58"
    source := ⟨"corbett-1991", "pp. 276ff."⟩
    language := "nyan1308"
    primaryText := "a-mphaka ndi a-galu a-kuthamanga."
    glossedWords := [⟨['a', '-', 'm', 'p', 'h', 'a', 'k', 'a'], ['c', 'a', 't'], []⟩, ⟨['n', 'd', 'i'], ['a', 'n', 'd'], [⟨['n', 'd', 'i'], ['a', 'n', 'd'], none⟩]⟩, ⟨['a', '-', 'g', 'a', 'l', 'u'], ['d', 'o', 'g'], []⟩, ⟨['a', '-', 'k', 'u', 't', 'h', 'a', 'm', 'a', 'n', 'g', 'a'], ['a', 'r', 'e', '.', 'r', 'u', 'n', 'n', 'i', 'n', 'g'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.4"), ("classes", "2 and 2"), ("requirement", "class in {2, 6}")] }

def ex_59 : Datum :=
  { id := "dalrymplekaplan2000_59"
    source := ⟨"corbett-1991", "pp. 276ff."⟩
    language := "nyan1308"
    primaryText := "a-mphaka ndi ma-lalanje a-li uko."
    glossedWords := [⟨['a', '-', 'm', 'p', 'h', 'a', 'k', 'a'], ['c', 'a', 't'], []⟩, ⟨['n', 'd', 'i'], ['a', 'n', 'd'], [⟨['n', 'd', 'i'], ['a', 'n', 'd'], none⟩]⟩, ⟨['m', 'a', '-', 'l', 'a', 'l', 'a', 'n', 'j', 'e'], ['o', 'r', 'a', 'n', 'g', 'e'], []⟩, ⟨['a', '-', 'l', 'i'], ['b', 'e'], []⟩, ⟨['u', 'k', 'o'], ['t', 'h', 'e', 'r', 'e'], [⟨['u', 'k', 'o'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.4"), ("classes", "2 and 6"), ("requirement", "class in {2, 6}")] }

def ex_61 : Datum :=
  { id := "dalrymplekaplan2000_61"
    source := ⟨"eisenberg-1973", "right node raising"⟩
    language := "stan1295"
    primaryText := "weil wir das Haus und die Müllers den Garten kaufen"
    glossedWords := [⟨['w', 'e', 'i', 'l'], ['b', 'e', 'c', 'a', 'u', 's', 'e'], [⟨['w', 'e', 'i', 'l'], ['b', 'e', 'c', 'a', 'u', 's', 'e'], none⟩]⟩, ⟨['w', 'i', 'r'], ['w', 'e'], [⟨['w', 'i', 'r'], ['w', 'e'], none⟩]⟩, ⟨['d', 'a', 's'], ['t', 'h', 'e'], [⟨['d', 'a', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['H', 'a', 'u', 's'], ['h', 'o', 'u', 's', 'e'], [⟨['H', 'a', 'u', 's'], ['h', 'o', 'u', 's', 'e'], none⟩]⟩, ⟨['u', 'n', 'd'], ['a', 'n', 'd'], [⟨['u', 'n', 'd'], ['a', 'n', 'd'], none⟩]⟩, ⟨['d', 'i', 'e'], ['t', 'h', 'e'], [⟨['d', 'i', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['M', 'ü', 'l', 'l', 'e', 'r', 's'], ['M', 'ü', 'l', 'l', 'e', 'r', 's'], [⟨['M', 'ü', 'l', 'l', 'e', 'r', 's'], ['M', 'ü', 'l', 'l', 'e', 'r', 's'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['G', 'a', 'r', 't', 'e', 'n'], ['g', 'a', 'r', 'd', 'e', 'n'], [⟨['G', 'a', 'r', 't', 'e', 'n'], ['g', 'a', 'r', 'd', 'e', 'n'], none⟩]⟩, ⟨['k', 'a', 'u', 'f', 'e', 'n'], ['b', 'u', 'y'], [⟨['k', 'a', 'u', 'f', 'e', 'n'], ['b', 'u', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.4"), ("subjects", "1PL and 3PL"), ("requirement", "person in {1, 3}")] }

def ex_64 : Datum :=
  { id := "dalrymplekaplan2000_64"
    source := ⟨"pullum-zwicky-1986", "p. 771"⟩
    method := some .elicitation
    language := "stan1295"
    primaryText := "weil ihr das Haus und Franz den Garten kauft"
    glossedWords := [⟨['w', 'e', 'i', 'l'], ['b', 'e', 'c', 'a', 'u', 's', 'e'], [⟨['w', 'e', 'i', 'l'], ['b', 'e', 'c', 'a', 'u', 's', 'e'], none⟩]⟩, ⟨['i', 'h', 'r'], ['y', 'o', 'u'], [⟨['i', 'h', 'r'], ['y', 'o', 'u'], none⟩]⟩, ⟨['d', 'a', 's'], ['t', 'h', 'e'], [⟨['d', 'a', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['H', 'a', 'u', 's'], ['h', 'o', 'u', 's', 'e'], [⟨['H', 'a', 'u', 's'], ['h', 'o', 'u', 's', 'e'], none⟩]⟩, ⟨['u', 'n', 'd'], ['a', 'n', 'd'], [⟨['u', 'n', 'd'], ['a', 'n', 'd'], none⟩]⟩, ⟨['F', 'r', 'a', 'n', 'z'], ['F', 'r', 'a', 'n', 'z'], [⟨['F', 'r', 'a', 'n', 'z'], ['F', 'r', 'a', 'n', 'z'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['G', 'a', 'r', 't', 'e', 'n'], ['g', 'a', 'r', 'd', 'e', 'n'], [⟨['G', 'a', 'r', 't', 'e', 'n'], ['g', 'a', 'r', 'd', 'e', 'n'], none⟩]⟩, ⟨['k', 'a', 'u', 'f', 't'], ['b', 'u', 'y'], [⟨['k', 'a', 'u', 'f', 't'], ['b', 'u', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.4"), ("subjects", "2PL and 3SG"), ("requirement", "cell in {2PL, 3SG}")] }

def ex_71 : Datum :=
  { id := "dalrymplekaplan2000_71"
    source := ⟨"dalrymple-kaplan-2000", "(71)"⟩
    language := "stan1288"
    primaryText := "José y yo hablamos."
    glossedWords := [⟨['J', 'o', 's', 'é'], ['J', 'o', 's', 'é'], [⟨['J', 'o', 's', 'é'], ['J', 'o', 's', 'é'], none⟩]⟩, ⟨['y'], ['a', 'n', 'd'], [⟨['y'], ['a', 'n', 'd'], none⟩]⟩, ⟨['y', 'o'], ['I'], [⟨['y', 'o'], ['I'], none⟩]⟩, ⟨['h', 'a', 'b', 'l', 'a', 'm', 'o', 's'], ['s', 'p', 'e', 'a', 'k', '.', '1', 'P', 'L'], [⟨['h', 'a', 'b', 'l', 'a', 'm', 'o', 's'], ['s', 'p', 'e', 'a', 'k', '.', '1', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "5"), ("clusivity", "no"), ("conjunct person", "3"), ("conjunct person", "1"), ("agreement person", "1")] }

def ex_71b : Datum :=
  { id := "dalrymplekaplan2000_71b"
    source := ⟨"dalrymple-kaplan-2000", "(71)"⟩
    language := "stan1288"
    primaryText := "José y yo habláis."
    glossedWords := [⟨['J', 'o', 's', 'é'], ['J', 'o', 's', 'é'], [⟨['J', 'o', 's', 'é'], ['J', 'o', 's', 'é'], none⟩]⟩, ⟨['y'], ['a', 'n', 'd'], [⟨['y'], ['a', 'n', 'd'], none⟩]⟩, ⟨['y', 'o'], ['I'], [⟨['y', 'o'], ['I'], none⟩]⟩, ⟨['h', 'a', 'b', 'l', 'á', 'i', 's'], ['s', 'p', 'e', 'a', 'k', '.', '2', 'P', 'L'], [⟨['h', 'a', 'b', 'l', 'á', 'i', 's'], ['s', 'p', 'e', 'a', 'k', '.', '2', 'P', 'L'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "5"), ("clusivity", "no"), ("conjunct person", "3"), ("conjunct person", "1"), ("agreement person", "2")] }

def ex_71c : Datum :=
  { id := "dalrymplekaplan2000_71c"
    source := ⟨"dalrymple-kaplan-2000", "(71)"⟩
    language := "stan1288"
    primaryText := "José y yo hablan."
    glossedWords := [⟨['J', 'o', 's', 'é'], ['J', 'o', 's', 'é'], [⟨['J', 'o', 's', 'é'], ['J', 'o', 's', 'é'], none⟩]⟩, ⟨['y'], ['a', 'n', 'd'], [⟨['y'], ['a', 'n', 'd'], none⟩]⟩, ⟨['y', 'o'], ['I'], [⟨['y', 'o'], ['I'], none⟩]⟩, ⟨['h', 'a', 'b', 'l', 'a', 'n'], ['s', 'p', 'e', 'a', 'k', '.', '3', 'P', 'L'], [⟨['h', 'a', 'b', 'l', 'a', 'n'], ['s', 'p', 'e', 'a', 'k', '.', '3', 'P', 'L'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "5"), ("clusivity", "no"), ("conjunct person", "3"), ("conjunct person", "1"), ("agreement person", "3")] }

def ex_76 : Datum :=
  { id := "dalrymplekaplan2000_76"
    source := ⟨"corbett-1983", "p. 178"⟩
    language := "slov1269"
    primaryText := "Ja a ty sme bratia."
    glossedWords := [⟨['J', 'a'], ['I'], [⟨['J', 'a'], ['I'], none⟩]⟩, ⟨['a'], ['a', 'n', 'd'], [⟨['a'], ['a', 'n', 'd'], none⟩]⟩, ⟨['t', 'y'], ['y', 'o', 'u'], [⟨['t', 'y'], ['y', 'o', 'u'], none⟩]⟩, ⟨['s', 'm', 'e'], ['a', 'r', 'e', '.', '1', 'P', 'L'], [⟨['s', 'm', 'e'], ['a', 'r', 'e', '.', '1', 'P', 'L'], none⟩]⟩, ⟨['b', 'r', 'a', 't', 'i', 'a'], ['b', 'r', 'o', 't', 'h', 'e', 'r', 's'], [⟨['b', 'r', 'a', 't', 'i', 'a'], ['b', 'r', 'o', 't', 'h', 'e', 'r', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "6"), ("clusivity", "no"), ("conjunct person", "1"), ("conjunct person", "2"), ("agreement person", "1")] }

def ex_81 : Datum :=
  { id := "dalrymplekaplan2000_81"
    source := ⟨"dalrymple-kaplan-2000", "(81)"⟩
    language := "pula1262"
    primaryText := "an e Bill kö Afriki djodu-don."
    glossedWords := [⟨['a', 'n'], ['y', 'o', 'u'], [⟨['a', 'n'], ['y', 'o', 'u'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], none⟩]⟩, ⟨['k', 'ö'], ['i', 'n'], [⟨['k', 'ö'], ['i', 'n'], none⟩]⟩, ⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], [⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], none⟩]⟩, ⟨['d', 'j', 'o', 'd', 'u', '-', 'd', 'o', 'n'], ['l', 'i', 'v', 'e', '.', '2', 'P', 'L'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "6.1"), ("clusivity", "yes"), ("conjunct person", "2"), ("conjunct person", "3"), ("agreement person", "2")] }

def ex_82 : Datum :=
  { id := "dalrymplekaplan2000_82"
    source := ⟨"dalrymple-kaplan-2000", "(82)"⟩
    language := "pula1262"
    primaryText := "Bill e George kö Afriki bè-djodi."
    glossedWords := [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['G', 'e', 'o', 'r', 'g', 'e'], ['G', 'e', 'o', 'r', 'g', 'e'], [⟨['G', 'e', 'o', 'r', 'g', 'e'], ['G', 'e', 'o', 'r', 'g', 'e'], none⟩]⟩, ⟨['k', 'ö'], ['i', 'n'], [⟨['k', 'ö'], ['i', 'n'], none⟩]⟩, ⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], [⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], none⟩]⟩, ⟨['b', 'è', '-', 'd', 'j', 'o', 'd', 'i'], ['l', 'i', 'v', 'e', '.', '3', 'P', 'L'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "6.1"), ("clusivity", "yes"), ("conjunct person", "3"), ("conjunct person", "3"), ("agreement person", "3")] }

def ex_83 : Datum :=
  { id := "dalrymplekaplan2000_83"
    source := ⟨"dalrymple-kaplan-2000", "(83)"⟩
    language := "pula1262"
    primaryText := "an e min kö Afriki djodu-dèn."
    glossedWords := [⟨['a', 'n'], ['y', 'o', 'u'], [⟨['a', 'n'], ['y', 'o', 'u'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['m', 'i', 'n'], ['I'], [⟨['m', 'i', 'n'], ['I'], none⟩]⟩, ⟨['k', 'ö'], ['i', 'n'], [⟨['k', 'ö'], ['i', 'n'], none⟩]⟩, ⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], [⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], none⟩]⟩, ⟨['d', 'j', 'o', 'd', 'u', '-', 'd', 'è', 'n'], ['l', 'i', 'v', 'e', '.', '1', 'I', 'N', 'C', 'L', '.', 'P', 'L'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "6.1"), ("clusivity", "yes"), ("conjunct person", "2"), ("conjunct person", "1"), ("agreement person", "1INCL")] }

def ex_84 : Datum :=
  { id := "dalrymplekaplan2000_84"
    source := ⟨"dalrymple-kaplan-2000", "(84)"⟩
    language := "pula1262"
    primaryText := "an e Bill e min kö Afriki djodu-dèn."
    glossedWords := [⟨['a', 'n'], ['y', 'o', 'u'], [⟨['a', 'n'], ['y', 'o', 'u'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['m', 'i', 'n'], ['I'], [⟨['m', 'i', 'n'], ['I'], none⟩]⟩, ⟨['k', 'ö'], ['i', 'n'], [⟨['k', 'ö'], ['i', 'n'], none⟩]⟩, ⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], [⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], none⟩]⟩, ⟨['d', 'j', 'o', 'd', 'u', '-', 'd', 'è', 'n'], ['l', 'i', 'v', 'e', '.', '1', 'I', 'N', 'C', 'L', '.', 'P', 'L'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "6.1"), ("clusivity", "yes"), ("conjunct person", "2"), ("conjunct person", "3"), ("conjunct person", "1"), ("agreement person", "1INCL")] }

def ex_85 : Datum :=
  { id := "dalrymplekaplan2000_85"
    source := ⟨"dalrymple-kaplan-2000", "(85)"⟩
    language := "pula1262"
    primaryText := "Bill e min kö Afriki mèn-djodi."
    glossedWords := [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['m', 'i', 'n'], ['I'], [⟨['m', 'i', 'n'], ['I'], none⟩]⟩, ⟨['k', 'ö'], ['i', 'n'], [⟨['k', 'ö'], ['i', 'n'], none⟩]⟩, ⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], [⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], none⟩]⟩, ⟨['m', 'è', 'n', '-', 'd', 'j', 'o', 'd', 'i'], ['l', 'i', 'v', 'e', '.', '1', 'E', 'X', 'C', 'L', '.', 'P', 'L'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "6.1"), ("clusivity", "yes"), ("conjunct person", "3"), ("conjunct person", "1"), ("agreement person", "1EXCL")] }

def ex_86 : Datum :=
  { id := "dalrymplekaplan2000_86"
    source := ⟨"dalrymple-kaplan-2000", "(86)"⟩
    language := "pula1262"
    primaryText := "Bill e mènèn kö Afriki mèn-djodi."
    glossedWords := [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], none⟩]⟩, ⟨['e'], ['a', 'n', 'd'], [⟨['e'], ['a', 'n', 'd'], none⟩]⟩, ⟨['m', 'è', 'n', 'è', 'n'], ['w', 'e', '.', 'E', 'X', 'C', 'L'], [⟨['m', 'è', 'n', 'è', 'n'], ['w', 'e', '.', 'E', 'X', 'C', 'L'], none⟩]⟩, ⟨['k', 'ö'], ['i', 'n'], [⟨['k', 'ö'], ['i', 'n'], none⟩]⟩, ⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], [⟨['A', 'f', 'r', 'i', 'k', 'i'], ['A', 'f', 'r', 'i', 'c', 'a'], none⟩]⟩, ⟨['m', 'è', 'n', '-', 'd', 'j', 'o', 'd', 'i'], ['l', 'i', 'v', 'e', '.', '1', 'E', 'X', 'C', 'L', '.', 'P', 'L'], []⟩]
    judgment := .acceptable
    paperFeatures := [("section", "6.1"), ("clusivity", "yes"), ("conjunct person", "3"), ("conjunct person", "1EXCL"), ("agreement person", "1EXCL")] }

def ex_95 : Datum :=
  { id := "dalrymplekaplan2000_95"
    source := ⟨"dalrymple-kaplan-2000", "(95)"⟩
    language := "stan1288"
    primaryText := "José y tú habláis."
    glossedWords := [⟨['J', 'o', 's', 'é'], ['J', 'o', 's', 'é'], [⟨['J', 'o', 's', 'é'], ['J', 'o', 's', 'é'], none⟩]⟩, ⟨['y'], ['a', 'n', 'd'], [⟨['y'], ['a', 'n', 'd'], none⟩]⟩, ⟨['t', 'ú'], ['y', 'o', 'u'], [⟨['t', 'ú'], ['y', 'o', 'u'], none⟩]⟩, ⟨['h', 'a', 'b', 'l', 'á', 'i', 's'], ['s', 'p', 'e', 'a', 'k', '.', '2', 'P', 'L'], [⟨['h', 'a', 'b', 'l', 'á', 'i', 's'], ['s', 'p', 'e', 'a', 'k', '.', '2', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "6.4"), ("clusivity", "no"), ("conjunct person", "3"), ("conjunct person", "2"), ("agreement person", "2")] }

def ex_107 : Datum :=
  { id := "dalrymplekaplan2000_107"
    source := ⟨"dalrymple-kaplan-2000", "(107)"⟩
    language := "hind1269"
    primaryText := "meraa kuttaa aur merii billii mere saath gʰar mẽ rahte hãĩ."
    glossedWords := [⟨['m', 'e', 'r', 'a', 'a'], ['m', 'y'], [⟨['m', 'e', 'r', 'a', 'a'], ['m', 'y'], none⟩]⟩, ⟨['k', 'u', 't', 't', 'a', 'a'], ['d', 'o', 'g'], [⟨['k', 'u', 't', 't', 'a', 'a'], ['d', 'o', 'g'], none⟩]⟩, ⟨['a', 'u', 'r'], ['a', 'n', 'd'], [⟨['a', 'u', 'r'], ['a', 'n', 'd'], none⟩]⟩, ⟨['m', 'e', 'r', 'i', 'i'], ['m', 'y'], [⟨['m', 'e', 'r', 'i', 'i'], ['m', 'y'], none⟩]⟩, ⟨['b', 'i', 'l', 'l', 'i', 'i'], ['c', 'a', 't'], [⟨['b', 'i', 'l', 'l', 'i', 'i'], ['c', 'a', 't'], none⟩]⟩, ⟨['m', 'e', 'r', 'e', ' ', 's', 'a', 'a', 't', 'h'], ['w', 'i', 't', 'h', ' ', 'm', 'e'], [⟨['m', 'e', 'r', 'e', ' ', 's', 'a', 'a', 't', 'h'], ['w', 'i', 't', 'h', ' ', 'm', 'e'], none⟩]⟩, ⟨['g', 'ʰ', 'a', 'r'], ['h', 'o', 'u', 's', 'e'], [⟨['g', 'ʰ', 'a', 'r'], ['h', 'o', 'u', 's', 'e'], none⟩]⟩, ⟨['m', 'ẽ'], ['L', 'O', 'C'], [⟨['m', 'ẽ'], ['L', 'O', 'C'], none⟩]⟩, ⟨['r', 'a', 'h', 't', 'e', ' ', 'h', 'ã', 'ĩ'], ['l', 'i', 'v', 'e', '.', 'M', 'A', 'S', 'C'], [⟨['r', 'a', 'h', 't', 'e', ' ', 'h', 'ã', 'ĩ'], ['l', 'i', 'v', 'e', '.', 'M', 'A', 'S', 'C'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7.1"), ("conjuncts", "MASC and FEM"), ("agreement", "MASC")] }

def ex_108 : Datum :=
  { id := "dalrymplekaplan2000_108"
    source := ⟨"dalrymple-kaplan-2000", "(108)"⟩
    language := "hind1269"
    primaryText := "yah laṛki aur uski mãã dilli mẽ rahtii hãĩ."
    glossedWords := [⟨['y', 'a', 'h'], ['t', 'h', 'i', 's'], [⟨['y', 'a', 'h'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['l', 'a', 'ṛ', 'k', 'i'], ['g', 'i', 'r', 'l'], [⟨['l', 'a', 'ṛ', 'k', 'i'], ['g', 'i', 'r', 'l'], none⟩]⟩, ⟨['a', 'u', 'r'], ['a', 'n', 'd'], [⟨['a', 'u', 'r'], ['a', 'n', 'd'], none⟩]⟩, ⟨['u', 's', 'k', 'i'], ['h', 'e', 'r'], [⟨['u', 's', 'k', 'i'], ['h', 'e', 'r'], none⟩]⟩, ⟨['m', 'ã', 'ã'], ['m', 'o', 't', 'h', 'e', 'r'], [⟨['m', 'ã', 'ã'], ['m', 'o', 't', 'h', 'e', 'r'], none⟩]⟩, ⟨['d', 'i', 'l', 'l', 'i'], ['D', 'e', 'l', 'h', 'i'], [⟨['d', 'i', 'l', 'l', 'i'], ['D', 'e', 'l', 'h', 'i'], none⟩]⟩, ⟨['m', 'ẽ'], ['L', 'O', 'C'], [⟨['m', 'ẽ'], ['L', 'O', 'C'], none⟩]⟩, ⟨['r', 'a', 'h', 't', 'i', 'i', ' ', 'h', 'ã', 'ĩ'], ['l', 'i', 'v', 'e', '.', 'F', 'E', 'M'], [⟨['r', 'a', 'h', 't', 'i', 'i', ' ', 'h', 'ã', 'ĩ'], ['l', 'i', 'v', 'e', '.', 'F', 'E', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7.1"), ("conjuncts", "FEM and FEM"), ("agreement", "FEM")] }

def ex_115 : Datum :=
  { id := "dalrymplekaplan2000_115"
    source := ⟨"dalrymple-kaplan-2000", "(115)"⟩
    language := "icel1247"
    primaryText := "drengurinn og telpan eru þreytt."
    glossedWords := [⟨['d', 'r', 'e', 'n', 'g', 'u', 'r', 'i', 'n', 'n'], ['t', 'h', 'e', '.', 'b', 'o', 'y'], [⟨['d', 'r', 'e', 'n', 'g', 'u', 'r', 'i', 'n', 'n'], ['t', 'h', 'e', '.', 'b', 'o', 'y'], none⟩]⟩, ⟨['o', 'g'], ['a', 'n', 'd'], [⟨['o', 'g'], ['a', 'n', 'd'], none⟩]⟩, ⟨['t', 'e', 'l', 'p', 'a', 'n'], ['t', 'h', 'e', '.', 'g', 'i', 'r', 'l'], [⟨['t', 'e', 'l', 'p', 'a', 'n'], ['t', 'h', 'e', '.', 'g', 'i', 'r', 'l'], none⟩]⟩, ⟨['e', 'r', 'u'], ['a', 'r', 'e'], [⟨['e', 'r', 'u'], ['a', 'r', 'e'], none⟩]⟩, ⟨['þ', 'r', 'e', 'y', 't', 't'], ['t', 'i', 'r', 'e', 'd', '.', 'N', 'E', 'U', 'T'], [⟨['þ', 'r', 'e', 'y', 't', 't'], ['t', 'i', 'r', 'e', 'd', '.', 'N', 'E', 'U', 'T'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7.2"), ("conjuncts", "MASC and FEM"), ("agreement", "NEUT")] }

def ex_116 : Datum :=
  { id := "dalrymplekaplan2000_116"
    source := ⟨"dalrymple-kaplan-2000", "(116)"⟩
    language := "icel1247"
    primaryText := "maðurinn og barnið eru þreytt."
    glossedWords := [⟨['m', 'a', 'ð', 'u', 'r', 'i', 'n', 'n'], ['t', 'h', 'e', '.', 'm', 'a', 'n'], [⟨['m', 'a', 'ð', 'u', 'r', 'i', 'n', 'n'], ['t', 'h', 'e', '.', 'm', 'a', 'n'], none⟩]⟩, ⟨['o', 'g'], ['a', 'n', 'd'], [⟨['o', 'g'], ['a', 'n', 'd'], none⟩]⟩, ⟨['b', 'a', 'r', 'n', 'i', 'ð'], ['t', 'h', 'e', '.', 'b', 'a', 'b', 'y'], [⟨['b', 'a', 'r', 'n', 'i', 'ð'], ['t', 'h', 'e', '.', 'b', 'a', 'b', 'y'], none⟩]⟩, ⟨['e', 'r', 'u'], ['a', 'r', 'e'], [⟨['e', 'r', 'u'], ['a', 'r', 'e'], none⟩]⟩, ⟨['þ', 'r', 'e', 'y', 't', 't'], ['t', 'i', 'r', 'e', 'd', '.', 'N', 'E', 'U', 'T'], [⟨['þ', 'r', 'e', 'y', 't', 't'], ['t', 'i', 'r', 'e', 'd', '.', 'N', 'E', 'U', 'T'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7.2"), ("conjuncts", "MASC and NEUT"), ("agreement", "NEUT")] }

def ex_117 : Datum :=
  { id := "dalrymplekaplan2000_117"
    source := ⟨"dalrymple-kaplan-2000", "(117)"⟩
    language := "icel1247"
    primaryText := "ég sá á og lamb bæði svört."
    glossedWords := [⟨['é', 'g'], ['I'], [⟨['é', 'g'], ['I'], none⟩]⟩, ⟨['s', 'á'], ['s', 'a', 'w'], [⟨['s', 'á'], ['s', 'a', 'w'], none⟩]⟩, ⟨['á'], ['a', '.', 'e', 'w', 'e'], [⟨['á'], ['a', '.', 'e', 'w', 'e'], none⟩]⟩, ⟨['o', 'g'], ['a', 'n', 'd'], [⟨['o', 'g'], ['a', 'n', 'd'], none⟩]⟩, ⟨['l', 'a', 'm', 'b'], ['a', '.', 'l', 'a', 'm', 'b'], [⟨['l', 'a', 'm', 'b'], ['a', '.', 'l', 'a', 'm', 'b'], none⟩]⟩, ⟨['b', 'æ', 'ð', 'i'], ['b', 'o', 't', 'h'], [⟨['b', 'æ', 'ð', 'i'], ['b', 'o', 't', 'h'], none⟩]⟩, ⟨['s', 'v', 'ö', 'r', 't'], ['b', 'l', 'a', 'c', 'k', '.', 'N', 'E', 'U', 'T'], [⟨['s', 'v', 'ö', 'r', 't'], ['b', 'l', 'a', 'c', 'k', '.', 'N', 'E', 'U', 'T'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7.2"), ("conjuncts", "FEM and NEUT"), ("agreement", "NEUT")] }

def ex_123 : Datum :=
  { id := "dalrymplekaplan2000_123"
    source := ⟨"dalrymple-kaplan-2000", "(123)"⟩
    language := "slov1268"
    primaryText := "To drevo in gnezdo na njem mi bosta ostala v spominu."
    glossedWords := [⟨['T', 'o'], ['t', 'h', 'a', 't'], [⟨['T', 'o'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['d', 'r', 'e', 'v', 'o'], ['t', 'r', 'e', 'e'], [⟨['d', 'r', 'e', 'v', 'o'], ['t', 'r', 'e', 'e'], none⟩]⟩, ⟨['i', 'n'], ['a', 'n', 'd'], [⟨['i', 'n'], ['a', 'n', 'd'], none⟩]⟩, ⟨['g', 'n', 'e', 'z', 'd', 'o'], ['t', 'h', 'e', '.', 'n', 'e', 's', 't'], [⟨['g', 'n', 'e', 'z', 'd', 'o'], ['t', 'h', 'e', '.', 'n', 'e', 's', 't'], none⟩]⟩, ⟨['n', 'a'], ['o', 'n'], [⟨['n', 'a'], ['o', 'n'], none⟩]⟩, ⟨['n', 'j', 'e', 'm'], ['i', 't'], [⟨['n', 'j', 'e', 'm'], ['i', 't'], none⟩]⟩, ⟨['m', 'i'], ['t', 'o', '.', 'm', 'e'], [⟨['m', 'i'], ['t', 'o', '.', 'm', 'e'], none⟩]⟩, ⟨['b', 'o', 's', 't', 'a'], ['w', 'i', 'l', 'l'], [⟨['b', 'o', 's', 't', 'a'], ['w', 'i', 'l', 'l'], none⟩]⟩, ⟨['o', 's', 't', 'a', 'l', 'a'], ['r', 'e', 'm', 'a', 'i', 'n', '.', 'M', 'A', 'S', 'C'], [⟨['o', 's', 't', 'a', 'l', 'a'], ['r', 'e', 'm', 'a', 'i', 'n', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['v'], ['i', 'n'], [⟨['v'], ['i', 'n'], none⟩]⟩, ⟨['s', 'p', 'o', 'm', 'i', 'n', 'u'], ['m', 'e', 'm', 'o', 'r', 'y'], [⟨['s', 'p', 'o', 'm', 'i', 'n', 'u'], ['m', 'e', 'm', 'o', 'r', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7.3"), ("conjuncts", "NEUT and NEUT"), ("agreement", "MASC")] }

def ex_128 : Datum :=
  { id := "dalrymplekaplan2000_128"
    source := ⟨"dalrymple-kaplan-2000", "(128)"⟩
    language := "hind1269"
    primaryText := "wah pahũcaa aur pahũcii."
    glossedWords := [⟨['w', 'a', 'h'], ['h', 'e', '/', 's', 'h', 'e'], [⟨['w', 'a', 'h'], ['h', 'e', '/', 's', 'h', 'e'], none⟩]⟩, ⟨['p', 'a', 'h', 'ũ', 'c', 'a', 'a'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'M', 'A', 'S', 'C'], [⟨['p', 'a', 'h', 'ũ', 'c', 'a', 'a'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['a', 'u', 'r'], ['a', 'n', 'd'], [⟨['a', 'u', 'r'], ['a', 'n', 'd'], none⟩]⟩, ⟨['p', 'a', 'h', 'ũ', 'c', 'i', 'i'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'F', 'E', 'M'], [⟨['p', 'a', 'h', 'ũ', 'c', 'i', 'i'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'F', 'E', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("section", "8"), ("requirements", "GENDER =c MASC and GENDER =c FEM")] }

def ex_141a : Datum :=
  { id := "dalrymplekaplan2000_141a"
    source := ⟨"dalrymple-kaplan-2000", "(141a)"⟩
    language := "hind1269"
    primaryText := "wah pahũcaa."
    glossedWords := [⟨['w', 'a', 'h'], ['h', 'e', '/', 's', 'h', 'e'], [⟨['w', 'a', 'h'], ['h', 'e', '/', 's', 'h', 'e'], none⟩]⟩, ⟨['p', 'a', 'h', 'ũ', 'c', 'a', 'a'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'M', 'A', 'S', 'C'], [⟨['p', 'a', 'h', 'ũ', 'c', 'a', 'a'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'M', 'A', 'S', 'C'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "8"), ("requirements", "GENDER =c MASC")] }

def ex_141b : Datum :=
  { id := "dalrymplekaplan2000_141b"
    source := ⟨"dalrymple-kaplan-2000", "(141b)"⟩
    language := "hind1269"
    primaryText := "wah pahũcii."
    glossedWords := [⟨['w', 'a', 'h'], ['h', 'e', '/', 's', 'h', 'e'], [⟨['w', 'a', 'h'], ['h', 'e', '/', 's', 'h', 'e'], none⟩]⟩, ⟨['p', 'a', 'h', 'ũ', 'c', 'i', 'i'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'F', 'E', 'M'], [⟨['p', 'a', 'h', 'ũ', 'c', 'i', 'i'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'F', 'E', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "8"), ("requirements", "GENDER =c FEM")] }

def all : List Datum := [ex_17, ex_32, ex_40, ex_41, ex_47, ex_48, ex_49, ex_53a, ex_53b, ex_54, ex_57, ex_58, ex_59, ex_61, ex_64, ex_71, ex_71b, ex_71c, ex_76, ex_81, ex_82, ex_83, ex_84, ex_85, ex_86, ex_95, ex_107, ex_108, ex_115, ex_116, ex_117, ex_123, ex_128, ex_141a, ex_141b]

/-- Whether the language distinguishes an inclusive and an exclusive first person. -/
inductive Clusive where
  /-- yes: an inclusive and an exclusive first person -/
  | yes
  /-- no: one first person -/
  | no
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `clusivity`. -/
def clusivity (e : Datum) : Option Clusive :=
  e.parse? "clusivity" [("yes", .yes), ("no", .no)]

/-- The person of a conjunct of the coordinate subject. -/
inductive ConjunctPerson where
  /-- 1: first person singular -/
  | first
  /-- 1EXCL: first person exclusive plural -/
  | firstExclusive
  /-- 2: second person -/
  | second
  /-- 3: third person -/
  | third
  deriving DecidableEq, Repr, Fintype

/-- The values a row records under `conjunct person`. -/
def conjuncts (e : Datum) : List ConjunctPerson :=
  (e.features "conjunct person").filterMap (List.lookup · [("1", .first), ("1EXCL", .firstExclusive), ("2", .second), ("3", .third)])

/-- The person of the verb form that agrees with the coordinate subject. -/
inductive AgreementPerson where
  /-- 1: first person -/
  | first
  /-- 1INCL: first person inclusive -/
  | firstInclusive
  /-- 1EXCL: first person exclusive -/
  | firstExclusive
  /-- 2: second person -/
  | second
  /-- 3: third person -/
  | third
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `agreement person`. -/
def agreement (e : Datum) : Option AgreementPerson :=
  e.parse? "agreement person" [("1", .first), ("1INCL", .firstInclusive), ("1EXCL", .firstExclusive), ("2", .second),
    ("3", .third)]

/-- The source's examples of feature indeterminacy and of feature resolution in coordination. -/
inductive Example where
  | ex_17
  | ex_32
  | ex_40
  | ex_41
  | ex_47
  | ex_48
  | ex_49
  | ex_53a
  | ex_53b
  | ex_54
  | ex_57
  | ex_58
  | ex_59
  | ex_61
  | ex_64
  | ex_71
  | ex_71b
  | ex_71c
  | ex_76
  | ex_81
  | ex_82
  | ex_83
  | ex_84
  | ex_85
  | ex_86
  | ex_95
  | ex_107
  | ex_108
  | ex_115
  | ex_116
  | ex_117
  | ex_123
  | ex_128
  | ex_141a
  | ex_141b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_17, .ex_32, .ex_40, .ex_41, .ex_47, .ex_48, .ex_49, .ex_53a, .ex_53b, .ex_54, .ex_57,
    .ex_58, .ex_59, .ex_61, .ex_64, .ex_71, .ex_71b, .ex_71c, .ex_76, .ex_81, .ex_82, .ex_83,
    .ex_84, .ex_85, .ex_86, .ex_95, .ex_107, .ex_108, .ex_115, .ex_116, .ex_117, .ex_123, .ex_128,
    .ex_141a, .ex_141b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_17 => _root_.DalrympleKaplan2000.Examples.ex_17
  | .ex_32 => _root_.DalrympleKaplan2000.Examples.ex_32
  | .ex_40 => _root_.DalrympleKaplan2000.Examples.ex_40
  | .ex_41 => _root_.DalrympleKaplan2000.Examples.ex_41
  | .ex_47 => _root_.DalrympleKaplan2000.Examples.ex_47
  | .ex_48 => _root_.DalrympleKaplan2000.Examples.ex_48
  | .ex_49 => _root_.DalrympleKaplan2000.Examples.ex_49
  | .ex_53a => _root_.DalrympleKaplan2000.Examples.ex_53a
  | .ex_53b => _root_.DalrympleKaplan2000.Examples.ex_53b
  | .ex_54 => _root_.DalrympleKaplan2000.Examples.ex_54
  | .ex_57 => _root_.DalrympleKaplan2000.Examples.ex_57
  | .ex_58 => _root_.DalrympleKaplan2000.Examples.ex_58
  | .ex_59 => _root_.DalrympleKaplan2000.Examples.ex_59
  | .ex_61 => _root_.DalrympleKaplan2000.Examples.ex_61
  | .ex_64 => _root_.DalrympleKaplan2000.Examples.ex_64
  | .ex_71 => _root_.DalrympleKaplan2000.Examples.ex_71
  | .ex_71b => _root_.DalrympleKaplan2000.Examples.ex_71b
  | .ex_71c => _root_.DalrympleKaplan2000.Examples.ex_71c
  | .ex_76 => _root_.DalrympleKaplan2000.Examples.ex_76
  | .ex_81 => _root_.DalrympleKaplan2000.Examples.ex_81
  | .ex_82 => _root_.DalrympleKaplan2000.Examples.ex_82
  | .ex_83 => _root_.DalrympleKaplan2000.Examples.ex_83
  | .ex_84 => _root_.DalrympleKaplan2000.Examples.ex_84
  | .ex_85 => _root_.DalrympleKaplan2000.Examples.ex_85
  | .ex_86 => _root_.DalrympleKaplan2000.Examples.ex_86
  | .ex_95 => _root_.DalrympleKaplan2000.Examples.ex_95
  | .ex_107 => _root_.DalrympleKaplan2000.Examples.ex_107
  | .ex_108 => _root_.DalrympleKaplan2000.Examples.ex_108
  | .ex_115 => _root_.DalrympleKaplan2000.Examples.ex_115
  | .ex_116 => _root_.DalrympleKaplan2000.Examples.ex_116
  | .ex_117 => _root_.DalrympleKaplan2000.Examples.ex_117
  | .ex_123 => _root_.DalrympleKaplan2000.Examples.ex_123
  | .ex_128 => _root_.DalrympleKaplan2000.Examples.ex_128
  | .ex_141a => _root_.DalrympleKaplan2000.Examples.ex_141a
  | .ex_141b => _root_.DalrympleKaplan2000.Examples.ex_141b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.DalrympleKaplan2000.Examples.all := rfl

/-- The value the example records under `clusivity`. -/
def Example.clusivity : Example → Option Clusive
  | .ex_17 => none
  | .ex_32 => none
  | .ex_40 => none
  | .ex_41 => none
  | .ex_47 => none
  | .ex_48 => none
  | .ex_49 => none
  | .ex_53a => none
  | .ex_53b => none
  | .ex_54 => none
  | .ex_57 => none
  | .ex_58 => none
  | .ex_59 => none
  | .ex_61 => none
  | .ex_64 => none
  | .ex_71 => some .no
  | .ex_71b => some .no
  | .ex_71c => some .no
  | .ex_76 => some .no
  | .ex_81 => some .yes
  | .ex_82 => some .yes
  | .ex_83 => some .yes
  | .ex_84 => some .yes
  | .ex_85 => some .yes
  | .ex_86 => some .yes
  | .ex_95 => some .no
  | .ex_107 => none
  | .ex_108 => none
  | .ex_115 => none
  | .ex_116 => none
  | .ex_117 => none
  | .ex_123 => none
  | .ex_128 => none
  | .ex_141a => none
  | .ex_141b => none

theorem Example.clusivity_datum :
    ∀ x : Example, _root_.DalrympleKaplan2000.Examples.clusivity x.datum = x.clusivity := by
  decide +kernel

/-- The values the example records under `conjunct person`. -/
def Example.conjuncts : Example → List ConjunctPerson
  | .ex_17 => []
  | .ex_32 => []
  | .ex_40 => []
  | .ex_41 => []
  | .ex_47 => []
  | .ex_48 => []
  | .ex_49 => []
  | .ex_53a => []
  | .ex_53b => []
  | .ex_54 => []
  | .ex_57 => []
  | .ex_58 => []
  | .ex_59 => []
  | .ex_61 => []
  | .ex_64 => []
  | .ex_71 => [.third, .first]
  | .ex_71b => [.third, .first]
  | .ex_71c => [.third, .first]
  | .ex_76 => [.first, .second]
  | .ex_81 => [.second, .third]
  | .ex_82 => [.third, .third]
  | .ex_83 => [.second, .first]
  | .ex_84 => [.second, .third, .first]
  | .ex_85 => [.third, .first]
  | .ex_86 => [.third, .firstExclusive]
  | .ex_95 => [.third, .second]
  | .ex_107 => []
  | .ex_108 => []
  | .ex_115 => []
  | .ex_116 => []
  | .ex_117 => []
  | .ex_123 => []
  | .ex_128 => []
  | .ex_141a => []
  | .ex_141b => []

theorem Example.conjuncts_datum :
    ∀ x : Example, _root_.DalrympleKaplan2000.Examples.conjuncts x.datum = x.conjuncts := by
  decide +kernel

/-- The value the example records under `agreement person`. -/
def Example.agreement : Example → Option AgreementPerson
  | .ex_17 => none
  | .ex_32 => none
  | .ex_40 => none
  | .ex_41 => none
  | .ex_47 => none
  | .ex_48 => none
  | .ex_49 => none
  | .ex_53a => none
  | .ex_53b => none
  | .ex_54 => none
  | .ex_57 => none
  | .ex_58 => none
  | .ex_59 => none
  | .ex_61 => none
  | .ex_64 => none
  | .ex_71 => some .first
  | .ex_71b => some .second
  | .ex_71c => some .third
  | .ex_76 => some .first
  | .ex_81 => some .second
  | .ex_82 => some .third
  | .ex_83 => some .firstInclusive
  | .ex_84 => some .firstInclusive
  | .ex_85 => some .firstExclusive
  | .ex_86 => some .firstExclusive
  | .ex_95 => some .second
  | .ex_107 => none
  | .ex_108 => none
  | .ex_115 => none
  | .ex_116 => none
  | .ex_117 => none
  | .ex_123 => none
  | .ex_128 => none
  | .ex_141a => none
  | .ex_141b => none

theorem Example.agreement_datum :
    ∀ x : Example, _root_.DalrympleKaplan2000.Examples.agreement x.datum = x.agreement := by
  decide +kernel

end DalrympleKaplan2000.Examples
