module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Cuervo2003` — typed example data

Auto-generated from `Linglib/Data/Examples/Cuervo2003.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Cuervo2003.Examples`.
-/

@[expose] public section

namespace Cuervo2003.Examples

def ex_29a : Datum :=
  { id := "cuervo2003_29a"
    source := ⟨"cuervo-2003", "(29a)"⟩
    language := "stan1288"
    primaryText := "Pablo le mandó un diccionario a Gabi."
    glossedWords := [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['m', 'a', 'n', 'd', 'ó'], ['s', 'e', 'n', 't'], [⟨['m', 'a', 'n', 'd', 'ó'], ['s', 'e', 'n', 't'], none⟩]⟩, ⟨['u', 'n'], ['a'], [⟨['u', 'n'], ['a'], none⟩]⟩, ⟨['d', 'i', 'c', 'c', 'i', 'o', 'n', 'a', 'r', 'i', 'o'], ['d', 'i', 'c', 't', 'i', 'o', 'n', 'a', 'r', 'y'], [⟨['d', 'i', 'c', 'c', 'i', 'o', 'n', 'a', 'r', 'i', 'o'], ['d', 'i', 'c', 't', 'i', 'o', 'n', 'a', 'r', 'y'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['G', 'a', 'b', 'i'], ['G', 'a', 'b', 'i'], [⟨['G', 'a', 'b', 'i'], ['G', 'a', 'b', 'i'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "mandar"), ("animate", "yes"), ("dative", "dp"), ("meaning", "recipient")] }

def ex_30 : Datum :=
  { id := "cuervo2003_30"
    source := ⟨"cuervo-2003", "(30)"⟩
    language := "stan1288"
    primaryText := "Pablo nos preparó sandwichitos de miga a todos."
    glossedWords := [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], none⟩]⟩, ⟨['n', 'o', 's'], ['C', 'L', '.', '1', '.', 'P', 'L', '.', 'D', 'A', 'T'], [⟨['n', 'o', 's'], ['C', 'L', '.', '1', '.', 'P', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['p', 'r', 'e', 'p', 'a', 'r', 'ó'], ['f', 'i', 'x', 'e', 'd'], [⟨['p', 'r', 'e', 'p', 'a', 'r', 'ó'], ['f', 'i', 'x', 'e', 'd'], none⟩]⟩, ⟨['s', 'a', 'n', 'd', 'w', 'i', 'c', 'h', 'i', 't', 'o', 's'], ['s', 'a', 'n', 'd', 'w', 'i', 'c', 'h', 'e', 's'], [⟨['s', 'a', 'n', 'd', 'w', 'i', 'c', 'h', 'i', 't', 'o', 's'], ['s', 'a', 'n', 'd', 'w', 'i', 'c', 'h', 'e', 's'], none⟩]⟩, ⟨['d', 'e'], ['o', 'f'], [⟨['d', 'e'], ['o', 'f'], none⟩]⟩, ⟨['m', 'i', 'g', 'a'], ['c', 'r', 'u', 'm', 'b'], [⟨['m', 'i', 'g', 'a'], ['c', 'r', 'u', 'm', 'b'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['t', 'o', 'd', 'o', 's'], ['a', 'l', 'l'], [⟨['t', 'o', 'd', 'o', 's'], ['a', 'l', 'l'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "preparar"), ("animate", "yes"), ("dative", "dp"), ("meaning", "recipient")] }

def ex_31 : Datum :=
  { id := "cuervo2003_31"
    source := ⟨"cuervo-2003", "(31)"⟩
    language := "stan1288"
    primaryText := "Pablo le sacó la bicicleta a Andreína."
    glossedWords := [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['s', 'a', 'c', 'ó'], ['t', 'o', 'o', 'k', '.', 'a', 'w', 'a', 'y'], [⟨['s', 'a', 'c', 'ó'], ['t', 'o', 'o', 'k', '.', 'a', 'w', 'a', 'y'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'i', 'c', 'i', 'c', 'l', 'e', 't', 'a'], ['b', 'i', 'c', 'y', 'c', 'l', 'e'], [⟨['b', 'i', 'c', 'i', 'c', 'l', 'e', 't', 'a'], ['b', 'i', 'c', 'y', 'c', 'l', 'e'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['A', 'n', 'd', 'r', 'e', 'í', 'n', 'a'], ['A', 'n', 'd', 'r', 'e', 'í', 'n', 'a'], [⟨['A', 'n', 'd', 'r', 'e', 'í', 'n', 'a'], ['A', 'n', 'd', 'r', 'e', 'í', 'n', 'a'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "sacar"), ("animate", "yes"), ("dative", "dp"), ("meaning", "source")] }

def ex_32 : Datum :=
  { id := "cuervo2003_32"
    source := ⟨"cuervo-2003", "(32)"⟩
    language := "stan1288"
    primaryText := "Pablo le lavó el auto a Valeria."
    glossedWords := [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a', 'v', 'ó'], ['w', 'a', 's', 'h', 'e', 'd'], [⟨['l', 'a', 'v', 'ó'], ['w', 'a', 's', 'h', 'e', 'd'], none⟩]⟩, ⟨['e', 'l'], ['t', 'h', 'e'], [⟨['e', 'l'], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'u', 't', 'o'], ['c', 'a', 'r'], [⟨['a', 'u', 't', 'o'], ['c', 'a', 'r'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['V', 'a', 'l', 'e', 'r', 'i', 'a'], ['V', 'a', 'l', 'e', 'r', 'i', 'a'], [⟨['V', 'a', 'l', 'e', 'r', 'i', 'a'], ['V', 'a', 'l', 'e', 'r', 'i', 'a'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "lavar"), ("animate", "yes"), ("dative", "dp"), ("meaning", "possessor")] }

def ex_33 : Datum :=
  { id := "cuervo2003_33"
    source := ⟨"cuervo-2003", "(33)"⟩
    language := "stan1288"
    primaryText := "Pablo le admira la paciencia a Valeria."
    glossedWords := [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], [⟨['P', 'a', 'b', 'l', 'o'], ['P', 'a', 'b', 'l', 'o'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['a', 'd', 'm', 'i', 'r', 'a'], ['a', 'd', 'm', 'i', 'r', 'e', 's'], [⟨['a', 'd', 'm', 'i', 'r', 'a'], ['a', 'd', 'm', 'i', 'r', 'e', 's'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'a', 'c', 'i', 'e', 'n', 'c', 'i', 'a'], ['p', 'a', 't', 'i', 'e', 'n', 'c', 'e'], [⟨['p', 'a', 'c', 'i', 'e', 'n', 'c', 'i', 'a'], ['p', 'a', 't', 'i', 'e', 'n', 'c', 'e'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['V', 'a', 'l', 'e', 'r', 'i', 'a'], ['V', 'a', 'l', 'e', 'r', 'i', 'a'], [⟨['V', 'a', 'l', 'e', 'r', 'i', 'a'], ['V', 'a', 'l', 'e', 'r', 'i', 'a'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "admirar"), ("animate", "yes"), ("dative", "dp"), ("meaning", "possessor")] }

def ex_34 : Datum :=
  { id := "cuervo2003_34"
    source := ⟨"cuervo-2003", "(34)"⟩
    language := "stan1288"
    primaryText := "A Gabi le llegaron dos cartas de Londres."
    glossedWords := [⟨['A'], ['D', 'A', 'T'], [⟨['A'], ['D', 'A', 'T'], none⟩]⟩, ⟨['G', 'a', 'b', 'i'], ['G', 'a', 'b', 'i'], [⟨['G', 'a', 'b', 'i'], ['G', 'a', 'b', 'i'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['l', 'l', 'e', 'g', 'a', 'r', 'o', 'n'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'P', 'L'], [⟨['l', 'l', 'e', 'g', 'a', 'r', 'o', 'n'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'P', 'L'], none⟩]⟩, ⟨['d', 'o', 's'], ['t', 'w', 'o'], [⟨['d', 'o', 's'], ['t', 'w', 'o'], none⟩]⟩, ⟨['c', 'a', 'r', 't', 'a', 's'], ['l', 'e', 't', 't', 'e', 'r', 's'], [⟨['c', 'a', 'r', 't', 'a', 's'], ['l', 'e', 't', 't', 'e', 'r', 's'], none⟩]⟩, ⟨['d', 'e'], ['f', 'r', 'o', 'm'], [⟨['d', 'e'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['L', 'o', 'n', 'd', 'r', 'e', 's'], ['L', 'o', 'n', 'd', 'o', 'n'], [⟨['L', 'o', 'n', 'd', 'r', 'e', 's'], ['L', 'o', 'n', 'd', 'o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "llegar"), ("animate", "yes"), ("dative", "dp"), ("meaning", "recipient")] }

def ex_35 : Datum :=
  { id := "cuervo2003_35"
    source := ⟨"cuervo-2003", "(35)"⟩
    language := "stan1288"
    primaryText := "Emilio le rompió la radio a Carolina."
    glossedWords := [⟨['E', 'm', 'i', 'l', 'i', 'o'], ['E', 'm', 'i', 'l', 'i', 'o'], [⟨['E', 'm', 'i', 'l', 'i', 'o'], ['E', 'm', 'i', 'l', 'i', 'o'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['r', 'o', 'm', 'p', 'i', 'ó'], ['b', 'r', 'o', 'k', 'e'], [⟨['r', 'o', 'm', 'p', 'i', 'ó'], ['b', 'r', 'o', 'k', 'e'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['r', 'a', 'd', 'i', 'o'], ['r', 'a', 'd', 'i', 'o'], [⟨['r', 'a', 'd', 'i', 'o'], ['r', 'a', 'd', 'i', 'o'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], [⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "romperCausative"), ("animate", "yes"), ("dative", "dp"), ("meaning", "affected")] }

def ex_36 : Datum :=
  { id := "cuervo2003_36"
    source := ⟨"cuervo-2003", "(36)"⟩
    language := "stan1288"
    primaryText := "A Carolina se le rompió la radio."
    glossedWords := [⟨['A'], ['D', 'A', 'T'], [⟨['A'], ['D', 'A', 'T'], none⟩]⟩, ⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], [⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], none⟩]⟩, ⟨['s', 'e'], ['S', 'E'], [⟨['s', 'e'], ['S', 'E'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['r', 'o', 'm', 'p', 'i', 'ó'], ['b', 'r', 'o', 'k', 'e'], [⟨['r', 'o', 'm', 'p', 'i', 'ó'], ['b', 'r', 'o', 'k', 'e'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['r', 'a', 'd', 'i', 'o'], ['r', 'a', 'd', 'i', 'o'], [⟨['r', 'a', 'd', 'i', 'o'], ['r', 'a', 'd', 'i', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "romperInchoative"), ("animate", "yes"), ("dative", "dp"), ("meaning", "affected")] }

def ex_37 : Datum :=
  { id := "cuervo2003_37"
    source := ⟨"cuervo-2003", "(37)"⟩
    language := "stan1288"
    primaryText := "A Daniela no le gustan los gatos."
    glossedWords := [⟨['A'], ['D', 'A', 'T'], [⟨['A'], ['D', 'A', 'T'], none⟩]⟩, ⟨['D', 'a', 'n', 'i', 'e', 'l', 'a'], ['D', 'a', 'n', 'i', 'e', 'l', 'a'], [⟨['D', 'a', 'n', 'i', 'e', 'l', 'a'], ['D', 'a', 'n', 'i', 'e', 'l', 'a'], none⟩]⟩, ⟨['n', 'o'], ['n', 'o', 't'], [⟨['n', 'o'], ['n', 'o', 't'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['g', 'u', 's', 't', 'a', 'n'], ['l', 'i', 'k', 'e', '.', 'P', 'L'], [⟨['g', 'u', 's', 't', 'a', 'n'], ['l', 'i', 'k', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['l', 'o', 's'], ['t', 'h', 'e'], [⟨['l', 'o', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['g', 'a', 't', 'o', 's'], ['c', 'a', 't', 's'], [⟨['g', 'a', 't', 'o', 's'], ['c', 'a', 't', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "gustar"), ("animate", "yes"), ("dative", "dp"), ("meaning", "experiencer")] }

def ex_38 : Datum :=
  { id := "cuervo2003_38"
    source := ⟨"cuervo-2003", "(38)"⟩
    language := "stan1288"
    primaryText := "A Laura le sobraron veinte pesos."
    glossedWords := [⟨['A'], ['D', 'A', 'T'], [⟨['A'], ['D', 'A', 'T'], none⟩]⟩, ⟨['L', 'a', 'u', 'r', 'a'], ['L', 'a', 'u', 'r', 'a'], [⟨['L', 'a', 'u', 'r', 'a'], ['L', 'a', 'u', 'r', 'a'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['s', 'o', 'b', 'r', 'a', 'r', 'o', 'n'], ['w', 'e', 'r', 'e', '.', 'e', 'x', 't', 'r', 'a', '.', 'P', 'L'], [⟨['s', 'o', 'b', 'r', 'a', 'r', 'o', 'n'], ['w', 'e', 'r', 'e', '.', 'e', 'x', 't', 'r', 'a', '.', 'P', 'L'], none⟩]⟩, ⟨['v', 'e', 'i', 'n', 't', 'e'], ['t', 'w', 'e', 'n', 't', 'y'], [⟨['v', 'e', 'i', 'n', 't', 'e'], ['t', 'w', 'e', 'n', 't', 'y'], none⟩]⟩, ⟨['p', 'e', 's', 'o', 's'], ['p', 'e', 's', 'o', 's'], [⟨['p', 'e', 's', 'o', 's'], ['p', 'e', 's', 'o', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "sobrar"), ("animate", "yes"), ("dative", "dp"), ("meaning", "possessor")] }

def ex_39a : Datum :=
  { id := "cuervo2003_39a"
    source := ⟨"cuervo-2003", "(39a)"⟩
    language := "stan1288"
    primaryText := "Juanita ya le camina."
    glossedWords := [⟨['J', 'u', 'a', 'n', 'i', 't', 'a'], ['J', 'u', 'a', 'n', 'i', 't', 'a'], [⟨['J', 'u', 'a', 'n', 'i', 't', 'a'], ['J', 'u', 'a', 'n', 'i', 't', 'a'], none⟩]⟩, ⟨['y', 'a'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], [⟨['y', 'a'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['c', 'a', 'm', 'i', 'n', 'a'], ['w', 'a', 'l', 'k', 's'], [⟨['c', 'a', 'm', 'i', 'n', 'a'], ['w', 'a', 'l', 'k', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "caminar"), ("animate", "yes"), ("dative", "clitic"), ("meaning", "ethical")] }

def ex_49 : Datum :=
  { id := "cuervo2003_49"
    source := ⟨"cuervo-2003", "(49)"⟩
    language := "stan1288"
    primaryText := "A Daniela le sucedió algo buenísimo."
    glossedWords := [⟨['A'], ['D', 'A', 'T'], [⟨['A'], ['D', 'A', 'T'], none⟩]⟩, ⟨['D', 'a', 'n', 'i', 'e', 'l', 'a'], ['D', 'a', 'n', 'i', 'e', 'l', 'a'], [⟨['D', 'a', 'n', 'i', 'e', 'l', 'a'], ['D', 'a', 'n', 'i', 'e', 'l', 'a'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['s', 'u', 'c', 'e', 'd', 'i', 'ó'], ['h', 'a', 'p', 'p', 'e', 'n', 'e', 'd'], [⟨['s', 'u', 'c', 'e', 'd', 'i', 'ó'], ['h', 'a', 'p', 'p', 'e', 'n', 'e', 'd'], none⟩]⟩, ⟨['a', 'l', 'g', 'o'], ['s', 'o', 'm', 'e', 't', 'h', 'i', 'n', 'g', '.', 'N', 'O', 'M'], [⟨['a', 'l', 'g', 'o'], ['s', 'o', 'm', 'e', 't', 'h', 'i', 'n', 'g', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['b', 'u', 'e', 'n', 'í', 's', 'i', 'm', 'o'], ['v', 'e', 'r', 'y', '.', 'g', 'o', 'o', 'd'], [⟨['b', 'u', 'e', 'n', 'í', 's', 'i', 'm', 'o'], ['v', 'e', 'r', 'y', '.', 'g', 'o', 'o', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "suceder"), ("animate", "yes"), ("dative", "dp"), ("meaning", "experiencer")] }

def ex_54a : Datum :=
  { id := "cuervo2003_54a"
    source := ⟨"cuervo-2003", "(54a)"⟩
    language := "stan1288"
    primaryText := "A las plantas les salieron flores."
    glossedWords := [⟨['A'], ['D', 'A', 'T'], [⟨['A'], ['D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a', 's'], ['t', 'h', 'e'], [⟨['l', 'a', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'l', 'a', 'n', 't', 'a', 's'], ['p', 'l', 'a', 'n', 't', 's'], [⟨['p', 'l', 'a', 'n', 't', 'a', 's'], ['p', 'l', 'a', 'n', 't', 's'], none⟩]⟩, ⟨['l', 'e', 's'], ['C', 'L', '.', 'D', 'A', 'T', '.', 'P', 'L'], [⟨['l', 'e', 's'], ['C', 'L', '.', 'D', 'A', 'T', '.', 'P', 'L'], none⟩]⟩, ⟨['s', 'a', 'l', 'i', 'e', 'r', 'o', 'n'], ['c', 'a', 'm', 'e', '.', 'o', 'u', 't'], [⟨['s', 'a', 'l', 'i', 'e', 'r', 'o', 'n'], ['c', 'a', 'm', 'e', '.', 'o', 'u', 't'], none⟩]⟩, ⟨['f', 'l', 'o', 'r', 'e', 's'], ['f', 'l', 'o', 'w', 'e', 'r', 's', '.', 'N', 'O', 'M'], [⟨['f', 'l', 'o', 'r', 'e', 's'], ['f', 'l', 'o', 'w', 'e', 'r', 's', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "salir"), ("animate", "no"), ("dative", "dp"), ("meaning", "possessor")] }

def ex_55 : Datum :=
  { id := "cuervo2003_55"
    source := ⟨"cuervo-2003", "(55)"⟩
    language := "stan1288"
    primaryText := "Al tintorero se le quemaron los pantalones de Carolina."
    glossedWords := [⟨['A', 'l'], ['D', 'A', 'T', '.', 't', 'h', 'e'], [⟨['A', 'l'], ['D', 'A', 'T', '.', 't', 'h', 'e'], none⟩]⟩, ⟨['t', 'i', 'n', 't', 'o', 'r', 'e', 'r', 'o'], ['d', 'r', 'y', '.', 'c', 'l', 'e', 'a', 'n', 'e', 'r'], [⟨['t', 'i', 'n', 't', 'o', 'r', 'e', 'r', 'o'], ['d', 'r', 'y', '.', 'c', 'l', 'e', 'a', 'n', 'e', 'r'], none⟩]⟩, ⟨['s', 'e'], ['S', 'E'], [⟨['s', 'e'], ['S', 'E'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['q', 'u', 'e', 'm', 'a', 'r', 'o', 'n'], ['b', 'u', 'r', 'n', 't', '.', 'P', 'L'], [⟨['q', 'u', 'e', 'm', 'a', 'r', 'o', 'n'], ['b', 'u', 'r', 'n', 't', '.', 'P', 'L'], none⟩]⟩, ⟨['l', 'o', 's'], ['t', 'h', 'e'], [⟨['l', 'o', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'a', 'n', 't', 'a', 'l', 'o', 'n', 'e', 's'], ['t', 'r', 'o', 'u', 's', 'e', 'r', 's'], [⟨['p', 'a', 'n', 't', 'a', 'l', 'o', 'n', 'e', 's'], ['t', 'r', 'o', 'u', 's', 'e', 'r', 's'], none⟩]⟩, ⟨['d', 'e'], ['o', 'f'], [⟨['d', 'e'], ['o', 'f'], none⟩]⟩, ⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], [⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], none⟩]⟩]
    judgment := .acceptable
    readings := [("affected", .acceptable), ("unintentional responsibility", .acceptable)]
    paperFeatures := [("predicate", "quemarInchoative"), ("animate", "yes"), ("dative", "dp"), ("meaning", "affected")] }

def ex_60 : Datum :=
  { id := "cuervo2003_60"
    source := ⟨"cuervo-2003", "(60)"⟩
    language := "stan1288"
    primaryText := "A la mesa se le rompieron dos patas."
    glossedWords := [⟨['A'], ['D', 'A', 'T'], [⟨['A'], ['D', 'A', 'T'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['m', 'e', 's', 'a'], ['t', 'a', 'b', 'l', 'e'], [⟨['m', 'e', 's', 'a'], ['t', 'a', 'b', 'l', 'e'], none⟩]⟩, ⟨['s', 'e'], ['S', 'E'], [⟨['s', 'e'], ['S', 'E'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['r', 'o', 'm', 'p', 'i', 'e', 'r', 'o', 'n'], ['b', 'r', 'o', 'k', 'e'], [⟨['r', 'o', 'm', 'p', 'i', 'e', 'r', 'o', 'n'], ['b', 'r', 'o', 'k', 'e'], none⟩]⟩, ⟨['d', 'o', 's'], ['t', 'w', 'o'], [⟨['d', 'o', 's'], ['t', 'w', 'o'], none⟩]⟩, ⟨['p', 'a', 't', 'a', 's'], ['l', 'e', 'g', 's'], [⟨['p', 'a', 't', 'a', 's'], ['l', 'e', 'g', 's'], none⟩]⟩]
    judgment := .acceptable
    readings := [("affected", .acceptable), ("unintentional responsibility", .ungrammatical)]
    paperFeatures := [("predicate", "romperInchoative"), ("animate", "no"), ("dative", "dp"), ("meaning", "affected")] }

def ex_66 : Datum :=
  { id := "cuervo2003_66"
    source := ⟨"cuervo-2003", "(66)"⟩
    language := "stan1288"
    primaryText := "Hugo le corrió a Vicki."
    glossedWords := [⟨['H', 'u', 'g', 'o'], ['H', 'u', 'g', 'o'], [⟨['H', 'u', 'g', 'o'], ['H', 'u', 'g', 'o'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['c', 'o', 'r', 'r', 'i', 'ó'], ['r', 'a', 'n'], [⟨['c', 'o', 'r', 'r', 'i', 'ó'], ['r', 'a', 'n'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['V', 'i', 'c', 'k', 'i'], ['V', 'i', 'c', 'k', 'i'], [⟨['V', 'i', 'c', 'k', 'i'], ['V', 'i', 'c', 'k', 'i'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("predicate", "correr"), ("animate", "yes"), ("dative", "dp")] }

def ex_67a : Datum :=
  { id := "cuervo2003_67a"
    source := ⟨"cuervo-2003", "(67a)"⟩
    language := "stan1288"
    primaryText := "Hugo le corrió una carrera a Vicki."
    glossedWords := [⟨['H', 'u', 'g', 'o'], ['H', 'u', 'g', 'o'], [⟨['H', 'u', 'g', 'o'], ['H', 'u', 'g', 'o'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['c', 'o', 'r', 'r', 'i', 'ó'], ['r', 'a', 'n'], [⟨['c', 'o', 'r', 'r', 'i', 'ó'], ['r', 'a', 'n'], none⟩]⟩, ⟨['u', 'n', 'a'], ['a'], [⟨['u', 'n', 'a'], ['a'], none⟩]⟩, ⟨['c', 'a', 'r', 'r', 'e', 'r', 'a'], ['r', 'a', 'c', 'e'], [⟨['c', 'a', 'r', 'r', 'e', 'r', 'a'], ['r', 'a', 'c', 'e'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['V', 'i', 'c', 'k', 'i'], ['V', 'i', 'c', 'k', 'i'], [⟨['V', 'i', 'c', 'k', 'i'], ['V', 'i', 'c', 'k', 'i'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "correrTransitive"), ("animate", "yes"), ("dative", "dp")] }

def ex_78 : Datum :=
  { id := "cuervo2003_78"
    source := ⟨"cuervo-2003", "(78)"⟩
    language := "stan1288"
    primaryText := "Juanita ya le camina a él."
    glossedWords := [⟨['J', 'u', 'a', 'n', 'i', 't', 'a'], ['J', 'u', 'a', 'n', 'i', 't', 'a'], [⟨['J', 'u', 'a', 'n', 'i', 't', 'a'], ['J', 'u', 'a', 'n', 'i', 't', 'a'], none⟩]⟩, ⟨['y', 'a'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], [⟨['y', 'a'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['c', 'a', 'm', 'i', 'n', 'a'], ['w', 'a', 'l', 'k', 's'], [⟨['c', 'a', 'm', 'i', 'n', 'a'], ['w', 'a', 'l', 'k', 's'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['é', 'l'], ['h', 'i', 'm'], [⟨['é', 'l'], ['h', 'i', 'm'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("predicate", "caminar"), ("animate", "yes"), ("dative", "dp")] }

def ex_90a : Datum :=
  { id := "cuervo2003_90a"
    source := ⟨"cuervo-2003", "(90a)"⟩
    language := "stan1288"
    primaryText := "Emilio le abrió las puertas a Carolina."
    glossedWords := [⟨['E', 'm', 'i', 'l', 'i', 'o'], ['E', 'm', 'i', 'l', 'i', 'o'], [⟨['E', 'm', 'i', 'l', 'i', 'o'], ['E', 'm', 'i', 'l', 'i', 'o'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['a', 'b', 'r', 'i', 'ó'], ['o', 'p', 'e', 'n', 'e', 'd'], [⟨['a', 'b', 'r', 'i', 'ó'], ['o', 'p', 'e', 'n', 'e', 'd'], none⟩]⟩, ⟨['l', 'a', 's'], ['t', 'h', 'e'], [⟨['l', 'a', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'u', 'e', 'r', 't', 'a', 's'], ['d', 'o', 'o', 'r', 's'], [⟨['p', 'u', 'e', 'r', 't', 'a', 's'], ['d', 'o', 'o', 'r', 's'], none⟩]⟩, ⟨['a'], ['D', 'A', 'T'], [⟨['a'], ['D', 'A', 'T'], none⟩]⟩, ⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], [⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "abrirCausative"), ("animate", "yes"), ("dative", "dp"), ("meaning", "affected")] }

def ex_90b : Datum :=
  { id := "cuervo2003_90b"
    source := ⟨"cuervo-2003", "(90b)"⟩
    language := "stan1288"
    primaryText := "A Carolina se le abrió la puerta."
    glossedWords := [⟨['A'], ['D', 'A', 'T'], [⟨['A'], ['D', 'A', 'T'], none⟩]⟩, ⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], [⟨['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], ['C', 'a', 'r', 'o', 'l', 'i', 'n', 'a'], none⟩]⟩, ⟨['s', 'e'], ['C', 'L', '.', 'R', 'E', 'F'], [⟨['s', 'e'], ['C', 'L', '.', 'R', 'E', 'F'], none⟩]⟩, ⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], [⟨['l', 'e'], ['C', 'L', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['a', 'b', 'r', 'i', 'ó'], ['o', 'p', 'e', 'n', 'e', 'd'], [⟨['a', 'b', 'r', 'i', 'ó'], ['o', 'p', 'e', 'n', 'e', 'd'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'u', 'e', 'r', 't', 'a'], ['d', 'o', 'o', 'r'], [⟨['p', 'u', 'e', 'r', 't', 'a'], ['d', 'o', 'o', 'r'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("predicate", "abrirInchoative"), ("animate", "yes"), ("dative", "dp"), ("meaning", "affected")] }

def ex_85ap : Datum :=
  { id := "cuervo2003_85ap"
    source := ⟨"cuervo-2003", "(85a')"⟩
    language := "stan1293"
    primaryText := "John passed Mary the ring."
    judgment := .acceptable
    paperFeatures := [("predicate", "pass"), ("animate", "yes"), ("dative", "dp"), ("meaning", "recipient")] }

def ex_88 : Datum :=
  { id := "cuervo2003_88"
    source := ⟨"cuervo-2003", "(88)"⟩
    language := "stan1293"
    primaryText := "Daniel opened Stephanie the door."
    judgment := .ungrammatical
    paperFeatures := [("predicate", "openCausative"), ("animate", "yes"), ("dative", "dp")] }

def ex_89a : Datum :=
  { id := "cuervo2003_89a"
    source := ⟨"cuervo-2003", "(89a)"⟩
    language := "stan1293"
    primaryText := "The door opened Stephanie."
    judgment := .ungrammatical
    paperFeatures := [("predicate", "openInchoative"), ("animate", "yes"), ("dative", "dp")] }

def ex_92b : Datum :=
  { id := "cuervo2003_92b"
    source := ⟨"cuervo-2003", "(92b)"⟩
    language := "stan1293"
    primaryText := "Two letters arrived Daniel."
    judgment := .ungrammatical
    paperFeatures := [("predicate", "arrive"), ("animate", "yes"), ("dative", "dp")] }

def all : List Datum := [ex_29a, ex_30, ex_31, ex_32, ex_33, ex_34, ex_35, ex_36, ex_37, ex_38, ex_39a, ex_49, ex_54a, ex_55, ex_60, ex_66, ex_67a, ex_78, ex_90a, ex_90b, ex_85ap, ex_88, ex_89a, ex_92b]

/-- The interpretation of the dative argument. -/
inductive DativeMeaning where
  /-- recipient: recipient -/
  | recipient
  /-- source: source -/
  | source
  /-- possessor: possessor -/
  | possessor
  /-- affected: affected argument -/
  | affected
  /-- experiencer: experiencer -/
  | experiencer
  /-- ethical: ethical dative -/
  | ethical
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `meaning`. -/
def dativeMeaning (e : Datum) : Option DativeMeaning :=
  e.parse? "meaning" [("recipient", .recipient), ("source", .source), ("possessor", .possessor),
    ("affected", .affected), ("experiencer", .experiencer), ("ethical", .ethical)]

end Cuervo2003.Examples
