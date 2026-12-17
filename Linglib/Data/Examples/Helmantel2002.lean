module

public import Linglib.Data.Examples.Schema

/-!
# `Helmantel2002` — typed example data

Auto-generated from `Linglib/Data/Examples/Helmantel2002.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Helmantel2002.Examples`.
-/

@[expose] public section

namespace Helmantel2002.Examples

def ex_1_24a_plek : Datum :=
  { id := "helmantel2002_1_24a_plek"
    source := ⟨"helmantel-2002", "(24a), ch. 1, p. 13"⟩
    language := "dutc1256"
    primaryText := "Onder het bed is een fijne plek"
    glossedWords := [⟨['O', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], [⟨['O', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'd'], ['b', 'e', 'd'], [⟨['b', 'e', 'd'], ['b', 'e', 'd'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['e', 'e', 'n'], ['a'], [⟨['e', 'e', 'n'], ['a'], none⟩]⟩, ⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], [⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], none⟩]⟩, ⟨['p', 'l', 'e', 'k'], ['p', 'l', 'a', 'c', 'e'], [⟨['p', 'l', 'e', 'k'], ['p', 'l', 'a', 'c', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "plek"), ("adposition", "onder")] }

def ex_1_24a_reis : Datum :=
  { id := "helmantel2002_1_24a_reis"
    source := ⟨"helmantel-2002", "(24a), ch. 1, p. 13"⟩
    language := "dutc1256"
    primaryText := "Onder het bed is een fijne reis"
    glossedWords := [⟨['O', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], [⟨['O', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'd'], ['b', 'e', 'd'], [⟨['b', 'e', 'd'], ['b', 'e', 'd'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['e', 'e', 'n'], ['a'], [⟨['e', 'e', 'n'], ['a'], none⟩]⟩, ⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], [⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], none⟩]⟩, ⟨['r', 'e', 'i', 's'], ['j', 'o', 'u', 'r', 'n', 'e', 'y'], [⟨['r', 'e', 'i', 's'], ['j', 'o', 'u', 'r', 'n', 'e', 'y'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "reis"), ("adposition", "onder")] }

def ex_1_24b_reis : Datum :=
  { id := "helmantel2002_1_24b_reis"
    source := ⟨"helmantel-2002", "(24b), ch. 1, p. 13"⟩
    language := "dutc1256"
    primaryText := "Naar Amsterdam is een fijne reis"
    glossedWords := [⟨['N', 'a', 'a', 'r'], ['t', 'o'], [⟨['N', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩, ⟨['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], ['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], [⟨['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], ['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['e', 'e', 'n'], ['a'], [⟨['e', 'e', 'n'], ['a'], none⟩]⟩, ⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], [⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], none⟩]⟩, ⟨['r', 'e', 'i', 's'], ['j', 'o', 'u', 'r', 'n', 'e', 'y'], [⟨['r', 'e', 'i', 's'], ['j', 'o', 'u', 'r', 'n', 'e', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "reis"), ("adposition", "naar")] }

def ex_1_24b_plek : Datum :=
  { id := "helmantel2002_1_24b_plek"
    source := ⟨"helmantel-2002", "(24b), ch. 1, p. 13"⟩
    language := "dutc1256"
    primaryText := "Naar Amsterdam is een fijne plek"
    glossedWords := [⟨['N', 'a', 'a', 'r'], ['t', 'o'], [⟨['N', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩, ⟨['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], ['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], [⟨['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], ['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['e', 'e', 'n'], ['a'], [⟨['e', 'e', 'n'], ['a'], none⟩]⟩, ⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], [⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], none⟩]⟩, ⟨['p', 'l', 'e', 'k'], ['p', 'l', 'a', 'c', 'e'], [⟨['p', 'l', 'e', 'k'], ['p', 'l', 'a', 'c', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "plek"), ("adposition", "naar")] }

def ex_1_25a : Datum :=
  { id := "helmantel2002_1_25a"
    source := ⟨"helmantel-2002", "(25a), ch. 1, p. 13"⟩
    language := "dutc1256"
    primaryText := "Langs de snelweg is een fijne plek"
    glossedWords := [⟨['L', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], [⟨['L', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 'n', 'e', 'l', 'w', 'e', 'g'], ['h', 'i', 'g', 'h', 'w', 'a', 'y'], [⟨['s', 'n', 'e', 'l', 'w', 'e', 'g'], ['h', 'i', 'g', 'h', 'w', 'a', 'y'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['e', 'e', 'n'], ['a'], [⟨['e', 'e', 'n'], ['a'], none⟩]⟩, ⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], [⟨['f', 'i', 'j', 'n', 'e'], ['n', 'i', 'c', 'e'], none⟩]⟩, ⟨['p', 'l', 'e', 'k'], ['p', 'l', 'a', 'c', 'e'], [⟨['p', 'l', 'e', 'k'], ['p', 'l', 'a', 'c', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "plek"), ("adposition", "langs")] }

def ex_1_25b : Datum :=
  { id := "helmantel2002_1_25b"
    source := ⟨"helmantel-2002", "(25b), printed (25a), ch. 1, p. 13"⟩
    language := "dutc1256"
    primaryText := "Langs Schiphol is de kortste route"
    glossedWords := [⟨['L', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], [⟨['L', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], none⟩]⟩, ⟨['S', 'c', 'h', 'i', 'p', 'h', 'o', 'l'], ['S', 'c', 'h', 'i', 'p', 'h', 'o', 'l'], [⟨['S', 'c', 'h', 'i', 'p', 'h', 'o', 'l'], ['S', 'c', 'h', 'i', 'p', 'h', 'o', 'l'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['k', 'o', 'r', 't', 's', 't', 'e'], ['s', 'h', 'o', 'r', 't', 'e', 's', 't'], [⟨['k', 'o', 'r', 't', 's', 't', 'e'], ['s', 'h', 'o', 'r', 't', 'e', 's', 't'], none⟩]⟩, ⟨['r', 'o', 'u', 't', 'e'], ['r', 'o', 'u', 't', 'e'], [⟨['r', 'o', 'u', 't', 'e'], ['r', 'o', 'u', 't', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "reis"), ("adposition", "langs")] }

def ex_1_26a : Datum :=
  { id := "helmantel2002_1_26a"
    source := ⟨"helmantel-2002", "(26a), ch. 1, p. 13"⟩
    language := "dutc1256"
    primaryText := "Jan bevindt zich achter het theater"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['b', 'e', 'v', 'i', 'n', 'd', 't'], ['f', 'i', 'n', 'd', 's'], [⟨['b', 'e', 'v', 'i', 'n', 'd', 't'], ['f', 'i', 'n', 'd', 's'], none⟩]⟩, ⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], [⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], none⟩]⟩, ⟨['a', 'c', 'h', 't', 'e', 'r'], ['b', 'e', 'h', 'i', 'n', 'd'], [⟨['a', 'c', 'h', 't', 'e', 'r'], ['b', 'e', 'h', 'i', 'n', 'd'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['t', 'h', 'e', 'a', 't', 'e', 'r'], ['t', 'h', 'e', 'a', 't', 'r', 'e'], [⟨['t', 'h', 'e', 'a', 't', 'e', 'r'], ['t', 'h', 'e', 'a', 't', 'r', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "bevinden"), ("adposition", "achter")] }

def ex_1_26b : Datum :=
  { id := "helmantel2002_1_26b"
    source := ⟨"helmantel-2002", "(26b), ch. 1, p. 13"⟩
    language := "dutc1256"
    primaryText := "Jan bevindt zich beneden de grote rivieren"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['b', 'e', 'v', 'i', 'n', 'd', 't'], ['f', 'i', 'n', 'd', 's'], [⟨['b', 'e', 'v', 'i', 'n', 'd', 't'], ['f', 'i', 'n', 'd', 's'], none⟩]⟩, ⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], [⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], none⟩]⟩, ⟨['b', 'e', 'n', 'e', 'd', 'e', 'n'], ['b', 'e', 'l', 'o', 'w'], [⟨['b', 'e', 'n', 'e', 'd', 'e', 'n'], ['b', 'e', 'l', 'o', 'w'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['g', 'r', 'o', 't', 'e'], ['b', 'i', 'g'], [⟨['g', 'r', 'o', 't', 'e'], ['b', 'i', 'g'], none⟩]⟩, ⟨['r', 'i', 'v', 'i', 'e', 'r', 'e', 'n'], ['r', 'i', 'v', 'e', 'r', 's'], [⟨['r', 'i', 'v', 'i', 'e', 'r', 'e', 'n'], ['r', 'i', 'v', 'e', 'r', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "bevinden"), ("adposition", "beneden")] }

def ex_1_26c : Datum :=
  { id := "helmantel2002_1_26c"
    source := ⟨"helmantel-2002", "(26c), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "De praatpalen bevinden zich langs de snelweg"
    glossedWords := [⟨['D', 'e'], ['t', 'h', 'e'], [⟨['D', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'r', 'a', 'a', 't', 'p', 'a', 'l', 'e', 'n'], ['e', 'm', 'e', 'r', 'g', 'e', 'n', 'c', 'y', ' ', 't', 'e', 'l', 'e', 'p', 'h', 'o', 'n', 'e', 's'], [⟨['p', 'r', 'a', 'a', 't', 'p', 'a', 'l', 'e', 'n'], ['e', 'm', 'e', 'r', 'g', 'e', 'n', 'c', 'y', ' ', 't', 'e', 'l', 'e', 'p', 'h', 'o', 'n', 'e', 's'], none⟩]⟩, ⟨['b', 'e', 'v', 'i', 'n', 'd', 'e', 'n'], ['f', 'i', 'n', 'd'], [⟨['b', 'e', 'v', 'i', 'n', 'd', 'e', 'n'], ['f', 'i', 'n', 'd'], none⟩]⟩, ⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], [⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], none⟩]⟩, ⟨['l', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], [⟨['l', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 'n', 'e', 'l', 'w', 'e', 'g'], ['h', 'i', 'g', 'h', 'w', 'a', 'y'], [⟨['s', 'n', 'e', 'l', 'w', 'e', 'g'], ['h', 'i', 'g', 'h', 'w', 'a', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "bevinden"), ("adposition", "langs")] }

def ex_1_27_naar : Datum :=
  { id := "helmantel2002_1_27_naar"
    source := ⟨"helmantel-2002", "(27), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Jan bevindt zich naar Amsterdam"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['b', 'e', 'v', 'i', 'n', 'd', 't'], ['f', 'i', 'n', 'd', 's'], [⟨['b', 'e', 'v', 'i', 'n', 'd', 't'], ['f', 'i', 'n', 'd', 's'], none⟩]⟩, ⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], [⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], none⟩]⟩, ⟨['n', 'a', 'a', 'r'], ['t', 'o'], [⟨['n', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩, ⟨['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], ['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], [⟨['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], ['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "bevinden"), ("adposition", "naar")] }

def ex_1_27_tot : Datum :=
  { id := "helmantel2002_1_27_tot"
    source := ⟨"helmantel-2002", "(27), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Jan bevindt zich tot Amsterdam"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['b', 'e', 'v', 'i', 'n', 'd', 't'], ['f', 'i', 'n', 'd', 's'], [⟨['b', 'e', 'v', 'i', 'n', 'd', 't'], ['f', 'i', 'n', 'd', 's'], none⟩]⟩, ⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], [⟨['z', 'i', 'c', 'h'], ['R', 'E', 'F', 'L'], none⟩]⟩, ⟨['t', 'o', 't'], ['u', 'n', 't', 'i', 'l'], [⟨['t', 'o', 't'], ['u', 'n', 't', 'i', 'l'], none⟩]⟩, ⟨['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], ['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], [⟨['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], ['A', 'm', 's', 't', 'e', 'r', 'd', 'a', 'm'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "bevinden"), ("adposition", "tot")] }

def ex_1_28a : Datum :=
  { id := "helmantel2002_1_28a"
    source := ⟨"helmantel-2002", "(28a), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Jan zet het boek de kast in"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['z', 'e', 't'], ['p', 'u', 't', 's'], [⟨['z', 'e', 't'], ['p', 'u', 't', 's'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], [⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['k', 'a', 's', 't'], ['c', 'u', 'p', 'b', 'o', 'a', 'r', 'd'], [⟨['k', 'a', 's', 't'], ['c', 'u', 'p', 'b', 'o', 'a', 'r', 'd'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "zetten"), ("adposition", "in")] }

def ex_1_28b : Datum :=
  { id := "helmantel2002_1_28b"
    source := ⟨"helmantel-2002", "(28b), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Jan zet het boek de kast op"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['z', 'e', 't'], ['p', 'u', 't', 's'], [⟨['z', 'e', 't'], ['p', 'u', 't', 's'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], [⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['k', 'a', 's', 't'], ['c', 'u', 'p', 'b', 'o', 'a', 'r', 'd'], [⟨['k', 'a', 's', 't'], ['c', 'u', 'p', 'b', 'o', 'a', 'r', 'd'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "zetten"), ("adposition", "op")] }

def ex_1_29a : Datum :=
  { id := "helmantel2002_1_29a"
    source := ⟨"helmantel-2002", "(29a), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Het pontje zet Mery het IJ over"
    glossedWords := [⟨['H', 'e', 't'], ['t', 'h', 'e'], [⟨['H', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'o', 'n', 't', 'j', 'e'], ['f', 'e', 'r', 'r', 'y'], [⟨['p', 'o', 'n', 't', 'j', 'e'], ['f', 'e', 'r', 'r', 'y'], none⟩]⟩, ⟨['z', 'e', 't'], ['p', 'u', 't', 's'], [⟨['z', 'e', 't'], ['p', 'u', 't', 's'], none⟩]⟩, ⟨['M', 'e', 'r', 'y'], ['M', 'e', 'r', 'y'], [⟨['M', 'e', 'r', 'y'], ['M', 'e', 'r', 'y'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['I', 'J'], ['I', 'J'], [⟨['I', 'J'], ['I', 'J'], none⟩]⟩, ⟨['o', 'v', 'e', 'r'], ['a', 'c', 'r', 'o', 's', 's'], [⟨['o', 'v', 'e', 'r'], ['a', 'c', 'r', 'o', 's', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "zetten"), ("adposition", "over")] }

def ex_1_29b : Datum :=
  { id := "helmantel2002_1_29b"
    source := ⟨"helmantel-2002", "(29b), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Cohen zet de illegalen het land uit"
    glossedWords := [⟨['C', 'o', 'h', 'e', 'n'], ['C', 'o', 'h', 'e', 'n'], [⟨['C', 'o', 'h', 'e', 'n'], ['C', 'o', 'h', 'e', 'n'], none⟩]⟩, ⟨['z', 'e', 't'], ['p', 'u', 't', 's'], [⟨['z', 'e', 't'], ['p', 'u', 't', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['i', 'l', 'l', 'e', 'g', 'a', 'l', 'e', 'n'], ['i', 'l', 'l', 'e', 'g', 'a', 'l', 's'], [⟨['i', 'l', 'l', 'e', 'g', 'a', 'l', 'e', 'n'], ['i', 'l', 'l', 'e', 'g', 'a', 'l', 's'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['l', 'a', 'n', 'd'], ['c', 'o', 'u', 'n', 't', 'r', 'y'], [⟨['l', 'a', 'n', 'd'], ['c', 'o', 'u', 'n', 't', 'r', 'y'], none⟩]⟩, ⟨['u', 'i', 't'], ['o', 'u', 't'], [⟨['u', 'i', 't'], ['o', 'u', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "zetten"), ("adposition", "uit")] }

def ex_1_30a : Datum :=
  { id := "helmantel2002_1_30a"
    source := ⟨"helmantel-2002", "(30a), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Jan is op de berg gewandeld"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩, ⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], [⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "wandelen"), ("adposition", "op")] }

def ex_1_30b : Datum :=
  { id := "helmantel2002_1_30b"
    source := ⟨"helmantel-2002", "(30b), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Jan is in de berg gewandeld"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩, ⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], [⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "wandelen"), ("adposition", "in")] }

def ex_1_30c : Datum :=
  { id := "helmantel2002_1_30c"
    source := ⟨"helmantel-2002", "(30c), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Jan is langs de berg gewandeld"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['l', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], [⟨['l', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩, ⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], [⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "wandelen"), ("adposition", "langs")] }

def ex_1_30d : Datum :=
  { id := "helmantel2002_1_30d"
    source := ⟨"helmantel-2002", "(30d), ch. 1, p. 14"⟩
    language := "dutc1256"
    primaryText := "Jan is door het bos gewandeld"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], [⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'o', 's'], ['f', 'o', 'r', 'e', 's', 't'], [⟨['b', 'o', 's'], ['f', 'o', 'r', 'e', 's', 't'], none⟩]⟩, ⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], [⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "wandelen"), ("adposition", "door")] }

def ex_1_31a : Datum :=
  { id := "helmantel2002_1_31a"
    source := ⟨"helmantel-2002", "(31a), ch. 1, p. 15"⟩
    language := "dutc1256"
    primaryText := "Piet fietst twee meter de tunnel in"
    glossedWords := [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], none⟩]⟩, ⟨['f', 'i', 'e', 't', 's', 't'], ['c', 'y', 'c', 'l', 'e', 's'], [⟨['f', 'i', 'e', 't', 's', 't'], ['c', 'y', 'c', 'l', 'e', 's'], none⟩]⟩, ⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['t', 'u', 'n', 'n', 'e', 'l'], ['t', 'u', 'n', 'n', 'e', 'l'], [⟨['t', 'u', 'n', 'n', 'e', 'l'], ['t', 'u', 'n', 'n', 'e', 'l'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "pathLength"), ("adposition", "in")] }

def ex_1_31b : Datum :=
  { id := "helmantel2002_1_31b"
    source := ⟨"helmantel-2002", "(31b), ch. 1, p. 15"⟩
    language := "dutc1256"
    primaryText := "Piet fietst twee meter de berg op"
    glossedWords := [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], none⟩]⟩, ⟨['f', 'i', 'e', 't', 's', 't'], ['c', 'y', 'c', 'l', 'e', 's'], [⟨['f', 'i', 'e', 't', 's', 't'], ['c', 'y', 'c', 'l', 'e', 's'], none⟩]⟩, ⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "pathLength"), ("adposition", "op")] }

def ex_1_31c : Datum :=
  { id := "helmantel2002_1_31c"
    source := ⟨"helmantel-2002", "(31c), ch. 1, p. 15"⟩
    language := "dutc1256"
    primaryText := "Hein rijdt twee meter de Erasmusbrug over"
    glossedWords := [⟨['H', 'e', 'i', 'n'], ['H', 'e', 'i', 'n'], [⟨['H', 'e', 'i', 'n'], ['H', 'e', 'i', 'n'], none⟩]⟩, ⟨['r', 'i', 'j', 'd', 't'], ['d', 'r', 'i', 'v', 'e', 's'], [⟨['r', 'i', 'j', 'd', 't'], ['d', 'r', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['E', 'r', 'a', 's', 'm', 'u', 's', 'b', 'r', 'u', 'g'], ['E', 'r', 'a', 's', 'm', 'u', 's', ' ', 'B', 'r', 'i', 'd', 'g', 'e'], [⟨['E', 'r', 'a', 's', 'm', 'u', 's', 'b', 'r', 'u', 'g'], ['E', 'r', 'a', 's', 'm', 'u', 's', ' ', 'B', 'r', 'i', 'd', 'g', 'e'], none⟩]⟩, ⟨['o', 'v', 'e', 'r'], ['a', 'c', 'r', 'o', 's', 's'], [⟨['o', 'v', 'e', 'r'], ['a', 'c', 'r', 'o', 's', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "pathLength"), ("adposition", "over")] }

def ex_1_31d : Datum :=
  { id := "helmantel2002_1_31d"
    source := ⟨"helmantel-2002", "(31d), ch. 1, p. 15"⟩
    language := "dutc1256"
    primaryText := "Piet rijdt drie meter de Schipholtunnel door"
    glossedWords := [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], none⟩]⟩, ⟨['r', 'i', 'j', 'd', 't'], ['d', 'r', 'i', 'v', 'e', 's'], [⟨['r', 'i', 'j', 'd', 't'], ['d', 'r', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['d', 'r', 'i', 'e'], ['t', 'h', 'r', 'e', 'e'], [⟨['d', 'r', 'i', 'e'], ['t', 'h', 'r', 'e', 'e'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['S', 'c', 'h', 'i', 'p', 'h', 'o', 'l', 't', 'u', 'n', 'n', 'e', 'l'], ['S', 'c', 'h', 'i', 'p', 'h', 'o', 'l', ' ', 'T', 'u', 'n', 'n', 'e', 'l'], [⟨['S', 'c', 'h', 'i', 'p', 'h', 'o', 'l', 't', 'u', 'n', 'n', 'e', 'l'], ['S', 'c', 'h', 'i', 'p', 'h', 'o', 'l', ' ', 'T', 'u', 'n', 'n', 'e', 'l'], none⟩]⟩, ⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], [⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "pathLength"), ("adposition", "door")] }

def ex_4_27c : Datum :=
  { id := "helmantel2002_4_27c"
    source := ⟨"helmantel-2002", "(27c), ch. 4, p. 112"⟩
    language := "dutc1256"
    primaryText := "De bal rolt drie meter het strafschopgebied binnen"
    glossedWords := [⟨['D', 'e'], ['t', 'h', 'e'], [⟨['D', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'a', 'l'], ['b', 'a', 'l', 'l'], [⟨['b', 'a', 'l'], ['b', 'a', 'l', 'l'], none⟩]⟩, ⟨['r', 'o', 'l', 't'], ['r', 'o', 'l', 'l', 's'], [⟨['r', 'o', 'l', 't'], ['r', 'o', 'l', 'l', 's'], none⟩]⟩, ⟨['d', 'r', 'i', 'e'], ['t', 'h', 'r', 'e', 'e'], [⟨['d', 'r', 'i', 'e'], ['t', 'h', 'r', 'e', 'e'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'r', 'a', 'f', 's', 'c', 'h', 'o', 'p', 'g', 'e', 'b', 'i', 'e', 'd'], ['p', 'e', 'n', 'a', 'l', 't', 'y', ' ', 'a', 'r', 'e', 'a'], [⟨['s', 't', 'r', 'a', 'f', 's', 'c', 'h', 'o', 'p', 'g', 'e', 'b', 'i', 'e', 'd'], ['p', 'e', 'n', 'a', 'l', 't', 'y', ' ', 'a', 'r', 'e', 'a'], none⟩]⟩, ⟨['b', 'i', 'n', 'n', 'e', 'n'], ['i', 'n', 's', 'i', 'd', 'e'], [⟨['b', 'i', 'n', 'n', 'e', 'n'], ['i', 'n', 's', 'i', 'd', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "pathLength"), ("adposition", "binnen")] }

def ex_4_28c : Datum :=
  { id := "helmantel2002_4_28c"
    source := ⟨"helmantel-2002", "(28c), ch. 4, p. 112"⟩
    language := "dutc1256"
    primaryText := "Hein fietst 100 km het IJsselmeer rond"
    glossedWords := [⟨['H', 'e', 'i', 'n'], ['H', 'e', 'i', 'n'], [⟨['H', 'e', 'i', 'n'], ['H', 'e', 'i', 'n'], none⟩]⟩, ⟨['f', 'i', 'e', 't', 's', 't'], ['c', 'y', 'c', 'l', 'e', 's'], [⟨['f', 'i', 'e', 't', 's', 't'], ['c', 'y', 'c', 'l', 'e', 's'], none⟩]⟩, ⟨['1', '0', '0', ' ', 'k', 'm'], ['1', '0', '0', ' ', 'k', 'm'], [⟨['1', '0', '0', ' ', 'k', 'm'], ['1', '0', '0', ' ', 'k', 'm'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['I', 'J', 's', 's', 'e', 'l', 'm', 'e', 'e', 'r'], ['I', 'J', 's', 's', 'e', 'l', 'm', 'e', 'e', 'r'], [⟨['I', 'J', 's', 's', 'e', 'l', 'm', 'e', 'e', 'r'], ['I', 'J', 's', 's', 'e', 'l', 'm', 'e', 'e', 'r'], none⟩]⟩, ⟨['r', 'o', 'n', 'd'], ['a', 'r', 'o', 'u', 'n', 'd'], [⟨['r', 'o', 'n', 'd'], ['a', 'r', 'o', 'u', 'n', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "pathLength"), ("adposition", "rond")] }

def ex_4_28d_om : Datum :=
  { id := "helmantel2002_4_28d_om"
    source := ⟨"helmantel-2002", "(28d), ch. 4, p. 112"⟩
    language := "dutc1256"
    primaryText := "Piet rent twee meter het huis om"
    glossedWords := [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], none⟩]⟩, ⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], [⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], none⟩]⟩, ⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'e', 'r', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'e', 'r', 's'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['h', 'u', 'i', 's'], ['h', 'o', 'u', 's', 'e'], [⟨['h', 'u', 'i', 's'], ['h', 'o', 'u', 's', 'e'], none⟩]⟩, ⟨['o', 'm'], ['a', 'r', 'o', 'u', 'n', 'd'], [⟨['o', 'm'], ['a', 'r', 'o', 'u', 'n', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "pathLength"), ("adposition", "om")] }

def ex_4_28d_langs : Datum :=
  { id := "helmantel2002_4_28d_langs"
    source := ⟨"helmantel-2002", "(28d), ch. 4, p. 112"⟩
    language := "dutc1256"
    primaryText := "Piet rent twee meter het huis langs"
    glossedWords := [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], none⟩]⟩, ⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], [⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], none⟩]⟩, ⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'e', 'r', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'e', 'r', 's'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['h', 'u', 'i', 's'], ['h', 'o', 'u', 's', 'e'], [⟨['h', 'u', 'i', 's'], ['h', 'o', 'u', 's', 'e'], none⟩]⟩, ⟨['l', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], [⟨['l', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "pathLength"), ("adposition", "langs")] }

def ex_4_28d_voorbij : Datum :=
  { id := "helmantel2002_4_28d_voorbij"
    source := ⟨"helmantel-2002", "(28d), ch. 4, p. 112"⟩
    language := "dutc1256"
    primaryText := "Piet rent twee meter het huis voorbij"
    glossedWords := [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], none⟩]⟩, ⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], [⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], none⟩]⟩, ⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'e', 'r', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'e', 'r', 's'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['h', 'u', 'i', 's'], ['h', 'o', 'u', 's', 'e'], [⟨['h', 'u', 'i', 's'], ['h', 'o', 'u', 's', 'e'], none⟩]⟩, ⟨['v', 'o', 'o', 'r', 'b', 'i', 'j'], ['p', 'a', 's', 't'], [⟨['v', 'o', 'o', 'r', 'b', 'i', 'j'], ['p', 'a', 's', 't'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "pathLength"), ("adposition", "voorbij")] }

def ex_4_28e : Datum :=
  { id := "helmantel2002_4_28e"
    source := ⟨"helmantel-2002", "(28e), ch. 4, p. 112"⟩
    language := "dutc1256"
    primaryText := "Hein rent drie meter de tunnel uit"
    glossedWords := [⟨['H', 'e', 'i', 'n'], ['H', 'e', 'i', 'n'], [⟨['H', 'e', 'i', 'n'], ['H', 'e', 'i', 'n'], none⟩]⟩, ⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], [⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], none⟩]⟩, ⟨['d', 'r', 'i', 'e'], ['t', 'h', 'r', 'e', 'e'], [⟨['d', 'r', 'i', 'e'], ['t', 'h', 'r', 'e', 'e'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'e', 'r', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'e', 'r', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['t', 'u', 'n', 'n', 'e', 'l'], ['t', 'u', 'n', 'n', 'e', 'l'], [⟨['t', 'u', 'n', 'n', 'e', 'l'], ['t', 'u', 'n', 'n', 'e', 'l'], none⟩]⟩, ⟨['u', 'i', 't'], ['o', 'u', 't'], [⟨['u', 'i', 't'], ['o', 'u', 't'], none⟩]⟩]
    judgment := .questionable
    paperFeatures := [("test", "pathLength"), ("adposition", "uit")] }

def ex_2_13 : Datum :=
  { id := "helmantel2002_2_13"
    source := ⟨"helmantel-2002", "(13), ch. 2, p. 30"⟩
    language := "dutc1256"
    primaryText := "Deze stoel heeft Maurits op gezeten"
    glossedWords := [⟨['D', 'e', 'z', 'e'], ['t', 'h', 'i', 's'], [⟨['D', 'e', 'z', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 't', 'o', 'e', 'l'], ['c', 'h', 'a', 'i', 'r'], [⟨['s', 't', 'o', 'e', 'l'], ['c', 'h', 'a', 'i', 'r'], none⟩]⟩, ⟨['h', 'e', 'e', 'f', 't'], ['h', 'a', 's'], [⟨['h', 'e', 'e', 'f', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['M', 'a', 'u', 'r', 'i', 't', 's'], ['M', 'a', 'u', 'r', 'i', 't', 's'], [⟨['M', 'a', 'u', 'r', 'i', 't', 's'], ['M', 'a', 'u', 'r', 'i', 't', 's'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩, ⟨['g', 'e', 'z', 'e', 't', 'e', 'n'], ['s', 'a', 't'], [⟨['g', 'e', 'z', 'e', 't', 'e', 'n'], ['s', 'a', 't'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "extraction"), ("structure", "prePP"), ("adposition", "op"), ("object", "definite")] }

def ex_2_14a : Datum :=
  { id := "helmantel2002_2_14a"
    source := ⟨"helmantel-2002", "(14a), ch. 2, p. 30"⟩
    language := "dutc1256"
    primaryText := "dat eekhoorntjes slapen tot de lente"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['e', 'e', 'k', 'h', 'o', 'o', 'r', 'n', 't', 'j', 'e', 's'], ['s', 'q', 'u', 'i', 'r', 'r', 'e', 'l', 's'], [⟨['e', 'e', 'k', 'h', 'o', 'o', 'r', 'n', 't', 'j', 'e', 's'], ['s', 'q', 'u', 'i', 'r', 'r', 'e', 'l', 's'], none⟩]⟩, ⟨['s', 'l', 'a', 'p', 'e', 'n'], ['s', 'l', 'e', 'e', 'p'], [⟨['s', 'l', 'a', 'p', 'e', 'n'], ['s', 'l', 'e', 'e', 'p'], none⟩]⟩, ⟨['t', 'o', 't'], ['t', 'i', 'l', 'l'], [⟨['t', 'o', 't'], ['t', 'i', 'l', 'l'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['l', 'e', 'n', 't', 'e'], ['s', 'p', 'r', 'i', 'n', 'g'], [⟨['l', 'e', 'n', 't', 'e'], ['s', 'p', 'r', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "extraposition"), ("structure", "prePPDir"), ("adposition", "tot"), ("object", "definite")] }

def ex_2_14b : Datum :=
  { id := "helmantel2002_2_14b"
    source := ⟨"helmantel-2002", "(14b), ch. 2, p. 31"⟩
    language := "dutc1256"
    primaryText := "dat ik luister naar muziek"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['i', 'k'], ['I'], [⟨['i', 'k'], ['I'], none⟩]⟩, ⟨['l', 'u', 'i', 's', 't', 'e', 'r'], ['l', 'i', 's', 't', 'e', 'n'], [⟨['l', 'u', 'i', 's', 't', 'e', 'r'], ['l', 'i', 's', 't', 'e', 'n'], none⟩]⟩, ⟨['n', 'a', 'a', 'r'], ['t', 'o'], [⟨['n', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩, ⟨['m', 'u', 'z', 'i', 'e', 'k'], ['m', 'u', 's', 'i', 'c'], [⟨['m', 'u', 'z', 'i', 'e', 'k'], ['m', 'u', 's', 'i', 'c'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "extraposition"), ("structure", "prePP"), ("adposition", "naar"), ("object", "definite")] }

def ex_2_18 : Datum :=
  { id := "helmantel2002_2_18"
    source := ⟨"helmantel-2002", "(18), ch. 2, p. 31"⟩
    language := "dutc1256"
    primaryText := "het station zal hij naar lopen"
    glossedWords := [⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], [⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], none⟩]⟩, ⟨['z', 'a', 'l'], ['w', 'i', 'l', 'l'], [⟨['z', 'a', 'l'], ['w', 'i', 'l', 'l'], none⟩]⟩, ⟨['h', 'i', 'j'], ['h', 'e'], [⟨['h', 'i', 'j'], ['h', 'e'], none⟩]⟩, ⟨['n', 'a', 'a', 'r'], ['t', 'o'], [⟨['n', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩, ⟨['l', 'o', 'p', 'e', 'n'], ['w', 'a', 'l', 'k'], [⟨['l', 'o', 'p', 'e', 'n'], ['w', 'a', 'l', 'k'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "extraction"), ("structure", "prePPDir"), ("adposition", "naar"), ("object", "definite")] }

def ex_2_29a : Datum :=
  { id := "helmantel2002_2_29a"
    source := ⟨"helmantel-2002", "(29a), ch. 2, p. 35"⟩
    language := "dutc1256"
    primaryText := "dat Piet loopt de gracht langs"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], none⟩]⟩, ⟨['l', 'o', 'o', 'p', 't'], ['w', 'a', 'l', 'k', 's'], [⟨['l', 'o', 'o', 'p', 't'], ['w', 'a', 'l', 'k', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['g', 'r', 'a', 'c', 'h', 't'], ['c', 'a', 'n', 'a', 'l'], [⟨['g', 'r', 'a', 'c', 'h', 't'], ['c', 'a', 'n', 'a', 'l'], none⟩]⟩, ⟨['l', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], [⟨['l', 'a', 'n', 'g', 's'], ['a', 'l', 'o', 'n', 'g'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "extraposition"), ("structure", "postPP"), ("adposition", "langs"), ("object", "definite")] }

def ex_2_29b : Datum :=
  { id := "helmantel2002_2_29b"
    source := ⟨"helmantel-2002", "(29b), ch. 2, p. 35"⟩
    language := "dutc1256"
    primaryText := "dat Joris rijdt de berg op"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'o', 'r', 'i', 's'], ['J', 'o', 'r', 'i', 's'], [⟨['J', 'o', 'r', 'i', 's'], ['J', 'o', 'r', 'i', 's'], none⟩]⟩, ⟨['r', 'i', 'j', 'd', 't'], ['d', 'r', 'i', 'v', 'e', 's'], [⟨['r', 'i', 'j', 'd', 't'], ['d', 'r', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "extraposition"), ("structure", "postPP"), ("adposition", "op"), ("object", "definite")] }

def ex_2_36 : Datum :=
  { id := "helmantel2002_2_36"
    source := ⟨"helmantel-2002", "(36), ch. 2, p. 38"⟩
    language := "dutc1256"
    primaryText := "dat Jan de tunnel waarschijnlijk in is gefietst"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['t', 'u', 'n', 'n', 'e', 'l'], ['t', 'u', 'n', 'n', 'e', 'l'], [⟨['t', 'u', 'n', 'n', 'e', 'l'], ['t', 'u', 'n', 'n', 'e', 'l'], none⟩]⟩, ⟨['w', 'a', 'a', 'r', 's', 'c', 'h', 'i', 'j', 'n', 'l', 'i', 'j', 'k'], ['p', 'r', 'o', 'b', 'a', 'b', 'l', 'y'], [⟨['w', 'a', 'a', 'r', 's', 'c', 'h', 'i', 'j', 'n', 'l', 'i', 'j', 'k'], ['p', 'r', 'o', 'b', 'a', 'b', 'l', 'y'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['g', 'e', 'f', 'i', 'e', 't', 's', 't'], ['c', 'y', 'c', 'l', 'e', 'd'], [⟨['g', 'e', 'f', 'i', 'e', 't', 's', 't'], ['c', 'y', 'c', 'l', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "extraction"), ("structure", "postPP"), ("adposition", "in"), ("object", "definite")] }

def ex_3_38a : Datum :=
  { id := "helmantel2002_3_38a"
    source := ⟨"helmantel-2002", "(38a), ch. 3, p. 76"⟩
    language := "dutc1256"
    primaryText := "De knikkers rollen door chloor"
    glossedWords := [⟨['D', 'e'], ['t', 'h', 'e'], [⟨['D', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['k', 'n', 'i', 'k', 'k', 'e', 'r', 's'], ['m', 'a', 'r', 'b', 'l', 'e', 's'], [⟨['k', 'n', 'i', 'k', 'k', 'e', 'r', 's'], ['m', 'a', 'r', 'b', 'l', 'e', 's'], none⟩]⟩, ⟨['r', 'o', 'l', 'l', 'e', 'n'], ['r', 'o', 'l', 'l'], [⟨['r', 'o', 'l', 'l', 'e', 'n'], ['r', 'o', 'l', 'l'], none⟩]⟩, ⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], [⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], none⟩]⟩, ⟨['c', 'h', 'l', 'o', 'o', 'r'], ['c', 'h', 'l', 'o', 'r', 'i', 'n', 'e'], [⟨['c', 'h', 'l', 'o', 'o', 'r'], ['c', 'h', 'l', 'o', 'r', 'i', 'n', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "prePP"), ("adposition", "door"), ("object", "bareMass")] }

def ex_3_38b_bare : Datum :=
  { id := "helmantel2002_3_38b_bare"
    source := ⟨"helmantel-2002", "(38b), ch. 3, p. 76"⟩
    language := "dutc1256"
    primaryText := "De knikkers rollen chloor door"
    glossedWords := [⟨['D', 'e'], ['t', 'h', 'e'], [⟨['D', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['k', 'n', 'i', 'k', 'k', 'e', 'r', 's'], ['m', 'a', 'r', 'b', 'l', 'e', 's'], [⟨['k', 'n', 'i', 'k', 'k', 'e', 'r', 's'], ['m', 'a', 'r', 'b', 'l', 'e', 's'], none⟩]⟩, ⟨['r', 'o', 'l', 'l', 'e', 'n'], ['r', 'o', 'l', 'l'], [⟨['r', 'o', 'l', 'l', 'e', 'n'], ['r', 'o', 'l', 'l'], none⟩]⟩, ⟨['c', 'h', 'l', 'o', 'o', 'r'], ['c', 'h', 'l', 'o', 'r', 'i', 'n', 'e'], [⟨['c', 'h', 'l', 'o', 'o', 'r'], ['c', 'h', 'l', 'o', 'r', 'i', 'n', 'e'], none⟩]⟩, ⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], [⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "licensing"), ("structure", "postPP"), ("adposition", "door"), ("object", "bareMass")] }

def ex_3_38b_de : Datum :=
  { id := "helmantel2002_3_38b_de"
    source := ⟨"helmantel-2002", "(38b), ch. 3, p. 76"⟩
    language := "dutc1256"
    primaryText := "De knikkers rollen de chloor door"
    glossedWords := [⟨['D', 'e'], ['t', 'h', 'e'], [⟨['D', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['k', 'n', 'i', 'k', 'k', 'e', 'r', 's'], ['m', 'a', 'r', 'b', 'l', 'e', 's'], [⟨['k', 'n', 'i', 'k', 'k', 'e', 'r', 's'], ['m', 'a', 'r', 'b', 'l', 'e', 's'], none⟩]⟩, ⟨['r', 'o', 'l', 'l', 'e', 'n'], ['r', 'o', 'l', 'l'], [⟨['r', 'o', 'l', 'l', 'e', 'n'], ['r', 'o', 'l', 'l'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['c', 'h', 'l', 'o', 'o', 'r'], ['c', 'h', 'l', 'o', 'r', 'i', 'n', 'e'], [⟨['c', 'h', 'l', 'o', 'o', 'r'], ['c', 'h', 'l', 'o', 'r', 'i', 'n', 'e'], none⟩]⟩, ⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], [⟨['d', 'o', 'o', 'r'], ['t', 'h', 'r', 'o', 'u', 'g', 'h'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "postPP"), ("adposition", "door"), ("object", "definite")] }

def ex_3_39a : Datum :=
  { id := "helmantel2002_3_39a"
    source := ⟨"helmantel-2002", "(39a), ch. 3, p. 76"⟩
    language := "dutc1256"
    primaryText := "Jan gooit de inhoud van het zakje in water"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['g', 'o', 'o', 'i', 't'], ['p', 'u', 't', 's'], [⟨['g', 'o', 'o', 'i', 't'], ['p', 'u', 't', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['i', 'n', 'h', 'o', 'u', 'd'], ['c', 'o', 'n', 't', 'e', 'n', 't', 's'], [⟨['i', 'n', 'h', 'o', 'u', 'd'], ['c', 'o', 'n', 't', 'e', 'n', 't', 's'], none⟩]⟩, ⟨['v', 'a', 'n'], ['o', 'f'], [⟨['v', 'a', 'n'], ['o', 'f'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['z', 'a', 'k', 'j', 'e'], ['b', 'a', 'g'], [⟨['z', 'a', 'k', 'j', 'e'], ['b', 'a', 'g'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['w', 'a', 't', 'e', 'r'], ['w', 'a', 't', 'e', 'r'], [⟨['w', 'a', 't', 'e', 'r'], ['w', 'a', 't', 'e', 'r'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "prePP"), ("adposition", "in"), ("object", "bareMass")] }

def ex_3_39b_bare : Datum :=
  { id := "helmantel2002_3_39b_bare"
    source := ⟨"helmantel-2002", "(39b), ch. 3, p. 76"⟩
    language := "dutc1256"
    primaryText := "Jan gooit de inhoud van het zakje water in"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['g', 'o', 'o', 'i', 't'], ['p', 'u', 't', 's'], [⟨['g', 'o', 'o', 'i', 't'], ['p', 'u', 't', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['i', 'n', 'h', 'o', 'u', 'd'], ['c', 'o', 'n', 't', 'e', 'n', 't', 's'], [⟨['i', 'n', 'h', 'o', 'u', 'd'], ['c', 'o', 'n', 't', 'e', 'n', 't', 's'], none⟩]⟩, ⟨['v', 'a', 'n'], ['o', 'f'], [⟨['v', 'a', 'n'], ['o', 'f'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['z', 'a', 'k', 'j', 'e'], ['b', 'a', 'g'], [⟨['z', 'a', 'k', 'j', 'e'], ['b', 'a', 'g'], none⟩]⟩, ⟨['w', 'a', 't', 'e', 'r'], ['w', 'a', 't', 'e', 'r'], [⟨['w', 'a', 't', 'e', 'r'], ['w', 'a', 't', 'e', 'r'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "licensing"), ("structure", "postPP"), ("adposition", "in"), ("object", "bareMass")] }

def ex_3_39b_het : Datum :=
  { id := "helmantel2002_3_39b_het"
    source := ⟨"helmantel-2002", "(39b), ch. 3, p. 76"⟩
    language := "dutc1256"
    primaryText := "Jan gooit de inhoud van het zakje het water in"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['g', 'o', 'o', 'i', 't'], ['p', 'u', 't', 's'], [⟨['g', 'o', 'o', 'i', 't'], ['p', 'u', 't', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['i', 'n', 'h', 'o', 'u', 'd'], ['c', 'o', 'n', 't', 'e', 'n', 't', 's'], [⟨['i', 'n', 'h', 'o', 'u', 'd'], ['c', 'o', 'n', 't', 'e', 'n', 't', 's'], none⟩]⟩, ⟨['v', 'a', 'n'], ['o', 'f'], [⟨['v', 'a', 'n'], ['o', 'f'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['z', 'a', 'k', 'j', 'e'], ['b', 'a', 'g'], [⟨['z', 'a', 'k', 'j', 'e'], ['b', 'a', 'g'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['w', 'a', 't', 'e', 'r'], ['w', 'a', 't', 'e', 'r'], [⟨['w', 'a', 't', 'e', 'r'], ['w', 'a', 't', 'e', 'r'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "postPP"), ("adposition", "in"), ("object", "definite")] }

def ex_3_40a : Datum :=
  { id := "helmantel2002_3_40a"
    source := ⟨"helmantel-2002", "(40a), ch. 3, p. 77"⟩
    language := "dutc1256"
    primaryText := "Jan stapt op de loopplank"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['s', 't', 'a', 'p', 't'], ['s', 't', 'e', 'p', 's'], [⟨['s', 't', 'a', 'p', 't'], ['s', 't', 'e', 'p', 's'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['l', 'o', 'o', 'p', 'p', 'l', 'a', 'n', 'k'], ['g', 'a', 'n', 'g', 'p', 'l', 'a', 'n', 'k'], [⟨['l', 'o', 'o', 'p', 'p', 'l', 'a', 'n', 'k'], ['g', 'a', 'n', 'g', 'p', 'l', 'a', 'n', 'k'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "prePP"), ("adposition", "op"), ("object", "definite")] }

def ex_3_40b : Datum :=
  { id := "helmantel2002_3_40b"
    source := ⟨"helmantel-2002", "(40b), ch. 3, p. 77"⟩
    language := "dutc1256"
    primaryText := "Jan stapt de loopplank op"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['s', 't', 'a', 'p', 't'], ['s', 't', 'e', 'p', 's'], [⟨['s', 't', 'a', 'p', 't'], ['s', 't', 'e', 'p', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['l', 'o', 'o', 'p', 'p', 'l', 'a', 'n', 'k'], ['g', 'a', 'n', 'g', 'p', 'l', 'a', 'n', 'k'], [⟨['l', 'o', 'o', 'p', 'p', 'l', 'a', 'n', 'k'], ['g', 'a', 'n', 'g', 'p', 'l', 'a', 'n', 'k'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "postPP"), ("adposition", "op"), ("object", "definite")] }

def ex_3_41a : Datum :=
  { id := "helmantel2002_3_41a"
    source := ⟨"helmantel-2002", "(41a), ch. 3, p. 77"⟩
    language := "dutc1256"
    primaryText := "Jan stapt op de kiezelsteen"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['s', 't', 'a', 'p', 't'], ['s', 't', 'e', 'p', 's'], [⟨['s', 't', 'a', 'p', 't'], ['s', 't', 'e', 'p', 's'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['k', 'i', 'e', 'z', 'e', 'l', 's', 't', 'e', 'e', 'n'], ['p', 'e', 'b', 'b', 'l', 'e'], [⟨['k', 'i', 'e', 'z', 'e', 'l', 's', 't', 'e', 'e', 'n'], ['p', 'e', 'b', 'b', 'l', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "prePP"), ("adposition", "op"), ("object", "pointlike")] }

def ex_3_41b : Datum :=
  { id := "helmantel2002_3_41b"
    source := ⟨"helmantel-2002", "(41b), ch. 3, p. 77"⟩
    language := "dutc1256"
    primaryText := "Jan stapt de kiezelsteen op"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['s', 't', 'a', 'p', 't'], ['s', 't', 'e', 'p', 's'], [⟨['s', 't', 'a', 'p', 't'], ['s', 't', 'e', 'p', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['k', 'i', 'e', 'z', 'e', 'l', 's', 't', 'e', 'e', 'n'], ['p', 'e', 'b', 'b', 'l', 'e'], [⟨['k', 'i', 'e', 'z', 'e', 'l', 's', 't', 'e', 'e', 'n'], ['p', 'e', 'b', 'b', 'l', 'e'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("test", "licensing"), ("structure", "postPP"), ("adposition", "op"), ("object", "pointlike")] }

def ex_3_42a : Datum :=
  { id := "helmantel2002_3_42a"
    source := ⟨"helmantel-2002", "(42a), ch. 3, p. 77"⟩
    language := "dutc1256"
    primaryText := "dat Jan de berg nu op wandelt"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩, ⟨['n', 'u'], ['n', 'o', 'w'], [⟨['n', 'u'], ['n', 'o', 'w'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩, ⟨['w', 'a', 'n', 'd', 'e', 'l', 't'], ['w', 'a', 'l', 'k', 's'], [⟨['w', 'a', 'n', 'd', 'e', 'l', 't'], ['w', 'a', 'l', 'k', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "extraction"), ("structure", "postPP"), ("adposition", "op"), ("object", "definite")] }

def ex_3_42b : Datum :=
  { id := "helmantel2002_3_42b"
    source := ⟨"helmantel-2002", "(42b), ch. 3, p. 77"⟩
    language := "dutc1256"
    primaryText := "dat Jan er nu in woont"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], [⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['n', 'u'], ['n', 'o', 'w'], [⟨['n', 'u'], ['n', 'o', 'w'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], [⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "extraction"), ("structure", "rWordPP"), ("adposition", "in"), ("object", "rWord")] }

def ex_3_42c : Datum :=
  { id := "helmantel2002_3_42c"
    source := ⟨"helmantel-2002", "(42b*), printed a second b., ch. 3, p. 77"⟩
    language := "dutc1256"
    primaryText := "dat Jan de flats nu tussen woont"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['f', 'l', 'a', 't', 's'], ['f', 'l', 'a', 't', 's'], [⟨['f', 'l', 'a', 't', 's'], ['f', 'l', 'a', 't', 's'], none⟩]⟩, ⟨['n', 'u'], ['n', 'o', 'w'], [⟨['n', 'u'], ['n', 'o', 'w'], none⟩]⟩, ⟨['t', 'u', 's', 's', 'e', 'n'], ['b', 'e', 't', 'w', 'e', 'e', 'n'], [⟨['t', 'u', 's', 's', 'e', 'n'], ['b', 'e', 't', 'w', 'e', 'e', 'n'], none⟩]⟩, ⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], [⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "extraction"), ("structure", "prePP"), ("adposition", "tussen"), ("object", "definite")] }

def ex_4_9a_voor : Datum :=
  { id := "helmantel2002_4_9a_voor"
    source := ⟨"helmantel-2002", "(9a), ch. 4, p. 103"⟩
    language := "dutc1256"
    primaryText := "twee meter voor de auto"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['v', 'o', 'o', 'r'], ['i', 'n', ' ', 'f', 'r', 'o', 'n', 't', ' ', 'o', 'f'], [⟨['v', 'o', 'o', 'r'], ['i', 'n', ' ', 'f', 'r', 'o', 'n', 't', ' ', 'o', 'f'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'u', 't', 'o'], ['c', 'a', 'r'], [⟨['a', 'u', 't', 'o'], ['c', 'a', 'r'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "length"), ("adposition", "voor")] }

def ex_4_9a_achter : Datum :=
  { id := "helmantel2002_4_9a_achter"
    source := ⟨"helmantel-2002", "(9a), ch. 4, p. 103"⟩
    language := "dutc1256"
    primaryText := "twee meter achter de auto"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['a', 'c', 'h', 't', 'e', 'r'], ['b', 'e', 'h', 'i', 'n', 'd'], [⟨['a', 'c', 'h', 't', 'e', 'r'], ['b', 'e', 'h', 'i', 'n', 'd'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'u', 't', 'o'], ['c', 'a', 'r'], [⟨['a', 'u', 't', 'o'], ['c', 'a', 'r'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "length"), ("adposition", "achter")] }

def ex_4_9b_boven : Datum :=
  { id := "helmantel2002_4_9b_boven"
    source := ⟨"helmantel-2002", "(9b), ch. 4, p. 103"⟩
    language := "dutc1256"
    primaryText := "twee meter boven ons"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['b', 'o', 'v', 'e', 'n'], ['a', 'b', 'o', 'v', 'e'], [⟨['b', 'o', 'v', 'e', 'n'], ['a', 'b', 'o', 'v', 'e'], none⟩]⟩, ⟨['o', 'n', 's'], ['u', 's'], [⟨['o', 'n', 's'], ['u', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "length"), ("adposition", "boven")] }

def ex_4_9b_onder : Datum :=
  { id := "helmantel2002_4_9b_onder"
    source := ⟨"helmantel-2002", "(9b), ch. 4, p. 103"⟩
    language := "dutc1256"
    primaryText := "twee meter onder ons"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['o', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], [⟨['o', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], none⟩]⟩, ⟨['o', 'n', 's'], ['u', 's'], [⟨['o', 'n', 's'], ['u', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "length"), ("adposition", "onder")] }

def ex_4_9c : Datum :=
  { id := "helmantel2002_4_9c"
    source := ⟨"helmantel-2002", "(9c), ch. 4, p. 103"⟩
    language := "dutc1256"
    primaryText := "twee meter naast het raam"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['n', 'a', 'a', 's', 't'], ['n', 'e', 'x', 't', ' ', 't', 'o'], [⟨['n', 'a', 'a', 's', 't'], ['n', 'e', 'x', 't', ' ', 't', 'o'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['r', 'a', 'a', 'm'], ['w', 'i', 'n', 'd', 'o', 'w'], [⟨['r', 'a', 'a', 'm'], ['w', 'i', 'n', 'd', 'o', 'w'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "length"), ("adposition", "naast")] }

def ex_4_9d : Datum :=
  { id := "helmantel2002_4_9d"
    source := ⟨"helmantel-2002", "(9d), ch. 4, p. 103"⟩
    language := "dutc1256"
    primaryText := "twee kilometer buiten de stad"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['k', 'i', 'l', 'o', 'm', 'e', 't', 'e', 'r'], ['k', 'i', 'l', 'o', 'm', 'e', 't', 'r', 'e', 's'], [⟨['k', 'i', 'l', 'o', 'm', 'e', 't', 'e', 'r'], ['k', 'i', 'l', 'o', 'm', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['b', 'u', 'i', 't', 'e', 'n'], ['o', 'u', 't', 's', 'i', 'd', 'e'], [⟨['b', 'u', 'i', 't', 'e', 'n'], ['o', 'u', 't', 's', 'i', 'd', 'e'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'a', 'd'], ['c', 'i', 't', 'y'], [⟨['s', 't', 'a', 'd'], ['c', 'i', 't', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "length"), ("adposition", "buiten")] }

def ex_4_10a_in : Datum :=
  { id := "helmantel2002_4_10a_in"
    source := ⟨"helmantel-2002", "(10a), ch. 4, p. 103"⟩
    language := "dutc1256"
    primaryText := "twee meter in de berg"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "length"), ("adposition", "in")] }

def ex_4_10a_op : Datum :=
  { id := "helmantel2002_4_10a_op"
    source := ⟨"helmantel-2002", "(10a), ch. 4, p. 103"⟩
    language := "dutc1256"
    primaryText := "twee meter op de berg"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "length"), ("adposition", "op")] }

def ex_4_10b : Datum :=
  { id := "helmantel2002_4_10b"
    source := ⟨"helmantel-2002", "(10b), ch. 4, p. 104"⟩
    language := "dutc1256"
    primaryText := "twee meter binnen de stad"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['b', 'i', 'n', 'n', 'e', 'n'], ['i', 'n', 's', 'i', 'd', 'e'], [⟨['b', 'i', 'n', 'n', 'e', 'n'], ['i', 'n', 's', 'i', 'd', 'e'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'a', 'd'], ['c', 'i', 't', 'y'], [⟨['s', 't', 'a', 'd'], ['c', 'i', 't', 'y'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "length"), ("adposition", "binnen")] }

def ex_4_10c : Datum :=
  { id := "helmantel2002_4_10c"
    source := ⟨"helmantel-2002", "(10c), ch. 4, p. 104"⟩
    language := "dutc1256"
    primaryText := "twee meter bij de auto"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['b', 'i', 'j'], ['n', 'e', 'a', 'r'], [⟨['b', 'i', 'j'], ['n', 'e', 'a', 'r'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['a', 'u', 't', 'o'], ['c', 'a', 'r'], [⟨['a', 'u', 't', 'o'], ['c', 'a', 'r'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "length"), ("adposition", "bij")] }

def ex_4_10d : Datum :=
  { id := "helmantel2002_4_10d"
    source := ⟨"helmantel-2002", "(10d), ch. 4, p. 104"⟩
    language := "dutc1256"
    primaryText := "twee meter tussen het raam en de deur"
    glossedWords := [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], [⟨['t', 'w', 'e', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], [⟨['m', 'e', 't', 'e', 'r'], ['m', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['t', 'u', 's', 's', 'e', 'n'], ['b', 'e', 't', 'w', 'e', 'e', 'n'], [⟨['t', 'u', 's', 's', 'e', 'n'], ['b', 'e', 't', 'w', 'e', 'e', 'n'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['r', 'a', 'a', 'm'], ['w', 'i', 'n', 'd', 'o', 'w'], [⟨['r', 'a', 'a', 'm'], ['w', 'i', 'n', 'd', 'o', 'w'], none⟩]⟩, ⟨['e', 'n'], ['a', 'n', 'd'], [⟨['e', 'n'], ['a', 'n', 'd'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['d', 'e', 'u', 'r'], ['d', 'o', 'o', 'r'], [⟨['d', 'e', 'u', 'r'], ['d', 'o', 'o', 'r'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "length"), ("adposition", "tussen")] }

def ex_4_15a : Datum :=
  { id := "helmantel2002_4_15a"
    source := ⟨"helmantel-2002", "(15a), ch. 4, p. 106"⟩
    language := "dutc1256"
    primaryText := "Het boek hangt 30 cm aan de muur"
    glossedWords := [⟨['H', 'e', 't'], ['t', 'h', 'e'], [⟨['H', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], [⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['h', 'a', 'n', 'g', 't'], ['h', 'a', 'n', 'g', 's'], [⟨['h', 'a', 'n', 'g', 't'], ['h', 'a', 'n', 'g', 's'], none⟩]⟩, ⟨['3', '0', ' ', 'c', 'm'], ['3', '0', ' ', 'c', 'm'], [⟨['3', '0', ' ', 'c', 'm'], ['3', '0', ' ', 'c', 'm'], none⟩]⟩, ⟨['a', 'a', 'n'], ['o', 'n'], [⟨['a', 'a', 'n'], ['o', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['m', 'u', 'u', 'r'], ['w', 'a', 'l', 'l'], [⟨['m', 'u', 'u', 'r'], ['w', 'a', 'l', 'l'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "length"), ("adposition", "aan")] }

def ex_4_15b : Datum :=
  { id := "helmantel2002_4_15b"
    source := ⟨"helmantel-2002", "(15b), ch. 4, p. 106"⟩
    language := "dutc1256"
    primaryText := "Jan woont 30 meter bij de molen"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], [⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['3', '0', ' ', 'm', 'e', 't', 'e', 'r'], ['3', '0', ' ', 'm', 'e', 't', 'r', 'e', 's'], [⟨['3', '0', ' ', 'm', 'e', 't', 'e', 'r'], ['3', '0', ' ', 'm', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['b', 'i', 'j'], ['n', 'e', 'a', 'r'], [⟨['b', 'i', 'j'], ['n', 'e', 'a', 'r'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['m', 'o', 'l', 'e', 'n'], ['m', 'i', 'l', 'l'], [⟨['m', 'o', 'l', 'e', 'n'], ['m', 'i', 'l', 'l'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "length"), ("adposition", "bij")] }

def ex_4_15c : Datum :=
  { id := "helmantel2002_4_15c"
    source := ⟨"helmantel-2002", "(15c), ch. 4, p. 106"⟩
    language := "dutc1256"
    primaryText := "Piet woont 30 km tussen Leiden en Pieterburen"
    glossedWords := [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], [⟨['P', 'i', 'e', 't'], ['P', 'i', 'e', 't'], none⟩]⟩, ⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], [⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['3', '0', ' ', 'k', 'm'], ['3', '0', ' ', 'k', 'm'], [⟨['3', '0', ' ', 'k', 'm'], ['3', '0', ' ', 'k', 'm'], none⟩]⟩, ⟨['t', 'u', 's', 's', 'e', 'n'], ['b', 'e', 't', 'w', 'e', 'e', 'n'], [⟨['t', 'u', 's', 's', 'e', 'n'], ['b', 'e', 't', 'w', 'e', 'e', 'n'], none⟩]⟩, ⟨['L', 'e', 'i', 'd', 'e', 'n'], ['L', 'e', 'i', 'd', 'e', 'n'], [⟨['L', 'e', 'i', 'd', 'e', 'n'], ['L', 'e', 'i', 'd', 'e', 'n'], none⟩]⟩, ⟨['e', 'n'], ['a', 'n', 'd'], [⟨['e', 'n'], ['a', 'n', 'd'], none⟩]⟩, ⟨['P', 'i', 'e', 't', 'e', 'r', 'b', 'u', 'r', 'e', 'n'], ['P', 'i', 'e', 't', 'e', 'r', 'b', 'u', 'r', 'e', 'n'], [⟨['P', 'i', 'e', 't', 'e', 'r', 'b', 'u', 'r', 'e', 'n'], ['P', 'i', 'e', 't', 'e', 'r', 'b', 'u', 'r', 'e', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "length"), ("adposition", "tussen")] }

def ex_4_15d : Datum :=
  { id := "helmantel2002_4_15d"
    source := ⟨"helmantel-2002", "(15d), ch. 4, p. 106"⟩
    language := "dutc1256"
    primaryText := "Joris staat 2 meter in het strafschopgebied"
    glossedWords := [⟨['J', 'o', 'r', 'i', 's'], ['J', 'o', 'r', 'i', 's'], [⟨['J', 'o', 'r', 'i', 's'], ['J', 'o', 'r', 'i', 's'], none⟩]⟩, ⟨['s', 't', 'a', 'a', 't'], ['s', 't', 'a', 'n', 'd', 's'], [⟨['s', 't', 'a', 'a', 't'], ['s', 't', 'a', 'n', 'd', 's'], none⟩]⟩, ⟨['2', ' ', 'm', 'e', 't', 'e', 'r'], ['2', ' ', 'm', 'e', 't', 'r', 'e', 's'], [⟨['2', ' ', 'm', 'e', 't', 'e', 'r'], ['2', ' ', 'm', 'e', 't', 'r', 'e', 's'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'r', 'a', 'f', 's', 'c', 'h', 'o', 'p', 'g', 'e', 'b', 'i', 'e', 'd'], ['p', 'e', 'n', 'a', 'l', 't', 'y', ' ', 'a', 'r', 'e', 'a'], [⟨['s', 't', 'r', 'a', 'f', 's', 'c', 'h', 'o', 'p', 'g', 'e', 'b', 'i', 'e', 'd'], ['p', 'e', 'n', 'a', 'l', 't', 'y', ' ', 'a', 'r', 'e', 'a'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "length"), ("adposition", "in")] }

def ex_4_15e : Datum :=
  { id := "helmantel2002_4_15e"
    source := ⟨"helmantel-2002", "(15e), ch. 4, p. 106"⟩
    language := "dutc1256"
    primaryText := "Korneel woont 1 km binnen de bebouwde kom"
    glossedWords := [⟨['K', 'o', 'r', 'n', 'e', 'e', 'l'], ['K', 'o', 'r', 'n', 'e', 'e', 'l'], [⟨['K', 'o', 'r', 'n', 'e', 'e', 'l'], ['K', 'o', 'r', 'n', 'e', 'e', 'l'], none⟩]⟩, ⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], [⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['1', ' ', 'k', 'm'], ['1', ' ', 'k', 'm'], [⟨['1', ' ', 'k', 'm'], ['1', ' ', 'k', 'm'], none⟩]⟩, ⟨['b', 'i', 'n', 'n', 'e', 'n'], ['i', 'n', 's', 'i', 'd', 'e'], [⟨['b', 'i', 'n', 'n', 'e', 'n'], ['i', 'n', 's', 'i', 'd', 'e'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'b', 'o', 'u', 'w', 'd', 'e', ' ', 'k', 'o', 'm'], ['b', 'u', 'i', 'l', 't', '-', 'u', 'p', ' ', 'a', 'r', 'e', 'a'], []⟩]
    judgment := .nearlyUngrammatical
    paperFeatures := [("test", "length"), ("adposition", "binnen")] }

def ex_4_19a_achter : Datum :=
  { id := "helmantel2002_4_19a_achter"
    source := ⟨"helmantel-2002", "(19a), ch. 4, p. 107"⟩
    language := "dutc1256"
    primaryText := "Jan woont vlak achter het station"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], [⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], [⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], none⟩]⟩, ⟨['a', 'c', 'h', 't', 'e', 'r'], ['b', 'e', 'h', 'i', 'n', 'd'], [⟨['a', 'c', 'h', 't', 'e', 'r'], ['b', 'e', 'h', 'i', 'n', 'd'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], [⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "vlak"), ("adposition", "achter")] }

def ex_4_19a_boven : Datum :=
  { id := "helmantel2002_4_19a_boven"
    source := ⟨"helmantel-2002", "(19a), ch. 4, p. 107"⟩
    language := "dutc1256"
    primaryText := "Jan woont vlak boven het station"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], [⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], [⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], none⟩]⟩, ⟨['b', 'o', 'v', 'e', 'n'], ['a', 'b', 'o', 'v', 'e'], [⟨['b', 'o', 'v', 'e', 'n'], ['a', 'b', 'o', 'v', 'e'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], [⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "vlak"), ("adposition", "boven")] }

def ex_4_19a_onder : Datum :=
  { id := "helmantel2002_4_19a_onder"
    source := ⟨"helmantel-2002", "(19a), ch. 4, p. 107"⟩
    language := "dutc1256"
    primaryText := "Jan woont vlak onder het station"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], [⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], [⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], none⟩]⟩, ⟨['o', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], [⟨['o', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], [⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "vlak"), ("adposition", "onder")] }

def ex_4_19a_bij : Datum :=
  { id := "helmantel2002_4_19a_bij"
    source := ⟨"helmantel-2002", "(19a), ch. 4, p. 107"⟩
    language := "dutc1256"
    primaryText := "Jan woont vlak bij het station"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], [⟨['w', 'o', 'o', 'n', 't'], ['l', 'i', 'v', 'e', 's'], none⟩]⟩, ⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], [⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], none⟩]⟩, ⟨['b', 'i', 'j'], ['n', 'e', 'a', 'r'], [⟨['b', 'i', 'j'], ['n', 'e', 'a', 'r'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], [⟨['s', 't', 'a', 't', 'i', 'o', 'n'], ['s', 't', 'a', 't', 'i', 'o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "vlak"), ("adposition", "bij")] }

def ex_4_19b : Datum :=
  { id := "helmantel2002_4_19b"
    source := ⟨"helmantel-2002", "(19b), ch. 4, p. 107"⟩
    language := "dutc1256"
    primaryText := "De bal ligt vlak buiten het strafschopgebied"
    glossedWords := [⟨['D', 'e'], ['t', 'h', 'e'], [⟨['D', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'a', 'l'], ['b', 'a', 'l', 'l'], [⟨['b', 'a', 'l'], ['b', 'a', 'l', 'l'], none⟩]⟩, ⟨['l', 'i', 'g', 't'], ['l', 'i', 'e', 's'], [⟨['l', 'i', 'g', 't'], ['l', 'i', 'e', 's'], none⟩]⟩, ⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], [⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], none⟩]⟩, ⟨['b', 'u', 'i', 't', 'e', 'n'], ['o', 'u', 't', 's', 'i', 'd', 'e'], [⟨['b', 'u', 'i', 't', 'e', 'n'], ['o', 'u', 't', 's', 'i', 'd', 'e'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'r', 'a', 'f', 's', 'c', 'h', 'o', 'p', 'g', 'e', 'b', 'i', 'e', 'd'], ['p', 'e', 'n', 'a', 'l', 't', 'y', ' ', 'a', 'r', 'e', 'a'], [⟨['s', 't', 'r', 'a', 'f', 's', 'c', 'h', 'o', 'p', 'g', 'e', 'b', 'i', 'e', 'd'], ['p', 'e', 'n', 'a', 'l', 't', 'y', ' ', 'a', 'r', 'e', 'a'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "vlak"), ("adposition", "buiten")] }

def ex_4_19c : Datum :=
  { id := "helmantel2002_4_19c"
    source := ⟨"helmantel-2002", "(19c), ch. 4, p. 108"⟩
    language := "dutc1256"
    primaryText := "Het kasteel ligt vlak aan het water"
    glossedWords := [⟨['H', 'e', 't'], ['t', 'h', 'e'], [⟨['H', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['k', 'a', 's', 't', 'e', 'e', 'l'], ['c', 'a', 's', 't', 'l', 'e'], [⟨['k', 'a', 's', 't', 'e', 'e', 'l'], ['c', 'a', 's', 't', 'l', 'e'], none⟩]⟩, ⟨['l', 'i', 'g', 't'], ['l', 'i', 'e', 's'], [⟨['l', 'i', 'g', 't'], ['l', 'i', 'e', 's'], none⟩]⟩, ⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], [⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], none⟩]⟩, ⟨['a', 'a', 'n'], ['o', 'n'], [⟨['a', 'a', 'n'], ['o', 'n'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['w', 'a', 't', 'e', 'r'], ['w', 'a', 't', 'e', 'r'], [⟨['w', 'a', 't', 'e', 'r'], ['w', 'a', 't', 'e', 'r'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "vlak"), ("adposition", "aan")] }

def ex_4_20a : Datum :=
  { id := "helmantel2002_4_20a"
    source := ⟨"helmantel-2002", "(20a), ch. 4, p. 108"⟩
    language := "dutc1256"
    primaryText := "Peter staat vlak op de grond"
    glossedWords := [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], none⟩]⟩, ⟨['s', 't', 'a', 'a', 't'], ['s', 't', 'a', 'n', 'd', 's'], [⟨['s', 't', 'a', 'a', 't'], ['s', 't', 'a', 'n', 'd', 's'], none⟩]⟩, ⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], [⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['g', 'r', 'o', 'n', 'd'], ['g', 'r', 'o', 'u', 'n', 'd'], [⟨['g', 'r', 'o', 'n', 'd'], ['g', 'r', 'o', 'u', 'n', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "vlak"), ("adposition", "op")] }

def ex_4_20b : Datum :=
  { id := "helmantel2002_4_20b"
    source := ⟨"helmantel-2002", "(20b), ch. 4, p. 108"⟩
    language := "dutc1256"
    primaryText := "Peter staat vlak tussen de wolkenkrabbers"
    glossedWords := [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], none⟩]⟩, ⟨['s', 't', 'a', 'a', 't'], ['s', 't', 'a', 'n', 'd', 's'], [⟨['s', 't', 'a', 'a', 't'], ['s', 't', 'a', 'n', 'd', 's'], none⟩]⟩, ⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], [⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], none⟩]⟩, ⟨['t', 'u', 's', 's', 'e', 'n'], ['b', 'e', 't', 'w', 'e', 'e', 'n'], [⟨['t', 'u', 's', 's', 'e', 'n'], ['b', 'e', 't', 'w', 'e', 'e', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['w', 'o', 'l', 'k', 'e', 'n', 'k', 'r', 'a', 'b', 'b', 'e', 'r', 's'], ['s', 'k', 'y', ' ', 's', 'c', 'r', 'a', 'p', 'e', 'r', 's'], [⟨['w', 'o', 'l', 'k', 'e', 'n', 'k', 'r', 'a', 'b', 'b', 'e', 'r', 's'], ['s', 'k', 'y', ' ', 's', 'c', 'r', 'a', 'p', 'e', 'r', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "vlak"), ("adposition", "tussen")] }

def ex_4_20c : Datum :=
  { id := "helmantel2002_4_20c"
    source := ⟨"helmantel-2002", "(20c), ch. 4, p. 108"⟩
    language := "dutc1256"
    primaryText := "De bal ligt vlak in het strafschopgebied"
    glossedWords := [⟨['D', 'e'], ['t', 'h', 'e'], [⟨['D', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'a', 'l'], ['b', 'a', 'l', 'l'], [⟨['b', 'a', 'l'], ['b', 'a', 'l', 'l'], none⟩]⟩, ⟨['l', 'i', 'g', 't'], ['l', 'i', 'e', 's'], [⟨['l', 'i', 'g', 't'], ['l', 'i', 'e', 's'], none⟩]⟩, ⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], [⟨['v', 'l', 'a', 'k'], ['c', 'l', 'o', 's', 'e'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['h', 'e', 't'], ['t', 'h', 'e'], [⟨['h', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['s', 't', 'r', 'a', 'f', 's', 'c', 'h', 'o', 'p', 'g', 'e', 'b', 'i', 'e', 'd'], ['p', 'e', 'n', 'a', 'l', 't', 'y', ' ', 'a', 'r', 'e', 'a'], [⟨['s', 't', 'r', 'a', 'f', 's', 'c', 'h', 'o', 'p', 'g', 'e', 'b', 'i', 'e', 'd'], ['p', 'e', 'n', 'a', 'l', 't', 'y', ' ', 'a', 'r', 'e', 'a'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "vlak"), ("adposition", "in")] }

def ex_5_12a : Datum :=
  { id := "helmantel2002_5_12a"
    source := ⟨"helmantel-2002", "(12a), ch. 5, p. 127"⟩
    language := "dutc1256"
    primaryText := "dat Jan speelde erin"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['s', 'p', 'e', 'e', 'l', 'd', 'e'], ['p', 'l', 'a', 'y', 'e', 'd'], [⟨['s', 'p', 'e', 'e', 'l', 'd', 'e'], ['p', 'l', 'a', 'y', 'e', 'd'], none⟩]⟩, ⟨['e', 'r', 'i', 'n'], ['t', 'h', 'e', 'r', 'e', 'i', 'n'], [⟨['e', 'r', 'i', 'n'], ['t', 'h', 'e', 'r', 'e', 'i', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "extraposition"), ("structure", "rWordPP"), ("adposition", "in"), ("object", "rWord")] }

def ex_5_12b : Datum :=
  { id := "helmantel2002_5_12b"
    source := ⟨"helmantel-2002", "(12b), ch. 5, p. 127"⟩
    language := "dutc1256"
    primaryText := "dat Jan speelde in de tuin"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['s', 'p', 'e', 'e', 'l', 'd', 'e'], ['p', 'l', 'a', 'y', 'e', 'd'], [⟨['s', 'p', 'e', 'e', 'l', 'd', 'e'], ['p', 'l', 'a', 'y', 'e', 'd'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['t', 'u', 'i', 'n'], ['g', 'a', 'r', 'd', 'e', 'n'], [⟨['t', 'u', 'i', 'n'], ['g', 'a', 'r', 'd', 'e', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "extraposition"), ("structure", "prePP"), ("adposition", "in"), ("object", "definite")] }

def ex_5_17a : Datum :=
  { id := "helmantel2002_5_17a"
    source := ⟨"helmantel-2002", "(17a), ch. 5, p. 129"⟩
    language := "dutc1256"
    primaryText := "dat Johan een t-shirt draagt onder zijn toga aan"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'o', 'h', 'a', 'n'], ['J', 'o', 'h', 'a', 'n'], [⟨['J', 'o', 'h', 'a', 'n'], ['J', 'o', 'h', 'a', 'n'], none⟩]⟩, ⟨['e', 'e', 'n'], ['a'], [⟨['e', 'e', 'n'], ['a'], none⟩]⟩, ⟨['t', '-', 's', 'h', 'i', 'r', 't'], ['t', '-', 's', 'h', 'i', 'r', 't'], [⟨['t'], ['t'], none⟩, ⟨['s', 'h', 'i', 'r', 't'], ['s', 'h', 'i', 'r', 't'], some '-'⟩]⟩, ⟨['d', 'r', 'a', 'a', 'g', 't'], ['w', 'e', 'a', 'r', 's'], [⟨['d', 'r', 'a', 'a', 'g', 't'], ['w', 'e', 'a', 'r', 's'], none⟩]⟩, ⟨['o', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], [⟨['o', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], none⟩]⟩, ⟨['z', 'i', 'j', 'n'], ['h', 'i', 's'], [⟨['z', 'i', 'j', 'n'], ['h', 'i', 's'], none⟩]⟩, ⟨['t', 'o', 'g', 'a'], ['r', 'o', 'b', 'e'], [⟨['t', 'o', 'g', 'a'], ['r', 'o', 'b', 'e'], none⟩]⟩, ⟨['a', 'a', 'n'], ['o', 'n'], [⟨['a', 'a', 'n'], ['o', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "extraposition"), ("structure", "circumPP"), ("adposition", "onder"), ("object", "definite")] }

def ex_5_17b : Datum :=
  { id := "helmantel2002_5_17b"
    source := ⟨"helmantel-2002", "(17b), ch. 5, p. 129"⟩
    language := "dutc1256"
    primaryText := "dat Jan uitrustte tegen de muur aan"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['u', 'i', 't', 'r', 'u', 's', 't', 't', 'e'], ['r', 'e', 's', 't', 'e', 'd'], [⟨['u', 'i', 't', 'r', 'u', 's', 't', 't', 'e'], ['r', 'e', 's', 't', 'e', 'd'], none⟩]⟩, ⟨['t', 'e', 'g', 'e', 'n'], ['a', 'g', 'a', 'i', 'n', 's', 't'], [⟨['t', 'e', 'g', 'e', 'n'], ['a', 'g', 'a', 'i', 'n', 's', 't'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['m', 'u', 'u', 'r'], ['w', 'a', 'l', 'l'], [⟨['m', 'u', 'u', 'r'], ['w', 'a', 'l', 'l'], none⟩]⟩, ⟨['a', 'a', 'n'], ['o', 'n'], [⟨['a', 'a', 'n'], ['o', 'n'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "extraposition"), ("structure", "circumPP"), ("adposition", "tegen"), ("object", "definite")] }

def ex_5_17a_pre : Datum :=
  { id := "helmantel2002_5_17a_pre"
    source := ⟨"helmantel-2002", "(17a), ch. 5, p. 129"⟩
    language := "dutc1256"
    primaryText := "dat Johan een t-shirt draagt onder zijn toga"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'o', 'h', 'a', 'n'], ['J', 'o', 'h', 'a', 'n'], [⟨['J', 'o', 'h', 'a', 'n'], ['J', 'o', 'h', 'a', 'n'], none⟩]⟩, ⟨['e', 'e', 'n'], ['a'], [⟨['e', 'e', 'n'], ['a'], none⟩]⟩, ⟨['t', '-', 's', 'h', 'i', 'r', 't'], ['t', '-', 's', 'h', 'i', 'r', 't'], [⟨['t'], ['t'], none⟩, ⟨['s', 'h', 'i', 'r', 't'], ['s', 'h', 'i', 'r', 't'], some '-'⟩]⟩, ⟨['d', 'r', 'a', 'a', 'g', 't'], ['w', 'e', 'a', 'r', 's'], [⟨['d', 'r', 'a', 'a', 'g', 't'], ['w', 'e', 'a', 'r', 's'], none⟩]⟩, ⟨['o', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], [⟨['o', 'n', 'd', 'e', 'r'], ['u', 'n', 'd', 'e', 'r'], none⟩]⟩, ⟨['z', 'i', 'j', 'n'], ['h', 'i', 's'], [⟨['z', 'i', 'j', 'n'], ['h', 'i', 's'], none⟩]⟩, ⟨['t', 'o', 'g', 'a'], ['r', 'o', 'b', 'e'], [⟨['t', 'o', 'g', 'a'], ['r', 'o', 'b', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "extraposition"), ("structure", "prePP"), ("adposition", "onder"), ("object", "definite")] }

def ex_5_17b_pre : Datum :=
  { id := "helmantel2002_5_17b_pre"
    source := ⟨"helmantel-2002", "(17b), ch. 5, p. 129"⟩
    language := "dutc1256"
    primaryText := "dat Jan uitrustte tegen de muur"
    glossedWords := [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['d', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['u', 'i', 't', 'r', 'u', 's', 't', 't', 'e'], ['r', 'e', 's', 't', 'e', 'd'], [⟨['u', 'i', 't', 'r', 'u', 's', 't', 't', 'e'], ['r', 'e', 's', 't', 'e', 'd'], none⟩]⟩, ⟨['t', 'e', 'g', 'e', 'n'], ['a', 'g', 'a', 'i', 'n', 's', 't'], [⟨['t', 'e', 'g', 'e', 'n'], ['a', 'g', 'a', 'i', 'n', 's', 't'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['m', 'u', 'u', 'r'], ['w', 'a', 'l', 'l'], [⟨['m', 'u', 'u', 'r'], ['w', 'a', 'l', 'l'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "extraposition"), ("structure", "prePP"), ("adposition", "tegen"), ("object", "definite")] }

def ex_6_31a : Datum :=
  { id := "helmantel2002_6_31a"
    source := ⟨"helmantel-2002", "(31a), ch. 6, p. 155"⟩
    language := "dutc1256"
    primaryText := "Jan is de berg op gewandeld"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [⟨['b', 'e', 'r', 'g'], ['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩, ⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], [⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "postPP"), ("adposition", "op"), ("object", "definite")] }

def ex_6_31b : Datum :=
  { id := "helmantel2002_6_31b"
    source := ⟨"helmantel-2002", "(31b), ch. 6, p. 155"⟩
    language := "dutc1256"
    primaryText := "Jan is er op gewandeld"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], [⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['o', 'p'], ['o', 'n'], [⟨['o', 'p'], ['o', 'n'], none⟩]⟩, ⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], [⟨['g', 'e', 'w', 'a', 'n', 'd', 'e', 'l', 'd'], ['w', 'a', 'l', 'k', 'e', 'd'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "licensing"), ("structure", "postPP"), ("adposition", "op"), ("object", "rWord")] }

def ex_6_35b : Datum :=
  { id := "helmantel2002_6_35b"
    source := ⟨"helmantel-2002", "(35b), ch. 6, p. 156"⟩
    language := "dutc1256"
    primaryText := "Jan ging er vandaan"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['g', 'i', 'n', 'g'], ['w', 'e', 'n', 't'], [⟨['g', 'i', 'n', 'g'], ['w', 'e', 'n', 't'], none⟩]⟩, ⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], [⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['v', 'a', 'n', 'd', 'a', 'a', 'n'], ['a', 'w', 'a', 'y'], [⟨['v', 'a', 'n', 'd', 'a', 'a', 'n'], ['a', 'w', 'a', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "proPP"), ("adposition", "bij"), ("object", "rWord")] }

def ex_6_36a : Datum :=
  { id := "helmantel2002_6_36a"
    source := ⟨"helmantel-2002", "(36a), ch. 6, p. 156"⟩
    language := "dutc1256"
    primaryText := "Het boek valt van de tafel af"
    glossedWords := [⟨['H', 'e', 't'], ['t', 'h', 'e'], [⟨['H', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], [⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['v', 'a', 'l', 't'], ['f', 'a', 'l', 'l', 's'], [⟨['v', 'a', 'l', 't'], ['f', 'a', 'l', 'l', 's'], none⟩]⟩, ⟨['v', 'a', 'n'], ['f', 'r', 'o', 'm'], [⟨['v', 'a', 'n'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['t', 'a', 'f', 'e', 'l'], ['t', 'a', 'b', 'l', 'e'], [⟨['t', 'a', 'f', 'e', 'l'], ['t', 'a', 'b', 'l', 'e'], none⟩]⟩, ⟨['a', 'f'], ['o', 'f', 'f'], [⟨['a', 'f'], ['o', 'f', 'f'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "circumPP"), ("adposition", "van"), ("object", "definite")] }

def ex_6_36b : Datum :=
  { id := "helmantel2002_6_36b"
    source := ⟨"helmantel-2002", "(36b), ch. 6, p. 156"⟩
    language := "dutc1256"
    primaryText := "Het boek valt er af"
    glossedWords := [⟨['H', 'e', 't'], ['t', 'h', 'e'], [⟨['H', 'e', 't'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], [⟨['b', 'o', 'e', 'k'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['v', 'a', 'l', 't'], ['f', 'a', 'l', 'l', 's'], [⟨['v', 'a', 'l', 't'], ['f', 'a', 'l', 'l', 's'], none⟩]⟩, ⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], [⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['a', 'f'], ['o', 'f', 'f'], [⟨['a', 'f'], ['o', 'f', 'f'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "proPP"), ("adposition", "van"), ("object", "rWord")] }

def ex_6_37a : Datum :=
  { id := "helmantel2002_6_37a"
    source := ⟨"helmantel-2002", "(37a), ch. 6, p. 156"⟩
    language := "dutc1256"
    primaryText := "Jan rent naar de boom"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], [⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], none⟩]⟩, ⟨['n', 'a', 'a', 'r'], ['t', 'o'], [⟨['n', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['b', 'o', 'o', 'm'], ['t', 'r', 'e', 'e'], [⟨['b', 'o', 'o', 'm'], ['t', 'r', 'e', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "prePPDir"), ("adposition", "naar"), ("object", "definite")] }

def ex_6_37b : Datum :=
  { id := "helmantel2002_6_37b"
    source := ⟨"helmantel-2002", "(37b), ch. 6, p. 156"⟩
    language := "dutc1256"
    primaryText := "Jan rent er naar"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], [⟨['r', 'e', 'n', 't'], ['r', 'u', 'n', 's'], none⟩]⟩, ⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], [⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['n', 'a', 'a', 'r'], ['t', 'o'], [⟨['n', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "licensing"), ("structure", "postPP"), ("adposition", "naar"), ("object", "rWord")] }

def ex_6_38a : Datum :=
  { id := "helmantel2002_6_38a"
    source := ⟨"helmantel-2002", "(38a), ch. 6, p. 157"⟩
    language := "dutc1256"
    primaryText := "Jan luistert naar de muziek"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['l', 'u', 'i', 's', 't', 'e', 'r', 't'], ['l', 'i', 's', 't', 'e', 'n', 's'], [⟨['l', 'u', 'i', 's', 't', 'e', 'r', 't'], ['l', 'i', 's', 't', 'e', 'n', 's'], none⟩]⟩, ⟨['n', 'a', 'a', 'r'], ['t', 'o'], [⟨['n', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩, ⟨['d', 'e'], ['t', 'h', 'e'], [⟨['d', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['m', 'u', 'z', 'i', 'e', 'k'], ['m', 'u', 's', 'i', 'c'], [⟨['m', 'u', 'z', 'i', 'e', 'k'], ['m', 'u', 's', 'i', 'c'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "prePP"), ("adposition", "naar"), ("object", "definite")] }

def ex_6_38b : Datum :=
  { id := "helmantel2002_6_38b"
    source := ⟨"helmantel-2002", "(38b), ch. 6, p. 157"⟩
    language := "dutc1256"
    primaryText := "Jan luistert er naar"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['l', 'u', 'i', 's', 't', 'e', 'r', 't'], ['l', 'i', 's', 't', 'e', 'n', 's'], [⟨['l', 'u', 'i', 's', 't', 'e', 'r', 't'], ['l', 'i', 's', 't', 'e', 'n', 's'], none⟩]⟩, ⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], [⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['n', 'a', 'a', 'r'], ['t', 'o'], [⟨['n', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "rWordPP"), ("adposition", "naar"), ("object", "rWord")] }

def ex_6_39 : Datum :=
  { id := "helmantel2002_6_39"
    source := ⟨"helmantel-2002", "(39), ch. 6, p. 157"⟩
    language := "dutc1256"
    primaryText := "Jan gaat er naar toe"
    glossedWords := [⟨['J', 'a', 'n'], ['J', 'a', 'n'], [⟨['J', 'a', 'n'], ['J', 'a', 'n'], none⟩]⟩, ⟨['g', 'a', 'a', 't'], ['g', 'o', 'e', 's'], [⟨['g', 'a', 'a', 't'], ['g', 'o', 'e', 's'], none⟩]⟩, ⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], [⟨['e', 'r'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['n', 'a', 'a', 'r'], ['t', 'o'], [⟨['n', 'a', 'a', 'r'], ['t', 'o'], none⟩]⟩, ⟨['t', 'o', 'e'], ['t', 'o'], [⟨['t', 'o', 'e'], ['t', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "licensing"), ("structure", "circumRPP"), ("adposition", "naar"), ("object", "rWord")] }

def all : List Datum := [ex_1_24a_plek, ex_1_24a_reis, ex_1_24b_reis, ex_1_24b_plek, ex_1_25a, ex_1_25b, ex_1_26a, ex_1_26b, ex_1_26c, ex_1_27_naar, ex_1_27_tot, ex_1_28a, ex_1_28b, ex_1_29a, ex_1_29b, ex_1_30a, ex_1_30b, ex_1_30c, ex_1_30d, ex_1_31a, ex_1_31b, ex_1_31c, ex_1_31d, ex_4_27c, ex_4_28c, ex_4_28d_om, ex_4_28d_langs, ex_4_28d_voorbij, ex_4_28e, ex_2_13, ex_2_14a, ex_2_14b, ex_2_18, ex_2_29a, ex_2_29b, ex_2_36, ex_3_38a, ex_3_38b_bare, ex_3_38b_de, ex_3_39a, ex_3_39b_bare, ex_3_39b_het, ex_3_40a, ex_3_40b, ex_3_41a, ex_3_41b, ex_3_42a, ex_3_42b, ex_3_42c, ex_4_9a_voor, ex_4_9a_achter, ex_4_9b_boven, ex_4_9b_onder, ex_4_9c, ex_4_9d, ex_4_10a_in, ex_4_10a_op, ex_4_10b, ex_4_10c, ex_4_10d, ex_4_15a, ex_4_15b, ex_4_15c, ex_4_15d, ex_4_15e, ex_4_19a_achter, ex_4_19a_boven, ex_4_19a_onder, ex_4_19a_bij, ex_4_19b, ex_4_19c, ex_4_20a, ex_4_20b, ex_4_20c, ex_5_12a, ex_5_12b, ex_5_17a, ex_5_17b, ex_5_17a_pre, ex_5_17b_pre, ex_6_31a, ex_6_31b, ex_6_35b, ex_6_36a, ex_6_36b, ex_6_37a, ex_6_37b, ex_6_38a, ex_6_38b, ex_6_39]

end Helmantel2002.Examples
