module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Marantz1991` — typed example data

Auto-generated from `Linglib/Data/Examples/Marantz1991.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Marantz1991.Examples`.
-/

@[expose] public section

namespace Marantz1991.Examples

def m1991_1a : Datum :=
  { id := "m1991_1a"
    source := ⟨"marantz-1991", "(1a)"⟩
    language := "nucl1302"
    primaryText := "vano pikr-ob-s mariḳaze."
    glossedWords := [⟨['v', 'a', 'n', 'o'], ['V', 'a', 'n', 'o', '.', 'N', 'O', 'M'], [⟨['v', 'a', 'n', 'o'], ['V', 'a', 'n', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['p', 'i', 'k', 'r', '-', 'o', 'b', '-', 's'], ['t', 'h', 'i', 'n', 'k', '-', 'I', 'N', 'F', 'L', '.', 'I'], []⟩, ⟨['m', 'a', 'r', 'i', 'ḳ', 'a', 'z', 'e'], ['M', 'a', 'r', 'i', 'k', 'a', '.', 'o', 'n'], [⟨['m', 'a', 'r', 'i', 'ḳ', 'a', 'z', 'e'], ['M', 'a', 'r', 'i', 'k', 'a', '.', 'o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "unergative"), ("inflection", "I"), ("subject", "NOM")] }

def m1991_1b : Datum :=
  { id := "m1991_1b"
    source := ⟨"marantz-1991", "(1b)"⟩
    language := "nucl1302"
    primaryText := "vano-m i-pikr-a mariḳaze."
    glossedWords := [⟨['v', 'a', 'n', 'o', '-', 'm'], ['V', 'a', 'n', 'o', '-', 'E', 'R', 'G'], [⟨['v', 'a', 'n', 'o'], ['V', 'a', 'n', 'o'], none⟩, ⟨['m'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['i', '-', 'p', 'i', 'k', 'r', '-', 'a'], ['t', 'h', 'i', 'n', 'k', '-', 'I', 'N', 'F', 'L', '.', 'I', 'I'], []⟩, ⟨['m', 'a', 'r', 'i', 'ḳ', 'a', 'z', 'e'], ['M', 'a', 'r', 'i', 'k', 'a', '.', 'o', 'n'], [⟨['m', 'a', 'r', 'i', 'ḳ', 'a', 'z', 'e'], ['M', 'a', 'r', 'i', 'k', 'a', '.', 'o', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "unergative"), ("inflection", "II"), ("subject", "ERG")] }

def m1991_1c : Datum :=
  { id := "m1991_1c"
    source := ⟨"marantz-1991", "(1c)"⟩
    language := "nucl1302"
    primaryText := "nino gia-s surateb-s a-čven-eb-s."
    glossedWords := [⟨['n', 'i', 'n', 'o'], ['N', 'i', 'n', 'o', '.', 'N', 'O', 'M'], [⟨['n', 'i', 'n', 'o'], ['N', 'i', 'n', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['g', 'i', 'a', '-', 's'], ['G', 'i', 'a', '-', 'D', 'A', 'T'], [⟨['g', 'i', 'a'], ['G', 'i', 'a'], none⟩, ⟨['s'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['s', 'u', 'r', 'a', 't', 'e', 'b', '-', 's'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's', '-', 'D', 'A', 'T'], [⟨['s', 'u', 'r', 'a', 't', 'e', 'b'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], none⟩, ⟨['s'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['a', '-', 'č', 'v', 'e', 'n', '-', 'e', 'b', '-', 's'], ['s', 'h', 'o', 'w', '-', 'I', 'N', 'F', 'L', '.', 'I'], []⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "transitive"), ("inflection", "I"), ("subject", "NOM"), ("object", "DAT")] }

def m1991_1d : Datum :=
  { id := "m1991_1d"
    source := ⟨"marantz-1991", "(1d)"⟩
    language := "nucl1302"
    primaryText := "nino-m gia-s surateb-i a-čven-a"
    glossedWords := [⟨['n', 'i', 'n', 'o', '-', 'm'], ['N', 'i', 'n', 'o', '-', 'E', 'R', 'G'], [⟨['n', 'i', 'n', 'o'], ['N', 'i', 'n', 'o'], none⟩, ⟨['m'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['g', 'i', 'a', '-', 's'], ['G', 'i', 'a', '-', 'D', 'A', 'T'], [⟨['g', 'i', 'a'], ['G', 'i', 'a'], none⟩, ⟨['s'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['s', 'u', 'r', 'a', 't', 'e', 'b', '-', 'i'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's', '-', 'N', 'O', 'M'], [⟨['s', 'u', 'r', 'a', 't', 'e', 'b'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['a', '-', 'č', 'v', 'e', 'n', '-', 'a'], ['s', 'h', 'o', 'w', '-', 'I', 'N', 'F', 'L', '.', 'I', 'I'], []⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "transitive"), ("inflection", "II"), ("subject", "ERG"), ("object", "NOM")] }

def m1991_2a : Datum :=
  { id := "m1991_2a"
    source := ⟨"marantz-1991", "(2a)"⟩
    language := "nucl1302"
    primaryText := "es saxl-i ivane-s a=u-šendeb-a."
    glossedWords := [⟨['e', 's'], ['t', 'h', 'i', 's'], [⟨['e', 's'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'a', 'x', 'l', '-', 'i'], ['h', 'o', 'u', 's', 'e', '-', 'N', 'O', 'M'], [⟨['s', 'a', 'x', 'l'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['i', 'v', 'a', 'n', 'e', '-', 's'], ['I', 'v', 'a', 'n', '-', 'D', 'A', 'T'], [⟨['i', 'v', 'a', 'n', 'e'], ['I', 'v', 'a', 'n'], none⟩, ⟨['s'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['a', '=', 'u', '-', 'š', 'e', 'n', 'd', 'e', 'b', '-', 'a'], ['P', 'r', 'e', 'V', '=', 'b', 'u', 'i', 'l', 't', '-', 'I', 'N', 'F', 'L', '.', 'I', '.', '3', 'S', 'G'], []⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "unaccusative"), ("inflection", "I"), ("subject", "NOM")] }

def m1991_2b : Datum :=
  { id := "m1991_2b"
    source := ⟨"marantz-1991", "(2b)"⟩
    language := "nucl1302"
    primaryText := "es saxl-i ivane-s a=u-šend-a."
    glossedWords := [⟨['e', 's'], ['t', 'h', 'i', 's'], [⟨['e', 's'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['s', 'a', 'x', 'l', '-', 'i'], ['h', 'o', 'u', 's', 'e', '-', 'N', 'O', 'M'], [⟨['s', 'a', 'x', 'l'], ['h', 'o', 'u', 's', 'e'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['i', 'v', 'a', 'n', 'e', '-', 's'], ['I', 'v', 'a', 'n', '-', 'D', 'A', 'T'], [⟨['i', 'v', 'a', 'n', 'e'], ['I', 'v', 'a', 'n'], none⟩, ⟨['s'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['a', '=', 'u', '-', 'š', 'e', 'n', 'd', '-', 'a'], ['P', 'r', 'e', 'V', '=', 'b', 'u', 'i', 'l', 't', '-', 'I', 'N', 'F', 'L', '.', 'I', 'I', '.', '3', 'S', 'G'], []⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "unaccusative"), ("inflection", "II"), ("subject", "NOM")] }

def m1991_3a : Datum :=
  { id := "m1991_3a"
    source := ⟨"marantz-1991", "(3a)"⟩
    language := "nucl1302"
    primaryText := "šen pelamuš-i g-i-qvar-s."
    glossedWords := [⟨['š', 'e', 'n'], ['y', 'o', 'u', '.', 'D', 'A', 'T'], [⟨['š', 'e', 'n'], ['y', 'o', 'u', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['p', 'e', 'l', 'a', 'm', 'u', 'š', '-', 'i'], ['p', 'e', 'l', 'a', 'm', 'u', 's', 'i', '-', 'N', 'O', 'M'], [⟨['p', 'e', 'l', 'a', 'm', 'u', 'š'], ['p', 'e', 'l', 'a', 'm', 'u', 's', 'i'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['g', '-', 'i', '-', 'q', 'v', 'a', 'r', '-', 's'], ['A', 'G', 'R', '-', 'l', 'i', 'k', 'e', '-', 'I', 'N', 'F', 'L', '.', 'I'], []⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "psych"), ("inflection", "I"), ("subject", "DAT"), ("object", "NOM")] }

def m1991_3b : Datum :=
  { id := "m1991_3b"
    source := ⟨"marantz-1991", "(3b)"⟩
    language := "nucl1302"
    primaryText := "šen pelamuš-i g-e-qvar-e."
    glossedWords := [⟨['š', 'e', 'n'], ['y', 'o', 'u', '.', 'D', 'A', 'T'], [⟨['š', 'e', 'n'], ['y', 'o', 'u', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['p', 'e', 'l', 'a', 'm', 'u', 'š', '-', 'i'], ['p', 'e', 'l', 'a', 'm', 'u', 's', 'i', '-', 'N', 'O', 'M'], [⟨['p', 'e', 'l', 'a', 'm', 'u', 'š'], ['p', 'e', 'l', 'a', 'm', 'u', 's', 'i'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['g', '-', 'e', '-', 'q', 'v', 'a', 'r', '-', 'e'], ['A', 'G', 'R', '-', 'l', 'i', 'k', 'e', '-', 'I', 'N', 'F', 'L', '.', 'I', 'I'], []⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "psych"), ("inflection", "II"), ("subject", "DAT"), ("object", "NOM")] }

def m1991_4a : Datum :=
  { id := "m1991_4a"
    source := ⟨"marantz-1991", "(4a)"⟩
    language := "hind1269"
    primaryText := "siita aayii."
    glossedWords := [⟨['s', 'i', 'i', 't', 'a'], ['S', 'i', 't', 'a', '.', 'F', 'E', 'M'], [⟨['s', 'i', 'i', 't', 'a'], ['S', 'i', 't', 'a', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['a', 'a', 'y', 'i', 'i'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '/', 'c', 'a', 'm', 'e', '-', 'F', 'E', 'M'], []⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "unaccusative"), ("inflection", "perfect"), ("subject", "NOM")] }

def m1991_4a_erg : Datum :=
  { id := "m1991_4a_erg"
    source := ⟨"marantz-1991", "(4a)"⟩
    language := "hind1269"
    primaryText := "siita ne aayii."
    glossedWords := [⟨['s', 'i', 'i', 't', 'a'], ['S', 'i', 't', 'a', '.', 'F', 'E', 'M'], [⟨['s', 'i', 'i', 't', 'a'], ['S', 'i', 't', 'a', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['n', 'e'], ['E', 'R', 'G'], [⟨['n', 'e'], ['E', 'R', 'G'], none⟩]⟩, ⟨['a', 'a', 'y', 'i', 'i'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '/', 'c', 'a', 'm', 'e', '-', 'F', 'E', 'M'], []⟩]
    judgment := .ungrammatical
    paperFeatures := [("clause", "unaccusative"), ("inflection", "perfect"), ("subject", "ERG")] }

def m1991_4b : Datum :=
  { id := "m1991_4b"
    source := ⟨"marantz-1991", "(4b)"⟩
    language := "hind1269"
    primaryText := "kutte bhoNke."
    glossedWords := [⟨['k', 'u', 't', 't', 'e'], ['d', 'o', 'g', 's', '.', 'M', 'A', 'S', 'C', '.', 'P', 'L'], [⟨['k', 'u', 't', 't', 'e'], ['d', 'o', 'g', 's', '.', 'M', 'A', 'S', 'C', '.', 'P', 'L'], none⟩]⟩, ⟨['b', 'h', 'o', 'N', 'k', 'e'], ['b', 'a', 'r', 'k', 'e', 'd', '.', 'M', 'A', 'S', 'C', '.', 'P', 'L'], [⟨['b', 'h', 'o', 'N', 'k', 'e'], ['b', 'a', 'r', 'k', 'e', 'd', '.', 'M', 'A', 'S', 'C', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "unergative"), ("inflection", "perfect"), ("subject", "NOM")] }

def m1991_4c : Datum :=
  { id := "m1991_4c"
    source := ⟨"marantz-1991", "(4c)"⟩
    language := "hind1269"
    primaryText := "kuttoN ne bhoNkaa."
    glossedWords := [⟨['k', 'u', 't', 't', 'o', 'N'], ['d', 'o', 'g', 's', '.', 'P', 'L'], [⟨['k', 'u', 't', 't', 'o', 'N'], ['d', 'o', 'g', 's', '.', 'P', 'L'], none⟩]⟩, ⟨['n', 'e'], ['E', 'R', 'G'], [⟨['n', 'e'], ['E', 'R', 'G'], none⟩]⟩, ⟨['b', 'h', 'o', 'N', 'k', 'a', 'a'], ['b', 'a', 'r', 'k', 'e', 'd', '.', 'M', 'A', 'S', 'C', '.', 'S', 'G'], [⟨['b', 'h', 'o', 'N', 'k', 'a', 'a'], ['b', 'a', 'r', 'k', 'e', 'd', '.', 'M', 'A', 'S', 'C', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "unergative"), ("inflection", "perfect"), ("subject", "ERG")] }

def m1991_4d : Datum :=
  { id := "m1991_4d"
    source := ⟨"marantz-1991", "(4d)"⟩
    language := "hind1269"
    primaryText := "raam ne roTii khaayii thii."
    glossedWords := [⟨['r', 'a', 'a', 'm'], ['R', 'a', 'm', '.', 'M', 'A', 'S', 'C'], [⟨['r', 'a', 'a', 'm'], ['R', 'a', 'm', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['n', 'e'], ['E', 'R', 'G'], [⟨['n', 'e'], ['E', 'R', 'G'], none⟩]⟩, ⟨['r', 'o', 'T', 'i', 'i'], ['b', 'r', 'e', 'a', 'd', '.', 'F', 'E', 'M'], [⟨['r', 'o', 'T', 'i', 'i'], ['b', 'r', 'e', 'a', 'd', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['k', 'h', 'a', 'a', 'y', 'i', 'i'], ['e', 'a', 't', '.', 'F', 'E', 'M'], [⟨['k', 'h', 'a', 'a', 'y', 'i', 'i'], ['e', 'a', 't', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['t', 'h', 'i', 'i'], ['b', 'e', '.', 'P', 'A', 'S', 'T', '.', 'F', 'E', 'M'], [⟨['t', 'h', 'i', 'i'], ['b', 'e', '.', 'P', 'A', 'S', 'T', '.', 'F', 'E', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "transitive"), ("inflection", "perfect"), ("subject", "ERG"), ("object", "NOM")] }

def m1991_5a : Datum :=
  { id := "m1991_5a"
    source := ⟨"marantz-1991", "(5a)"⟩
    language := "basq1248"
    primaryText := "Ni etorri naiz."
    glossedWords := [⟨['N', 'i'], ['I', '.', 'A', 'B', 'S'], [⟨['N', 'i'], ['I', '.', 'A', 'B', 'S'], none⟩]⟩, ⟨['e', 't', 'o', 'r', 'r', 'i'], ['c', 'o', 'm', 'e'], [⟨['e', 't', 'o', 'r', 'r', 'i'], ['c', 'o', 'm', 'e'], none⟩]⟩, ⟨['n', 'a', 'i', 'z'], ['1', 'S', 'G', '.', 'b', 'e'], [⟨['n', 'a', 'i', 'z'], ['1', 'S', 'G', '.', 'b', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "unaccusative"), ("subject", "ABS")] }

def m1991_5b : Datum :=
  { id := "m1991_5b"
    source := ⟨"marantz-1991", "(5b)"⟩
    language := "basq1248"
    primaryText := "Nik lan egin dut."
    glossedWords := [⟨['N', 'i', 'k'], ['I', '.', 'E', 'R', 'G'], [⟨['N', 'i', 'k'], ['I', '.', 'E', 'R', 'G'], none⟩]⟩, ⟨['l', 'a', 'n'], ['w', 'o', 'r', 'k'], [⟨['l', 'a', 'n'], ['w', 'o', 'r', 'k'], none⟩]⟩, ⟨['e', 'g', 'i', 'n'], ['d', 'o'], [⟨['e', 'g', 'i', 'n'], ['d', 'o'], none⟩]⟩, ⟨['d', 'u', 't'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['d', 'u', 't'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "unergative"), ("subject", "ERG")] }

def m1991_5c : Datum :=
  { id := "m1991_5c"
    source := ⟨"marantz-1991", "(5c)"⟩
    language := "basq1248"
    primaryText := "Nik libura ekarri dut."
    glossedWords := [⟨['N', 'i', 'k'], ['I', '.', 'E', 'R', 'G'], [⟨['N', 'i', 'k'], ['I', '.', 'E', 'R', 'G'], none⟩]⟩, ⟨['l', 'i', 'b', 'u', 'r', 'a'], ['b', 'o', 'o', 'k', '.', 'A', 'B', 'S'], [⟨['l', 'i', 'b', 'u', 'r', 'a'], ['b', 'o', 'o', 'k', '.', 'A', 'B', 'S'], none⟩]⟩, ⟨['e', 'k', 'a', 'r', 'r', 'i'], ['b', 'o', 'u', 'g', 'h', 't'], [⟨['e', 'k', 'a', 'r', 'r', 'i'], ['b', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['d', 'u', 't'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], [⟨['d', 'u', 't'], ['h', 'a', 'v', 'e', '.', '1', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("clause", "transitive"), ("subject", "ERG"), ("object", "ABS")] }

def all : List Datum := [m1991_1a, m1991_1b, m1991_1c, m1991_1d, m1991_2a, m1991_2b, m1991_3a, m1991_3b, m1991_4a, m1991_4a_erg, m1991_4b, m1991_4c, m1991_4d, m1991_5a, m1991_5b, m1991_5c]

/-- The type of clause an example illustrates. -/
inductive ClauseType where
  /-- transitive: a transitive clause -/
  | transitive
  /-- unergative: an unergative clause -/
  | unergative
  /-- unaccusative: an unaccusative clause -/
  | unaccusative
  /-- psych: a clause with a psychological predicate and a dative experiencer -/
  | psych
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `clause`. -/
def clauseType (e : Datum) : Option ClauseType :=
  e.parse? "clause" [("transitive", .transitive), ("unergative", .unergative), ("unaccusative", .unaccusative),
    ("psych", .psych)]

end Marantz1991.Examples
