module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Song2022` — typed example data

Auto-generated from `Linglib/Data/Examples/Song2022.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Song2022.Examples`.
-/

@[expose] public section

namespace Song2022.Examples

def ex_3a_possibly_not : Datum :=
  { id := "song2022_3a_possibly_not"
    source := ⟨"nilsen-2003", "(4a)"⟩
    language := "norw1258"
    primaryText := "Ståle har muligens ikke spist hvetekakene sine."
    glossedWords := [⟨['S', 't', 'å', 'l', 'e'], ['S'], [⟨['S', 't', 'å', 'l', 'e'], ['S'], none⟩]⟩, ⟨['h', 'a', 'r'], ['h', 'a', 's'], [⟨['h', 'a', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], [⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], none⟩]⟩, ⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], [⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], none⟩]⟩, ⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], [⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'v', 'e', 't', 'e', 'k', 'a', 'k', 'e', 'n', 'e'], ['t', 'h', 'e', '-', 'w', 'h', 'e', 'a', 't', 'i', 'e', 's'], []⟩, ⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], [⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("item", "possibly"), ("item", "not"), ("direction", "descending")] }

def ex_3a_not_possibly : Datum :=
  { id := "song2022_3a_not_possibly"
    source := ⟨"nilsen-2003", "(4b)"⟩
    language := "norw1258"
    primaryText := "Ståle har ikke muligens spist hvetekakene sine."
    glossedWords := [⟨['S', 't', 'å', 'l', 'e'], ['S'], [⟨['S', 't', 'å', 'l', 'e'], ['S'], none⟩]⟩, ⟨['h', 'a', 'r'], ['h', 'a', 's'], [⟨['h', 'a', 'r'], ['h', 'a', 's'], none⟩]⟩, ⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], [⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], none⟩]⟩, ⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], [⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], none⟩]⟩, ⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], [⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'v', 'e', 't', 'e', 'k', 'a', 'k', 'e', 'n', 'e'], ['t', 'h', 'e', '-', 'w', 'h', 'e', 'a', 't', 'i', 'e', 's'], []⟩, ⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], [⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("item", "not"), ("item", "possibly"), ("direction", "descending")] }

def ex_3b_not_always : Datum :=
  { id := "song2022_3b_not_always"
    source := ⟨"nilsen-2003", "(5a)"⟩
    language := "norw1258"
    primaryText := "Ståle hadde ikke alltid spist hvetekakene sine."
    glossedWords := [⟨['S', 't', 'å', 'l', 'e'], ['S'], [⟨['S', 't', 'å', 'l', 'e'], ['S'], none⟩]⟩, ⟨['h', 'a', 'd', 'd', 'e'], ['h', 'a', 'd'], [⟨['h', 'a', 'd', 'd', 'e'], ['h', 'a', 'd'], none⟩]⟩, ⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], [⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], none⟩]⟩, ⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], [⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'v', 'e', 't', 'e', 'k', 'a', 'k', 'e', 'n', 'e'], ['t', 'h', 'e', '-', 'w', 'h', 'e', 'a', 't', 'i', 'e', 's'], []⟩, ⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], [⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("item", "not"), ("item", "always"), ("direction", "descending")] }

def ex_3b_always_not : Datum :=
  { id := "song2022_3b_always_not"
    source := ⟨"nilsen-2003", "(5b)"⟩
    language := "norw1258"
    primaryText := "Ståle hadde alltid ikke spist hvetekakene sine."
    glossedWords := [⟨['S', 't', 'å', 'l', 'e'], ['S'], [⟨['S', 't', 'å', 'l', 'e'], ['S'], none⟩]⟩, ⟨['h', 'a', 'd', 'd', 'e'], ['h', 'a', 'd'], [⟨['h', 'a', 'd', 'd', 'e'], ['h', 'a', 'd'], none⟩]⟩, ⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], [⟨['i', 'k', 'k', 'e'], ['n', 'o', 't'], none⟩]⟩, ⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], [⟨['s', 'p', 'i', 's', 't'], ['e', 'a', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'v', 'e', 't', 'e', 'k', 'a', 'k', 'e', 'n', 'e'], ['t', 'h', 'e', '-', 'w', 'h', 'e', 'a', 't', 'i', 'e', 's'], []⟩, ⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], [⟨['s', 'i', 'n', 'e'], ['h', 'i', 's'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("item", "always"), ("item", "not"), ("direction", "descending")] }

def ex_3c : Datum :=
  { id := "song2022_3c"
    source := ⟨"nilsen-2003", "(7a)"⟩
    language := "norw1258"
    primaryText := "Dette er et morsomt, gratis spill hvor spillerne alltid muligens er et klikk fra å vinne $1000!"
    glossedWords := [⟨['D', 'e', 't', 't', 'e'], ['t', 'h', 'i', 's'], [⟨['D', 'e', 't', 't', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['e', 'r'], ['i', 's'], [⟨['e', 'r'], ['i', 's'], none⟩]⟩, ⟨['e', 't'], ['a'], [⟨['e', 't'], ['a'], none⟩]⟩, ⟨['m', 'o', 'r', 's', 'o', 'm', 't', ','], ['f', 'u', 'n'], [⟨['m', 'o', 'r', 's', 'o', 'm', 't'], ['f', 'u', 'n'], none⟩]⟩, ⟨['g', 'r', 'a', 't', 'i', 's'], ['f', 'r', 'e', 'e'], [⟨['g', 'r', 'a', 't', 'i', 's'], ['f', 'r', 'e', 'e'], none⟩]⟩, ⟨['s', 'p', 'i', 'l', 'l'], ['g', 'a', 'm', 'e'], [⟨['s', 'p', 'i', 'l', 'l'], ['g', 'a', 'm', 'e'], none⟩]⟩, ⟨['h', 'v', 'o', 'r'], ['w', 'h', 'e', 'r', 'e'], [⟨['h', 'v', 'o', 'r'], ['w', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['s', 'p', 'i', 'l', 'l', 'e', 'r', 'n', 'e'], ['t', 'h', 'e', '-', 'p', 'l', 'a', 'y', 'e', 'r', 's'], []⟩, ⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], [⟨['a', 'l', 'l', 't', 'i', 'd'], ['a', 'l', 'w', 'a', 'y', 's'], none⟩]⟩, ⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], [⟨['m', 'u', 'l', 'i', 'g', 'e', 'n', 's'], ['p', 'o', 's', 's', 'i', 'b', 'l', 'y'], none⟩]⟩, ⟨['e', 'r'], ['a', 'r', 'e'], [⟨['e', 'r'], ['a', 'r', 'e'], none⟩]⟩, ⟨['e', 't'], ['o', 'n', 'e'], [⟨['e', 't'], ['o', 'n', 'e'], none⟩]⟩, ⟨['k', 'l', 'i', 'k', 'k'], ['c', 'l', 'i', 'c', 'k'], [⟨['k', 'l', 'i', 'k', 'k'], ['c', 'l', 'i', 'c', 'k'], none⟩]⟩, ⟨['f', 'r', 'a'], ['f', 'r', 'o', 'm'], [⟨['f', 'r', 'a'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['å'], ['t', 'o'], [⟨['å'], ['t', 'o'], none⟩]⟩, ⟨['v', 'i', 'n', 'n', 'e'], ['w', 'i', 'n'], [⟨['v', 'i', 'n', 'n', 'e'], ['w', 'i', 'n'], none⟩]⟩, ⟨['$', '1', '0', '0', '0'], ['$', '1', '0', '0', '0'], [⟨['$', '1', '0', '0', '0'], ['$', '1', '0', '0', '0'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("item", "always"), ("item", "possibly"), ("direction", "descending")] }

def ex_4a_wh_che : Datum :=
  { id := "song2022_4a_wh_che"
    source := ⟨"song-2022", "(4a)"⟩
    language := "vene1258"
    primaryText := "Me domando chi che Nane ga visto al marcà."
    glossedWords := [⟨['M', 'e'], ['m', 'e'], [⟨['M', 'e'], ['m', 'e'], none⟩]⟩, ⟨['d', 'o', 'm', 'a', 'n', 'd', 'o'], ['I', '.', 'a', 's', 'k'], [⟨['d', 'o', 'm', 'a', 'n', 'd', 'o'], ['I', '.', 'a', 's', 'k'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'o'], [⟨['c', 'h', 'i'], ['w', 'h', 'o'], none⟩]⟩, ⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['N', 'a', 'n', 'e'], ['N', 'a', 'n', 'e'], [⟨['N', 'a', 'n', 'e'], ['N', 'a', 'n', 'e'], none⟩]⟩, ⟨['g', 'a'], ['h', 'a', 's'], [⟨['g', 'a'], ['h', 'a', 's'], none⟩]⟩, ⟨['v', 'i', 's', 't', 'o'], ['s', 'e', 'e', 'n'], [⟨['v', 'i', 's', 't', 'o'], ['s', 'e', 'e', 'n'], none⟩]⟩, ⟨['a', 'l'], ['a', 't', '.', 't', 'h', 'e'], [⟨['a', 'l'], ['a', 't', '.', 't', 'h', 'e'], none⟩]⟩, ⟨['m', 'a', 'r', 'c', 'à'], ['m', 'a', 'r', 'k', 'e', 't'], [⟨['m', 'a', 'r', 'c', 'à'], ['m', 'a', 'r', 'k', 'e', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("item", "wh-phrase"), ("item", "complementizer"), ("direction", "descending")] }

def ex_4a_che_wh : Datum :=
  { id := "song2022_4a_che_wh"
    source := ⟨"song-2022", "(4a)"⟩
    language := "vene1258"
    primaryText := "Me domando che chi Nane ga visto al marcà."
    glossedWords := [⟨['M', 'e'], ['m', 'e'], [⟨['M', 'e'], ['m', 'e'], none⟩]⟩, ⟨['d', 'o', 'm', 'a', 'n', 'd', 'o'], ['I', '.', 'a', 's', 'k'], [⟨['d', 'o', 'm', 'a', 'n', 'd', 'o'], ['I', '.', 'a', 's', 'k'], none⟩]⟩, ⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'o'], [⟨['c', 'h', 'i'], ['w', 'h', 'o'], none⟩]⟩, ⟨['N', 'a', 'n', 'e'], ['N', 'a', 'n', 'e'], [⟨['N', 'a', 'n', 'e'], ['N', 'a', 'n', 'e'], none⟩]⟩, ⟨['g', 'a'], ['h', 'a', 's'], [⟨['g', 'a'], ['h', 'a', 's'], none⟩]⟩, ⟨['v', 'i', 's', 't', 'o'], ['s', 'e', 'e', 'n'], [⟨['v', 'i', 's', 't', 'o'], ['s', 'e', 'e', 'n'], none⟩]⟩, ⟨['a', 'l'], ['a', 't', '.', 't', 'h', 'e'], [⟨['a', 'l'], ['a', 't', '.', 't', 'h', 'e'], none⟩]⟩, ⟨['m', 'a', 'r', 'c', 'à'], ['m', 'a', 'r', 'k', 'e', 't'], [⟨['m', 'a', 'r', 'c', 'à'], ['m', 'a', 'r', 'k', 'e', 't'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("item", "complementizer"), ("item", "wh-phrase"), ("direction", "descending")] }

def ex_4b_che_topic : Datum :=
  { id := "song2022_4b_che_topic"
    source := ⟨"song-2022", "(4b)"⟩
    language := "vene1258"
    primaryText := "Me dispiase che a Marco i ghe gabia ditto cussi."
    glossedWords := [⟨['M', 'e'], ['m', 'e'], [⟨['M', 'e'], ['m', 'e'], none⟩]⟩, ⟨['d', 'i', 's', 'p', 'i', 'a', 's', 'e'], ['i', 's', '.', 's', 'o', 'r', 'r', 'y'], [⟨['d', 'i', 's', 'p', 'i', 'a', 's', 'e'], ['i', 's', '.', 's', 'o', 'r', 'r', 'y'], none⟩]⟩, ⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['M', 'a', 'r', 'c', 'o'], ['M', 'a', 'r', 'c', 'o'], [⟨['M', 'a', 'r', 'c', 'o'], ['M', 'a', 'r', 'c', 'o'], none⟩]⟩, ⟨['i'], ['t', 'h', 'e', 'y'], [⟨['i'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['g', 'h', 'e'], ['t', 'o', '.', 'h', 'i', 'm'], [⟨['g', 'h', 'e'], ['t', 'o', '.', 'h', 'i', 'm'], none⟩]⟩, ⟨['g', 'a', 'b', 'i', 'a'], ['h', 'a', 'v', 'e', '.', 'S', 'U', 'B', 'J'], [⟨['g', 'a', 'b', 'i', 'a'], ['h', 'a', 'v', 'e', '.', 'S', 'U', 'B', 'J'], none⟩]⟩, ⟨['d', 'i', 't', 't', 'o'], ['t', 'o', 'l', 'd'], [⟨['d', 'i', 't', 't', 'o'], ['t', 'o', 'l', 'd'], none⟩]⟩, ⟨['c', 'u', 's', 's', 'i'], ['s', 'o'], [⟨['c', 'u', 's', 's', 'i'], ['s', 'o'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("item", "complementizer"), ("item", "dislocated phrase"), ("direction", "descending")] }

def ex_4b_topic_che : Datum :=
  { id := "song2022_4b_topic_che"
    source := ⟨"song-2022", "(4b)"⟩
    language := "vene1258"
    primaryText := "Me dispiase a Marco che i ghe gabia ditto cussi."
    glossedWords := [⟨['M', 'e'], ['m', 'e'], [⟨['M', 'e'], ['m', 'e'], none⟩]⟩, ⟨['d', 'i', 's', 'p', 'i', 'a', 's', 'e'], ['i', 's', '.', 's', 'o', 'r', 'r', 'y'], [⟨['d', 'i', 's', 'p', 'i', 'a', 's', 'e'], ['i', 's', '.', 's', 'o', 'r', 'r', 'y'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['M', 'a', 'r', 'c', 'o'], ['M', 'a', 'r', 'c', 'o'], [⟨['M', 'a', 'r', 'c', 'o'], ['M', 'a', 'r', 'c', 'o'], none⟩]⟩, ⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['i'], ['t', 'h', 'e', 'y'], [⟨['i'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['g', 'h', 'e'], ['t', 'o', '.', 'h', 'i', 'm'], [⟨['g', 'h', 'e'], ['t', 'o', '.', 'h', 'i', 'm'], none⟩]⟩, ⟨['g', 'a', 'b', 'i', 'a'], ['h', 'a', 'v', 'e', '.', 'S', 'U', 'B', 'J'], [⟨['g', 'a', 'b', 'i', 'a'], ['h', 'a', 'v', 'e', '.', 'S', 'U', 'B', 'J'], none⟩]⟩, ⟨['d', 'i', 't', 't', 'o'], ['t', 'o', 'l', 'd'], [⟨['d', 'i', 't', 't', 'o'], ['t', 'o', 'l', 'd'], none⟩]⟩, ⟨['c', 'u', 's', 's', 'i'], ['s', 'o'], [⟨['c', 'u', 's', 's', 'i'], ['s', 'o'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("item", "dislocated phrase"), ("item", "complementizer"), ("direction", "descending")] }

def ex_4c : Datum :=
  { id := "song2022_4c"
    source := ⟨"song-2022", "(4c)"⟩
    language := "vene1258"
    primaryText := "Me domando a chi el premio Nobel i ghe lo podarà dar."
    glossedWords := [⟨['M', 'e'], ['m', 'e'], [⟨['M', 'e'], ['m', 'e'], none⟩]⟩, ⟨['d', 'o', 'm', 'a', 'n', 'd', 'o'], ['I', '.', 'a', 's', 'k'], [⟨['d', 'o', 'm', 'a', 'n', 'd', 'o'], ['I', '.', 'a', 's', 'k'], none⟩]⟩, ⟨['a'], ['t', 'o'], [⟨['a'], ['t', 'o'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'o'], [⟨['c', 'h', 'i'], ['w', 'h', 'o'], none⟩]⟩, ⟨['e', 'l'], ['t', 'h', 'e'], [⟨['e', 'l'], ['t', 'h', 'e'], none⟩]⟩, ⟨['p', 'r', 'e', 'm', 'i', 'o'], ['p', 'r', 'i', 'z', 'e'], [⟨['p', 'r', 'e', 'm', 'i', 'o'], ['p', 'r', 'i', 'z', 'e'], none⟩]⟩, ⟨['N', 'o', 'b', 'e', 'l'], ['N', 'o', 'b', 'e', 'l'], [⟨['N', 'o', 'b', 'e', 'l'], ['N', 'o', 'b', 'e', 'l'], none⟩]⟩, ⟨['i'], ['t', 'h', 'e', 'y'], [⟨['i'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['g', 'h', 'e'], ['t', 'o', '.', 'h', 'i', 'm'], [⟨['g', 'h', 'e'], ['t', 'o', '.', 'h', 'i', 'm'], none⟩]⟩, ⟨['l', 'o'], ['i', 't'], [⟨['l', 'o'], ['i', 't'], none⟩]⟩, ⟨['p', 'o', 'd', 'a', 'r', 'à'], ['c', 'o', 'u', 'l', 'd'], [⟨['p', 'o', 'd', 'a', 'r', 'à'], ['c', 'o', 'u', 'l', 'd'], none⟩]⟩, ⟨['d', 'a', 'r'], ['g', 'i', 'v', 'e'], [⟨['d', 'a', 'r'], ['g', 'i', 'v', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("item", "wh-phrase"), ("item", "dislocated phrase"), ("direction", "descending")] }

def ex_5a : Datum :=
  { id := "song2022_5a"
    source := ⟨"song-2022", "(5a)"⟩
    language := "imba1240"
    primaryText := "miku-naya-wa-ju-n"
    glossedWords := [⟨['m', 'i', 'k', 'u', '-', 'n', 'a', 'y', 'a', '-', 'w', 'a', '-', 'j', 'u', '-', 'n'], ['e', 'a', 't', '-', 'D', 'E', 'S', '-', '1', '-', 'P', 'R', 'O', 'G', '-', '3'], [⟨['m', 'i', 'k', 'u'], ['e', 'a', 't'], none⟩, ⟨['n', 'a', 'y', 'a'], ['D', 'E', 'S'], some '-'⟩, ⟨['w', 'a'], ['1'], some '-'⟩, ⟨['j', 'u'], ['P', 'R', 'O', 'G'], some '-'⟩, ⟨['n'], ['3'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("item", "desiderative"), ("item", "first person"), ("item", "progressive"), ("direction", "ascending")] }

def ex_5b : Datum :=
  { id := "song2022_5b"
    source := ⟨"song-2022", "(5b)"⟩
    language := "imba1240"
    primaryText := "miku-ju-naya-wa-n"
    glossedWords := [⟨['m', 'i', 'k', 'u', '-', 'j', 'u', '-', 'n', 'a', 'y', 'a', '-', 'w', 'a', '-', 'n'], ['e', 'a', 't', '-', 'P', 'R', 'O', 'G', '-', 'D', 'E', 'S', '-', '1', '-', '3'], [⟨['m', 'i', 'k', 'u'], ['e', 'a', 't'], none⟩, ⟨['j', 'u'], ['P', 'R', 'O', 'G'], some '-'⟩, ⟨['n', 'a', 'y', 'a'], ['D', 'E', 'S'], some '-'⟩, ⟨['w', 'a'], ['1'], some '-'⟩, ⟨['n'], ['3'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("item", "progressive"), ("item", "desiderative"), ("item", "first person"), ("direction", "ascending")] }

def ju_wa : Datum :=
  { id := "song2022_ju_wa"
    source := ⟨"song-2022", "section 3.1"⟩
    language := "imba1240"
    primaryText := "-ju-wa-"
    judgment := .ungrammatical
    paperFeatures := [("item", "progressive"), ("item", "first person"), ("direction", "ascending")] }

def all : List Datum := [ex_3a_possibly_not, ex_3a_not_possibly, ex_3b_not_always, ex_3b_always_not, ex_3c, ex_4a_wh_che, ex_4a_che_wh, ex_4b_che_topic, ex_4b_topic_che, ex_4c, ex_5a, ex_5b, ju_wa]

/-- The expressions of the example whose order is at issue, from left to right. -/
inductive Item where
  /-- possibly: *muligens* ‘possibly’ -/
  | possibly
  /-- not: *ikke* ‘not’ -/
  | negation
  /-- always: *alltid* ‘always’ -/
  | always
  /-- wh-phrase: an embedded *wh*-phrase -/
  | wh
  /-- complementizer: *che* ‘that’ -/
  | complementizer
  /-- dislocated phrase: a clitic left-dislocated phrase -/
  | dislocated
  /-- desiderative: *-naya-* -/
  | desiderative
  /-- first person: *-wa-* -/
  | firstPerson
  /-- progressive: *-ju-* -/
  | progressive
  deriving DecidableEq, Repr, Fintype

/-- The values a row records under `item`. -/
def items (e : Datum) : List Item :=
  (e.features "item").filterMap (List.lookup · [("possibly", .possibly), ("not", .negation), ("always", .always), ("wh-phrase", .wh),
    ("complementizer", .complementizer), ("dislocated phrase", .dislocated),
    ("desiderative", .desiderative), ("first person", .firstPerson),
    ("progressive", .progressive)])

/-- The direction in which the source reads the order of the heads off the example. -/
inductive Direction where
  /-- descending: from the highest head down -/
  | descending
  /-- ascending: from the lowest head up, as with suffixes -/
  | ascending
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `direction`. -/
def direction (e : Datum) : Option Direction :=
  e.parse? "direction" [("descending", .descending), ("ascending", .ascending)]

/-- The paper's examples of transitivity failure. -/
inductive Example where
  | ex_3a_possibly_not
  | ex_3a_not_possibly
  | ex_3b_not_always
  | ex_3b_always_not
  | ex_3c
  | ex_4a_wh_che
  | ex_4a_che_wh
  | ex_4b_che_topic
  | ex_4b_topic_che
  | ex_4c
  | ex_5a
  | ex_5b
  | ju_wa
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_3a_possibly_not, .ex_3a_not_possibly, .ex_3b_not_always, .ex_3b_always_not, .ex_3c,
    .ex_4a_wh_che, .ex_4a_che_wh, .ex_4b_che_topic, .ex_4b_topic_che, .ex_4c, .ex_5a, .ex_5b,
    .ju_wa]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_3a_possibly_not => _root_.Song2022.Examples.ex_3a_possibly_not
  | .ex_3a_not_possibly => _root_.Song2022.Examples.ex_3a_not_possibly
  | .ex_3b_not_always => _root_.Song2022.Examples.ex_3b_not_always
  | .ex_3b_always_not => _root_.Song2022.Examples.ex_3b_always_not
  | .ex_3c => _root_.Song2022.Examples.ex_3c
  | .ex_4a_wh_che => _root_.Song2022.Examples.ex_4a_wh_che
  | .ex_4a_che_wh => _root_.Song2022.Examples.ex_4a_che_wh
  | .ex_4b_che_topic => _root_.Song2022.Examples.ex_4b_che_topic
  | .ex_4b_topic_che => _root_.Song2022.Examples.ex_4b_topic_che
  | .ex_4c => _root_.Song2022.Examples.ex_4c
  | .ex_5a => _root_.Song2022.Examples.ex_5a
  | .ex_5b => _root_.Song2022.Examples.ex_5b
  | .ju_wa => _root_.Song2022.Examples.ju_wa

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Song2022.Examples.all := rfl

/-- The values the example records under `item`. -/
def Example.items : Example → List Item
  | .ex_3a_possibly_not => [.possibly, .negation]
  | .ex_3a_not_possibly => [.negation, .possibly]
  | .ex_3b_not_always => [.negation, .always]
  | .ex_3b_always_not => [.always, .negation]
  | .ex_3c => [.always, .possibly]
  | .ex_4a_wh_che => [.wh, .complementizer]
  | .ex_4a_che_wh => [.complementizer, .wh]
  | .ex_4b_che_topic => [.complementizer, .dislocated]
  | .ex_4b_topic_che => [.dislocated, .complementizer]
  | .ex_4c => [.wh, .dislocated]
  | .ex_5a => [.desiderative, .firstPerson, .progressive]
  | .ex_5b => [.progressive, .desiderative, .firstPerson]
  | .ju_wa => [.progressive, .firstPerson]

theorem Example.items_datum :
    ∀ x : Example, _root_.Song2022.Examples.items x.datum = x.items := by
  decide +kernel

/-- The value the example records under `direction`. -/
def Example.direction : Example → Option Direction
  | .ex_3a_possibly_not => some .descending
  | .ex_3a_not_possibly => some .descending
  | .ex_3b_not_always => some .descending
  | .ex_3b_always_not => some .descending
  | .ex_3c => some .descending
  | .ex_4a_wh_che => some .descending
  | .ex_4a_che_wh => some .descending
  | .ex_4b_che_topic => some .descending
  | .ex_4b_topic_che => some .descending
  | .ex_4c => some .descending
  | .ex_5a => some .ascending
  | .ex_5b => some .ascending
  | .ju_wa => some .ascending

theorem Example.direction_datum :
    ∀ x : Example, _root_.Song2022.Examples.direction x.datum = x.direction := by
  decide +kernel

end Song2022.Examples
