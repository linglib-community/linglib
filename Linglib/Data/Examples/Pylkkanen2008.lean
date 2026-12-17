module

public import Linglib.Data.Examples.Schema

/-!
# `Pylkkanen2008` — typed example data

Auto-generated from `Linglib/Data/Examples/Pylkkanen2008.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Pylkkanen2008.Examples`.
-/

@[expose] public section

namespace Pylkkanen2008.Examples

def ex19a : Datum :=
  { id := "pylkkanen2008_ex19a"
    source := ⟨"pylkkanen-2008", "ch. 2, (19a)"⟩
    language := "stan1293"
    primaryText := "I baked him a cake."
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "recipient")] }

def ex19b : Datum :=
  { id := "pylkkanen2008_ex19b"
    source := ⟨"pylkkanen-2008", "ch. 2, (19b)"⟩
    language := "nucl1643"
    primaryText := "Taroo-ga Hanako-ni tegami-o kaita."
    glossedWords := [⟨['T', 'a', 'r', 'o', 'o', '-', 'g', 'a'], ['T', 'a', 'r', 'o', '-', 'N', 'O', 'M'], [⟨['T', 'a', 'r', 'o', 'o'], ['T', 'a', 'r', 'o'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['H', 'a', 'n', 'a', 'k', 'o', '-', 'n', 'i'], ['H', 'a', 'n', 'a', 'k', 'o', '-', 'D', 'A', 'T'], [⟨['H', 'a', 'n', 'a', 'k', 'o'], ['H', 'a', 'n', 'a', 'k', 'o'], none⟩, ⟨['n', 'i'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['t', 'e', 'g', 'a', 'm', 'i', '-', 'o'], ['l', 'e', 't', 't', 'e', 'r', '-', 'A', 'C', 'C'], [⟨['t', 'e', 'g', 'a', 'm', 'i'], ['l', 'e', 't', 't', 'e', 'r'], none⟩, ⟨['o'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['k', 'a', 'i', 't', 'a'], ['w', 'r', 'o', 't', 'e'], [⟨['k', 'a', 'i', 't', 'a'], ['w', 'r', 'o', 't', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "recipient")] }

def ex19c : Datum :=
  { id := "pylkkanen2008_ex19c"
    source := ⟨"pylkkanen-2008", "ch. 2, (19c)"⟩
    language := "kore1280"
    primaryText := "John-i Mary-hanthey pyunci-lul sse-ess-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'i'], ['J', 'o', 'h', 'n', '-', 'N', 'O', 'M'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'h', 'a', 'n', 't', 'h', 'e', 'y'], ['M', 'a', 'r', 'y', '-', 'D', 'A', 'T'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['h', 'a', 'n', 't', 'h', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['p', 'y', 'u', 'n', 'c', 'i', '-', 'l', 'u', 'l'], ['l', 'e', 't', 't', 'e', 'r', '-', 'A', 'C', 'C'], [⟨['p', 'y', 'u', 'n', 'c', 'i'], ['l', 'e', 't', 't', 'e', 'r'], none⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['s', 's', 'e', '-', 'e', 's', 's', '-', 't', 'a'], ['w', 'r', 'o', 't', 'e', '-', 'P', 'A', 'S', 'T', '-', 'P', 'L', 'A', 'I', 'N'], [⟨['s', 's', 'e'], ['w', 'r', 'o', 't', 'e'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['P', 'L', 'A', 'I', 'N'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "recipient")] }

def ex19d : Datum :=
  { id := "pylkkanen2008_ex19d"
    source := ⟨"pylkkanen-2008", "ch. 2, (19d)"⟩
    language := "gand1255"
    primaryText := "Mukasa ya-som-e-dde Katonga ekitabo."
    glossedWords := [⟨['M', 'u', 'k', 'a', 's', 'a'], ['M', 'u', 'k', 'a', 's', 'a'], [⟨['M', 'u', 'k', 'a', 's', 'a'], ['M', 'u', 'k', 'a', 's', 'a'], none⟩]⟩, ⟨['y', 'a', '-', 's', 'o', 'm', '-', 'e', '-', 'd', 'd', 'e'], ['3', 'S', 'G', '.', 'P', 'A', 'S', 'T', '-', 'r', 'e', 'a', 'd', '-', 'A', 'P', 'P', 'L', '-', 'P', 'A', 'S', 'T'], [⟨['y', 'a'], ['3', 'S', 'G', '.', 'P', 'A', 'S', 'T'], none⟩, ⟨['s', 'o', 'm'], ['r', 'e', 'a', 'd'], some '-'⟩, ⟨['e'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['d', 'd', 'e'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['K', 'a', 't', 'o', 'n', 'g', 'a'], ['K', 'a', 't', 'o', 'n', 'g', 'a'], [⟨['K', 'a', 't', 'o', 'n', 'g', 'a'], ['K', 'a', 't', 'o', 'n', 'g', 'a'], none⟩]⟩, ⟨['e', 'k', 'i', 't', 'a', 'b', 'o'], ['b', 'o', 'o', 'k'], [⟨['e', 'k', 'i', 't', 'a', 'b', 'o'], ['b', 'o', 'o', 'k'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "benefactive")] }

def ex19e : Datum :=
  { id := "pylkkanen2008_ex19e"
    source := ⟨"pylkkanen-2008", "ch. 2, (19e)"⟩
    language := "vend1245"
    primaryText := "Nd-o-tandulela tshimu ya mukegulu."
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "benefactive")] }

def ex19f : Datum :=
  { id := "pylkkanen2008_ex19f"
    source := ⟨"pylkkanen-2008", "ch. 2, (19f)"⟩
    language := "alba1267"
    primaryText := "Drita i poqi Agimit kek."
    glossedWords := [⟨['D', 'r', 'i', 't', 'a'], ['D', 'r', 'i', 't', 'a', '.', 'N', 'O', 'M'], [⟨['D', 'r', 'i', 't', 'a'], ['D', 'r', 'i', 't', 'a', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['i'], ['C', 'L'], [⟨['i'], ['C', 'L'], none⟩]⟩, ⟨['p', 'o', 'q', 'i'], ['b', 'a', 'k', 'e', 'd'], [⟨['p', 'o', 'q', 'i'], ['b', 'a', 'k', 'e', 'd'], none⟩]⟩, ⟨['A', 'g', 'i', 'm', 'i', 't'], ['A', 'g', 'i', 'm', '.', 'D', 'A', 'T'], [⟨['A', 'g', 'i', 'm', 'i', 't'], ['A', 'g', 'i', 'm', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['k', 'e', 'k'], ['c', 'a', 'k', 'e'], [⟨['k', 'e', 'k'], ['c', 'a', 'k', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "benefactive")] }

def ex20a : Datum :=
  { id := "pylkkanen2008_ex20a"
    source := ⟨"pylkkanen-2008", "ch. 2, (20a)"⟩
    language := "stan1293"
    primaryText := "I ran him."
    judgment := .ungrammatical
    paperFeatures := [("test", "unergative")] }

def ex20b : Datum :=
  { id := "pylkkanen2008_ex20b"
    source := ⟨"pylkkanen-2008", "ch. 2, (20b)"⟩
    language := "stan1293"
    primaryText := "I held him the bag."
    judgment := .ungrammatical
    paperFeatures := [("test", "static")] }

def ex21a : Datum :=
  { id := "pylkkanen2008_ex21a"
    source := ⟨"pylkkanen-2008", "ch. 2, (21a)"⟩
    language := "nucl1643"
    primaryText := "Taroo-ga Hanako-ni hasit-ta."
    glossedWords := [⟨['T', 'a', 'r', 'o', 'o', '-', 'g', 'a'], ['T', 'a', 'r', 'o', '-', 'N', 'O', 'M'], [⟨['T', 'a', 'r', 'o', 'o'], ['T', 'a', 'r', 'o'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['H', 'a', 'n', 'a', 'k', 'o', '-', 'n', 'i'], ['H', 'a', 'n', 'a', 'k', 'o', '-', 'D', 'A', 'T'], [⟨['H', 'a', 'n', 'a', 'k', 'o'], ['H', 'a', 'n', 'a', 'k', 'o'], none⟩, ⟨['n', 'i'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['h', 'a', 's', 'i', 't', '-', 't', 'a'], ['r', 'u', 'n', '-', 'P', 'A', 'S', 'T'], [⟨['h', 'a', 's', 'i', 't'], ['r', 'u', 'n'], none⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "unergative")] }

def ex21b : Datum :=
  { id := "pylkkanen2008_ex21b"
    source := ⟨"pylkkanen-2008", "ch. 2, (21b)"⟩
    language := "nucl1643"
    primaryText := "Taroo-ga Hanako-ni kanojo-no kaban-o mot-ta."
    glossedWords := [⟨['T', 'a', 'r', 'o', 'o', '-', 'g', 'a'], ['T', 'a', 'r', 'o', '-', 'N', 'O', 'M'], [⟨['T', 'a', 'r', 'o', 'o'], ['T', 'a', 'r', 'o'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['H', 'a', 'n', 'a', 'k', 'o', '-', 'n', 'i'], ['H', 'a', 'n', 'a', 'k', 'o', '-', 'D', 'A', 'T'], [⟨['H', 'a', 'n', 'a', 'k', 'o'], ['H', 'a', 'n', 'a', 'k', 'o'], none⟩, ⟨['n', 'i'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['k', 'a', 'n', 'o', 'j', 'o', '-', 'n', 'o'], ['s', 'h', 'e', '-', 'G', 'E', 'N'], [⟨['k', 'a', 'n', 'o', 'j', 'o'], ['s', 'h', 'e'], none⟩, ⟨['n', 'o'], ['G', 'E', 'N'], some '-'⟩]⟩, ⟨['k', 'a', 'b', 'a', 'n', '-', 'o'], ['b', 'a', 'g', '-', 'A', 'C', 'C'], [⟨['k', 'a', 'b', 'a', 'n'], ['b', 'a', 'g'], none⟩, ⟨['o'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['m', 'o', 't', '-', 't', 'a'], ['h', 'o', 'l', 'd', '-', 'P', 'A', 'S', 'T'], [⟨['m', 'o', 't'], ['h', 'o', 'l', 'd'], none⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "static")] }

def ex22a : Datum :=
  { id := "pylkkanen2008_ex22a"
    source := ⟨"pylkkanen-2008", "ch. 2, (22a)"⟩
    language := "kore1280"
    primaryText := "Mary-ka John-hanthey talli-ess-ta."
    glossedWords := [⟨['M', 'a', 'r', 'y', '-', 'k', 'a'], ['M', 'a', 'r', 'y', '-', 'N', 'O', 'M'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['J', 'o', 'h', 'n', '-', 'h', 'a', 'n', 't', 'h', 'e', 'y'], ['J', 'o', 'h', 'n', '-', 'D', 'A', 'T'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['h', 'a', 'n', 't', 'h', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['t', 'a', 'l', 'l', 'i', '-', 'e', 's', 's', '-', 't', 'a'], ['r', 'u', 'n', '-', 'P', 'A', 'S', 'T', '-', 'P', 'L', 'A', 'I', 'N'], [⟨['t', 'a', 'l', 'l', 'i'], ['r', 'u', 'n'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['P', 'L', 'A', 'I', 'N'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "unergative")] }

def ex22b : Datum :=
  { id := "pylkkanen2008_ex22b"
    source := ⟨"pylkkanen-2008", "ch. 2, (22b)"⟩
    language := "kore1280"
    primaryText := "John-i Mary-hanthey kabang-ul cap-ass-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'i'], ['J', 'o', 'h', 'n', '-', 'N', 'O', 'M'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'h', 'a', 'n', 't', 'h', 'e', 'y'], ['M', 'a', 'r', 'y', '-', 'D', 'A', 'T'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['h', 'a', 'n', 't', 'h', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['k', 'a', 'b', 'a', 'n', 'g', '-', 'u', 'l'], ['b', 'a', 'g', '-', 'A', 'C', 'C'], [⟨['k', 'a', 'b', 'a', 'n', 'g'], ['b', 'a', 'g'], none⟩, ⟨['u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['c', 'a', 'p', '-', 'a', 's', 's', '-', 't', 'a'], ['h', 'o', 'l', 'd', '-', 'P', 'A', 'S', 'T', '-', 'P', 'L', 'A', 'I', 'N'], [⟨['c', 'a', 'p'], ['h', 'o', 'l', 'd'], none⟩, ⟨['a', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['P', 'L', 'A', 'I', 'N'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "static")] }

def ex23a : Datum :=
  { id := "pylkkanen2008_ex23a"
    source := ⟨"pylkkanen-2008", "ch. 2, (23a)"⟩
    language := "gand1255"
    primaryText := "Mukasa ya-tambu-le-dde Katonga."
    glossedWords := [⟨['M', 'u', 'k', 'a', 's', 'a'], ['M', 'u', 'k', 'a', 's', 'a'], [⟨['M', 'u', 'k', 'a', 's', 'a'], ['M', 'u', 'k', 'a', 's', 'a'], none⟩]⟩, ⟨['y', 'a', '-', 't', 'a', 'm', 'b', 'u', '-', 'l', 'e', '-', 'd', 'd', 'e'], ['3', 'S', 'G', '.', 'P', 'A', 'S', 'T', '-', 'w', 'a', 'l', 'k', '-', 'A', 'P', 'P', 'L', '-', 'P', 'A', 'S', 'T'], [⟨['y', 'a'], ['3', 'S', 'G', '.', 'P', 'A', 'S', 'T'], none⟩, ⟨['t', 'a', 'm', 'b', 'u'], ['w', 'a', 'l', 'k'], some '-'⟩, ⟨['l', 'e'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['d', 'd', 'e'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['K', 'a', 't', 'o', 'n', 'g', 'a'], ['K', 'a', 't', 'o', 'n', 'g', 'a'], [⟨['K', 'a', 't', 'o', 'n', 'g', 'a'], ['K', 'a', 't', 'o', 'n', 'g', 'a'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "unergative")] }

def ex23b : Datum :=
  { id := "pylkkanen2008_ex23b"
    source := ⟨"pylkkanen-2008", "ch. 2, (23b)"⟩
    language := "gand1255"
    primaryText := "Katonga ya-kwaant-i-dde Mukasa ensawo."
    glossedWords := [⟨['K', 'a', 't', 'o', 'n', 'g', 'a'], ['K', 'a', 't', 'o', 'n', 'g', 'a'], [⟨['K', 'a', 't', 'o', 'n', 'g', 'a'], ['K', 'a', 't', 'o', 'n', 'g', 'a'], none⟩]⟩, ⟨['y', 'a', '-', 'k', 'w', 'a', 'a', 'n', 't', '-', 'i', '-', 'd', 'd', 'e'], ['3', 'S', 'G', '.', 'P', 'A', 'S', 'T', '-', 'h', 'o', 'l', 'd', '-', 'A', 'P', 'P', 'L', '-', 'P', 'A', 'S', 'T'], [⟨['y', 'a'], ['3', 'S', 'G', '.', 'P', 'A', 'S', 'T'], none⟩, ⟨['k', 'w', 'a', 'a', 'n', 't'], ['h', 'o', 'l', 'd'], some '-'⟩, ⟨['i'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['d', 'd', 'e'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['M', 'u', 'k', 'a', 's', 'a'], ['M', 'u', 'k', 'a', 's', 'a'], [⟨['M', 'u', 'k', 'a', 's', 'a'], ['M', 'u', 'k', 'a', 's', 'a'], none⟩]⟩, ⟨['e', 'n', 's', 'a', 'w', 'o'], ['b', 'a', 'g'], [⟨['e', 'n', 's', 'a', 'w', 'o'], ['b', 'a', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "static")] }

def ex24a : Datum :=
  { id := "pylkkanen2008_ex24a"
    source := ⟨"pylkkanen-2008", "ch. 2, (24a)"⟩
    language := "vend1245"
    primaryText := "Ndi-do-shum-el-a musadzi."
    glossedWords := [⟨['N', 'd', 'i', '-', 'd', 'o', '-', 's', 'h', 'u', 'm', '-', 'e', 'l', '-', 'a'], ['1', 'S', 'G', '-', 'F', 'U', 'T', '-', 'w', 'o', 'r', 'k', '-', 'A', 'P', 'P', 'L', '-', 'F', 'V'], [⟨['N', 'd', 'i'], ['1', 'S', 'G'], none⟩, ⟨['d', 'o'], ['F', 'U', 'T'], some '-'⟩, ⟨['s', 'h', 'u', 'm'], ['w', 'o', 'r', 'k'], some '-'⟩, ⟨['e', 'l'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['a'], ['F', 'V'], some '-'⟩]⟩, ⟨['m', 'u', 's', 'a', 'd', 'z', 'i'], ['l', 'a', 'd', 'y'], [⟨['m', 'u', 's', 'a', 'd', 'z', 'i'], ['l', 'a', 'd', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "unergative")] }

def ex24b : Datum :=
  { id := "pylkkanen2008_ex24b"
    source := ⟨"pylkkanen-2008", "ch. 2, (24b)"⟩
    language := "vend1245"
    primaryText := "Nd-o-far-el-a Mukasa khali."
    glossedWords := [⟨['N', 'd', '-', 'o', '-', 'f', 'a', 'r', '-', 'e', 'l', '-', 'a'], ['1', 'S', 'G', '-', 'P', 'A', 'S', 'T', '-', 'h', 'o', 'l', 'd', '-', 'A', 'P', 'P', 'L', '-', 'F', 'V'], [⟨['N', 'd'], ['1', 'S', 'G'], none⟩, ⟨['o'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['f', 'a', 'r'], ['h', 'o', 'l', 'd'], some '-'⟩, ⟨['e', 'l'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['a'], ['F', 'V'], some '-'⟩]⟩, ⟨['M', 'u', 'k', 'a', 's', 'a'], ['M', 'u', 'k', 'a', 's', 'a'], [⟨['M', 'u', 'k', 'a', 's', 'a'], ['M', 'u', 'k', 'a', 's', 'a'], none⟩]⟩, ⟨['k', 'h', 'a', 'l', 'i'], ['p', 'o', 't'], [⟨['k', 'h', 'a', 'l', 'i'], ['p', 'o', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "static")] }

def ex25a : Datum :=
  { id := "pylkkanen2008_ex25a"
    source := ⟨"pylkkanen-2008", "ch. 2, (25a)"⟩
    language := "alba1267"
    primaryText := "I vrapova."
    glossedWords := [⟨['I'], ['h', 'i', 'm', '.', 'D', 'A', 'T', '.', 'C', 'L'], [⟨['I'], ['h', 'i', 'm', '.', 'D', 'A', 'T', '.', 'C', 'L'], none⟩]⟩, ⟨['v', 'r', 'a', 'p', 'o', 'v', 'a'], ['r', 'a', 'n', '.', '1', 'S', 'G'], [⟨['v', 'r', 'a', 'p', 'o', 'v', 'a'], ['r', 'a', 'n', '.', '1', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "unergative")] }

def ex25b : Datum :=
  { id := "pylkkanen2008_ex25b"
    source := ⟨"pylkkanen-2008", "ch. 2, (25b)"⟩
    language := "alba1267"
    primaryText := "Agimi i mban Drites çanten time."
    glossedWords := [⟨['A', 'g', 'i', 'm', 'i'], ['A', 'g', 'i', 'm', '.', 'N', 'O', 'M'], [⟨['A', 'g', 'i', 'm', 'i'], ['A', 'g', 'i', 'm', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['i'], ['C', 'L'], [⟨['i'], ['C', 'L'], none⟩]⟩, ⟨['m', 'b', 'a', 'n'], ['h', 'o', 'l', 'd', 's'], [⟨['m', 'b', 'a', 'n'], ['h', 'o', 'l', 'd', 's'], none⟩]⟩, ⟨['D', 'r', 'i', 't', 'e', 's'], ['D', 'r', 'i', 't', 'a', '.', 'D', 'A', 'T'], [⟨['D', 'r', 'i', 't', 'e', 's'], ['D', 'r', 'i', 't', 'a', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['ç', 'a', 'n', 't', 'e', 'n'], ['b', 'a', 'g', '.', 'A', 'C', 'C'], [⟨['ç', 'a', 'n', 't', 'e', 'n'], ['b', 'a', 'g', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['t', 'i', 'm', 'e'], ['m', 'y'], [⟨['t', 'i', 'm', 'e'], ['m', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "static")] }

def ex26a : Datum :=
  { id := "pylkkanen2008_ex26a"
    source := ⟨"pylkkanen-2008", "ch. 2, (26a)"⟩
    language := "stan1293"
    primaryText := "I gave Mary the meat raw."
    judgment := .acceptable
    paperFeatures := [("test", "depictiveObject")] }

def ex26b : Datum :=
  { id := "pylkkanen2008_ex26b"
    source := ⟨"pylkkanen-2008", "ch. 2, (26b)"⟩
    language := "stan1293"
    primaryText := "I gave Mary the meat hungry."
    judgment := .ungrammatical
    paperFeatures := [("test", "depictiveApplied")] }

def ex40a : Datum :=
  { id := "pylkkanen2008_ex40a"
    source := ⟨"pylkkanen-2008", "ch. 2, (40a)"⟩
    language := "nucl1643"
    primaryText := "Taroo-ga hadaka-de Hanako-ni hon-o yonda."
    glossedWords := [⟨['T', 'a', 'r', 'o', 'o', '-', 'g', 'a'], ['T', 'a', 'r', 'o', '-', 'N', 'O', 'M'], [⟨['T', 'a', 'r', 'o', 'o'], ['T', 'a', 'r', 'o'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['h', 'a', 'd', 'a', 'k', 'a', '-', 'd', 'e'], ['n', 'a', 'k', 'e', 'd'], []⟩, ⟨['H', 'a', 'n', 'a', 'k', 'o', '-', 'n', 'i'], ['H', 'a', 'n', 'a', 'k', 'o', '-', 'D', 'A', 'T'], [⟨['H', 'a', 'n', 'a', 'k', 'o'], ['H', 'a', 'n', 'a', 'k', 'o'], none⟩, ⟨['n', 'i'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['h', 'o', 'n', '-', 'o'], ['b', 'o', 'o', 'k', '-', 'A', 'C', 'C'], [⟨['h', 'o', 'n'], ['b', 'o', 'o', 'k'], none⟩, ⟨['o'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['y', 'o', 'n', 'd', 'a'], ['r', 'e', 'a', 'd', '.', 'P', 'A', 'S', 'T'], [⟨['y', 'o', 'n', 'd', 'a'], ['r', 'e', 'a', 'd', '.', 'P', 'A', 'S', 'T'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("test", "depictiveApplied")] }

def ex43a : Datum :=
  { id := "pylkkanen2008_ex43a"
    source := ⟨"pylkkanen-2008", "ch. 2, (43a)"⟩
    language := "gand1255"
    primaryText := "Mustafa ya-ko-le-dde Katonga nga mulwadde."
    glossedWords := [⟨['M', 'u', 's', 't', 'a', 'f', 'a'], ['M', 'u', 's', 't', 'a', 'f', 'a'], [⟨['M', 'u', 's', 't', 'a', 'f', 'a'], ['M', 'u', 's', 't', 'a', 'f', 'a'], none⟩]⟩, ⟨['y', 'a', '-', 'k', 'o', '-', 'l', 'e', '-', 'd', 'd', 'e'], ['3', 'S', 'G', '.', 'P', 'A', 'S', 'T', '-', 'w', 'o', 'r', 'k', '-', 'A', 'P', 'P', 'L', '-', 'P', 'A', 'S', 'T'], [⟨['y', 'a'], ['3', 'S', 'G', '.', 'P', 'A', 'S', 'T'], none⟩, ⟨['k', 'o'], ['w', 'o', 'r', 'k'], some '-'⟩, ⟨['l', 'e'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['d', 'd', 'e'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩, ⟨['K', 'a', 't', 'o', 'n', 'g', 'a'], ['K', 'a', 't', 'o', 'n', 'g', 'a'], [⟨['K', 'a', 't', 'o', 'n', 'g', 'a'], ['K', 'a', 't', 'o', 'n', 'g', 'a'], none⟩]⟩, ⟨['n', 'g', 'a'], [], [⟨['n', 'g', 'a'], [], none⟩]⟩, ⟨['m', 'u', 'l', 'w', 'a', 'd', 'd', 'e'], ['s', 'i', 'c', 'k'], [⟨['m', 'u', 'l', 'w', 'a', 'd', 'd', 'e'], ['s', 'i', 'c', 'k'], none⟩]⟩]
    context := "Mustafa is healthy and Katonga is sick."
    judgment := .acceptable
    paperFeatures := [("test", "depictiveApplied")] }

def ex12 : Datum :=
  { id := "pylkkanen2008_ex12"
    source := ⟨"pylkkanen-2008", "ch. 2, (12)"⟩
    language := "kore1280"
    primaryText := "Totuk-i Mary-hanthey panci-lul humchi-ess-ta."
    glossedWords := [⟨['T', 'o', 't', 'u', 'k', '-', 'i'], ['t', 'h', 'i', 'e', 'f', '-', 'N', 'O', 'M'], [⟨['T', 'o', 't', 'u', 'k'], ['t', 'h', 'i', 'e', 'f'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'h', 'a', 'n', 't', 'h', 'e', 'y'], ['M', 'a', 'r', 'y', '-', 'D', 'A', 'T'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['h', 'a', 'n', 't', 'h', 'e', 'y'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['p', 'a', 'n', 'c', 'i', '-', 'l', 'u', 'l'], ['r', 'i', 'n', 'g', '-', 'A', 'C', 'C'], [⟨['p', 'a', 'n', 'c', 'i'], ['r', 'i', 'n', 'g'], none⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['h', 'u', 'm', 'c', 'h', 'i', '-', 'e', 's', 's', '-', 't', 'a'], ['s', 't', 'e', 'a', 'l', '-', 'P', 'A', 'S', 'T', '-', 'P', 'L', 'A', 'I', 'N'], [⟨['h', 'u', 'm', 'c', 'h', 'i'], ['s', 't', 'e', 'a', 'l'], none⟩, ⟨['e', 's', 's'], ['P', 'A', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['P', 'L', 'A', 'I', 'N'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "source")] }

def ex82a : Datum :=
  { id := "pylkkanen2008_ex82a"
    source := ⟨"pylkkanen-2008", "ch. 2, (82a)"⟩
    language := "hebr1245"
    primaryText := "Ha-yalda kilkela le-Dan et ha-radio."
    glossedWords := [⟨['H', 'a', '-', 'y', 'a', 'l', 'd', 'a'], ['t', 'h', 'e', '-', 'g', 'i', 'r', 'l'], [⟨['H', 'a'], ['t', 'h', 'e'], none⟩, ⟨['y', 'a', 'l', 'd', 'a'], ['g', 'i', 'r', 'l'], some '-'⟩]⟩, ⟨['k', 'i', 'l', 'k', 'e', 'l', 'a'], ['s', 'p', 'o', 'i', 'l', 'e', 'd'], [⟨['k', 'i', 'l', 'k', 'e', 'l', 'a'], ['s', 'p', 'o', 'i', 'l', 'e', 'd'], none⟩]⟩, ⟨['l', 'e', '-', 'D', 'a', 'n'], ['t', 'o', '-', 'D', 'a', 'n'], [⟨['l', 'e'], ['t', 'o'], none⟩, ⟨['D', 'a', 'n'], ['D', 'a', 'n'], some '-'⟩]⟩, ⟨['e', 't'], ['A', 'C', 'C'], [⟨['e', 't'], ['A', 'C', 'C'], none⟩]⟩, ⟨['h', 'a', '-', 'r', 'a', 'd', 'i', 'o'], ['t', 'h', 'e', '-', 'r', 'a', 'd', 'i', 'o'], [⟨['h', 'a'], ['t', 'h', 'e'], none⟩, ⟨['r', 'a', 'd', 'i', 'o'], ['r', 'a', 'd', 'i', 'o'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "source"), ("construction", "possessorDative")] }

def ex120a : Datum :=
  { id := "pylkkanen2008_ex120a"
    source := ⟨"pylkkanen-2008", "ch. 2, (120a)"⟩
    language := "nucl1643"
    primaryText := "Hanako-ga dorobou-ni yubiwa-o to-rare-ta."
    glossedWords := [⟨['H', 'a', 'n', 'a', 'k', 'o', '-', 'g', 'a'], ['H', 'a', 'n', 'a', 'k', 'o', '-', 'N', 'O', 'M'], [⟨['H', 'a', 'n', 'a', 'k', 'o'], ['H', 'a', 'n', 'a', 'k', 'o'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['d', 'o', 'r', 'o', 'b', 'o', 'u', '-', 'n', 'i'], ['t', 'h', 'i', 'e', 'f', '-', 'D', 'A', 'T'], [⟨['d', 'o', 'r', 'o', 'b', 'o', 'u'], ['t', 'h', 'i', 'e', 'f'], none⟩, ⟨['n', 'i'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['y', 'u', 'b', 'i', 'w', 'a', '-', 'o'], ['r', 'i', 'n', 'g', '-', 'A', 'C', 'C'], [⟨['y', 'u', 'b', 'i', 'w', 'a'], ['r', 'i', 'n', 'g'], none⟩, ⟨['o'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['t', 'o', '-', 'r', 'a', 'r', 'e', '-', 't', 'a'], ['s', 't', 'e', 'a', 'l', '-', 'P', 'A', 'S', 'S', '-', 'P', 'A', 'S', 'T'], [⟨['t', 'o'], ['s', 't', 'e', 'a', 'l'], none⟩, ⟨['r', 'a', 'r', 'e'], ['P', 'A', 'S', 'S'], some '-'⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "source"), ("construction", "adversityGapped")] }

def ex121a : Datum :=
  { id := "pylkkanen2008_ex121a"
    source := ⟨"pylkkanen-2008", "ch. 2, (121a)"⟩
    language := "nucl1643"
    primaryText := "Taroo-ga Hanako-ni shinkoushukyoo-o hajime-rare-ta."
    glossedWords := [⟨['T', 'a', 'r', 'o', 'o', '-', 'g', 'a'], ['T', 'a', 'r', 'o', '-', 'N', 'O', 'M'], [⟨['T', 'a', 'r', 'o', 'o'], ['T', 'a', 'r', 'o'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['H', 'a', 'n', 'a', 'k', 'o', '-', 'n', 'i'], ['H', 'a', 'n', 'a', 'k', 'o', '-', 'D', 'A', 'T'], [⟨['H', 'a', 'n', 'a', 'k', 'o'], ['H', 'a', 'n', 'a', 'k', 'o'], none⟩, ⟨['n', 'i'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['s', 'h', 'i', 'n', 'k', 'o', 'u', 's', 'h', 'u', 'k', 'y', 'o', 'o', '-', 'o'], ['n', 'e', 'w', '.', 'r', 'e', 'l', 'i', 'g', 'i', 'o', 'n', '-', 'A', 'C', 'C'], [⟨['s', 'h', 'i', 'n', 'k', 'o', 'u', 's', 'h', 'u', 'k', 'y', 'o', 'o'], ['n', 'e', 'w', '.', 'r', 'e', 'l', 'i', 'g', 'i', 'o', 'n'], none⟩, ⟨['o'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['h', 'a', 'j', 'i', 'm', 'e', '-', 'r', 'a', 'r', 'e', '-', 't', 'a'], ['b', 'e', 'g', 'i', 'n', '-', 'P', 'A', 'S', 'S', '-', 'P', 'A', 'S', 'T'], [⟨['h', 'a', 'j', 'i', 'm', 'e'], ['b', 'e', 'g', 'i', 'n'], none⟩, ⟨['r', 'a', 'r', 'e'], ['P', 'A', 'S', 'S'], some '-'⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "baseline"), ("relation", "malefactive"), ("construction", "adversityGapless")] }

def ex95 : Datum :=
  { id := "pylkkanen2008_ex95"
    source := ⟨"pylkkanen-2008", "ch. 3, (95)"⟩
    language := "stan1293"
    primaryText := "John cried the child."
    judgment := .ungrammatical
    paperFeatures := [("test", "rootCausativeUnergative")] }

def ex96 : Datum :=
  { id := "pylkkanen2008_ex96"
    source := ⟨"pylkkanen-2008", "ch. 3, (96)"⟩
    language := "nucl1643"
    primaryText := "John-ga kodomo-o nak-asi-ta."
    glossedWords := [⟨['J', 'o', 'h', 'n', '-', 'g', 'a'], ['J', 'o', 'h', 'n', '-', 'N', 'O', 'M'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩, ⟨['g', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['k', 'o', 'd', 'o', 'm', 'o', '-', 'o'], ['c', 'h', 'i', 'l', 'd', '-', 'A', 'C', 'C'], [⟨['k', 'o', 'd', 'o', 'm', 'o'], ['c', 'h', 'i', 'l', 'd'], none⟩, ⟨['o'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['n', 'a', 'k', '-', 'a', 's', 'i', '-', 't', 'a'], ['c', 'r', 'y', '-', 'C', 'A', 'U', 'S', 'E', '-', 'P', 'A', 'S', 'T'], [⟨['n', 'a', 'k'], ['c', 'r', 'y'], none⟩, ⟨['a', 's', 'i'], ['C', 'A', 'U', 'S', 'E'], some '-'⟩, ⟨['t', 'a'], ['P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("test", "rootCausativeUnergative")] }

def all : List Datum := [ex19a, ex19b, ex19c, ex19d, ex19e, ex19f, ex20a, ex20b, ex21a, ex21b, ex22a, ex22b, ex23a, ex23b, ex24a, ex24b, ex25a, ex25b, ex26a, ex26b, ex40a, ex43a, ex12, ex82a, ex120a, ex121a, ex95, ex96]

end Pylkkanen2008.Examples
