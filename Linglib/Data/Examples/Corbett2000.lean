module

public import Linglib.Data.Examples.Schema

/-!
# `Corbett2000` — typed example data

Auto-generated from `Linglib/Data/Examples/Corbett2000.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Corbett2000.Examples`.
-/

@[expose] public section

namespace Corbett2000.Examples

def ex_2_1 : Datum :=
  { id := "corbett2000_2_1"
    source := ⟨"corbett-2000", "ch. 2 (1)"⟩
    language := "bais1246"
    primaryText := "lúban foofe"
    glossedWords := [⟨['l', 'ú', 'b', 'a', 'n'], ['l', 'i', 'o', 'n', '.', 'G', 'E', 'N', 'E', 'R', 'A', 'L'], [⟨['l', 'ú', 'b', 'a', 'n'], ['l', 'i', 'o', 'n', '.', 'G', 'E', 'N', 'E', 'R', 'A', 'L'], none⟩]⟩, ⟨['f', 'o', 'o', 'f', 'e'], ['w', 'a', 't', 'c', 'h', 'e', 'd', '.', '1', '.', 'S', 'G'], [⟨['f', 'o', 'o', 'f', 'e'], ['w', 'a', 't', 'c', 'h', 'e', 'd', '.', '1', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "lúban"), ("number", "general"), ("form", "lúban")] }

def ex_2_2 : Datum :=
  { id := "corbett2000_2_2"
    source := ⟨"corbett-2000", "ch. 2 (2)"⟩
    language := "bais1246"
    primaryText := "lubán-titi foofe"
    glossedWords := [⟨['l', 'u', 'b', 'á', 'n', '-', 't', 'i', 't', 'i'], ['l', 'i', 'o', 'n', '-', 'S', 'G'], [⟨['l', 'u', 'b', 'á', 'n'], ['l', 'i', 'o', 'n'], none⟩, ⟨['t', 'i', 't', 'i'], ['S', 'G'], some '-'⟩]⟩, ⟨['f', 'o', 'o', 'f', 'e'], ['w', 'a', 't', 'c', 'h', 'e', 'd', '.', '1', '.', 'S', 'G'], [⟨['f', 'o', 'o', 'f', 'e'], ['w', 'a', 't', 'c', 'h', 'e', 'd', '.', '1', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "lúban"), ("number", "singular"), ("form", "lubántiti")] }

def ex_2_3 : Datum :=
  { id := "corbett2000_2_3"
    source := ⟨"corbett-2000", "ch. 2 (3)"⟩
    language := "bais1246"
    primaryText := "luban-jaa foofe"
    glossedWords := [⟨['l', 'u', 'b', 'a', 'n', '-', 'j', 'a', 'a'], ['l', 'i', 'o', 'n', '-', 'P', 'A', 'U', 'C', 'A', 'L'], [⟨['l', 'u', 'b', 'a', 'n'], ['l', 'i', 'o', 'n'], none⟩, ⟨['j', 'a', 'a'], ['P', 'A', 'U', 'C', 'A', 'L'], some '-'⟩]⟩, ⟨['f', 'o', 'o', 'f', 'e'], ['w', 'a', 't', 'c', 'h', 'e', 'd', '.', '1', '.', 'S', 'G'], [⟨['f', 'o', 'o', 'f', 'e'], ['w', 'a', 't', 'c', 'h', 'e', 'd', '.', '1', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "lúban"), ("number", "paucal"), ("form", "lubanjaa")] }

def ex_2_4 : Datum :=
  { id := "corbett2000_2_4"
    source := ⟨"corbett-2000", "ch. 2 (4)"⟩
    language := "bais1246"
    primaryText := "luban-jool foofe"
    glossedWords := [⟨['l', 'u', 'b', 'a', 'n', '-', 'j', 'o', 'o', 'l'], ['l', 'i', 'o', 'n', '-', 'P', 'L'], [⟨['l', 'u', 'b', 'a', 'n'], ['l', 'i', 'o', 'n'], none⟩, ⟨['j', 'o', 'o', 'l'], ['P', 'L'], some '-'⟩]⟩, ⟨['f', 'o', 'o', 'f', 'e'], ['w', 'a', 't', 'c', 'h', 'e', 'd', '.', '1', '.', 'S', 'G'], [⟨['f', 'o', 'o', 'f', 'e'], ['w', 'a', 't', 'c', 'h', 'e', 'd', '.', '1', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "lúban"), ("number", "plural"), ("form", "lubanjool")] }

def ex_2_8 : Datum :=
  { id := "corbett2000_2_8"
    source := ⟨"corbett-2000", "ch. 2 (8)"⟩
    language := "pula1262"
    primaryText := "ko biini tun waawi marde beere"
    glossedWords := [⟨['k', 'o'], ['P', 'A', 'R', 'T', 'I', 'C', 'L', 'E'], [⟨['k', 'o'], ['P', 'A', 'R', 'T', 'I', 'C', 'L', 'E'], none⟩]⟩, ⟨['b', 'i', 'i', 'n', 'i'], ['b', 'o', 't', 't', 'l', 'e'], [⟨['b', 'i', 'i', 'n', 'i'], ['b', 'o', 't', 't', 'l', 'e'], none⟩]⟩, ⟨['t', 'u', 'n'], ['o', 'n', 'l', 'y'], [⟨['t', 'u', 'n'], ['o', 'n', 'l', 'y'], none⟩]⟩, ⟨['w', 'a', 'a', 'w', 'i'], ['c', 'a', 'n', '.', 'P', 'E', 'R', 'F', 'V'], [⟨['w', 'a', 'a', 'w', 'i'], ['c', 'a', 'n', '.', 'P', 'E', 'R', 'F', 'V'], none⟩]⟩, ⟨['m', 'a', 'r', 'd', 'e'], ['p', 'r', 'e', 's', 'e', 'r', 'v', 'e'], [⟨['m', 'a', 'r', 'd', 'e'], ['p', 'r', 'e', 's', 'e', 'r', 'v', 'e'], none⟩]⟩, ⟨['b', 'e', 'e', 'r', 'e'], ['b', 'e', 'e', 'r'], [⟨['b', 'e', 'e', 'r', 'e'], ['b', 'e', 'e', 'r'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "general")] }

def ex_2_9 : Datum :=
  { id := "corbett2000_2_9"
    source := ⟨"corbett-2000", "ch. 2 (9)"⟩
    language := "pula1262"
    primaryText := "nyaari peďay"
    glossedWords := [⟨['n', 'y', 'a', 'a', 'r', 'i'], ['c', 'a', 't', '(', 's', ')'], [⟨['n', 'y', 'a', 'a', 'r', 'i'], ['c', 'a', 't', '(', 's', ')'], none⟩]⟩, ⟨['p', 'e', 'ď', 'a', 'y'], ['s', 'c', 'r', 'a', 't', 'c', 'h'], [⟨['p', 'e', 'ď', 'a', 'y'], ['s', 'c', 'r', 'a', 't', 'c', 'h'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "general")] }

def ex_2_10 : Datum :=
  { id := "corbett2000_2_10"
    source := ⟨"corbett-2000", "ch. 2 (10)"⟩
    language := "pula1262"
    primaryText := "pucc-u latay"
    glossedWords := [⟨['p', 'u', 'c', 'c', '-', 'u'], ['h', 'o', 'r', 's', 'e', '-', 'S', 'G'], [⟨['p', 'u', 'c', 'c'], ['h', 'o', 'r', 's', 'e'], none⟩, ⟨['u'], ['S', 'G'], some '-'⟩]⟩, ⟨['l', 'a', 't', 'a', 'y'], ['k', 'i', 'c', 'k'], [⟨['l', 'a', 't', 'a', 'y'], ['k', 'i', 'c', 'k'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "singular")] }

def ex_2_13 : Datum :=
  { id := "corbett2000_2_13"
    source := ⟨"corbett-2000", "ch. 2 (13)"⟩
    language := "nucl1643"
    primaryText := "Kooen ni wa inu ga iru rasii."
    glossedWords := [⟨['K', 'o', 'o', 'e', 'n'], ['p', 'a', 'r', 'k'], [⟨['K', 'o', 'o', 'e', 'n'], ['p', 'a', 'r', 'k'], none⟩]⟩, ⟨['n', 'i'], ['i', 'n'], [⟨['n', 'i'], ['i', 'n'], none⟩]⟩, ⟨['w', 'a'], ['T', 'O', 'P', 'I', 'C'], [⟨['w', 'a'], ['T', 'O', 'P', 'I', 'C'], none⟩]⟩, ⟨['i', 'n', 'u'], ['d', 'o', 'g'], [⟨['i', 'n', 'u'], ['d', 'o', 'g'], none⟩]⟩, ⟨['g', 'a'], ['S', 'U', 'B', 'J'], [⟨['g', 'a'], ['S', 'U', 'B', 'J'], none⟩]⟩, ⟨['i', 'r', 'u'], ['b', 'e'], [⟨['i', 'r', 'u'], ['b', 'e'], none⟩]⟩, ⟨['r', 'a', 's', 'i', 'i'], ['s', 'e', 'e', 'm', 's'], [⟨['r', 'a', 's', 'i', 'i'], ['s', 'e', 'e', 'm', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "general")] }

def ex_2_14 : Datum :=
  { id := "corbett2000_2_14"
    source := ⟨"corbett-2000", "ch. 2 (14)"⟩
    language := "even1260"
    primaryText := "zawod-la bəj ɡurɡə̄wci-n"
    glossedWords := [⟨['z', 'a', 'w', 'o', 'd', '-', 'l', 'a'], ['f', 'a', 'c', 't', 'o', 'r', 'y', '-', 'L', 'O', 'C'], [⟨['z', 'a', 'w', 'o', 'd'], ['f', 'a', 'c', 't', 'o', 'r', 'y'], none⟩, ⟨['l', 'a'], ['L', 'O', 'C'], some '-'⟩]⟩, ⟨['b', 'ə', 'j'], ['m', 'a', 'n'], [⟨['b', 'ə', 'j'], ['m', 'a', 'n'], none⟩]⟩, ⟨['ɡ', 'u', 'r', 'ɡ', 'ə', '̄', 'w', 'c', 'i', '-', 'n'], ['w', 'o', 'r', 'k', '-', '3', '.', 'S', 'G'], [⟨['ɡ', 'u', 'r', 'ɡ', 'ə', '̄', 'w', 'c', 'i'], ['w', 'o', 'r', 'k'], none⟩, ⟨['n'], ['3', '.', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "general")] }

def ex_2_15 : Datum :=
  { id := "corbett2000_2_15"
    source := ⟨"corbett-2000", "ch. 2 (15)"⟩
    language := "even1260"
    primaryText := "tala asi ɡurɡə̄wci-n"
    glossedWords := [⟨['t', 'a', 'l', 'a'], ['h', 'e', 'r', 'e'], [⟨['t', 'a', 'l', 'a'], ['h', 'e', 'r', 'e'], none⟩]⟩, ⟨['a', 's', 'i'], ['w', 'o', 'm', 'a', 'n'], [⟨['a', 's', 'i'], ['w', 'o', 'm', 'a', 'n'], none⟩]⟩, ⟨['ɡ', 'u', 'r', 'ɡ', 'ə', '̄', 'w', 'c', 'i', '-', 'n'], ['w', 'o', 'r', 'k', '-', '3', '.', 'S', 'G'], [⟨['ɡ', 'u', 'r', 'ɡ', 'ə', '̄', 'w', 'c', 'i'], ['w', 'o', 'r', 'k'], none⟩, ⟨['n'], ['3', '.', 'S', 'G'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "general")] }

def ex_2_16 : Datum :=
  { id := "corbett2000_2_16"
    source := ⟨"corbett-2000", "ch. 2 (16)"⟩
    language := "taga1270"
    primaryText := "mga aso"
    glossedWords := [⟨['m', 'g', 'a'], ['P', 'L', 'U', 'R', 'A', 'L'], [⟨['m', 'g', 'a'], ['P', 'L', 'U', 'R', 'A', 'L'], none⟩]⟩, ⟨['a', 's', 'o'], ['d', 'o', 'g'], [⟨['a', 's', 'o'], ['d', 'o', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "plural")] }

def ex_2_32 : Datum :=
  { id := "corbett2000_2_32"
    source := ⟨"corbett-2000", "ch. 2 (32)"⟩
    language := "slov1268"
    primaryText := "nóge me bolijo"
    glossedWords := [⟨['n', 'ó', 'g', 'e'], ['f', 'o', 'o', 't', '.', 'P', 'L'], [⟨['n', 'ó', 'g', 'e'], ['f', 'o', 'o', 't', '.', 'P', 'L'], none⟩]⟩, ⟨['m', 'e'], ['1', '.', 'S', 'G', '.', 'A', 'C', 'C'], [⟨['m', 'e'], ['1', '.', 'S', 'G', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['b', 'o', 'l', 'i', 'j', 'o'], ['h', 'u', 'r', 't', '.', 'P', 'L'], [⟨['b', 'o', 'l', 'i', 'j', 'o'], ['h', 'u', 'r', 't', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "plural"), ("referents", "2")] }

def ex_2_33 : Datum :=
  { id := "corbett2000_2_33"
    source := ⟨"corbett-2000", "ch. 2 (33)"⟩
    language := "long1395"
    primaryText := "m-arua goni pilu na, ara goni-a pilu-i liva'a-na pilu ni boo-i m-arua na'i-a i ei"
    glossedWords := [⟨['m', '-', 'a', 'r', 'u', 'a'], ['C', 'O', 'N', 'J', '-', '3', '.', 'D', 'U', 'A', 'L'], [⟨['m'], ['C', 'O', 'N', 'J'], none⟩, ⟨['a', 'r', 'u', 'a'], ['3', '.', 'D', 'U', 'A', 'L'], some '-'⟩]⟩, ⟨['g', 'o', 'n', 'i'], ['b', 'u', 'i', 'l', 'd'], [⟨['g', 'o', 'n', 'i'], ['b', 'u', 'i', 'l', 'd'], none⟩]⟩, ⟨['p', 'i', 'l', 'u'], ['f', 'e', 'n', 'c', 'e'], [⟨['p', 'i', 'l', 'u'], ['f', 'e', 'n', 'c', 'e'], none⟩]⟩, ⟨['n', 'a'], ['P', 'E', 'R', 'F', 'V'], [⟨['n', 'a'], ['P', 'E', 'R', 'F', 'V'], none⟩]⟩, ⟨['a', 'r', 'a'], ['3', '.', 'P', 'L'], [⟨['a', 'r', 'a'], ['3', '.', 'P', 'L'], none⟩]⟩, ⟨['g', 'o', 'n', 'i', '-', 'a'], ['b', 'u', 'i', 'l', 'd', '-', '3', '.', 'S', 'G', '.', 'O', 'B', 'J'], [⟨['g', 'o', 'n', 'i'], ['b', 'u', 'i', 'l', 'd'], none⟩, ⟨['a'], ['3', '.', 'S', 'G', '.', 'O', 'B', 'J'], some '-'⟩]⟩, ⟨['p', 'i', 'l', 'u', '-', 'i'], ['f', 'e', 'n', 'c', 'e', '-', 'S', 'G'], [⟨['p', 'i', 'l', 'u'], ['f', 'e', 'n', 'c', 'e'], none⟩, ⟨['i'], ['S', 'G'], some '-'⟩]⟩, ⟨['l', 'i', 'v', 'a', '\'', 'a', '-', 'n', 'a'], ['l', 'i', 'k', 'e', '-', '3', '.', 'S', 'G'], [⟨['l', 'i', 'v', 'a', '\'', 'a'], ['l', 'i', 'k', 'e'], none⟩, ⟨['n', 'a'], ['3', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['p', 'i', 'l', 'u'], ['f', 'e', 'n', 'c', 'e'], [⟨['p', 'i', 'l', 'u'], ['f', 'e', 'n', 'c', 'e'], none⟩]⟩, ⟨['n', 'i'], ['L', 'I', 'G'], [⟨['n', 'i'], ['L', 'I', 'G'], none⟩]⟩, ⟨['b', 'o', 'o', '-', 'i'], ['p', 'i', 'g', '-', 'S', 'G'], [⟨['b', 'o', 'o'], ['p', 'i', 'g'], none⟩, ⟨['i'], ['S', 'G'], some '-'⟩]⟩, ⟨['m', '-', 'a', 'r', 'u', 'a'], ['C', 'O', 'N', 'J', '-', '3', '.', 'D', 'U', 'A', 'L'], [⟨['m'], ['C', 'O', 'N', 'J'], none⟩, ⟨['a', 'r', 'u', 'a'], ['3', '.', 'D', 'U', 'A', 'L'], some '-'⟩]⟩, ⟨['n', 'a', '\'', 'i', '-', 'a'], ['p', 'u', 't', '-', '3', '.', 'S', 'G', '.', 'O', 'B', 'J'], [⟨['n', 'a', '\'', 'i'], ['p', 'u', 't'], none⟩, ⟨['a'], ['3', '.', 'S', 'G', '.', 'O', 'B', 'J'], some '-'⟩]⟩, ⟨['i'], ['L', 'O', 'C'], [⟨['i'], ['L', 'O', 'C'], none⟩]⟩, ⟨['e', 'i'], ['t', 'h', 'e', 'r', 'e'], [⟨['e', 'i'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩]
    judgment := .acceptable }

def ex_2_34 : Datum :=
  { id := "corbett2000_2_34"
    source := ⟨"corbett-2000", "ch. 2 (34)"⟩
    language := "pira1253"
    primaryText := "hiapióxio soxóá xo-ó-xio"
    glossedWords := [⟨['h', 'i', 'a', 'p', 'i', 'ó', 'x', 'i', 'o'], ['3'], [⟨['h', 'i', 'a', 'p', 'i', 'ó', 'x', 'i', 'o'], ['3'], none⟩]⟩, ⟨['s', 'o', 'x', 'ó', 'á'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], [⟨['s', 'o', 'x', 'ó', 'á'], ['a', 'l', 'r', 'e', 'a', 'd', 'y'], none⟩]⟩, ⟨['x', 'o', '-', 'ó', '-', 'x', 'i', 'o'], ['j', 'u', 'n', 'g', 'l', 'e', '-', 'L', 'O', 'C', '-', 'D', 'I', 'R'], [⟨['x', 'o'], ['j', 'u', 'n', 'g', 'l', 'e'], none⟩, ⟨['ó'], ['L', 'O', 'C'], some '-'⟩, ⟨['x', 'i', 'o'], ['D', 'I', 'R'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_2_35 : Datum :=
  { id := "corbett2000_2_35"
    source := ⟨"corbett-2000", "ch. 2 (35)"⟩
    language := "pira1253"
    primaryText := "ti gíxai pí-o ahá-p-i-í"
    glossedWords := [⟨['t', 'i'], ['1'], [⟨['t', 'i'], ['1'], none⟩]⟩, ⟨['g', 'í', 'x', 'a', 'i'], ['2'], [⟨['g', 'í', 'x', 'a', 'i'], ['2'], none⟩]⟩, ⟨['p', 'í', '-', 'o'], ['a', 'l', 's', 'o', '-', 'O', 'B', 'L'], [⟨['p', 'í'], ['a', 'l', 's', 'o'], none⟩, ⟨['o'], ['O', 'B', 'L'], some '-'⟩]⟩, ⟨['a', 'h', 'á', '-', 'p', '-', 'i', '-', 'í'], ['g', 'o', '-', 'I', 'M', 'P', 'R', 'F', 'V', '-', 'P', 'R', 'O', 'X', '-', 'C', 'O', 'M', 'P', 'L', 'E', 'T', 'E', '.', 'C', 'E', 'R', 'T', 'A', 'I', 'N', 'T', 'Y'], [⟨['a', 'h', 'á'], ['g', 'o'], none⟩, ⟨['p'], ['I', 'M', 'P', 'R', 'F', 'V'], some '-'⟩, ⟨['i'], ['P', 'R', 'O', 'X'], some '-'⟩, ⟨['í'], ['C', 'O', 'M', 'P', 'L', 'E', 'T', 'E', '.', 'C', 'E', 'R', 'T', 'A', 'I', 'N', 'T', 'Y'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_2_23 : Datum :=
  { id := "corbett2000_2_23"
    source := ⟨"corbett-2000", "ch. 2 (23)"⟩
    language := "surs1246"
    primaryText := "gimhat káwán"
    glossedWords := [⟨['g', 'i', 'm', 'h', 'a', 't'], ['1', '.', 'E', 'X', 'C', 'L', '.', 'Q', 'U', 'A', 'D', 'R', 'A', 'L'], [⟨['g', 'i', 'm', 'h', 'a', 't'], ['1', '.', 'E', 'X', 'C', 'L', '.', 'Q', 'U', 'A', 'D', 'R', 'A', 'L'], none⟩]⟩, ⟨['k', 'á', 'w', 'á', 'n'], ['m', 'a', 't', 'e', 'r', 'n', 'a', 'l', '.', 'u', 'n', 'c', 'l', 'e', ':', 'n', 'e', 'p', 'h', 'e', 'w', '/', 'n', 'i', 'e', 'c', 'e'], [⟨['k', 'á', 'w', 'á', 'n'], ['m', 'a', 't', 'e', 'r', 'n', 'a', 'l', '.', 'u', 'n', 'c', 'l', 'e', ':', 'n', 'e', 'p', 'h', 'e', 'w', '/', 'n', 'i', 'e', 'c', 'e'], none⟩]⟩]
    judgment := .acceptable }

def ex_3_2 : Datum :=
  { id := "corbett2000_3_2"
    source := ⟨"corbett-2000", "ch. 3 (2)"⟩
    language := "slav1253"
    primaryText := "se-ya se-ya-ke"
    glossedWords := [⟨['s', 'e', '-', 'y', 'a'], ['1', '.', 'S', 'G', '-', 's', 'o', 'n'], [⟨['s', 'e'], ['1', '.', 'S', 'G'], none⟩, ⟨['y', 'a'], ['s', 'o', 'n'], some '-'⟩]⟩, ⟨['s', 'e', '-', 'y', 'a', '-', 'k', 'e'], ['1', '.', 'S', 'G', '-', 's', 'o', 'n', '-', 'P', 'L'], [⟨['s', 'e'], ['1', '.', 'S', 'G'], none⟩, ⟨['y', 'a'], ['s', 'o', 'n'], some '-'⟩, ⟨['k', 'e'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "kin"), ("marking", "optional")] }

def ex_3_3 : Datum :=
  { id := "corbett2000_3_3"
    source := ⟨"corbett-2000", "ch. 3 (3)"⟩
    language := "slav1253"
    primaryText := "t'eere t'eere-ke"
    glossedWords := [⟨['t', '\'', 'e', 'e', 'r', 'e'], ['g', 'i', 'r', 'l'], [⟨['t', '\'', 'e', 'e', 'r', 'e'], ['g', 'i', 'r', 'l'], none⟩]⟩, ⟨['t', '\'', 'e', 'e', 'r', 'e', '-', 'k', 'e'], ['g', 'i', 'r', 'l', '-', 'P', 'L'], [⟨['t', '\'', 'e', 'e', 'r', 'e'], ['g', 'i', 'r', 'l'], none⟩, ⟨['k', 'e'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "human"), ("marking", "optional")] }

def ex_3_4 : Datum :=
  { id := "corbett2000_3_4"
    source := ⟨"corbett-2000", "ch. 3 (4)"⟩
    language := "slav1253"
    primaryText := "lį lį-ke"
    glossedWords := [⟨['l', 'į'], ['d', 'o', 'g'], [⟨['l', 'į'], ['d', 'o', 'g'], none⟩]⟩, ⟨['l', 'į', '-', 'k', 'e'], ['d', 'o', 'g', '-', 'P', 'L'], [⟨['l', 'į'], ['d', 'o', 'g'], none⟩, ⟨['k', 'e'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "higherAnimate"), ("marking", "optional")] }

def ex_3_5 : Datum :=
  { id := "corbett2000_3_5"
    source := ⟨"corbett-2000", "ch. 3 (5)"⟩
    language := "gunw1252"
    primaryText := "Abanmani-na-ng bininj"
    glossedWords := [⟨['A', 'b', 'a', 'n', 'm', 'a', 'n', 'i', '-', 'n', 'a', '-', 'n', 'g'], ['1', '.', 'M', 'I', 'N', '/', '3', '.', 'U', 'N', 'I', 'T', '.', 'A', 'U', 'G', '-', 's', 'e', 'e', '-', 'P', 'A', 'S', 'T', '.', 'P', 'R', 'F', 'V'], [⟨['A', 'b', 'a', 'n', 'm', 'a', 'n', 'i'], ['1', '.', 'M', 'I', 'N', '/', '3', '.', 'U', 'N', 'I', 'T', '.', 'A', 'U', 'G'], none⟩, ⟨['n', 'a'], ['s', 'e', 'e'], some '-'⟩, ⟨['n', 'g'], ['P', 'A', 'S', 'T', '.', 'P', 'R', 'F', 'V'], some '-'⟩]⟩, ⟨['b', 'i', 'n', 'i', 'n', 'j'], ['m', 'a', 'n'], [⟨['b', 'i', 'n', 'i', 'n', 'j'], ['m', 'a', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "human"), ("agreement", "obligatory")] }

def ex_3_6 : Datum :=
  { id := "corbett2000_3_6"
    source := ⟨"corbett-2000", "ch. 3 (6)"⟩
    language := "gunw1252"
    primaryText := "Duruk ginga ba-bayeng ba-ngune-ng na-wern-gen"
    glossedWords := [⟨['D', 'u', 'r', 'u', 'k'], ['d', 'o', 'g'], [⟨['D', 'u', 'r', 'u', 'k'], ['d', 'o', 'g'], none⟩]⟩, ⟨['g', 'i', 'n', 'g', 'a'], ['c', 'r', 'o', 'c', 'o', 'd', 'i', 'l', 'e'], [⟨['g', 'i', 'n', 'g', 'a'], ['c', 'r', 'o', 'c', 'o', 'd', 'i', 'l', 'e'], none⟩]⟩, ⟨['b', 'a', '-', 'b', 'a', 'y', 'e', 'n', 'g'], ['3', '.', 'M', 'I', 'N', '/', '3', '.', 'M', 'I', 'N', '-', 'b', 'i', 't', 'e', '.', 'P', 'A', 'S', 'T', '.', 'P', 'R', 'F', 'V'], [⟨['b', 'a'], ['3', '.', 'M', 'I', 'N', '/', '3', '.', 'M', 'I', 'N'], none⟩, ⟨['b', 'a', 'y', 'e', 'n', 'g'], ['b', 'i', 't', 'e', '.', 'P', 'A', 'S', 'T', '.', 'P', 'R', 'F', 'V'], some '-'⟩]⟩, ⟨['b', 'a', '-', 'n', 'g', 'u', 'n', 'e', '-', 'n', 'g'], ['3', '.', 'M', 'I', 'N', '/', '3', '.', 'M', 'I', 'N', '-', 'e', 'a', 't', '-', 'P', 'A', 'S', 'T', '.', 'P', 'R', 'F', 'V'], [⟨['b', 'a'], ['3', '.', 'M', 'I', 'N', '/', '3', '.', 'M', 'I', 'N'], none⟩, ⟨['n', 'g', 'u', 'n', 'e'], ['e', 'a', 't'], some '-'⟩, ⟨['n', 'g'], ['P', 'A', 'S', 'T', '.', 'P', 'R', 'F', 'V'], some '-'⟩]⟩, ⟨['n', 'a', '-', 'w', 'e', 'r', 'n', '-', 'g', 'e', 'n'], ['M', 'A', 'S', 'C', '-', 'm', 'a', 'n', 'y', '-', 'G', 'E', 'N'], [⟨['n', 'a'], ['M', 'A', 'S', 'C'], none⟩, ⟨['w', 'e', 'r', 'n'], ['m', 'a', 'n', 'y'], some '-'⟩, ⟨['g', 'e', 'n'], ['G', 'E', 'N'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "higherAnimate"), ("agreement", "excluded")] }

def ex_3_7 : Datum :=
  { id := "corbett2000_3_7"
    source := ⟨"corbett-2000", "ch. 3 (7)"⟩
    language := "nucl1622"
    primaryText := "e-pe patur e-pe akek ka"
    glossedWords := [⟨['e', '-', 'p', 'e'], ['I', '-', 'D', 'E', 'F'], [⟨['e'], ['I'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['p', 'a', 't', 'u', 'r'], ['b', 'o', 'y'], [⟨['p', 'a', 't', 'u', 'r'], ['b', 'o', 'y'], none⟩]⟩, ⟨['e', '-', 'p', 'e'], ['I', '-', 'D', 'E', 'F'], [⟨['e'], ['I'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['a', 'k', 'e', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'I'], [⟨['a', 'k', 'e', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'I'], none⟩]⟩, ⟨['k', 'a'], ['b', 'e'], [⟨['k', 'a'], ['b', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("gender", "I")] }

def ex_3_8 : Datum :=
  { id := "corbett2000_3_8"
    source := ⟨"corbett-2000", "ch. 3 (8)"⟩
    language := "nucl1622"
    primaryText := "u-pe kivasom u-pe akuk ka"
    glossedWords := [⟨['u', '-', 'p', 'e'], ['I', 'I', '-', 'D', 'E', 'F'], [⟨['u'], ['I', 'I'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['k', 'i', 'v', 'a', 's', 'o', 'm'], ['d', 'a', 'u', 'g', 'h', 't', 'e', 'r'], [⟨['k', 'i', 'v', 'a', 's', 'o', 'm'], ['d', 'a', 'u', 'g', 'h', 't', 'e', 'r'], none⟩]⟩, ⟨['u', '-', 'p', 'e'], ['I', 'I', '-', 'D', 'E', 'F'], [⟨['u'], ['I', 'I'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['a', 'k', 'u', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'I', 'I'], [⟨['a', 'k', 'u', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'I', 'I'], none⟩]⟩, ⟨['k', 'a'], ['b', 'e'], [⟨['k', 'a'], ['b', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("gender", "II")] }

def ex_3_9 : Datum :=
  { id := "corbett2000_3_9"
    source := ⟨"corbett-2000", "ch. 3 (9)"⟩
    language := "nucl1622"
    primaryText := "i-pe patur i-pe akik ka"
    glossedWords := [⟨['i', '-', 'p', 'e'], ['P', 'L', '-', 'D', 'E', 'F'], [⟨['i'], ['P', 'L'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['p', 'a', 't', 'u', 'r'], ['b', 'o', 'y', '.', 'P', 'L'], [⟨['p', 'a', 't', 'u', 'r'], ['b', 'o', 'y', '.', 'P', 'L'], none⟩]⟩, ⟨['i', '-', 'p', 'e'], ['P', 'L', '-', 'D', 'E', 'F'], [⟨['i'], ['P', 'L'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['a', 'k', 'i', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'P', 'L'], [⟨['a', 'k', 'i', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'P', 'L'], none⟩]⟩, ⟨['k', 'a'], ['b', 'e'], [⟨['k', 'a'], ['b', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("gender", "I")] }

def ex_3_10 : Datum :=
  { id := "corbett2000_3_10"
    source := ⟨"corbett-2000", "ch. 3 (10)"⟩
    language := "nucl1622"
    primaryText := "i-pe kivasom i-pe akik ka"
    glossedWords := [⟨['i', '-', 'p', 'e'], ['P', 'L', '-', 'D', 'E', 'F'], [⟨['i'], ['P', 'L'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['k', 'i', 'v', 'a', 's', 'o', 'm'], ['d', 'a', 'u', 'g', 'h', 't', 'e', 'r'], [⟨['k', 'i', 'v', 'a', 's', 'o', 'm'], ['d', 'a', 'u', 'g', 'h', 't', 'e', 'r'], none⟩]⟩, ⟨['i', '-', 'p', 'e'], ['P', 'L', '-', 'D', 'E', 'F'], [⟨['i'], ['P', 'L'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['a', 'k', 'i', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'P', 'L'], [⟨['a', 'k', 'i', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'P', 'L'], none⟩]⟩, ⟨['k', 'a'], ['b', 'e'], [⟨['k', 'a'], ['b', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("gender", "II")] }

def ex_3_11 : Datum :=
  { id := "corbett2000_3_11"
    source := ⟨"corbett-2000", "ch. 3 (11)"⟩
    language := "nucl1622"
    primaryText := "e-pe de e-pe akak ka"
    glossedWords := [⟨['e', '-', 'p', 'e'], ['I', 'I', 'I', '-', 'D', 'E', 'F'], [⟨['e'], ['I', 'I', 'I'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['d', 'e'], ['w', 'o', 'o', 'd'], [⟨['d', 'e'], ['w', 'o', 'o', 'd'], none⟩]⟩, ⟨['e', '-', 'p', 'e'], ['I', 'I', 'I', '-', 'D', 'E', 'F'], [⟨['e'], ['I', 'I', 'I'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['a', 'k', 'a', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'I', 'I', 'I'], [⟨['a', 'k', 'a', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'I', 'I', 'I'], none⟩]⟩, ⟨['k', 'a'], ['b', 'e'], [⟨['k', 'a'], ['b', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("gender", "III")] }

def ex_3_12 : Datum :=
  { id := "corbett2000_3_12"
    source := ⟨"corbett-2000", "ch. 3 (12)"⟩
    language := "nucl1622"
    primaryText := "i-pe behaᵘ i-pe akik ka"
    glossedWords := [⟨['i', '-', 'p', 'e'], ['I', 'V', '-', 'D', 'E', 'F'], [⟨['i'], ['I', 'V'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['b', 'e', 'h', 'a', 'ᵘ'], ['p', 'o', 'l', 'e'], [⟨['b', 'e', 'h', 'a', 'ᵘ'], ['p', 'o', 'l', 'e'], none⟩]⟩, ⟨['i', '-', 'p', 'e'], ['I', 'V', '-', 'D', 'E', 'F'], [⟨['i'], ['I', 'V'], none⟩, ⟨['p', 'e'], ['D', 'E', 'F'], some '-'⟩]⟩, ⟨['a', 'k', 'i', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'I', 'V'], [⟨['a', 'k', 'i', 'k'], ['l', 'i', 'g', 'h', 't', '.', 'I', 'V'], none⟩]⟩, ⟨['k', 'a'], ['b', 'e'], [⟨['k', 'a'], ['b', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("gender", "IV")] }

def ex_3_13 : Datum :=
  { id := "corbett2000_3_13"
    source := ⟨"corbett-2000", "ch. 3 (13)"⟩
    language := "stan1293"
    primaryText := "This sheep has been cloned."
    glossedWords := [⟨['T', 'h', 'i', 's'], ['t', 'h', 'i', 's', '.', 'S', 'G'], [⟨['T', 'h', 'i', 's'], ['t', 'h', 'i', 's', '.', 'S', 'G'], none⟩]⟩, ⟨['s', 'h', 'e', 'e', 'p'], ['s', 'h', 'e', 'e', 'p'], [⟨['s', 'h', 'e', 'e', 'p'], ['s', 'h', 'e', 'e', 'p'], none⟩]⟩, ⟨['h', 'a', 's'], ['h', 'a', 's'], [⟨['h', 'a', 's'], ['h', 'a', 's'], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], ['b', 'e', 'e', 'n'], [⟨['b', 'e', 'e', 'n'], ['b', 'e', 'e', 'n'], none⟩]⟩, ⟨['c', 'l', 'o', 'n', 'e', 'd'], ['c', 'l', 'o', 'n', 'e', 'd'], [⟨['c', 'l', 'o', 'n', 'e', 'd'], ['c', 'l', 'o', 'n', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "sheep"), ("morphology", "no"), ("syntax", "yes")] }

def ex_3_14 : Datum :=
  { id := "corbett2000_3_14"
    source := ⟨"corbett-2000", "ch. 3 (14)"⟩
    language := "stan1293"
    primaryText := "These sheep have been cloned."
    glossedWords := [⟨['T', 'h', 'e', 's', 'e'], ['t', 'h', 'i', 's', '.', 'P', 'L'], [⟨['T', 'h', 'e', 's', 'e'], ['t', 'h', 'i', 's', '.', 'P', 'L'], none⟩]⟩, ⟨['s', 'h', 'e', 'e', 'p'], ['s', 'h', 'e', 'e', 'p'], [⟨['s', 'h', 'e', 'e', 'p'], ['s', 'h', 'e', 'e', 'p'], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], ['h', 'a', 'v', 'e'], [⟨['h', 'a', 'v', 'e'], ['h', 'a', 'v', 'e'], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], ['b', 'e', 'e', 'n'], [⟨['b', 'e', 'e', 'n'], ['b', 'e', 'e', 'n'], none⟩]⟩, ⟨['c', 'l', 'o', 'n', 'e', 'd'], ['c', 'l', 'o', 'n', 'e', 'd'], [⟨['c', 'l', 'o', 'n', 'e', 'd'], ['c', 'l', 'o', 'n', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "sheep"), ("morphology", "no"), ("syntax", "yes")] }

def ex_3_15 : Datum :=
  { id := "corbett2000_3_15"
    source := ⟨"corbett-2000", "ch. 3 (15)"⟩
    language := "stan1293"
    primaryText := "This peesh has been fed."
    glossedWords := [⟨['T', 'h', 'i', 's'], ['t', 'h', 'i', 's', '.', 'S', 'G'], [⟨['T', 'h', 'i', 's'], ['t', 'h', 'i', 's', '.', 'S', 'G'], none⟩]⟩, ⟨['p', 'e', 'e', 's', 'h'], ['p', 'e', 'e', 's', 'h'], [⟨['p', 'e', 'e', 's', 'h'], ['p', 'e', 'e', 's', 'h'], none⟩]⟩, ⟨['h', 'a', 's'], ['h', 'a', 's'], [⟨['h', 'a', 's'], ['h', 'a', 's'], none⟩]⟩, ⟨['b', 'e', 'e', 'n'], ['b', 'e', 'e', 'n'], [⟨['b', 'e', 'e', 'n'], ['b', 'e', 'e', 'n'], none⟩]⟩, ⟨['f', 'e', 'd'], ['f', 'e', 'd'], [⟨['f', 'e', 'd'], ['f', 'e', 'd'], none⟩]⟩]
    context := "A hypothetical noun peesh 'cloned sheep'."
    judgment := .acceptable
    contrasts := [("This peeshes has been fed.", .ungrammatical)] }

def ex_3_17 : Datum :=
  { id := "corbett2000_3_17"
    source := ⟨"corbett-2000", "ch. 3 (17)"⟩
    language := "stan1293"
    primaryText := "We observed three elephant in the game park."
    glossedWords := [⟨['W', 'e'], ['w', 'e'], [⟨['W', 'e'], ['w', 'e'], none⟩]⟩, ⟨['o', 'b', 's', 'e', 'r', 'v', 'e', 'd'], ['o', 'b', 's', 'e', 'r', 'v', 'e', 'd'], [⟨['o', 'b', 's', 'e', 'r', 'v', 'e', 'd'], ['o', 'b', 's', 'e', 'r', 'v', 'e', 'd'], none⟩]⟩, ⟨['t', 'h', 'r', 'e', 'e'], ['t', 'h', 'r', 'e', 'e'], [⟨['t', 'h', 'r', 'e', 'e'], ['t', 'h', 'r', 'e', 'e'], none⟩]⟩, ⟨['e', 'l', 'e', 'p', 'h', 'a', 'n', 't'], ['e', 'l', 'e', 'p', 'h', 'a', 'n', 't'], [⟨['e', 'l', 'e', 'p', 'h', 'a', 'n', 't'], ['e', 'l', 'e', 'p', 'h', 'a', 'n', 't'], none⟩]⟩, ⟨['i', 'n'], ['i', 'n'], [⟨['i', 'n'], ['i', 'n'], none⟩]⟩, ⟨['t', 'h', 'e'], ['t', 'h', 'e'], [⟨['t', 'h', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['g', 'a', 'm', 'e'], ['g', 'a', 'm', 'e'], [⟨['g', 'a', 'm', 'e'], ['g', 'a', 'm', 'e'], none⟩]⟩, ⟨['p', 'a', 'r', 'k'], ['p', 'a', 'r', 'k'], [⟨['p', 'a', 'r', 'k'], ['p', 'a', 'r', 'k'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "elephant"), ("morphology", "no")] }

def ex_3_18 : Datum :=
  { id := "corbett2000_3_18"
    source := ⟨"corbett-2000", "ch. 3 (18)"⟩
    language := "stan1293"
    primaryText := "The elephant are downwind of us."
    glossedWords := [⟨['T', 'h', 'e'], ['t', 'h', 'e'], [⟨['T', 'h', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['e', 'l', 'e', 'p', 'h', 'a', 'n', 't'], ['e', 'l', 'e', 'p', 'h', 'a', 'n', 't'], [⟨['e', 'l', 'e', 'p', 'h', 'a', 'n', 't'], ['e', 'l', 'e', 'p', 'h', 'a', 'n', 't'], none⟩]⟩, ⟨['a', 'r', 'e'], ['a', 'r', 'e'], [⟨['a', 'r', 'e'], ['a', 'r', 'e'], none⟩]⟩, ⟨['d', 'o', 'w', 'n', 'w', 'i', 'n', 'd'], ['d', 'o', 'w', 'n', 'w', 'i', 'n', 'd'], [⟨['d', 'o', 'w', 'n', 'w', 'i', 'n', 'd'], ['d', 'o', 'w', 'n', 'w', 'i', 'n', 'd'], none⟩]⟩, ⟨['o', 'f'], ['o', 'f'], [⟨['o', 'f'], ['o', 'f'], none⟩]⟩, ⟨['u', 's'], ['u', 's'], [⟨['u', 's'], ['u', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "elephant"), ("syntax", "yes")] }

def ex_3_19 : Datum :=
  { id := "corbett2000_3_19"
    source := ⟨"corbett-2000", "ch. 3 (19)"⟩
    language := "stan1293"
    primaryText := "you can do that yourself"
    glossedWords := [⟨['y', 'o', 'u'], ['y', 'o', 'u'], [⟨['y', 'o', 'u'], ['y', 'o', 'u'], none⟩]⟩, ⟨['c', 'a', 'n'], ['c', 'a', 'n'], [⟨['c', 'a', 'n'], ['c', 'a', 'n'], none⟩]⟩, ⟨['d', 'o'], ['d', 'o'], [⟨['d', 'o'], ['d', 'o'], none⟩]⟩, ⟨['t', 'h', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['t', 'h', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['y', 'o', 'u', 'r', 's', 'e', 'l', 'f'], ['y', 'o', 'u', 'r', 's', 'e', 'l', 'f'], [⟨['y', 'o', 'u', 'r', 's', 'e', 'l', 'f'], ['y', 'o', 'u', 'r', 's', 'e', 'l', 'f'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "you"), ("number", "singular")] }

def ex_3_20 : Datum :=
  { id := "corbett2000_3_20"
    source := ⟨"corbett-2000", "ch. 3 (20)"⟩
    language := "stan1293"
    primaryText := "you can do that yourselves"
    glossedWords := [⟨['y', 'o', 'u'], ['y', 'o', 'u'], [⟨['y', 'o', 'u'], ['y', 'o', 'u'], none⟩]⟩, ⟨['c', 'a', 'n'], ['c', 'a', 'n'], [⟨['c', 'a', 'n'], ['c', 'a', 'n'], none⟩]⟩, ⟨['d', 'o'], ['d', 'o'], [⟨['d', 'o'], ['d', 'o'], none⟩]⟩, ⟨['t', 'h', 'a', 't'], ['t', 'h', 'a', 't'], [⟨['t', 'h', 'a', 't'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['y', 'o', 'u', 'r', 's', 'e', 'l', 'v', 'e', 's'], ['y', 'o', 'u', 'r', 's', 'e', 'l', 'v', 'e', 's'], [⟨['y', 'o', 'u', 'r', 's', 'e', 'l', 'v', 'e', 's'], ['y', 'o', 'u', 'r', 's', 'e', 'l', 'v', 'e', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "you"), ("number", "plural")] }

def ex_3_21 : Datum :=
  { id := "corbett2000_3_21"
    source := ⟨"corbett-2000", "ch. 3 (21)"⟩
    language := "muna1247"
    primaryText := "ihintu-umu o-kala-amu"
    glossedWords := [⟨['i', 'h', 'i', 'n', 't', 'u', '-', 'u', 'm', 'u'], ['2', '-', 'P', 'L'], [⟨['i', 'h', 'i', 'n', 't', 'u'], ['2'], none⟩, ⟨['u', 'm', 'u'], ['P', 'L'], some '-'⟩]⟩, ⟨['o', '-', 'k', 'a', 'l', 'a', '-', 'a', 'm', 'u'], ['2', '-', 'g', 'o', '-', 'P', 'L'], [⟨['o'], ['2'], none⟩, ⟨['k', 'a', 'l', 'a'], ['g', 'o'], some '-'⟩, ⟨['a', 'm', 'u'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "addressee"), ("agreement", "obligatory")] }

def ex_3_22 : Datum :=
  { id := "corbett2000_3_22"
    source := ⟨"corbett-2000", "ch. 3 (22)"⟩
    language := "muna1247"
    primaryText := "bara-hi-no no-hali"
    glossedWords := [⟨['b', 'a', 'r', 'a', '-', 'h', 'i', '-', 'n', 'o'], ['g', 'o', 'o', 'd', '-', 'P', 'L', '-', 'h', 'i', 's'], [⟨['b', 'a', 'r', 'a'], ['g', 'o', 'o', 'd'], none⟩, ⟨['h', 'i'], ['P', 'L'], some '-'⟩, ⟨['n', 'o'], ['h', 'i', 's'], some '-'⟩]⟩, ⟨['n', 'o', '-', 'h', 'a', 'l', 'i'], ['3', '.', 'S', 'G', '.', 'R', 'E', 'A', 'L', 'I', 'S', '-', 'e', 'x', 'p', 'e', 'n', 's', 'i', 'v', 'e'], [⟨['n', 'o'], ['3', '.', 'S', 'G', '.', 'R', 'E', 'A', 'L', 'I', 'S'], none⟩, ⟨['h', 'a', 'l', 'i'], ['e', 'x', 'p', 'e', 'n', 's', 'i', 'v', 'e'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "inanimate"), ("agreement", "excluded")] }

def ex_3_23 : Datum :=
  { id := "corbett2000_3_23"
    source := ⟨"corbett-2000", "ch. 3 (23)"⟩
    language := "muna1247"
    primaryText := "o kadadi-hi no-rato-mo/do-rato-mo"
    glossedWords := [⟨['o'], ['A', 'R', 'T'], [⟨['o'], ['A', 'R', 'T'], none⟩]⟩, ⟨['k', 'a', 'd', 'a', 'd', 'i', '-', 'h', 'i'], ['a', 'n', 'i', 'm', 'a', 'l', '-', 'P', 'L'], [⟨['k', 'a', 'd', 'a', 'd', 'i'], ['a', 'n', 'i', 'm', 'a', 'l'], none⟩, ⟨['h', 'i'], ['P', 'L'], some '-'⟩]⟩, ⟨['n', 'o', '-', 'r', 'a', 't', 'o', '-', 'm', 'o', '/', 'd', 'o', '-', 'r', 'a', 't', 'o', '-', 'm', 'o'], ['3', '.', 'S', 'G', '.', 'R', 'E', 'A', 'L', 'I', 'S', '-', 'a', 'r', 'r', 'i', 'v', 'e', '-', 'P', 'F', '/', '3', '.', 'P', 'L', '.', 'R', 'E', 'A', 'L', 'I', 'S', '-', 'a', 'r', 'r', 'i', 'v', 'e', '-', 'P', 'E', 'R', 'F', 'V'], [⟨['n', 'o'], ['3', '.', 'S', 'G', '.', 'R', 'E', 'A', 'L', 'I', 'S'], none⟩, ⟨['r', 'a', 't', 'o'], ['a', 'r', 'r', 'i', 'v', 'e'], some '-'⟩, ⟨['m', 'o', '/', 'd', 'o'], ['P', 'F', '/', '3', '.', 'P', 'L', '.', 'R', 'E', 'A', 'L', 'I', 'S'], some '-'⟩, ⟨['r', 'a', 't', 'o'], ['a', 'r', 'r', 'i', 'v', 'e'], some '-'⟩, ⟨['m', 'o'], ['P', 'E', 'R', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "lowerAnimate"), ("agreement", "optional")] }

def ex_3_24 : Datum :=
  { id := "corbett2000_3_24"
    source := ⟨"corbett-2000", "ch. 3 (24)"⟩
    language := "miya1266"
    primaryText := "tə̀vam tsə́r"
    glossedWords := [⟨['t', 'ə', '̀', 'v', 'a', 'm'], ['w', 'o', 'm', 'a', 'n', '.', 'P', 'L'], [⟨['t', 'ə', '̀', 'v', 'a', 'm'], ['w', 'o', 'm', 'a', 'n', '.', 'P', 'L'], none⟩]⟩, ⟨['t', 's', 'ə', '́', 'r'], ['t', 'w', 'o'], [⟨['t', 's', 'ə', '́', 'r'], ['t', 'w', 'o'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("'ám tsər", .ungrammatical)]
    paperFeatures := [("position", "human"), ("marking", "obligatory")] }

def ex_3_25 : Datum :=
  { id := "corbett2000_3_25"
    source := ⟨"corbett-2000", "ch. 3 (25)"⟩
    language := "miya1266"
    primaryText := "zə̀kiyáyàw vaatlə"
    glossedWords := [⟨['z', 'ə', '̀', 'k', 'i', 'y', 'á', 'y', 'à', 'w'], ['s', 't', 'o', 'n', 'e', '.', 'P', 'L'], [⟨['z', 'ə', '̀', 'k', 'i', 'y', 'á', 'y', 'à', 'w'], ['s', 't', 'o', 'n', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['v', 'a', 'a', 't', 'l', 'ə'], ['f', 'i', 'v', 'e'], [⟨['v', 'a', 'a', 't', 'l', 'ə'], ['f', 'i', 'v', 'e'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("zə́kiy vaatlə", .acceptable)]
    paperFeatures := [("position", "inanimate"), ("marking", "optional")] }

def ex_3_26 : Datum :=
  { id := "corbett2000_3_26"
    source := ⟨"corbett-2000", "ch. 3 (26)"⟩
    language := "miya1266"
    primaryText := "níykin dzáfə"
    glossedWords := [⟨['n', 'í', 'y', 'k', 'i', 'n'], ['t', 'h', 'i', 's', '.', 'P', 'L'], [⟨['n', 'í', 'y', 'k', 'i', 'n'], ['t', 'h', 'i', 's', '.', 'P', 'L'], none⟩]⟩, ⟨['d', 'z', 'á', 'f', 'ə'], ['m', 'a', 'n', '.', 'P', 'L'], [⟨['d', 'z', 'á', 'f', 'ə'], ['m', 'a', 'n', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "human"), ("agreement", "obligatory")] }

def ex_3_27 : Datum :=
  { id := "corbett2000_3_27"
    source := ⟨"corbett-2000", "ch. 3 (27)"⟩
    language := "miya1266"
    primaryText := "nákən víyayúwawàw"
    glossedWords := [⟨['n', 'á', 'k', 'ə', 'n'], ['t', 'h', 'i', 's', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['n', 'á', 'k', 'ə', 'n'], ['t', 'h', 'i', 's', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['v', 'í', 'y', 'a', 'y', 'ú', 'w', 'a', 'w', 'à', 'w'], ['f', 'i', 'r', 'e', 'p', 'l', 'a', 'c', 'e', '.', 'P', 'L'], [⟨['v', 'í', 'y', 'a', 'y', 'ú', 'w', 'a', 'w', 'à', 'w'], ['f', 'i', 'r', 'e', 'p', 'l', 'a', 'c', 'e', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "inanimate"), ("agreement", "excluded")] }

def ex_3_28 : Datum :=
  { id := "corbett2000_3_28"
    source := ⟨"corbett-2000", "ch. 3 (28)"⟩
    language := "miya1266"
    primaryText := "tákən tlərkáyayàw"
    glossedWords := [⟨['t', 'á', 'k', 'ə', 'n'], ['t', 'h', 'i', 's', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['t', 'á', 'k', 'ə', 'n'], ['t', 'h', 'i', 's', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['t', 'l', 'ə', 'r', 'k', 'á', 'y', 'a', 'y', 'à', 'w'], ['c', 'a', 'l', 'a', 'b', 'a', 's', 'h', '.', 'P', 'L'], [⟨['t', 'l', 'ə', 'r', 'k', 'á', 'y', 'a', 'y', 'à', 'w'], ['c', 'a', 'l', 'a', 'b', 'a', 's', 'h', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("position", "inanimate"), ("agreement", "excluded")] }

def ex_4_1 : Datum :=
  { id := "corbett2000_4_1"
    source := ⟨"corbett-2000", "ch. 4 (1)"⟩
    language := "hebr1245"
    primaryText := "ha-yom ʕavar maher"
    glossedWords := [⟨['h', 'a', '-', 'y', 'o', 'm'], ['D', 'E', 'F', '-', 'd', 'a', 'y'], [⟨['h', 'a'], ['D', 'E', 'F'], none⟩, ⟨['y', 'o', 'm'], ['d', 'a', 'y'], some '-'⟩]⟩, ⟨['ʕ', 'a', 'v', 'a', 'r'], ['p', 'a', 's', 's', '.', 'P', 'A', 'S', 'T', '.', '3', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['ʕ', 'a', 'v', 'a', 'r'], ['p', 'a', 's', 's', '.', 'P', 'A', 'S', 'T', '.', '3', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['m', 'a', 'h', 'e', 'r'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], [⟨['m', 'a', 'h', 'e', 'r'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("controller", "singular"), ("target", "singular")] }

def ex_4_2 : Datum :=
  { id := "corbett2000_4_2"
    source := ⟨"corbett-2000", "ch. 4 (2)"⟩
    language := "hebr1245"
    primaryText := "ha-yom-ayim ʕavru maher"
    glossedWords := [⟨['h', 'a', '-', 'y', 'o', 'm', '-', 'a', 'y', 'i', 'm'], ['D', 'E', 'F', '-', 'd', 'a', 'y', '-', 'D', 'U', 'A', 'L'], [⟨['h', 'a'], ['D', 'E', 'F'], none⟩, ⟨['y', 'o', 'm'], ['d', 'a', 'y'], some '-'⟩, ⟨['a', 'y', 'i', 'm'], ['D', 'U', 'A', 'L'], some '-'⟩]⟩, ⟨['ʕ', 'a', 'v', 'r', 'u'], ['p', 'a', 's', 's', '.', 'P', 'A', 'S', 'T', '.', '3', '.', 'P', 'L'], [⟨['ʕ', 'a', 'v', 'r', 'u'], ['p', 'a', 's', 's', '.', 'P', 'A', 'S', 'T', '.', '3', '.', 'P', 'L'], none⟩]⟩, ⟨['m', 'a', 'h', 'e', 'r'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], [⟨['m', 'a', 'h', 'e', 'r'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("controller", "dual"), ("target", "plural")] }

def ex_4_3 : Datum :=
  { id := "corbett2000_4_3"
    source := ⟨"corbett-2000", "ch. 4 (3)"⟩
    language := "hebr1245"
    primaryText := "ha-yam-im ʕavru maher"
    glossedWords := [⟨['h', 'a', '-', 'y', 'a', 'm', '-', 'i', 'm'], ['D', 'E', 'F', '-', 'd', 'a', 'y', '-', 'P', 'L'], [⟨['h', 'a'], ['D', 'E', 'F'], none⟩, ⟨['y', 'a', 'm'], ['d', 'a', 'y'], some '-'⟩, ⟨['i', 'm'], ['P', 'L'], some '-'⟩]⟩, ⟨['ʕ', 'a', 'v', 'r', 'u'], ['p', 'a', 's', 's', '.', 'P', 'A', 'S', 'T', '.', '3', '.', 'P', 'L'], [⟨['ʕ', 'a', 'v', 'r', 'u'], ['p', 'a', 's', 's', '.', 'P', 'A', 'S', 'T', '.', '3', '.', 'P', 'L'], none⟩]⟩, ⟨['m', 'a', 'h', 'e', 'r'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], [⟨['m', 'a', 'h', 'e', 'r'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("controller", "plural"), ("target", "plural")] }

def ex_4_4 : Datum :=
  { id := "corbett2000_4_4"
    source := ⟨"corbett-2000", "ch. 4 (4)"⟩
    language := "hung1274"
    primaryText := "János"
    glossedWords := [⟨['J', 'á', 'n', 'o', 's'], ['J', 'o', 'h', 'n'], [⟨['J', 'á', 'n', 'o', 's'], ['J', 'o', 'h', 'n'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "singular")] }

def ex_4_5 : Datum :=
  { id := "corbett2000_4_5"
    source := ⟨"corbett-2000", "ch. 4 (5)"⟩
    language := "hung1274"
    primaryText := "János-ok"
    glossedWords := [⟨['J', 'á', 'n', 'o', 's', '-', 'o', 'k'], ['J', 'o', 'h', 'n', '-', 'P', 'L'], [⟨['J', 'á', 'n', 'o', 's'], ['J', 'o', 'h', 'n'], none⟩, ⟨['o', 'k'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "plural")] }

def ex_4_6 : Datum :=
  { id := "corbett2000_4_6"
    source := ⟨"corbett-2000", "ch. 4 (6)"⟩
    language := "hung1274"
    primaryText := "János-ék"
    glossedWords := [⟨['J', 'á', 'n', 'o', 's', '-', 'é', 'k'], ['J', 'o', 'h', 'n', '-', 'A', 'S', 'S', 'O', 'C', '.', 'P', 'L'], [⟨['J', 'á', 'n', 'o', 's'], ['J', 'o', 'h', 'n'], none⟩, ⟨['é', 'k'], ['A', 'S', 'S', 'O', 'C', '.', 'P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("associative", "yes")] }

def ex_4_12 : Datum :=
  { id := "corbett2000_4_12"
    source := ⟨"corbett-2000", "ch. 4 (12)"⟩
    language := "cent2127"
    primaryText := "cuna"
    glossedWords := [⟨['c', 'u', 'n', 'a'], ['C', 'h', 'u', 'n', 'a'], [⟨['c', 'u', 'n', 'a'], ['C', 'h', 'u', 'n', 'a'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "singular")] }

def ex_4_13 : Datum :=
  { id := "corbett2000_4_13"
    source := ⟨"corbett-2000", "ch. 4 (13)"⟩
    language := "cent2127"
    primaryText := "cunankut ayag-tu-t"
    glossedWords := [⟨['c', 'u', 'n', 'a', 'n', 'k', 'u', 't'], ['C', 'h', 'u', 'n', 'a', '.', 'A', 'S', 'S', 'O', 'C', '.', 'P', 'L'], [⟨['c', 'u', 'n', 'a', 'n', 'k', 'u', 't'], ['C', 'h', 'u', 'n', 'a', '.', 'A', 'S', 'S', 'O', 'C', '.', 'P', 'L'], none⟩]⟩, ⟨['a', 'y', 'a', 'g', '-', 't', 'u', '-', 't'], ['g', 'o', '-', 'I', 'N', 'D', 'I', 'C', '-', '3', '.', 'P', 'L'], [⟨['a', 'y', 'a', 'g'], ['g', 'o'], none⟩, ⟨['t', 'u'], ['I', 'N', 'D', 'I', 'C'], some '-'⟩, ⟨['t'], ['3', '.', 'P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "plural"), ("associative", "yes")] }

def ex_4_14 : Datum :=
  { id := "corbett2000_4_14"
    source := ⟨"corbett-2000", "ch. 4 (14)"⟩
    language := "cent2127"
    primaryText := "cunankuk ayag-tu-k"
    glossedWords := [⟨['c', 'u', 'n', 'a', 'n', 'k', 'u', 'k'], ['C', 'h', 'u', 'n', 'a', '.', 'A', 'S', 'S', 'O', 'C', '.', 'D', 'U'], [⟨['c', 'u', 'n', 'a', 'n', 'k', 'u', 'k'], ['C', 'h', 'u', 'n', 'a', '.', 'A', 'S', 'S', 'O', 'C', '.', 'D', 'U'], none⟩]⟩, ⟨['a', 'y', 'a', 'g', '-', 't', 'u', '-', 'k'], ['g', 'o', '-', 'I', 'N', 'D', 'I', 'C', '-', '3', '.', 'D', 'U'], [⟨['a', 'y', 'a', 'g'], ['g', 'o'], none⟩, ⟨['t', 'u'], ['I', 'N', 'D', 'I', 'C'], some '-'⟩, ⟨['k'], ['3', '.', 'D', 'U'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "dual"), ("associative", "yes")] }

def ex_4_15 : Datum :=
  { id := "corbett2000_4_15"
    source := ⟨"corbett-2000", "ch. 4 (15)"⟩
    language := "cent2127"
    primaryText := "cunankuk arnaq=llu ayag-tu-k"
    glossedWords := [⟨['c', 'u', 'n', 'a', 'n', 'k', 'u', 'k'], ['C', 'h', 'u', 'n', 'a', '.', 'A', 'S', 'S', 'O', 'C', '.', 'D', 'U'], [⟨['c', 'u', 'n', 'a', 'n', 'k', 'u', 'k'], ['C', 'h', 'u', 'n', 'a', '.', 'A', 'S', 'S', 'O', 'C', '.', 'D', 'U'], none⟩]⟩, ⟨['a', 'r', 'n', 'a', 'q', '=', 'l', 'l', 'u'], ['w', 'o', 'm', 'a', 'n', '=', 't', 'o', 'o'], [⟨['a', 'r', 'n', 'a', 'q'], ['w', 'o', 'm', 'a', 'n'], none⟩, ⟨['l', 'l', 'u'], ['t', 'o', 'o'], some '='⟩]⟩, ⟨['a', 'y', 'a', 'g', '-', 't', 'u', '-', 'k'], ['g', 'o', '-', 'I', 'N', 'D', 'I', 'C', '-', '3', '.', 'D', 'U'], [⟨['a', 'y', 'a', 'g'], ['g', 'o'], none⟩, ⟨['t', 'u'], ['I', 'N', 'D', 'I', 'C'], some '-'⟩, ⟨['k'], ['3', '.', 'D', 'U'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "dual"), ("associative", "yes")] }

def ex_4_27 : Datum :=
  { id := "corbett2000_4_27"
    source := ⟨"corbett-2000", "ch. 4 (27)"⟩
    language := "astu1245"
    primaryText := "la maéra tába sék-o"
    glossedWords := [⟨['l', 'a'], ['D', 'E', 'F', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['l', 'a'], ['D', 'E', 'F', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['m', 'a', 'é', 'r', 'a'], ['w', 'o', 'o', 'd'], [⟨['m', 'a', 'é', 'r', 'a'], ['w', 'o', 'o', 'd'], none⟩]⟩, ⟨['t', 'á', 'b', 'a'], ['w', 'a', 's'], [⟨['t', 'á', 'b', 'a'], ['w', 'a', 's'], none⟩]⟩, ⟨['s', 'é', 'k', '-', 'o'], ['d', 'r', 'y', '-', 'M', 'A', 'S', 'S'], [⟨['s', 'é', 'k'], ['d', 'r', 'y'], none⟩, ⟨['o'], ['M', 'A', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "predicate"), ("agreement", "mass")] }

def ex_4_28 : Datum :=
  { id := "corbett2000_4_28"
    source := ⟨"corbett-2000", "ch. 4 (28)"⟩
    language := "astu1245"
    primaryText := "la maéra tába sék-a"
    glossedWords := [⟨['l', 'a'], ['D', 'E', 'F', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['l', 'a'], ['D', 'E', 'F', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['m', 'a', 'é', 'r', 'a'], ['w', 'o', 'o', 'd'], [⟨['m', 'a', 'é', 'r', 'a'], ['w', 'o', 'o', 'd'], none⟩]⟩, ⟨['t', 'á', 'b', 'a'], ['w', 'a', 's'], [⟨['t', 'á', 'b', 'a'], ['w', 'a', 's'], none⟩]⟩, ⟨['s', 'é', 'k', '-', 'a'], ['d', 'r', 'y', '-', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['s', 'é', 'k'], ['d', 'r', 'y'], none⟩, ⟨['a'], ['S', 'G', '.', 'F', 'E', 'M'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "predicate"), ("agreement", "gender")] }

def ex_4_29 : Datum :=
  { id := "corbett2000_4_29"
    source := ⟨"corbett-2000", "ch. 4 (29)"⟩
    language := "astu1245"
    primaryText := "el kafé négr-o"
    glossedWords := [⟨['e', 'l'], ['D', 'E', 'F', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['e', 'l'], ['D', 'E', 'F', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['k', 'a', 'f', 'é'], ['c', 'o', 'f', 'f', 'e', 'e'], [⟨['k', 'a', 'f', 'é'], ['c', 'o', 'f', 'f', 'e', 'e'], none⟩]⟩, ⟨['n', 'é', 'g', 'r', '-', 'o'], ['b', 'l', 'a', 'c', 'k', '-', 'M', 'A', 'S', 'S'], [⟨['n', 'é', 'g', 'r'], ['b', 'l', 'a', 'c', 'k'], none⟩, ⟨['o'], ['M', 'A', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "attributive"), ("agreement", "mass")] }

def ex_4_30 : Datum :=
  { id := "corbett2000_4_30"
    source := ⟨"corbett-2000", "ch. 4 (30)"⟩
    language := "astu1245"
    primaryText := "la boróna négr-o"
    glossedWords := [⟨['l', 'a'], ['D', 'E', 'F', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['l', 'a'], ['D', 'E', 'F', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['b', 'o', 'r', 'ó', 'n', 'a'], ['c', 'o', 'r', 'n', 'b', 'r', 'e', 'a', 'd'], [⟨['b', 'o', 'r', 'ó', 'n', 'a'], ['c', 'o', 'r', 'n', 'b', 'r', 'e', 'a', 'd'], none⟩]⟩, ⟨['n', 'é', 'g', 'r', '-', 'o'], ['b', 'l', 'a', 'c', 'k', '-', 'M', 'A', 'S', 'S'], [⟨['n', 'é', 'g', 'r'], ['b', 'l', 'a', 'c', 'k'], none⟩, ⟨['o'], ['M', 'A', 'S', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "attributive"), ("agreement", "mass")] }

def ex_5_21 : Datum :=
  { id := "corbett2000_5_21"
    source := ⟨"corbett-2000", "ch. 5 (21)"⟩
    language := "kiow1266"
    primaryText := "cę̂· gyà-tʰɔ́n"
    glossedWords := [⟨['c', 'ę', '̂', '·'], ['h', 'o', 'r', 's', 'e'], [⟨['c', 'ę', '̂', '·'], ['h', 'o', 'r', 's', 'e'], none⟩]⟩, ⟨['g', 'y', 'à', '-', 't', 'ʰ', 'ɔ', '́', 'n'], ['1', '.', 'S', 'G', '.', 'A', 'G', 'T', '/', 'S', 'G', '.', 'O', 'B', 'J', '-', 'f', 'i', 'n', 'd', '.', 'P', 'E', 'R', 'F', 'V'], [⟨['g', 'y', 'à'], ['1', '.', 'S', 'G', '.', 'A', 'G', 'T', '/', 'S', 'G', '.', 'O', 'B', 'J'], none⟩, ⟨['t', 'ʰ', 'ɔ', '́', 'n'], ['f', 'i', 'n', 'd', '.', 'P', 'E', 'R', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("class", "animate"), ("number", "singular"), ("inverse", "no")] }

def ex_5_22 : Datum :=
  { id := "corbett2000_5_22"
    source := ⟨"corbett-2000", "ch. 5 (22)"⟩
    language := "kiow1266"
    primaryText := "cę̂· nèn-tʰɔ́n"
    glossedWords := [⟨['c', 'ę', '̂', '·'], ['h', 'o', 'r', 's', 'e'], [⟨['c', 'ę', '̂', '·'], ['h', 'o', 'r', 's', 'e'], none⟩]⟩, ⟨['n', 'è', 'n', '-', 't', 'ʰ', 'ɔ', '́', 'n'], ['1', '.', 'S', 'G', '.', 'A', 'G', 'T', '/', 'D', 'U', 'A', 'L', '.', 'O', 'B', 'J', '-', 'f', 'i', 'n', 'd', '.', 'P', 'E', 'R', 'F', 'V'], [⟨['n', 'è', 'n'], ['1', '.', 'S', 'G', '.', 'A', 'G', 'T', '/', 'D', 'U', 'A', 'L', '.', 'O', 'B', 'J'], none⟩, ⟨['t', 'ʰ', 'ɔ', '́', 'n'], ['f', 'i', 'n', 'd', '.', 'P', 'E', 'R', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("class", "animate"), ("number", "dual"), ("inverse", "no")] }

def ex_5_23 : Datum :=
  { id := "corbett2000_5_23"
    source := ⟨"corbett-2000", "ch. 5 (23)"⟩
    language := "kiow1266"
    primaryText := "cę̂·-gɔ́ dé-tʰɔ́n"
    glossedWords := [⟨['c', 'ę', '̂', '·', '-', 'g', 'ɔ', '́'], ['h', 'o', 'r', 's', 'e', '.', 'I', 'N', 'V'], []⟩, ⟨['d', 'é', '-', 't', 'ʰ', 'ɔ', '́', 'n'], ['1', '.', 'S', 'G', '.', 'A', 'G', 'T', '/', 'I', 'N', 'V', '.', 'O', 'B', 'J', '-', 'f', 'i', 'n', 'd', '.', 'P', 'E', 'R', 'F', 'V'], [⟨['d', 'é'], ['1', '.', 'S', 'G', '.', 'A', 'G', 'T', '/', 'I', 'N', 'V', '.', 'O', 'B', 'J'], none⟩, ⟨['t', 'ʰ', 'ɔ', '́', 'n'], ['f', 'i', 'n', 'd', '.', 'P', 'E', 'R', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("class", "animate"), ("number", "plural"), ("inverse", "yes")] }

def ex_5_40 : Datum :=
  { id := "corbett2000_5_40"
    source := ⟨"corbett-2000", "ch. 5 (40)"⟩
    language := "hopi1249"
    primaryText := "Pam wari"
    glossedWords := [⟨['P', 'a', 'm'], ['t', 'h', 'a', 't', '.', 'S', 'G'], [⟨['P', 'a', 'm'], ['t', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['w', 'a', 'r', 'i'], ['r', 'u', 'n', '.', 'P', 'E', 'R', 'F', 'V', '.', 'S', 'G'], [⟨['w', 'a', 'r', 'i'], ['r', 'u', 'n', '.', 'P', 'E', 'R', 'F', 'V', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("pronoun", "sg"), ("verb", "sg"), ("number", "singular")] }

def ex_5_41 : Datum :=
  { id := "corbett2000_5_41"
    source := ⟨"corbett-2000", "ch. 5 (41)"⟩
    language := "hopi1249"
    primaryText := "Puma yùutu"
    glossedWords := [⟨['P', 'u', 'm', 'a'], ['t', 'h', 'a', 't', '.', 'P', 'L'], [⟨['P', 'u', 'm', 'a'], ['t', 'h', 'a', 't', '.', 'P', 'L'], none⟩]⟩, ⟨['y', 'ù', 'u', 't', 'u'], ['r', 'u', 'n', '.', 'P', 'E', 'R', 'F', 'V', '.', 'P', 'L'], [⟨['y', 'ù', 'u', 't', 'u'], ['r', 'u', 'n', '.', 'P', 'E', 'R', 'F', 'V', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("pronoun", "pl"), ("verb", "pl"), ("number", "plural")] }

def ex_5_42 : Datum :=
  { id := "corbett2000_5_42"
    source := ⟨"corbett-2000", "ch. 5 (42)"⟩
    language := "hopi1249"
    primaryText := "Puma wari"
    glossedWords := [⟨['P', 'u', 'm', 'a'], ['t', 'h', 'a', 't', '.', 'P', 'L'], [⟨['P', 'u', 'm', 'a'], ['t', 'h', 'a', 't', '.', 'P', 'L'], none⟩]⟩, ⟨['w', 'a', 'r', 'i'], ['r', 'u', 'n', '.', 'P', 'E', 'R', 'F', 'V', '.', 'S', 'G'], [⟨['w', 'a', 'r', 'i'], ['r', 'u', 'n', '.', 'P', 'E', 'R', 'F', 'V', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("pronoun", "pl"), ("verb", "sg"), ("number", "dual")] }

def ex_5_43 : Datum :=
  { id := "corbett2000_5_43"
    source := ⟨"corbett-2000", "ch. 5 (43)"⟩
    language := "zuni1245"
    primaryText := "ʔa:či ʔa:-kya"
    glossedWords := [⟨['ʔ', 'a', ':', 'č', 'i'], ['D', 'U', 'A', 'L'], [⟨['ʔ', 'a', 'č', 'i'], ['D', 'U', 'A', 'L'], none⟩]⟩, ⟨['ʔ', 'a', ':', '-', 'k', 'y', 'a'], ['g', 'o', '-', 'p', 'a', 's', 't'], [⟨['ʔ', 'a'], ['g', 'o'], none⟩, ⟨['k', 'y', 'a'], ['p', 'a', 's', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "dual")] }

def ex_5_44 : Datum :=
  { id := "corbett2000_5_44"
    source := ⟨"corbett-2000", "ch. 5 (44)"⟩
    language := "zuni1245"
    primaryText := "hon ʔa:či ʔa:-kya"
    glossedWords := [⟨['h', 'o', 'n'], ['1', '.', 'P', 'L', '.', 'N', 'O', 'M'], [⟨['h', 'o', 'n'], ['1', '.', 'P', 'L', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['ʔ', 'a', ':', 'č', 'i'], ['D', 'U', 'A', 'L'], [⟨['ʔ', 'a', 'č', 'i'], ['D', 'U', 'A', 'L'], none⟩]⟩, ⟨['ʔ', 'a', ':', '-', 'k', 'y', 'a'], ['g', 'o', '-', 'p', 'a', 's', 't'], [⟨['ʔ', 'a'], ['g', 'o'], none⟩, ⟨['k', 'y', 'a'], ['p', 'a', 's', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "dual")] }

def ex_5_45 : Datum :=
  { id := "corbett2000_5_45"
    source := ⟨"corbett-2000", "ch. 5 (45)"⟩
    language := "zuni1245"
    primaryText := "hon ʔa:-kya"
    glossedWords := [⟨['h', 'o', 'n'], ['1', '.', 'P', 'L', '.', 'N', 'O', 'M'], [⟨['h', 'o', 'n'], ['1', '.', 'P', 'L', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['ʔ', 'a', ':', '-', 'k', 'y', 'a'], ['g', 'o', '-', 'p', 'a', 's', 't'], [⟨['ʔ', 'a'], ['g', 'o'], none⟩, ⟨['k', 'y', 'a'], ['p', 'a', 's', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "dual")] }

def ex_5_46 : Datum :=
  { id := "corbett2000_5_46"
    source := ⟨"corbett-2000", "ch. 5 (46)"⟩
    language := "zuni1245"
    primaryText := "hoʔ ʔa:w-a:-kya"
    glossedWords := [⟨['h', 'o', 'ʔ'], ['1', '.', 'S', 'G', '.', 'N', 'O', 'M'], [⟨['h', 'o', 'ʔ'], ['1', '.', 'S', 'G', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['ʔ', 'a', ':', 'w', '-', 'a', ':', '-', 'k', 'y', 'a'], ['P', 'L', '-', 'g', 'o', '-', 'p', 'a', 's', 't'], [⟨['ʔ', 'a', 'w'], ['P', 'L'], none⟩, ⟨['a'], ['g', 'o'], some '-'⟩, ⟨['k', 'y', 'a'], ['p', 'a', 's', 't'], some '-'⟩]⟩]
    judgment := .ungrammatical }

def ex_5_47 : Datum :=
  { id := "corbett2000_5_47"
    source := ⟨"corbett-2000", "ch. 5 (47)"⟩
    language := "zuni1245"
    primaryText := "hon ʔa:w-a:-kya"
    glossedWords := [⟨['h', 'o', 'n'], ['1', '.', 'P', 'L', '.', 'N', 'O', 'M'], [⟨['h', 'o', 'n'], ['1', '.', 'P', 'L', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['ʔ', 'a', ':', 'w', '-', 'a', ':', '-', 'k', 'y', 'a'], ['P', 'L', '-', 'g', 'o', '-', 'p', 'a', 's', 't'], [⟨['ʔ', 'a', 'w'], ['P', 'L'], none⟩, ⟨['a'], ['g', 'o'], some '-'⟩, ⟨['k', 'y', 'a'], ['p', 'a', 's', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "plural")] }

def ex_5_48 : Datum :=
  { id := "corbett2000_5_48"
    source := ⟨"corbett-2000", "ch. 5 (48)"⟩
    language := "zuni1245"
    primaryText := "ʔa:w-akcek(ʔi) ʔa:-kya"
    glossedWords := [⟨['ʔ', 'a', ':', 'w', '-', 'a', 'k', 'c', 'e', 'k', '(', 'ʔ', 'i', ')'], ['P', 'L', '-', 'b', 'o', 'y'], [⟨['ʔ', 'a', 'w'], ['P', 'L'], none⟩, ⟨['a', 'k', 'c', 'e', 'k', 'ʔ', 'i'], ['b', 'o', 'y'], some '-'⟩]⟩, ⟨['ʔ', 'a', ':', '-', 'k', 'y', 'a'], ['g', 'o', '-', 'p', 'a', 's', 't'], [⟨['ʔ', 'a'], ['g', 'o'], none⟩, ⟨['k', 'y', 'a'], ['p', 'a', 's', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "dual")] }

def ex_5_49 : Datum :=
  { id := "corbett2000_5_49"
    source := ⟨"corbett-2000", "ch. 5 (49)"⟩
    language := "zuni1245"
    primaryText := "ʔa:w-akcek(ʔi) ʔa:či ʔa:-kya"
    glossedWords := [⟨['ʔ', 'a', ':', 'w', '-', 'a', 'k', 'c', 'e', 'k', '(', 'ʔ', 'i', ')'], ['P', 'L', '-', 'b', 'o', 'y'], [⟨['ʔ', 'a', 'w'], ['P', 'L'], none⟩, ⟨['a', 'k', 'c', 'e', 'k', 'ʔ', 'i'], ['b', 'o', 'y'], some '-'⟩]⟩, ⟨['ʔ', 'a', ':', 'č', 'i'], ['D', 'U', 'A', 'L'], [⟨['ʔ', 'a', 'č', 'i'], ['D', 'U', 'A', 'L'], none⟩]⟩, ⟨['ʔ', 'a', ':', '-', 'k', 'y', 'a'], ['g', 'o', '-', 'p', 'a', 's', 't'], [⟨['ʔ', 'a'], ['g', 'o'], none⟩, ⟨['k', 'y', 'a'], ['p', 'a', 's', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("number", "dual")] }

def ex_6_1 : Datum :=
  { id := "corbett2000_6_1"
    source := ⟨"corbett-2000", "ch. 6 (1)"⟩
    language := "russ1263"
    primaryText := "on rasskazyva-et tebe tak-ie anekdot-y?"
    glossedWords := [⟨['o', 'n'], ['3', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['o', 'n'], ['3', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['r', 'a', 's', 's', 'k', 'a', 'z', 'y', 'v', 'a', '-', 'e', 't'], ['t', 'e', 'l', 'l', '-', '3', '.', 'S', 'G'], [⟨['r', 'a', 's', 's', 'k', 'a', 'z', 'y', 'v', 'a'], ['t', 'e', 'l', 'l'], none⟩, ⟨['e', 't'], ['3', '.', 'S', 'G'], some '-'⟩]⟩, ⟨['t', 'e', 'b', 'e'], ['2', '.', 'S', 'G', '.', 'D', 'A', 'T'], [⟨['t', 'e', 'b', 'e'], ['2', '.', 'S', 'G', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['t', 'a', 'k', '-', 'i', 'e'], ['s', 'u', 'c', 'h', '-', 'P', 'L', '.', 'A', 'C', 'C'], [⟨['t', 'a', 'k'], ['s', 'u', 'c', 'h'], none⟩, ⟨['i', 'e'], ['P', 'L', '.', 'A', 'C', 'C'], some '-'⟩]⟩, ⟨['a', 'n', 'e', 'k', 'd', 'o', 't', '-', 'y'], ['j', 'o', 'k', 'e', '-', 'P', 'L', '.', 'A', 'C', 'C'], [⟨['a', 'n', 'e', 'k', 'd', 'o', 't'], ['j', 'o', 'k', 'e'], none⟩, ⟨['y'], ['P', 'L', '.', 'A', 'C', 'C'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_6_2 : Datum :=
  { id := "corbett2000_6_2"
    source := ⟨"corbett-2000", "ch. 6 (2)"⟩
    language := "amel1241"
    primaryText := "dana (age) ho-ig-a"
    glossedWords := [⟨['d', 'a', 'n', 'a'], ['m', 'a', 'n'], [⟨['d', 'a', 'n', 'a'], ['m', 'a', 'n'], none⟩]⟩, ⟨['(', 'a', 'g', 'e', ')'], ['3', '.', 'P', 'L'], [⟨['a', 'g', 'e'], ['3', '.', 'P', 'L'], none⟩]⟩, ⟨['h', 'o', '-', 'i', 'g', '-', 'a'], ['c', 'o', 'm', 'e', '-', '3', '.', 'P', 'L', '-', 'T', 'O', 'D', 'A', 'Y', '\'', 'S', '.', 'P', 'A', 'S', 'T'], [⟨['h', 'o'], ['c', 'o', 'm', 'e'], none⟩, ⟨['i', 'g'], ['3', '.', 'P', 'L'], some '-'⟩, ⟨['a'], ['T', 'O', 'D', 'A', 'Y', '\'', 'S', '.', 'P', 'A', 'S', 'T'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_6_4 : Datum :=
  { id := "corbett2000_6_4"
    source := ⟨"corbett-2000", "ch. 6 (4)"⟩
    language := "bais1246"
    primaryText := "lúban hudure"
    glossedWords := [⟨['l', 'ú', 'b', 'a', 'n'], ['l', 'i', 'o', 'n', '.', 'G', 'E', 'N', 'E', 'R', 'A', 'L'], [⟨['l', 'ú', 'b', 'a', 'n'], ['l', 'i', 'o', 'n', '.', 'G', 'E', 'N', 'E', 'R', 'A', 'L'], none⟩]⟩, ⟨['h', 'u', 'd', 'u', 'r', 'e'], ['s', 'l', 'e', 'p', 't'], [⟨['h', 'u', 'd', 'u', 'r', 'e'], ['s', 'l', 'e', 'p', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "lúban"), ("number", "general"), ("concord", "masc")] }

def ex_6_5 : Datum :=
  { id := "corbett2000_6_5"
    source := ⟨"corbett-2000", "ch. 6 (5)"⟩
    language := "bais1246"
    primaryText := "lubán-titi hudure"
    glossedWords := [⟨['l', 'u', 'b', 'á', 'n', '-', 't', 'i', 't', 'i'], ['l', 'i', 'o', 'n', '-', 'S', 'G'], [⟨['l', 'u', 'b', 'á', 'n'], ['l', 'i', 'o', 'n'], none⟩, ⟨['t', 'i', 't', 'i'], ['S', 'G'], some '-'⟩]⟩, ⟨['h', 'u', 'd', 'u', 'r', 'e'], ['s', 'l', 'e', 'p', 't'], [⟨['h', 'u', 'd', 'u', 'r', 'e'], ['s', 'l', 'e', 'p', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "lúban"), ("number", "singular"), ("concord", "masc")] }

def ex_6_6 : Datum :=
  { id := "corbett2000_6_6"
    source := ⟨"corbett-2000", "ch. 6 (6)"⟩
    language := "bais1246"
    primaryText := "luban-jaa hudureene"
    glossedWords := [⟨['l', 'u', 'b', 'a', 'n', '-', 'j', 'a', 'a'], ['l', 'i', 'o', 'n', '-', 'P', 'A', 'U', 'C', 'A', 'L'], [⟨['l', 'u', 'b', 'a', 'n'], ['l', 'i', 'o', 'n'], none⟩, ⟨['j', 'a', 'a'], ['P', 'A', 'U', 'C', 'A', 'L'], some '-'⟩]⟩, ⟨['h', 'u', 'd', 'u', 'r', 'e', 'e', 'n', 'e'], ['s', 'l', 'e', 'p', 't'], [⟨['h', 'u', 'd', 'u', 'r', 'e', 'e', 'n', 'e'], ['s', 'l', 'e', 'p', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "lúban"), ("number", "paucal"), ("concord", "plural")] }

def ex_6_7 : Datum :=
  { id := "corbett2000_6_7"
    source := ⟨"corbett-2000", "ch. 6 (7)"⟩
    language := "bais1246"
    primaryText := "luban-jool hudure"
    glossedWords := [⟨['l', 'u', 'b', 'a', 'n', '-', 'j', 'o', 'o', 'l'], ['l', 'i', 'o', 'n', '-', 'P', 'L'], [⟨['l', 'u', 'b', 'a', 'n'], ['l', 'i', 'o', 'n'], none⟩, ⟨['j', 'o', 'o', 'l'], ['P', 'L'], some '-'⟩]⟩, ⟨['h', 'u', 'd', 'u', 'r', 'e'], ['s', 'l', 'e', 'p', 't'], [⟨['h', 'u', 'd', 'u', 'r', 'e'], ['s', 'l', 'e', 'p', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "lúban"), ("number", "plural"), ("concord", "masc")] }

def ex_6_8 : Datum :=
  { id := "corbett2000_6_8"
    source := ⟨"corbett-2000", "ch. 6 (8)"⟩
    language := "bais1246"
    primaryText := "kimbír hudurte"
    glossedWords := [⟨['k', 'i', 'm', 'b', 'í', 'r'], ['b', 'i', 'r', 'd', '.', 'G', 'E', 'N', 'E', 'R', 'A', 'L'], [⟨['k', 'i', 'm', 'b', 'í', 'r'], ['b', 'i', 'r', 'd', '.', 'G', 'E', 'N', 'E', 'R', 'A', 'L'], none⟩]⟩, ⟨['h', 'u', 'd', 'u', 'r', 't', 'e'], ['s', 'l', 'e', 'p', 't'], [⟨['h', 'u', 'd', 'u', 'r', 't', 'e'], ['s', 'l', 'e', 'p', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "kimbír"), ("number", "general"), ("concord", "fem")] }

def ex_6_9 : Datum :=
  { id := "corbett2000_6_9"
    source := ⟨"corbett-2000", "ch. 6 (9)"⟩
    language := "bais1246"
    primaryText := "kimbír-titi hudurte"
    glossedWords := [⟨['k', 'i', 'm', 'b', 'í', 'r', '-', 't', 'i', 't', 'i'], ['b', 'i', 'r', 'd', '-', 'S', 'G'], [⟨['k', 'i', 'm', 'b', 'í', 'r'], ['b', 'i', 'r', 'd'], none⟩, ⟨['t', 'i', 't', 'i'], ['S', 'G'], some '-'⟩]⟩, ⟨['h', 'u', 'd', 'u', 'r', 't', 'e'], ['s', 'l', 'e', 'p', 't'], [⟨['h', 'u', 'd', 'u', 'r', 't', 'e'], ['s', 'l', 'e', 'p', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "kimbír"), ("number", "singular"), ("concord", "fem")] }

def ex_6_10 : Datum :=
  { id := "corbett2000_6_10"
    source := ⟨"corbett-2000", "ch. 6 (10)"⟩
    language := "bais1246"
    primaryText := "kimbir-jaa hudureene"
    glossedWords := [⟨['k', 'i', 'm', 'b', 'i', 'r', '-', 'j', 'a', 'a'], ['b', 'i', 'r', 'd', '-', 'P', 'A', 'U', 'C', 'A', 'L'], [⟨['k', 'i', 'm', 'b', 'i', 'r'], ['b', 'i', 'r', 'd'], none⟩, ⟨['j', 'a', 'a'], ['P', 'A', 'U', 'C', 'A', 'L'], some '-'⟩]⟩, ⟨['h', 'u', 'd', 'u', 'r', 'e', 'e', 'n', 'e'], ['s', 'l', 'e', 'p', 't'], [⟨['h', 'u', 'd', 'u', 'r', 'e', 'e', 'n', 'e'], ['s', 'l', 'e', 'p', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "kimbír"), ("number", "paucal"), ("concord", "plural")] }

def ex_6_11 : Datum :=
  { id := "corbett2000_6_11"
    source := ⟨"corbett-2000", "ch. 6 (11)"⟩
    language := "bais1246"
    primaryText := "kimbir-jool hudure"
    glossedWords := [⟨['k', 'i', 'm', 'b', 'i', 'r', '-', 'j', 'o', 'o', 'l'], ['b', 'i', 'r', 'd', '-', 'P', 'L'], [⟨['k', 'i', 'm', 'b', 'i', 'r'], ['b', 'i', 'r', 'd'], none⟩, ⟨['j', 'o', 'o', 'l'], ['P', 'L'], some '-'⟩]⟩, ⟨['h', 'u', 'd', 'u', 'r', 'e'], ['s', 'l', 'e', 'p', 't'], [⟨['h', 'u', 'd', 'u', 'r', 'e'], ['s', 'l', 'e', 'p', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("noun", "kimbír"), ("number", "plural"), ("concord", "masc")] }

def ex_6_12 : Datum :=
  { id := "corbett2000_6_12"
    source := ⟨"corbett-2000", "ch. 6 (12)"⟩
    language := "stan1293"
    primaryText := "For Bill to make it to a 9 o'clock class is amazing."
    glossedWords := [⟨['F', 'o', 'r'], ['f', 'o', 'r'], [⟨['F', 'o', 'r'], ['f', 'o', 'r'], none⟩]⟩, ⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], [⟨['B', 'i', 'l', 'l'], ['B', 'i', 'l', 'l'], none⟩]⟩, ⟨['t', 'o'], ['t', 'o'], [⟨['t', 'o'], ['t', 'o'], none⟩]⟩, ⟨['m', 'a', 'k', 'e'], ['m', 'a', 'k', 'e'], [⟨['m', 'a', 'k', 'e'], ['m', 'a', 'k', 'e'], none⟩]⟩, ⟨['i', 't'], ['i', 't'], [⟨['i', 't'], ['i', 't'], none⟩]⟩, ⟨['t', 'o'], ['t', 'o'], [⟨['t', 'o'], ['t', 'o'], none⟩]⟩, ⟨['a'], ['a'], [⟨['a'], ['a'], none⟩]⟩, ⟨['9'], ['9'], [⟨['9'], ['9'], none⟩]⟩, ⟨['o', '\'', 'c', 'l', 'o', 'c', 'k'], ['o', '\'', 'c', 'l', 'o', 'c', 'k'], [⟨['o', '\'', 'c', 'l', 'o', 'c', 'k'], ['o', '\'', 'c', 'l', 'o', 'c', 'k'], none⟩]⟩, ⟨['c', 'l', 'a', 's', 's'], ['c', 'l', 'a', 's', 's'], [⟨['c', 'l', 'a', 's', 's'], ['c', 'l', 'a', 's', 's'], none⟩]⟩, ⟨['i', 's'], ['i', 's'], [⟨['i', 's'], ['i', 's'], none⟩]⟩, ⟨['a', 'm', 'a', 'z', 'i', 'n', 'g'], ['a', 'm', 'a', 'z', 'i', 'n', 'g'], [⟨['a', 'm', 'a', 'z', 'i', 'n', 'g'], ['a', 'm', 'a', 'z', 'i', 'n', 'g'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("default", "singular"), ("language", "stan1293")] }

def ex_6_14 : Datum :=
  { id := "corbett2000_6_14"
    source := ⟨"corbett-2000", "ch. 6 (14)"⟩
    language := "kiow1266"
    primaryText := "kʰí·dêl gyà-sál"
    glossedWords := [⟨['k', 'ʰ', 'í', '·', 'd', 'ê', 'l'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['k', 'ʰ', 'í', '·', 'd', 'ê', 'l'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['g', 'y', 'à', '-', 's', 'á', 'l'], ['P', 'L', '-', 'h', 'o', 't'], [⟨['g', 'y', 'à'], ['P', 'L'], none⟩, ⟨['s', 'á', 'l'], ['h', 'o', 't'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("default", "plural"), ("language", "kiow1266")] }

def ex_6_15 : Datum :=
  { id := "corbett2000_6_15"
    source := ⟨"corbett-2000", "ch. 6 (15)"⟩
    language := "norw1258"
    primaryText := "pannekaker er godt"
    glossedWords := [⟨['p', 'a', 'n', 'n', 'e', 'k', 'a', 'k', 'e', 'r'], ['p', 'a', 'n', 'c', 'a', 'k', 'e', 's'], [⟨['p', 'a', 'n', 'n', 'e', 'k', 'a', 'k', 'e', 'r'], ['p', 'a', 'n', 'c', 'a', 'k', 'e', 's'], none⟩]⟩, ⟨['e', 'r'], ['C', 'O', 'P'], [⟨['e', 'r'], ['C', 'O', 'P'], none⟩]⟩, ⟨['g', 'o', 'd', 't'], ['g', 'o', 'o', 'd', '.', 'S', 'G', '.', 'N', 'E', 'U', 'T'], [⟨['g', 'o', 'd', 't'], ['g', 'o', 'o', 'd', '.', 'S', 'G', '.', 'N', 'E', 'U', 'T'], none⟩]⟩]
    judgment := .acceptable }

def ex_6_16 : Datum :=
  { id := "corbett2000_6_16"
    source := ⟨"corbett-2000", "ch. 6 (16)"⟩
    language := "hebr1245"
    primaryText := "ha-samim ze bə'aya"
    glossedWords := [⟨['h', 'a', '-', 's', 'a', 'm', 'i', 'm'], ['t', 'h', 'e', ' ', 'd', 'r', 'u', 'g', 's', '.', 'P', 'L', '.', 'M', 'A', 'S', 'C'], []⟩, ⟨['z', 'e'], ['t', 'h', 'i', 's', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['z', 'e'], ['t', 'h', 'i', 's', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['b', 'ə', '\'', 'a', 'y', 'a'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], [⟨['b', 'ə', '\'', 'a', 'y', 'a'], ['p', 'r', 'o', 'b', 'l', 'e', 'm'], none⟩]⟩]
    judgment := .acceptable }

def ex_6_17 : Datum :=
  { id := "corbett2000_6_17"
    source := ⟨"corbett-2000", "ch. 6 (17)"⟩
    language := "stan1293"
    primaryText := "the committee have decided"
    glossedWords := [⟨['t', 'h', 'e'], ['t', 'h', 'e'], [⟨['t', 'h', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], [⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], ['h', 'a', 'v', 'e', '.', 'P', 'L'], [⟨['h', 'a', 'v', 'e'], ['h', 'a', 'v', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], [⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "predicate"), ("agreement", "semantic")] }

def ex_6_19a : Datum :=
  { id := "corbett2000_6_19a"
    source := ⟨"corbett-2000", "ch. 6 (19)"⟩
    language := "stan1293"
    primaryText := "this committee"
    glossedWords := [⟨['t', 'h', 'i', 's'], ['t', 'h', 'i', 's', '.', 'S', 'G'], [⟨['t', 'h', 'i', 's'], ['t', 'h', 'i', 's', '.', 'S', 'G'], none⟩]⟩, ⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], [⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "attributive"), ("agreement", "syntactic")] }

def ex_6_19b : Datum :=
  { id := "corbett2000_6_19b"
    source := ⟨"corbett-2000", "ch. 6 (19)"⟩
    language := "stan1293"
    primaryText := "these committee"
    glossedWords := [⟨['t', 'h', 'e', 's', 'e'], ['t', 'h', 'i', 's', '.', 'P', 'L'], [⟨['t', 'h', 'e', 's', 'e'], ['t', 'h', 'i', 's', '.', 'P', 'L'], none⟩]⟩, ⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], [⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("target", "attributive"), ("agreement", "semantic")] }

def ex_6_20a : Datum :=
  { id := "corbett2000_6_20a"
    source := ⟨"corbett-2000", "ch. 6 (20)"⟩
    language := "stan1293"
    primaryText := "The committee has decided."
    glossedWords := [⟨['T', 'h', 'e'], ['t', 'h', 'e'], [⟨['T', 'h', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], [⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], none⟩]⟩, ⟨['h', 'a', 's'], ['h', 'a', 's', '.', 'S', 'G'], [⟨['h', 'a', 's'], ['h', 'a', 's', '.', 'S', 'G'], none⟩]⟩, ⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], [⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "predicate"), ("agreement", "syntactic")] }

def ex_6_20b : Datum :=
  { id := "corbett2000_6_20b"
    source := ⟨"corbett-2000", "ch. 6 (20)"⟩
    language := "stan1293"
    primaryText := "The committee have decided."
    glossedWords := [⟨['T', 'h', 'e'], ['t', 'h', 'e'], [⟨['T', 'h', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], [⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], ['h', 'a', 'v', 'e', '.', 'P', 'L'], [⟨['h', 'a', 'v', 'e'], ['h', 'a', 'v', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], [⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "predicate"), ("agreement", "semantic")] }

def ex_6_21a : Datum :=
  { id := "corbett2000_6_21a"
    source := ⟨"corbett-2000", "ch. 6 (21)"⟩
    language := "stan1293"
    primaryText := "the committee, which has decided"
    glossedWords := [⟨['t', 'h', 'e'], ['t', 'h', 'e'], [⟨['t', 'h', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], [⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], none⟩]⟩, ⟨['w', 'h', 'i', 'c', 'h'], ['w', 'h', 'i', 'c', 'h'], [⟨['w', 'h', 'i', 'c', 'h'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['h', 'a', 's'], ['h', 'a', 's', '.', 'S', 'G'], [⟨['h', 'a', 's'], ['h', 'a', 's', '.', 'S', 'G'], none⟩]⟩, ⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], [⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "relativePronoun"), ("agreement", "syntactic")] }

def ex_6_21b : Datum :=
  { id := "corbett2000_6_21b"
    source := ⟨"corbett-2000", "ch. 6 (21)"⟩
    language := "stan1293"
    primaryText := "the committee, who have decided"
    glossedWords := [⟨['t', 'h', 'e'], ['t', 'h', 'e'], [⟨['t', 'h', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], [⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], none⟩]⟩, ⟨['w', 'h', 'o'], ['w', 'h', 'o'], [⟨['w', 'h', 'o'], ['w', 'h', 'o'], none⟩]⟩, ⟨['h', 'a', 'v', 'e'], ['h', 'a', 'v', 'e', '.', 'P', 'L'], [⟨['h', 'a', 'v', 'e'], ['h', 'a', 'v', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], [⟨['d', 'e', 'c', 'i', 'd', 'e', 'd'], ['d', 'e', 'c', 'i', 'd', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "relativePronoun"), ("agreement", "semantic")] }

def ex_6_22a : Datum :=
  { id := "corbett2000_6_22a"
    source := ⟨"corbett-2000", "ch. 6 (22)"⟩
    language := "stan1293"
    primaryText := "The committee ... It ..."
    glossedWords := [⟨['T', 'h', 'e'], ['t', 'h', 'e'], [⟨['T', 'h', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], [⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], none⟩]⟩, ⟨['I', 't'], ['i', 't'], [⟨['I', 't'], ['i', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "personalPronoun"), ("agreement", "syntactic")] }

def ex_6_22b : Datum :=
  { id := "corbett2000_6_22b"
    source := ⟨"corbett-2000", "ch. 6 (22)"⟩
    language := "stan1293"
    primaryText := "The committee ... They ..."
    glossedWords := [⟨['T', 'h', 'e'], ['t', 'h', 'e'], [⟨['T', 'h', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], [⟨['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], ['c', 'o', 'm', 'm', 'i', 't', 't', 'e', 'e'], none⟩]⟩, ⟨['T', 'h', 'e', 'y'], ['t', 'h', 'e', 'y'], [⟨['T', 'h', 'e', 'y'], ['t', 'h', 'e', 'y'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "personalPronoun"), ("agreement", "semantic")] }

def ex_6_23 : Datum :=
  { id := "corbett2000_6_23"
    source := ⟨"corbett-2000", "ch. 6 (23)"⟩
    language := "samo1305"
    primaryText := "Ua momoe uma le aiga."
    glossedWords := [⟨['U', 'a'], ['P', 'E', 'R', 'F', 'V'], [⟨['U', 'a'], ['P', 'E', 'R', 'F', 'V'], none⟩]⟩, ⟨['m', 'o', 'm', 'o', 'e'], ['s', 'l', 'e', 'e', 'p', '.', 'P', 'L'], [⟨['m', 'o', 'm', 'o', 'e'], ['s', 'l', 'e', 'e', 'p', '.', 'P', 'L'], none⟩]⟩, ⟨['u', 'm', 'a'], ['a', 'l', 'l'], [⟨['u', 'm', 'a'], ['a', 'l', 'l'], none⟩]⟩, ⟨['l', 'e'], ['A', 'R', 'T', '.', 'S', 'G'], [⟨['l', 'e'], ['A', 'R', 'T', '.', 'S', 'G'], none⟩]⟩, ⟨['a', 'i', 'g', 'a'], ['f', 'a', 'm', 'i', 'l', 'y'], [⟨['a', 'i', 'g', 'a'], ['f', 'a', 'm', 'i', 'l', 'y'], none⟩]⟩]
    judgment := .acceptable }

def ex_6_24 : Datum :=
  { id := "corbett2000_6_24"
    source := ⟨"corbett-2000", "ch. 6 (24)"⟩
    language := "samo1305"
    primaryText := "'A tēte'i le 'au-pua'a ..."
    glossedWords := [⟨['\'', 'A'], ['b', 'u', 't'], [⟨['\'', 'A'], ['b', 'u', 't'], none⟩]⟩, ⟨['t', 'ē', 't', 'e', '\'', 'i'], ['s', 'u', 'd', 'd', 'e', 'n', 'l', 'y', '.', 'a', 'w', 'a', 'k', 'e', '.', 'P', 'L'], [⟨['t', 'ē', 't', 'e', '\'', 'i'], ['s', 'u', 'd', 'd', 'e', 'n', 'l', 'y', '.', 'a', 'w', 'a', 'k', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['l', 'e'], ['A', 'R', 'T', '.', 'S', 'G'], [⟨['l', 'e'], ['A', 'R', 'T', '.', 'S', 'G'], none⟩]⟩, ⟨['\'', 'a', 'u', '-', 'p', 'u', 'a', '\'', 'a'], ['C', 'O', 'L', 'L', '-', 'p', 'i', 'g'], [⟨['\'', 'a', 'u'], ['C', 'O', 'L', 'L'], none⟩, ⟨['p', 'u', 'a', '\'', 'a'], ['p', 'i', 'g'], some '-'⟩]⟩]
    judgment := .acceptable }

def ex_6_25 : Datum :=
  { id := "corbett2000_6_25"
    source := ⟨"corbett-2000", "ch. 6 (25)"⟩
    language := "russ1263"
    primaryText := "Góša pr'ijéxal'i!"
    glossedWords := [⟨['G', 'ó', 'š', 'a'], ['G', 'o', 's', 'h', 'a'], [⟨['G', 'ó', 'š', 'a'], ['G', 'o', 's', 'h', 'a'], none⟩]⟩, ⟨['p', 'r', '\'', 'i', 'j', 'é', 'x', 'a', 'l', '\'', 'i'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'P', 'A', 'S', 'T', '.', 'P', 'L'], [⟨['p', 'r', '\'', 'i', 'j', 'é', 'x', 'a', 'l', '\'', 'i'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'P', 'A', 'S', 'T', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable }

def ex_6_26 : Datum :=
  { id := "corbett2000_6_26"
    source := ⟨"corbett-2000", "ch. 6 (26)"⟩
    language := "russ1263"
    primaryText := "moj brat tam tóža žýl'i"
    glossedWords := [⟨['m', 'o', 'j'], ['m', 'y', '.', 'S', 'G'], [⟨['m', 'o', 'j'], ['m', 'y', '.', 'S', 'G'], none⟩]⟩, ⟨['b', 'r', 'a', 't'], ['b', 'r', 'o', 't', 'h', 'e', 'r', '.', 'S', 'G'], [⟨['b', 'r', 'a', 't'], ['b', 'r', 'o', 't', 'h', 'e', 'r', '.', 'S', 'G'], none⟩]⟩, ⟨['t', 'a', 'm'], ['t', 'h', 'e', 'r', 'e'], [⟨['t', 'a', 'm'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['t', 'ó', 'ž', 'a'], ['a', 'l', 's', 'o'], [⟨['t', 'ó', 'ž', 'a'], ['a', 'l', 's', 'o'], none⟩]⟩, ⟨['ž', 'ý', 'l', '\'', 'i'], ['l', 'i', 'v', 'e', 'd', '.', 'P', 'L'], [⟨['ž', 'ý', 'l', '\'', 'i'], ['l', 'i', 'v', 'e', 'd', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable }

def ex_6_28 : Datum :=
  { id := "corbett2000_6_28"
    source := ⟨"corbett-2000", "ch. 6 (28)"⟩
    language := "mace1250"
    primaryText := "Vie ste stanal-e nervozen"
    glossedWords := [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], none⟩]⟩, ⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], [⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['s', 't', 'a', 'n', 'a', 'l', '-', 'e'], ['b', 'e', 'c', 'o', 'm', 'e', '-', 'P', 'L'], [⟨['s', 't', 'a', 'n', 'a', 'l'], ['b', 'e', 'c', 'o', 'm', 'e'], none⟩, ⟨['e'], ['P', 'L'], some '-'⟩]⟩, ⟨['n', 'e', 'r', 'v', 'o', 'z', 'e', 'n'], ['n', 'e', 'r', 'v', 'o', 'u', 's', '.', 'S', 'G'], [⟨['n', 'e', 'r', 'v', 'o', 'z', 'e', 'n'], ['n', 'e', 'r', 'v', 'o', 'u', 's', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "adjective"), ("agreement", "singular")] }

def ex_6_28v : Datum :=
  { id := "corbett2000_6_28v"
    source := ⟨"corbett-2000", "ch. 6 (28)"⟩
    language := "mace1250"
    primaryText := "Vie ste stanal-e nervozen"
    glossedWords := [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], none⟩]⟩, ⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], [⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['s', 't', 'a', 'n', 'a', 'l', '-', 'e'], ['b', 'e', 'c', 'o', 'm', 'e', '-', 'P', 'L'], [⟨['s', 't', 'a', 'n', 'a', 'l'], ['b', 'e', 'c', 'o', 'm', 'e'], none⟩, ⟨['e'], ['P', 'L'], some '-'⟩]⟩, ⟨['n', 'e', 'r', 'v', 'o', 'z', 'e', 'n'], ['n', 'e', 'r', 'v', 'o', 'u', 's', '.', 'S', 'G'], [⟨['n', 'e', 'r', 'v', 'o', 'z', 'e', 'n'], ['n', 'e', 'r', 'v', 'o', 'u', 's', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "participle"), ("agreement", "plural")] }

def ex_6_29 : Datum :=
  { id := "corbett2000_6_29"
    source := ⟨"corbett-2000", "ch. 6 (29)"⟩
    language := "mace1250"
    primaryText := "Vie ste mnogu dobar"
    glossedWords := [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], none⟩]⟩, ⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], [⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['m', 'n', 'o', 'g', 'u'], ['v', 'e', 'r', 'y'], [⟨['m', 'n', 'o', 'g', 'u'], ['v', 'e', 'r', 'y'], none⟩]⟩, ⟨['d', 'o', 'b', 'a', 'r'], ['k', 'i', 'n', 'd', '.', 'S', 'G'], [⟨['d', 'o', 'b', 'a', 'r'], ['k', 'i', 'n', 'd', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "adjective"), ("agreement", "singular")] }

def ex_6_29v : Datum :=
  { id := "corbett2000_6_29v"
    source := ⟨"corbett-2000", "ch. 6 (29)"⟩
    language := "mace1250"
    primaryText := "Vie ste mnogu dobri"
    glossedWords := [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], none⟩]⟩, ⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], [⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['m', 'n', 'o', 'g', 'u'], ['v', 'e', 'r', 'y'], [⟨['m', 'n', 'o', 'g', 'u'], ['v', 'e', 'r', 'y'], none⟩]⟩, ⟨['d', 'o', 'b', 'r', 'i'], ['k', 'i', 'n', 'd', '.', 'P', 'L'], [⟨['d', 'o', 'b', 'r', 'i'], ['k', 'i', 'n', 'd', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "adjective"), ("agreement", "plural")] }

def ex_6_30 : Datum :=
  { id := "corbett2000_6_30"
    source := ⟨"corbett-2000", "ch. 6 (30)"⟩
    language := "mace1250"
    primaryText := "Vie ste mi prijatel."
    glossedWords := [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], [⟨['V', 'i', 'e'], ['Y', 'o', 'u'], none⟩]⟩, ⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], [⟨['s', 't', 'e'], ['a', 'r', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['m', 'i'], ['1', '.', 'D', 'A', 'T'], [⟨['m', 'i'], ['1', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['p', 'r', 'i', 'j', 'a', 't', 'e', 'l'], ['f', 'r', 'i', 'e', 'n', 'd', '.', 'S', 'G'], [⟨['p', 'r', 'i', 'j', 'a', 't', 'e', 'l'], ['f', 'r', 'i', 'e', 'n', 'd', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "noun"), ("agreement", "singular")] }

def ex_6_31 : Datum :=
  { id := "corbett2000_6_31"
    source := ⟨"corbett-2000", "ch. 6 (31)"⟩
    language := "russ1263"
    primaryText := "Teper' na nej byl sinij kostjum i novaja belaja bluzka"
    glossedWords := [⟨['T', 'e', 'p', 'e', 'r', '\''], ['n', 'o', 'w'], [⟨['T', 'e', 'p', 'e', 'r', '\''], ['n', 'o', 'w'], none⟩]⟩, ⟨['n', 'a'], ['o', 'n'], [⟨['n', 'a'], ['o', 'n'], none⟩]⟩, ⟨['n', 'e', 'j'], ['h', 'e', 'r'], [⟨['n', 'e', 'j'], ['h', 'e', 'r'], none⟩]⟩, ⟨['b', 'y', 'l'], ['w', 'a', 's', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['b', 'y', 'l'], ['w', 'a', 's', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['s', 'i', 'n', 'i', 'j'], ['(', 'd', 'a', 'r', 'k', ')', ' ', 'b', 'l', 'u', 'e'], [⟨['s', 'i', 'n', 'i', 'j'], ['(', 'd', 'a', 'r', 'k', ')', ' ', 'b', 'l', 'u', 'e'], none⟩]⟩, ⟨['k', 'o', 's', 't', 'j', 'u', 'm'], ['d', 'r', 'e', 's', 's', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['k', 'o', 's', 't', 'j', 'u', 'm'], ['d', 'r', 'e', 's', 's', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['i'], ['a', 'n', 'd'], [⟨['i'], ['a', 'n', 'd'], none⟩]⟩, ⟨['n', 'o', 'v', 'a', 'j', 'a'], ['n', 'e', 'w'], [⟨['n', 'o', 'v', 'a', 'j', 'a'], ['n', 'e', 'w'], none⟩]⟩, ⟨['b', 'e', 'l', 'a', 'j', 'a'], ['w', 'h', 'i', 't', 'e'], [⟨['b', 'e', 'l', 'a', 'j', 'a'], ['w', 'h', 'i', 't', 'e'], none⟩]⟩, ⟨['b', 'l', 'u', 'z', 'k', 'a'], ['b', 'l', 'o', 'u', 's', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['b', 'l', 'u', 'z', 'k', 'a'], ['b', 'l', 'o', 'u', 's', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "nearest"), ("conjunct", "kostjum"), ("conjunct", "bluzka"), ("targetForm", "byl")] }

def ex_6_32 : Datum :=
  { id := "corbett2000_6_32"
    source := ⟨"corbett-2000", "ch. 6 (32)"⟩
    language := "kash1274"
    primaryText := "Odraza i strach czierowôł jego postępkama"
    glossedWords := [⟨['O', 'd', 'r', 'a', 'z', 'a'], ['r', 'e', 'v', 'u', 'l', 's', 'i', 'o', 'n', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['O', 'd', 'r', 'a', 'z', 'a'], ['r', 'e', 'v', 'u', 'l', 's', 'i', 'o', 'n', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['i'], ['a', 'n', 'd'], [⟨['i'], ['a', 'n', 'd'], none⟩]⟩, ⟨['s', 't', 'r', 'a', 'c', 'h'], ['f', 'e', 'a', 'r', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['s', 't', 'r', 'a', 'c', 'h'], ['f', 'e', 'a', 'r', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['c', 'z', 'i', 'e', 'r', 'o', 'w', 'ô', 'ł'], ['d', 'i', 'r', 'e', 'c', 't', 'e', 'd', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['c', 'z', 'i', 'e', 'r', 'o', 'w', 'ô', 'ł'], ['d', 'i', 'r', 'e', 'c', 't', 'e', 'd', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['j', 'e', 'g', 'o'], ['h', 'i', 's'], [⟨['j', 'e', 'g', 'o'], ['h', 'i', 's'], none⟩]⟩, ⟨['p', 'o', 's', 't', 'ę', 'p', 'k', 'a', 'm', 'a'], ['a', 'c', 't', 'i', 'o', 'n', 's'], [⟨['p', 'o', 's', 't', 'ę', 'p', 'k', 'a', 'm', 'a'], ['a', 'c', 't', 'i', 'o', 'n', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "nearest"), ("conjunct", "Odraza"), ("conjunct", "strach"), ("targetForm", "czierowôł")] }

def ex_6_33 : Datum :=
  { id := "corbett2000_6_33"
    source := ⟨"corbett-2000", "ch. 6 (33)"⟩
    language := "slov1268"
    primaryText := "knjige in peresa so se podražil-e"
    glossedWords := [⟨['k', 'n', 'j', 'i', 'g', 'e'], ['b', 'o', 'o', 'k', '.', 'P', 'L', '.', 'F', 'E', 'M'], [⟨['k', 'n', 'j', 'i', 'g', 'e'], ['b', 'o', 'o', 'k', '.', 'P', 'L', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['i', 'n'], ['a', 'n', 'd'], [⟨['i', 'n'], ['a', 'n', 'd'], none⟩]⟩, ⟨['p', 'e', 'r', 'e', 's', 'a'], ['p', 'e', 'n', '.', 'P', 'L', '.', 'N', 'E', 'U', 'T'], [⟨['p', 'e', 'r', 'e', 's', 'a'], ['p', 'e', 'n', '.', 'P', 'L', '.', 'N', 'E', 'U', 'T'], none⟩]⟩, ⟨['s', 'o'], ['A', 'U', 'X', '.', 'P', 'L'], [⟨['s', 'o'], ['A', 'U', 'X', '.', 'P', 'L'], none⟩]⟩, ⟨['s', 'e'], ['R', 'E', 'F', 'L'], [⟨['s', 'e'], ['R', 'E', 'F', 'L'], none⟩]⟩, ⟨['p', 'o', 'd', 'r', 'a', 'ž', 'i', 'l', '-', 'e'], ['g', 'o', 't', '.', 'd', 'e', 'a', 'r', '-', 'P', 'L', '.', 'F', 'E', 'M'], [⟨['p', 'o', 'd', 'r', 'a', 'ž', 'i', 'l'], ['g', 'o', 't', '.', 'd', 'e', 'a', 'r'], none⟩, ⟨['e'], ['P', 'L', '.', 'F', 'E', 'M'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "first"), ("conjunct", "knjige"), ("conjunct", "peresa"), ("targetForm", "podražil-e")] }

def ex_6_34 : Datum :=
  { id := "corbett2000_6_34"
    source := ⟨"corbett-2000", "ch. 6 (34)"⟩
    language := "slov1268"
    primaryText := "Tonček in Marina sta prizadevn-a"
    glossedWords := [⟨['T', 'o', 'n', 'č', 'e', 'k'], ['T', 'o', 'n', 'č', 'e', 'k', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['T', 'o', 'n', 'č', 'e', 'k'], ['T', 'o', 'n', 'č', 'e', 'k', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['i', 'n'], ['a', 'n', 'd'], [⟨['i', 'n'], ['a', 'n', 'd'], none⟩]⟩, ⟨['M', 'a', 'r', 'i', 'n', 'a'], ['M', 'a', 'r', 'i', 'n', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['M', 'a', 'r', 'i', 'n', 'a'], ['M', 'a', 'r', 'i', 'n', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['s', 't', 'a'], ['b', 'e', '.', 'D', 'U'], [⟨['s', 't', 'a'], ['b', 'e', '.', 'D', 'U'], none⟩]⟩, ⟨['p', 'r', 'i', 'z', 'a', 'd', 'e', 'v', 'n', '-', 'a'], ['a', 's', 's', 'i', 'd', 'u', 'o', 'u', 's', '-', 'D', 'U', '.', 'M', 'A', 'S', 'C'], [⟨['p', 'r', 'i', 'z', 'a', 'd', 'e', 'v', 'n'], ['a', 's', 's', 'i', 'd', 'u', 'o', 'u', 's'], none⟩, ⟨['a'], ['D', 'U', '.', 'M', 'A', 'S', 'C'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "all"), ("conjunct", "Tonček"), ("conjunct", "Marina"), ("targetForm", "prizadevn-a")] }

def ex_6_35 : Datum :=
  { id := "corbett2000_6_35"
    source := ⟨"corbett-2000", "ch. 6 (35)"⟩
    language := "slov1268"
    primaryText := "Milka in njeno tele sta bil-a zunaj"
    glossedWords := [⟨['M', 'i', 'l', 'k', 'a'], ['M', 'i', 'l', 'k', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['M', 'i', 'l', 'k', 'a'], ['M', 'i', 'l', 'k', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['i', 'n'], ['a', 'n', 'd'], [⟨['i', 'n'], ['a', 'n', 'd'], none⟩]⟩, ⟨['n', 'j', 'e', 'n', 'o'], ['h', 'e', 'r'], [⟨['n', 'j', 'e', 'n', 'o'], ['h', 'e', 'r'], none⟩]⟩, ⟨['t', 'e', 'l', 'e'], ['c', 'a', 'l', 'f', '.', 'S', 'G', '.', 'N', 'E', 'U', 'T'], [⟨['t', 'e', 'l', 'e'], ['c', 'a', 'l', 'f', '.', 'S', 'G', '.', 'N', 'E', 'U', 'T'], none⟩]⟩, ⟨['s', 't', 'a'], ['A', 'U', 'X', '.', 'D', 'U'], [⟨['s', 't', 'a'], ['A', 'U', 'X', '.', 'D', 'U'], none⟩]⟩, ⟨['b', 'i', 'l', '-', 'a'], ['b', 'e', 'e', 'n', '-', 'D', 'U', '.', 'M', 'A', 'S', 'C'], [⟨['b', 'i', 'l'], ['b', 'e', 'e', 'n'], none⟩, ⟨['a'], ['D', 'U', '.', 'M', 'A', 'S', 'C'], some '-'⟩]⟩, ⟨['z', 'u', 'n', 'a', 'j'], ['o', 'u', 't', 's', 'i', 'd', 'e'], [⟨['z', 'u', 'n', 'a', 'j'], ['o', 'u', 't', 's', 'i', 'd', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "all"), ("conjunct", "Milka"), ("conjunct", "tele"), ("targetForm", "bil-a")] }

def ex_6_36 : Datum :=
  { id := "corbett2000_6_36"
    source := ⟨"corbett-2000", "ch. 6 (36)"⟩
    language := "slov1268"
    primaryText := "dve teleti in eno žrebe so bil-i zunaj"
    glossedWords := [⟨['d', 'v', 'e'], ['t', 'w', 'o'], [⟨['d', 'v', 'e'], ['t', 'w', 'o'], none⟩]⟩, ⟨['t', 'e', 'l', 'e', 't', 'i'], ['c', 'a', 'l', 'f', '.', 'D', 'U', '.', 'N', 'E', 'U', 'T'], [⟨['t', 'e', 'l', 'e', 't', 'i'], ['c', 'a', 'l', 'f', '.', 'D', 'U', '.', 'N', 'E', 'U', 'T'], none⟩]⟩, ⟨['i', 'n'], ['a', 'n', 'd'], [⟨['i', 'n'], ['a', 'n', 'd'], none⟩]⟩, ⟨['e', 'n', 'o'], ['o', 'n', 'e'], [⟨['e', 'n', 'o'], ['o', 'n', 'e'], none⟩]⟩, ⟨['ž', 'r', 'e', 'b', 'e'], ['f', 'o', 'a', 'l', '.', 'S', 'G', '.', 'N', 'E', 'U', 'T'], [⟨['ž', 'r', 'e', 'b', 'e'], ['f', 'o', 'a', 'l', '.', 'S', 'G', '.', 'N', 'E', 'U', 'T'], none⟩]⟩, ⟨['s', 'o'], ['A', 'U', 'X', '.', 'P', 'L'], [⟨['s', 'o'], ['A', 'U', 'X', '.', 'P', 'L'], none⟩]⟩, ⟨['b', 'i', 'l', '-', 'i'], ['b', 'e', 'e', 'n', '-', 'P', 'L', '.', 'M', 'A', 'S', 'C'], [⟨['b', 'i', 'l'], ['b', 'e', 'e', 'n'], none⟩, ⟨['i'], ['P', 'L', '.', 'M', 'A', 'S', 'C'], some '-'⟩]⟩, ⟨['z', 'u', 'n', 'a', 'j'], ['o', 'u', 't', 's', 'i', 'd', 'e'], [⟨['z', 'u', 'n', 'a', 'j'], ['o', 'u', 't', 's', 'i', 'd', 'e'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "all"), ("conjunct", "teleti"), ("conjunct", "žrebe"), ("targetForm", "bil-i")] }

def ex_6_37 : Datum :=
  { id := "corbett2000_6_37"
    source := ⟨"corbett-2000", "ch. 6 (37)"⟩
    language := "slov1268"
    primaryText := "Marina, Marta in Marjanca so prizadevn-e"
    glossedWords := [⟨['M', 'a', 'r', 'i', 'n', 'a'], ['M', 'a', 'r', 'i', 'n', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['M', 'a', 'r', 'i', 'n', 'a'], ['M', 'a', 'r', 'i', 'n', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['M', 'a', 'r', 't', 'a'], ['M', 'a', 'r', 't', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['M', 'a', 'r', 't', 'a'], ['M', 'a', 'r', 't', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['i', 'n'], ['a', 'n', 'd'], [⟨['i', 'n'], ['a', 'n', 'd'], none⟩]⟩, ⟨['M', 'a', 'r', 'j', 'a', 'n', 'c', 'a'], ['M', 'a', 'r', 'j', 'a', 'n', 'c', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['M', 'a', 'r', 'j', 'a', 'n', 'c', 'a'], ['M', 'a', 'r', 'j', 'a', 'n', 'c', 'a', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['s', 'o'], ['b', 'e', '.', 'P', 'L'], [⟨['s', 'o'], ['b', 'e', '.', 'P', 'L'], none⟩]⟩, ⟨['p', 'r', 'i', 'z', 'a', 'd', 'e', 'v', 'n', '-', 'e'], ['a', 's', 's', 'i', 'd', 'u', 'o', 'u', 's', '-', 'P', 'L', '.', 'F', 'E', 'M'], [⟨['p', 'r', 'i', 'z', 'a', 'd', 'e', 'v', 'n'], ['a', 's', 's', 'i', 'd', 'u', 'o', 'u', 's'], none⟩, ⟨['e'], ['P', 'L', '.', 'F', 'E', 'M'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "all"), ("conjunct", "Marina"), ("conjunct", "Marta"), ("conjunct", "Marjanca"), ("targetForm", "prizadevn-e")] }

def ex_6_38 : Datum :=
  { id := "corbett2000_6_38"
    source := ⟨"corbett-2000", "ch. 6 (38)"⟩
    language := "russ1263"
    primaryText := "Marija zadumalas' ob ostavlenn-yx muž-e i dočer-i: kak oni tam, čto s nimi?"
    glossedWords := [⟨['M', 'a', 'r', 'i', 'j', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'j', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['z', 'a', 'd', 'u', 'm', 'a', 'l', 'a', 's', '\''], ['t', 'h', 'o', 'u', 'g', 'h', 't'], [⟨['z', 'a', 'd', 'u', 'm', 'a', 'l', 'a', 's', '\''], ['t', 'h', 'o', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['o', 'b'], ['a', 'b', 'o', 'u', 't'], [⟨['o', 'b'], ['a', 'b', 'o', 'u', 't'], none⟩]⟩, ⟨['o', 's', 't', 'a', 'v', 'l', 'e', 'n', 'n', '-', 'y', 'x'], ['l', 'e', 'f', 't', '.', 'b', 'e', 'h', 'i', 'n', 'd', '-', 'P', 'L', '.', 'L', 'O', 'C'], [⟨['o', 's', 't', 'a', 'v', 'l', 'e', 'n', 'n'], ['l', 'e', 'f', 't', '.', 'b', 'e', 'h', 'i', 'n', 'd'], none⟩, ⟨['y', 'x'], ['P', 'L', '.', 'L', 'O', 'C'], some '-'⟩]⟩, ⟨['m', 'u', 'ž', '-', 'e'], ['h', 'u', 's', 'b', 'a', 'n', 'd', '-', 'S', 'G', '.', 'L', 'O', 'C'], [⟨['m', 'u', 'ž'], ['h', 'u', 's', 'b', 'a', 'n', 'd'], none⟩, ⟨['e'], ['S', 'G', '.', 'L', 'O', 'C'], some '-'⟩]⟩, ⟨['i'], ['a', 'n', 'd'], [⟨['i'], ['a', 'n', 'd'], none⟩]⟩, ⟨['d', 'o', 'č', 'e', 'r', '-', 'i'], ['d', 'a', 'u', 'g', 'h', 't', 'e', 'r', '-', 'S', 'G', '.', 'L', 'O', 'C'], [⟨['d', 'o', 'č', 'e', 'r'], ['d', 'a', 'u', 'g', 'h', 't', 'e', 'r'], none⟩, ⟨['i'], ['S', 'G', '.', 'L', 'O', 'C'], some '-'⟩]⟩, ⟨['k', 'a', 'k'], ['h', 'o', 'w'], [⟨['k', 'a', 'k'], ['h', 'o', 'w'], none⟩]⟩, ⟨['o', 'n', 'i'], ['t', 'h', 'e', 'y'], [⟨['o', 'n', 'i'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['t', 'a', 'm'], ['t', 'h', 'e', 'r', 'e'], [⟨['t', 'a', 'm'], ['t', 'h', 'e', 'r', 'e'], none⟩]⟩, ⟨['č', 't', 'o'], ['w', 'h', 'a', 't'], [⟨['č', 't', 'o'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['s'], ['w', 'i', 't', 'h'], [⟨['s'], ['w', 'i', 't', 'h'], none⟩]⟩, ⟨['n', 'i', 'm', 'i'], ['t', 'h', 'e', 'm'], [⟨['n', 'i', 'm', 'i'], ['t', 'h', 'e', 'm'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "attributive"), ("conjunctAgreement", "all"), ("conjunct", "muž-e"), ("conjunct", "dočer-i"), ("targetForm", "ostavlenn-yx")] }

def ex_6_39 : Datum :=
  { id := "corbett2000_6_39"
    source := ⟨"corbett-2000", "ch. 6 (39)"⟩
    language := "russ1263"
    primaryText := "Èt-a vzyskatel'nost', samokritičnost' tože raspolagal-i k nemu."
    glossedWords := [⟨['È', 't', '-', 'a'], ['T', 'h', 'i', 's', '-', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['È', 't'], ['T', 'h', 'i', 's'], none⟩, ⟨['a'], ['S', 'G', '.', 'F', 'E', 'M'], some '-'⟩]⟩, ⟨['v', 'z', 'y', 's', 'k', 'a', 't', 'e', 'l', '\'', 'n', 'o', 's', 't', '\''], ['e', 'x', 'a', 'c', 't', 'i', 'n', 'g', 'n', 'e', 's', 's'], [⟨['v', 'z', 'y', 's', 'k', 'a', 't', 'e', 'l', '\'', 'n', 'o', 's', 't', '\''], ['e', 'x', 'a', 'c', 't', 'i', 'n', 'g', 'n', 'e', 's', 's'], none⟩]⟩, ⟨['s', 'a', 'm', 'o', 'k', 'r', 'i', 't', 'i', 'č', 'n', 'o', 's', 't', '\''], ['s', 'e', 'l', 'f', '-', 'c', 'r', 'i', 't', 'i', 'c', 'a', 'l', 'n', 'e', 's', 's'], []⟩, ⟨['t', 'o', 'ž', 'e'], ['a', 'l', 's', 'o'], [⟨['t', 'o', 'ž', 'e'], ['a', 'l', 's', 'o'], none⟩]⟩, ⟨['r', 'a', 's', 'p', 'o', 'l', 'a', 'g', 'a', 'l', '-', 'i'], ['d', 'i', 's', 'p', 'o', 's', 'e', 'd', '-', 'P', 'L'], [⟨['r', 'a', 's', 'p', 'o', 'l', 'a', 'g', 'a', 'l'], ['d', 'i', 's', 'p', 'o', 's', 'e', 'd'], none⟩, ⟨['i'], ['P', 'L'], some '-'⟩]⟩, ⟨['k'], ['t', 'o'], [⟨['k'], ['t', 'o'], none⟩]⟩, ⟨['n', 'e', 'm', 'u'], ['h', 'i', 'm'], [⟨['n', 'e', 'm', 'u'], ['h', 'i', 'm'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("target", "attributive"), ("conjunctAgreement", "nearest"), ("conjunct", "vzyskatel'nost'"), ("conjunct", "samokritičnost'"), ("targetForm", "Èt-a")] }

def ex_6_40a : Datum :=
  { id := "corbett2000_6_40a"
    source := ⟨"corbett-2000", "ch. 6 (40)"⟩
    language := "hung1274"
    primaryText := "John és Jill megérkezt-ek."
    glossedWords := [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩]⟩, ⟨['é', 's'], ['a', 'n', 'd'], [⟨['é', 's'], ['a', 'n', 'd'], none⟩]⟩, ⟨['J', 'i', 'l', 'l'], ['J', 'i', 'l', 'l'], [⟨['J', 'i', 'l', 'l'], ['J', 'i', 'l', 'l'], none⟩]⟩, ⟨['m', 'e', 'g', 'é', 'r', 'k', 'e', 'z', 't', '-', 'e', 'k'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '-', 'P', 'L'], [⟨['m', 'e', 'g', 'é', 'r', 'k', 'e', 'z', 't'], ['a', 'r', 'r', 'i', 'v', 'e', 'd'], none⟩, ⟨['e', 'k'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("animate", "yes"), ("agreement", "plural")] }

def ex_6_40b : Datum :=
  { id := "corbett2000_6_40b"
    source := ⟨"corbett-2000", "ch. 6 (40)"⟩
    language := "hung1274"
    primaryText := "John és Jill megérkezett."
    glossedWords := [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], [⟨['J', 'o', 'h', 'n'], ['J', 'o', 'h', 'n'], none⟩]⟩, ⟨['é', 's'], ['a', 'n', 'd'], [⟨['é', 's'], ['a', 'n', 'd'], none⟩]⟩, ⟨['J', 'i', 'l', 'l'], ['J', 'i', 'l', 'l'], [⟨['J', 'i', 'l', 'l'], ['J', 'i', 'l', 'l'], none⟩]⟩, ⟨['m', 'e', 'g', 'é', 'r', 'k', 'e', 'z', 'e', 't', 't'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'S', 'G'], [⟨['m', 'e', 'g', 'é', 'r', 'k', 'e', 'z', 'e', 't', 't'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("animate", "yes"), ("agreement", "singular")] }

def ex_6_41a : Datum :=
  { id := "corbett2000_6_41a"
    source := ⟨"corbett-2000", "ch. 6 (41)"⟩
    language := "hung1274"
    primaryText := "A könyv és a kommentár megérkezett."
    glossedWords := [⟨['A'], ['A', 'R', 'T'], [⟨['A'], ['A', 'R', 'T'], none⟩]⟩, ⟨['k', 'ö', 'n', 'y', 'v'], ['b', 'o', 'o', 'k'], [⟨['k', 'ö', 'n', 'y', 'v'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['é', 's'], ['a', 'n', 'd'], [⟨['é', 's'], ['a', 'n', 'd'], none⟩]⟩, ⟨['a'], ['A', 'R', 'T'], [⟨['a'], ['A', 'R', 'T'], none⟩]⟩, ⟨['k', 'o', 'm', 'm', 'e', 'n', 't', 'á', 'r'], ['c', 'o', 'm', 'm', 'e', 'n', 't', 'a', 'r', 'y'], [⟨['k', 'o', 'm', 'm', 'e', 'n', 't', 'á', 'r'], ['c', 'o', 'm', 'm', 'e', 'n', 't', 'a', 'r', 'y'], none⟩]⟩, ⟨['m', 'e', 'g', 'é', 'r', 'k', 'e', 'z', 'e', 't', 't'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'S', 'G'], [⟨['m', 'e', 'g', 'é', 'r', 'k', 'e', 'z', 'e', 't', 't'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("animate", "no"), ("agreement", "singular")] }

def ex_6_41b : Datum :=
  { id := "corbett2000_6_41b"
    source := ⟨"corbett-2000", "ch. 6 (41)"⟩
    language := "hung1274"
    primaryText := "A könyv és a kommentár megérkezt-ek."
    glossedWords := [⟨['A'], ['A', 'R', 'T'], [⟨['A'], ['A', 'R', 'T'], none⟩]⟩, ⟨['k', 'ö', 'n', 'y', 'v'], ['b', 'o', 'o', 'k'], [⟨['k', 'ö', 'n', 'y', 'v'], ['b', 'o', 'o', 'k'], none⟩]⟩, ⟨['é', 's'], ['a', 'n', 'd'], [⟨['é', 's'], ['a', 'n', 'd'], none⟩]⟩, ⟨['a'], ['A', 'R', 'T'], [⟨['a'], ['A', 'R', 'T'], none⟩]⟩, ⟨['k', 'o', 'm', 'm', 'e', 'n', 't', 'á', 'r'], ['c', 'o', 'm', 'm', 'e', 'n', 't', 'a', 'r', 'y'], [⟨['k', 'o', 'm', 'm', 'e', 'n', 't', 'á', 'r'], ['c', 'o', 'm', 'm', 'e', 'n', 't', 'a', 'r', 'y'], none⟩]⟩, ⟨['m', 'e', 'g', 'é', 'r', 'k', 'e', 'z', 't', '-', 'e', 'k'], ['a', 'r', 'r', 'i', 'v', 'e', 'd', '-', 'P', 'L'], [⟨['m', 'e', 'g', 'é', 'r', 'k', 'e', 'z', 't'], ['a', 'r', 'r', 'i', 'v', 'e', 'd'], none⟩, ⟨['e', 'k'], ['P', 'L'], some '-'⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("animate", "no"), ("agreement", "plural")] }

def ex_6_42a : Datum :=
  { id := "corbett2000_6_42a"
    source := ⟨"corbett-2000", "ch. 6 (42)"⟩
    language := "moro1292"
    primaryText := "Mša ʕumar w ʕali"
    glossedWords := [⟨['M', 'š', 'a'], ['l', 'e', 'f', 't', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['M', 'š', 'a'], ['l', 'e', 'f', 't', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['ʕ', 'u', 'm', 'a', 'r'], ['O', 'm', 'a', 'r'], [⟨['ʕ', 'u', 'm', 'a', 'r'], ['O', 'm', 'a', 'r'], none⟩]⟩, ⟨['w'], ['a', 'n', 'd'], [⟨['w'], ['a', 'n', 'd'], none⟩]⟩, ⟨['ʕ', 'a', 'l', 'i'], ['A', 'l', 'i'], [⟨['ʕ', 'a', 'l', 'i'], ['A', 'l', 'i'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "nearest"), ("conjunct", "ʕumar"), ("conjunct", "ʕali"), ("targetForm", "Mša")] }

def ex_6_43a : Datum :=
  { id := "corbett2000_6_43a"
    source := ⟨"corbett-2000", "ch. 6 (43)"⟩
    language := "moro1292"
    primaryText := "ʕumar w ʕali mšaw"
    glossedWords := [⟨['ʕ', 'u', 'm', 'a', 'r'], ['O', 'm', 'a', 'r'], [⟨['ʕ', 'u', 'm', 'a', 'r'], ['O', 'm', 'a', 'r'], none⟩]⟩, ⟨['w'], ['a', 'n', 'd'], [⟨['w'], ['a', 'n', 'd'], none⟩]⟩, ⟨['ʕ', 'a', 'l', 'i'], ['A', 'l', 'i'], [⟨['ʕ', 'a', 'l', 'i'], ['A', 'l', 'i'], none⟩]⟩, ⟨['m', 'š', 'a', 'w'], ['l', 'e', 'f', 't', '.', 'P', 'L'], [⟨['m', 'š', 'a', 'w'], ['l', 'e', 'f', 't', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "all"), ("conjunct", "ʕumar"), ("conjunct", "ʕali"), ("targetForm", "mšaw")] }

def ex_6_43b : Datum :=
  { id := "corbett2000_6_43b"
    source := ⟨"corbett-2000", "ch. 6 (43)"⟩
    language := "moro1292"
    primaryText := "ʕumar w ʕali mša"
    glossedWords := [⟨['ʕ', 'u', 'm', 'a', 'r'], ['O', 'm', 'a', 'r'], [⟨['ʕ', 'u', 'm', 'a', 'r'], ['O', 'm', 'a', 'r'], none⟩]⟩, ⟨['w'], ['a', 'n', 'd'], [⟨['w'], ['a', 'n', 'd'], none⟩]⟩, ⟨['ʕ', 'a', 'l', 'i'], ['A', 'l', 'i'], [⟨['ʕ', 'a', 'l', 'i'], ['A', 'l', 'i'], none⟩]⟩, ⟨['m', 'š', 'a'], ['l', 'e', 'f', 't', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['m', 'š', 'a'], ['l', 'e', 'f', 't', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("conjunctAgreement", "nearest"), ("conjunct", "ʕumar"), ("conjunct", "ʕali"), ("targetForm", "mša")] }

def ex_6_44a : Datum :=
  { id := "corbett2000_6_44a"
    source := ⟨"corbett-2000", "ch. 6 (44)"⟩
    language := "moro1292"
    primaryText := "l-kas w z-zlafa thərrəsu"
    glossedWords := [⟨['l', '-', 'k', 'a', 's'], ['D', 'E', 'F', '-', 'g', 'l', 'a', 's', 's', '.', 'M', 'A', 'S', 'C'], [⟨['l'], ['D', 'E', 'F'], none⟩, ⟨['k', 'a', 's'], ['g', 'l', 'a', 's', 's', '.', 'M', 'A', 'S', 'C'], some '-'⟩]⟩, ⟨['w'], ['a', 'n', 'd'], [⟨['w'], ['a', 'n', 'd'], none⟩]⟩, ⟨['z', '-', 'z', 'l', 'a', 'f', 'a'], ['D', 'E', 'F', '-', 'b', 'o', 'w', 'l', '.', 'F', 'E', 'M'], [⟨['z'], ['D', 'E', 'F'], none⟩, ⟨['z', 'l', 'a', 'f', 'a'], ['b', 'o', 'w', 'l', '.', 'F', 'E', 'M'], some '-'⟩]⟩, ⟨['t', 'h', 'ə', 'r', 'r', 'ə', 's', 'u'], ['b', 'r', 'o', 'k', 'e', '.', 'P', 'L'], [⟨['t', 'h', 'ə', 'r', 'r', 'ə', 's', 'u'], ['b', 'r', 'o', 'k', 'e', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("conjunctAgreement", "all"), ("conjunct", "l-kas"), ("conjunct", "z-zlafa"), ("targetForm", "thərrəsu")] }

def ex_6_44b : Datum :=
  { id := "corbett2000_6_44b"
    source := ⟨"corbett-2000", "ch. 6 (44)"⟩
    language := "moro1292"
    primaryText := "l-kas w z-zlafa thərrsat"
    glossedWords := [⟨['l', '-', 'k', 'a', 's'], ['D', 'E', 'F', '-', 'g', 'l', 'a', 's', 's', '.', 'M', 'A', 'S', 'C'], [⟨['l'], ['D', 'E', 'F'], none⟩, ⟨['k', 'a', 's'], ['g', 'l', 'a', 's', 's', '.', 'M', 'A', 'S', 'C'], some '-'⟩]⟩, ⟨['w'], ['a', 'n', 'd'], [⟨['w'], ['a', 'n', 'd'], none⟩]⟩, ⟨['z', '-', 'z', 'l', 'a', 'f', 'a'], ['D', 'E', 'F', '-', 'b', 'o', 'w', 'l', '.', 'F', 'E', 'M'], [⟨['z'], ['D', 'E', 'F'], none⟩, ⟨['z', 'l', 'a', 'f', 'a'], ['b', 'o', 'w', 'l', '.', 'F', 'E', 'M'], some '-'⟩]⟩, ⟨['t', 'h', 'ə', 'r', 'r', 's', 'a', 't'], ['b', 'r', 'o', 'k', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['t', 'h', 'ə', 'r', 'r', 's', 'a', 't'], ['b', 'r', 'o', 'k', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("conjunctAgreement", "nearest"), ("conjunct", "l-kas"), ("conjunct", "z-zlafa"), ("targetForm", "thərrsat")] }

def ex_6_45 : Datum :=
  { id := "corbett2000_6_45"
    source := ⟨"corbett-2000", "ch. 6 (45)"⟩
    language := "afar1241"
    primaryText := "kàa-kee tèt temeete/yemeeten"
    glossedWords := [⟨['k', 'à', 'a', '-', 'k', 'e', 'e'], ['h', 'e', '-', 'a', 'n', 'd'], [⟨['k', 'à', 'a'], ['h', 'e'], none⟩, ⟨['k', 'e', 'e'], ['a', 'n', 'd'], some '-'⟩]⟩, ⟨['t', 'è', 't'], ['s', 'h', 'e'], [⟨['t', 'è', 't'], ['s', 'h', 'e'], none⟩]⟩, ⟨['t', 'e', 'm', 'e', 'e', 't', 'e', '/', 'y', 'e', 'm', 'e', 'e', 't', 'e', 'n'], ['c', 'a', 'm', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M', '/', 'c', 'a', 'm', 'e', '.', 'P', 'L'], [⟨['t', 'e', 'm', 'e', 'e', 't', 'e', '/', 'y', 'e', 'm', 'e', 'e', 't', 'e', 'n'], ['c', 'a', 'm', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M', '/', 'c', 'a', 'm', 'e', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable }

def ex_6_46 : Datum :=
  { id := "corbett2000_6_46"
    source := ⟨"corbett-2000", "ch. 6 (46)"⟩
    language := "afar1241"
    primaryText := "tèt-kee kàa temeete/yemeeten"
    glossedWords := [⟨['t', 'è', 't', '-', 'k', 'e', 'e'], ['s', 'h', 'e', '-', 'a', 'n', 'd'], [⟨['t', 'è', 't'], ['s', 'h', 'e'], none⟩, ⟨['k', 'e', 'e'], ['a', 'n', 'd'], some '-'⟩]⟩, ⟨['k', 'à', 'a'], ['h', 'e'], [⟨['k', 'à', 'a'], ['h', 'e'], none⟩]⟩, ⟨['t', 'e', 'm', 'e', 'e', 't', 'e', '/', 'y', 'e', 'm', 'e', 'e', 't', 'e', 'n'], ['c', 'a', 'm', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M', '/', 'c', 'a', 'm', 'e', '.', 'P', 'L'], [⟨['t', 'e', 'm', 'e', 'e', 't', 'e', '/', 'y', 'e', 'm', 'e', 'e', 't', 'e', 'n'], ['c', 'a', 'm', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M', '/', 'c', 'a', 'm', 'e', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable }

def ex_6_49 : Datum :=
  { id := "corbett2000_6_49"
    source := ⟨"corbett-2000", "ch. 6 (49)"⟩
    language := "afar1241"
    primaryText := "woò baacoytaa-kee kày barra temeete/yemeeten"
    glossedWords := [⟨['w', 'o', 'ò'], ['t', 'h', 'a', 't'], [⟨['w', 'o', 'ò'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['b', 'a', 'a', 'c', 'o', 'y', 't', 'a', 'a', '-', 'k', 'e', 'e'], ['p', 'o', 'o', 'r', '.', 'm', 'a', 'n', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C', '-', 'a', 'n', 'd'], [⟨['b', 'a', 'a', 'c', 'o', 'y', 't', 'a', 'a'], ['p', 'o', 'o', 'r', '.', 'm', 'a', 'n', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩, ⟨['k', 'e', 'e'], ['a', 'n', 'd'], some '-'⟩]⟩, ⟨['k', 'à', 'y'], ['h', 'i', 's'], [⟨['k', 'à', 'y'], ['h', 'i', 's'], none⟩]⟩, ⟨['b', 'a', 'r', 'r', 'a'], ['w', 'i', 'f', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['b', 'a', 'r', 'r', 'a'], ['w', 'i', 'f', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['t', 'e', 'm', 'e', 'e', 't', 'e', '/', 'y', 'e', 'm', 'e', 'e', 't', 'e', 'n'], ['c', 'a', 'm', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M', '/', 'c', 'a', 'm', 'e', '.', 'P', 'L'], [⟨['t', 'e', 'm', 'e', 'e', 't', 'e', '/', 'y', 'e', 'm', 'e', 'e', 't', 'e', 'n'], ['c', 'a', 'm', 'e', '.', 'S', 'G', '.', 'F', 'E', 'M', '/', 'c', 'a', 'm', 'e', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("animacy", "human")] }

def ex_6_50 : Datum :=
  { id := "corbett2000_6_50"
    source := ⟨"corbett-2000", "ch. 6 (50)"⟩
    language := "afar1241"
    primaryText := "wàkrii-kee yangùla kudde/?kuden"
    glossedWords := [⟨['w', 'à', 'k', 'r', 'i', 'i', '-', 'k', 'e', 'e'], ['j', 'a', 'c', 'k', 'a', 'l', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C', '-', 'a', 'n', 'd'], [⟨['w', 'à', 'k', 'r', 'i', 'i'], ['j', 'a', 'c', 'k', 'a', 'l', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩, ⟨['k', 'e', 'e'], ['a', 'n', 'd'], some '-'⟩]⟩, ⟨['y', 'a', 'n', 'g', 'ù', 'l', 'a'], ['h', 'y', 'e', 'n', 'a', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['y', 'a', 'n', 'g', 'ù', 'l', 'a'], ['h', 'y', 'e', 'n', 'a', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['k', 'u', 'd', 'd', 'e', '/', '?', 'k', 'u', 'd', 'e', 'n'], ['r', 'a', 'n', '.', 'a', 'w', 'a', 'y', '.', 'S', 'G', '.', 'F', 'E', 'M', '/', 'r', 'a', 'n', '.', 'a', 'w', 'a', 'y', '.', 'P', 'L'], [⟨['k', 'u', 'd', 'd', 'e', '/', 'k', 'u', 'd', 'e', 'n'], ['r', 'a', 'n', '.', 'a', 'w', 'a', 'y', '.', 'S', 'G', '.', 'F', 'E', 'M', '/', 'r', 'a', 'n', '.', 'a', 'w', 'a', 'y', '.', 'P', 'L'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("animacy", "animal")] }

def ex_6_51 : Datum :=
  { id := "corbett2000_6_51"
    source := ⟨"corbett-2000", "ch. 6 (51)"⟩
    language := "afar1241"
    primaryText := "daroò-kee cadò tummurruqe"
    glossedWords := [⟨['d', 'a', 'r', 'o', 'ò', '-', 'k', 'e', 'e'], ['g', 'r', 'a', 'i', 'n', '.', 'S', 'G', '.', 'F', 'E', 'M', '-', 'a', 'n', 'd'], [⟨['d', 'a', 'r', 'o', 'ò'], ['g', 'r', 'a', 'i', 'n', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩, ⟨['k', 'e', 'e'], ['a', 'n', 'd'], some '-'⟩]⟩, ⟨['c', 'a', 'd', 'ò'], ['m', 'e', 'a', 't', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['c', 'a', 'd', 'ò'], ['m', 'e', 'a', 't', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩, ⟨['t', 'u', 'm', 'm', 'u', 'r', 'r', 'u', 'q', 'e'], ['h', 'a', 'v', 'e', '.', 'f', 'i', 'n', 'i', 's', 'h', 'e', 'd', '.', 'S', 'G', '.', 'F', 'E', 'M'], [⟨['t', 'u', 'm', 'm', 'u', 'r', 'r', 'u', 'q', 'e'], ['h', 'a', 'v', 'e', '.', 'f', 'i', 'n', 'i', 's', 'h', 'e', 'd', '.', 'S', 'G', '.', 'F', 'E', 'M'], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("daroò-kee cadò yummurruqen", .ungrammatical)]
    paperFeatures := [("animacy", "inanimate")] }

def ex_6_52 : Datum :=
  { id := "corbett2000_6_52"
    source := ⟨"corbett-2000", "ch. 6 (52)"⟩
    language := "bela1254"
    primaryText := "dzed z unukam laviŭ rybu"
    glossedWords := [⟨['d', 'z', 'e', 'd'], ['g', 'r', 'a', 'n', 'd', 'f', 'a', 't', 'h', 'e', 'r'], [⟨['d', 'z', 'e', 'd'], ['g', 'r', 'a', 'n', 'd', 'f', 'a', 't', 'h', 'e', 'r'], none⟩]⟩, ⟨['z'], ['w', 'i', 't', 'h'], [⟨['z'], ['w', 'i', 't', 'h'], none⟩]⟩, ⟨['u', 'n', 'u', 'k', 'a', 'm'], ['g', 'r', 'a', 'n', 'd', 's', 'o', 'n', '.', 'S', 'G', '.', 'I', 'N', 'S', 'T'], [⟨['u', 'n', 'u', 'k', 'a', 'm'], ['g', 'r', 'a', 'n', 'd', 's', 'o', 'n', '.', 'S', 'G', '.', 'I', 'N', 'S', 'T'], none⟩]⟩, ⟨['l', 'a', 'v', 'i', 'ŭ'], ['c', 'a', 't', 'c', 'h', '.', 'P', 'A', 'S', 'T', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], [⟨['l', 'a', 'v', 'i', 'ŭ'], ['c', 'a', 't', 'c', 'h', '.', 'P', 'A', 'S', 'T', '.', 'S', 'G', '.', 'M', 'A', 'S', 'C'], none⟩]⟩, ⟨['r', 'y', 'b', 'u'], ['f', 'i', 's', 'h'], [⟨['r', 'y', 'b', 'u'], ['f', 'i', 's', 'h'], none⟩]⟩]
    judgment := .acceptable }

def ex_6_53 : Datum :=
  { id := "corbett2000_6_53"
    source := ⟨"corbett-2000", "ch. 6 (53)"⟩
    language := "bela1254"
    primaryText := "brat z sjastroju pajšl-i u tèatr"
    glossedWords := [⟨['b', 'r', 'a', 't'], ['b', 'r', 'o', 't', 'h', 'e', 'r'], [⟨['b', 'r', 'a', 't'], ['b', 'r', 'o', 't', 'h', 'e', 'r'], none⟩]⟩, ⟨['z'], ['w', 'i', 't', 'h'], [⟨['z'], ['w', 'i', 't', 'h'], none⟩]⟩, ⟨['s', 'j', 'a', 's', 't', 'r', 'o', 'j', 'u'], ['s', 'i', 's', 't', 'e', 'r', '.', 'S', 'G', '.', 'I', 'N', 'S', 'T'], [⟨['s', 'j', 'a', 's', 't', 'r', 'o', 'j', 'u'], ['s', 'i', 's', 't', 'e', 'r', '.', 'S', 'G', '.', 'I', 'N', 'S', 'T'], none⟩]⟩, ⟨['p', 'a', 'j', 'š', 'l', '-', 'i'], ['g', 'o', '.', 'P', 'A', 'S', 'T', '.', 'P', 'L'], []⟩, ⟨['u'], ['t', 'o'], [⟨['u'], ['t', 'o'], none⟩]⟩, ⟨['t', 'è', 'a', 't', 'r'], ['t', 'h', 'e', 'a', 't', 'r', 'e'], [⟨['t', 'è', 'a', 't', 'r'], ['t', 'h', 'e', 'a', 't', 'r', 'e'], none⟩]⟩]
    judgment := .acceptable }

def all : List Datum := [ex_2_1, ex_2_2, ex_2_3, ex_2_4, ex_2_8, ex_2_9, ex_2_10, ex_2_13, ex_2_14, ex_2_15, ex_2_16, ex_2_32, ex_2_33, ex_2_34, ex_2_35, ex_2_23, ex_3_2, ex_3_3, ex_3_4, ex_3_5, ex_3_6, ex_3_7, ex_3_8, ex_3_9, ex_3_10, ex_3_11, ex_3_12, ex_3_13, ex_3_14, ex_3_15, ex_3_17, ex_3_18, ex_3_19, ex_3_20, ex_3_21, ex_3_22, ex_3_23, ex_3_24, ex_3_25, ex_3_26, ex_3_27, ex_3_28, ex_4_1, ex_4_2, ex_4_3, ex_4_4, ex_4_5, ex_4_6, ex_4_12, ex_4_13, ex_4_14, ex_4_15, ex_4_27, ex_4_28, ex_4_29, ex_4_30, ex_5_21, ex_5_22, ex_5_23, ex_5_40, ex_5_41, ex_5_42, ex_5_43, ex_5_44, ex_5_45, ex_5_46, ex_5_47, ex_5_48, ex_5_49, ex_6_1, ex_6_2, ex_6_4, ex_6_5, ex_6_6, ex_6_7, ex_6_8, ex_6_9, ex_6_10, ex_6_11, ex_6_12, ex_6_14, ex_6_15, ex_6_16, ex_6_17, ex_6_19a, ex_6_19b, ex_6_20a, ex_6_20b, ex_6_21a, ex_6_21b, ex_6_22a, ex_6_22b, ex_6_23, ex_6_24, ex_6_25, ex_6_26, ex_6_28, ex_6_28v, ex_6_29, ex_6_29v, ex_6_30, ex_6_31, ex_6_32, ex_6_33, ex_6_34, ex_6_35, ex_6_36, ex_6_37, ex_6_38, ex_6_39, ex_6_40a, ex_6_40b, ex_6_41a, ex_6_41b, ex_6_42a, ex_6_43a, ex_6_43b, ex_6_44a, ex_6_44b, ex_6_45, ex_6_46, ex_6_49, ex_6_50, ex_6_51, ex_6_52, ex_6_53]

end Corbett2000.Examples
