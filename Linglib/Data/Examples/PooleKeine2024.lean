module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `PooleKeine2024` — typed example data

Auto-generated from `Linglib/Data/Examples/PooleKeine2024.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace PooleKeine2024.Examples`.
-/

@[expose] public section

namespace PooleKeine2024.Examples

def ex_21 : Datum :=
  { id := "poolekeine2024_21"
    source := ⟨"poole-keine-2024", "(21)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "kitnii tasviirẽ Sita-ne Sangita-se kahaa ki vo dikhaanaa caahtii hai?"
    glossedWords := [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], none⟩]⟩, ⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], [⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], none⟩]⟩, ⟨['S', 'i', 't', 'a', '-', 'n', 'e'], ['S', 'i', 't', 'a', '-', 'E', 'R', 'G'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['S', 'a', 'n', 'g', 'i', 't', 'a', '-', 's', 'e'], ['S', 'a', 'n', 'g', 'i', 't', 'a', '-', 'I', 'N', 'S', 'T', 'R'], [⟨['S', 'a', 'n', 'g', 'i', 't', 'a'], ['S', 'a', 'n', 'g', 'i', 't', 'a'], none⟩, ⟨['s', 'e'], ['I', 'N', 'S', 'T', 'R'], some '-'⟩]⟩, ⟨['k', 'a', 'h', 'a', 'a'], ['t', 'o', 'l', 'd'], [⟨['k', 'a', 'h', 'a', 'a'], ['t', 'o', 'l', 'd'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['v', 'o'], ['s', 'h', 'e'], [⟨['v', 'o'], ['s', 'h', 'e'], none⟩]⟩, ⟨['d', 'i', 'k', 'h', 'a', 'a', 'n', 'a', 'a'], ['s', 'h', 'o', 'w', '.', 'I', 'N', 'F'], [⟨['d', 'i', 'k', 'h', 'a', 'a', 'n', 'a', 'a'], ['s', 'h', 'o', 'w', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['c', 'a', 'a', 'h', 't', 'i', 'i'], ['w', 'a', 'n', 't', 's'], [⟨['c', 'a', 'a', 'h', 't', 'i', 'i'], ['w', 'a', 'n', 't', 's'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩]
    context := "Sita wants to show pictures from her trip as a slide show. She tells Sangita that she picked 100 pictures, and they go over 52 of them individually before Sita has to leave. Possible answers: 52 (many over tell), 100 (tell over many)."
    judgment := .acceptable
    readings := [("surface scope", .nearlyUngrammatical), ("reconstructed scope", .acceptable)]
    paperFeatures := [("order", "no Condition C")] }

def ex_22 : Datum :=
  { id := "poolekeine2024_22"
    source := ⟨"poole-keine-2024", "(22)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "kitnii tasviirẽ Sita-ne tay kiyaa hai ki vo dikhaaegii?"
    glossedWords := [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], none⟩]⟩, ⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], [⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], none⟩]⟩, ⟨['S', 'i', 't', 'a', '-', 'n', 'e'], ['S', 'i', 't', 'a', '-', 'E', 'R', 'G'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['t', 'a', 'y'], ['d', 'e', 'c', 'i', 'd', 'e'], [⟨['t', 'a', 'y'], ['d', 'e', 'c', 'i', 'd', 'e'], none⟩]⟩, ⟨['k', 'i', 'y', 'a', 'a'], ['d', 'o'], [⟨['k', 'i', 'y', 'a', 'a'], ['d', 'o'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['v', 'o'], ['s', 'h', 'e'], [⟨['v', 'o'], ['s', 'h', 'e'], none⟩]⟩, ⟨['d', 'i', 'k', 'h', 'a', 'a', 'e', 'g', 'i', 'i'], ['w', 'i', 'l', 'l', '.', 's', 'h', 'o', 'w'], [⟨['d', 'i', 'k', 'h', 'a', 'a', 'e', 'g', 'i', 'i'], ['w', 'i', 'l', 'l', '.', 's', 'h', 'o', 'w'], none⟩]⟩]
    context := "Sita decides to show 100 of her 500 pictures. She has chosen 52 specific pictures, and the remaining 48 will be chosen at random at the party."
    judgment := .acceptable
    readings := [("surface scope", .nearlyUngrammatical), ("reconstructed scope", .acceptable)]
    paperFeatures := [("order", "no Condition C")] }

def ex_26 : Datum :=
  { id := "poolekeine2024_26"
    source := ⟨"poole-keine-2024", "(26)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "kitnii tasviirẽ jo Sita-ko pasand hãĩ us-ne Sangita-se kahaa ki vo dikhaanaa caahtii hai?"
    glossedWords := [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], none⟩]⟩, ⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], [⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], none⟩]⟩, ⟨['j', 'o'], ['R', 'E', 'L'], [⟨['j', 'o'], ['R', 'E', 'L'], none⟩]⟩, ⟨['S', 'i', 't', 'a', '-', 'k', 'o'], ['S', 'i', 't', 'a', '-', 'D', 'A', 'T'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩, ⟨['k', 'o'], ['D', 'A', 'T'], some '-'⟩]⟩, ⟨['p', 'a', 's', 'a', 'n', 'd'], ['l', 'i', 'k', 'e', 's'], [⟨['p', 'a', 's', 'a', 'n', 'd'], ['l', 'i', 'k', 'e', 's'], none⟩]⟩, ⟨['h', 'ã', 'ĩ'], ['A', 'U', 'X'], [⟨['h', 'ã', 'ĩ'], ['A', 'U', 'X'], none⟩]⟩, ⟨['u', 's', '-', 'n', 'e'], ['s', 'h', 'e', '-', 'E', 'R', 'G'], [⟨['u', 's'], ['s', 'h', 'e'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['S', 'a', 'n', 'g', 'i', 't', 'a', '-', 's', 'e'], ['S', 'a', 'n', 'g', 'i', 't', 'a', '-', 'I', 'N', 'S', 'T', 'R'], [⟨['S', 'a', 'n', 'g', 'i', 't', 'a'], ['S', 'a', 'n', 'g', 'i', 't', 'a'], none⟩, ⟨['s', 'e'], ['I', 'N', 'S', 'T', 'R'], some '-'⟩]⟩, ⟨['k', 'a', 'h', 'a', 'a'], ['t', 'o', 'l', 'd'], [⟨['k', 'a', 'h', 'a', 'a'], ['t', 'o', 'l', 'd'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['v', 'o'], ['s', 'h', 'e'], [⟨['v', 'o'], ['s', 'h', 'e'], none⟩]⟩, ⟨['d', 'i', 'k', 'h', 'a', 'a', 'n', 'a', 'a'], ['s', 'h', 'o', 'w', '.', 'I', 'N', 'F'], [⟨['d', 'i', 'k', 'h', 'a', 'a', 'n', 'a', 'a'], ['s', 'h', 'o', 'w', '.', 'I', 'N', 'F'], none⟩]⟩, ⟨['c', 'a', 'a', 'h', 't', 'i', 'i'], ['w', 'a', 'n', 't', 's'], [⟨['c', 'a', 'a', 'h', 't', 'i', 'i'], ['w', 'a', 'n', 't', 's'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩]
    context := "Sita wants to show pictures from her trip as a slide show. She tells Sangita that she picked 100 pictures, and they go over 52 of them individually before Sita has to leave. Possible answers: 52 (many over tell), 100 (tell over many)."
    judgment := .acceptable
    readings := [("surface scope", .nearlyUngrammatical), ("reconstructed scope", .acceptable)]
    paperFeatures := [("order", "Condition C")] }

def ex_27 : Datum :=
  { id := "poolekeine2024_27"
    source := ⟨"poole-keine-2024", "(27)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "kitnii tasviirẽ jo Sita-ne khĩĩcĩĩ hãĩ us-ne tay kiyaa hai ki vo dikhaaegii?"
    glossedWords := [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], none⟩]⟩, ⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], [⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], none⟩]⟩, ⟨['j', 'o'], ['R', 'E', 'L'], [⟨['j', 'o'], ['R', 'E', 'L'], none⟩]⟩, ⟨['S', 'i', 't', 'a', '-', 'n', 'e'], ['S', 'i', 't', 'a', '-', 'E', 'R', 'G'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['k', 'h', 'ĩ', 'ĩ', 'c', 'ĩ', 'ĩ'], ['p', 'u', 'l', 'l', 'e', 'd'], [⟨['k', 'h', 'ĩ', 'ĩ', 'c', 'ĩ', 'ĩ'], ['p', 'u', 'l', 'l', 'e', 'd'], none⟩]⟩, ⟨['h', 'ã', 'ĩ'], ['A', 'U', 'X'], [⟨['h', 'ã', 'ĩ'], ['A', 'U', 'X'], none⟩]⟩, ⟨['u', 's', '-', 'n', 'e'], ['s', 'h', 'e', '-', 'E', 'R', 'G'], [⟨['u', 's'], ['s', 'h', 'e'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['t', 'a', 'y'], ['d', 'e', 'c', 'i', 'd', 'e'], [⟨['t', 'a', 'y'], ['d', 'e', 'c', 'i', 'd', 'e'], none⟩]⟩, ⟨['k', 'i', 'y', 'a', 'a'], ['d', 'o'], [⟨['k', 'i', 'y', 'a', 'a'], ['d', 'o'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['v', 'o'], ['s', 'h', 'e'], [⟨['v', 'o'], ['s', 'h', 'e'], none⟩]⟩, ⟨['d', 'i', 'k', 'h', 'a', 'a', 'e', 'g', 'i', 'i'], ['w', 'i', 'l', 'l', '.', 's', 'h', 'o', 'w'], [⟨['d', 'i', 'k', 'h', 'a', 'a', 'e', 'g', 'i', 'i'], ['w', 'i', 'l', 'l', '.', 's', 'h', 'o', 'w'], none⟩]⟩]
    context := "Sita decides to show 100 of her 500 pictures. She has chosen 52 specific pictures, and the remaining 48 will be chosen at random at the party."
    judgment := .acceptable
    readings := [("surface scope", .nearlyUngrammatical), ("reconstructed scope", .acceptable)]
    paperFeatures := [("order", "Condition C")] }

def ex_28b : Datum :=
  { id := "poolekeine2024_28b"
    source := ⟨"poole-keine-2024", "(28b)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "ek bhuutnii jo us-se pyaar kartii hai Pratap soctaa hai ki Sangita-ne dekhii"
    glossedWords := [⟨['e', 'k'], ['a'], [⟨['e', 'k'], ['a'], none⟩]⟩, ⟨['b', 'h', 'u', 'u', 't', 'n', 'i', 'i'], ['g', 'h', 'o', 's', 't'], [⟨['b', 'h', 'u', 'u', 't', 'n', 'i', 'i'], ['g', 'h', 'o', 's', 't'], none⟩]⟩, ⟨['j', 'o'], ['R', 'E', 'L'], [⟨['j', 'o'], ['R', 'E', 'L'], none⟩]⟩, ⟨['u', 's', '-', 's', 'e'], ['h', 'i', 'm', '-', 'I', 'N', 'S', 'T', 'R'], [⟨['u', 's'], ['h', 'i', 'm'], none⟩, ⟨['s', 'e'], ['I', 'N', 'S', 'T', 'R'], some '-'⟩]⟩, ⟨['p', 'y', 'a', 'a', 'r'], ['l', 'o', 'v', 'e'], [⟨['p', 'y', 'a', 'a', 'r'], ['l', 'o', 'v', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', 't', 'i', 'i'], ['d', 'o'], [⟨['k', 'a', 'r', 't', 'i', 'i'], ['d', 'o'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['P', 'r', 'a', 't', 'a', 'p'], ['P', 'r', 'a', 't', 'a', 'p'], [⟨['P', 'r', 'a', 't', 'a', 'p'], ['P', 'r', 'a', 't', 'a', 'p'], none⟩]⟩, ⟨['s', 'o', 'c', 't', 'a', 'a'], ['t', 'h', 'i', 'n', 'k', 's'], [⟨['s', 'o', 'c', 't', 'a', 'a'], ['t', 'h', 'i', 'n', 'k', 's'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['S', 'a', 'n', 'g', 'i', 't', 'a', '-', 'n', 'e'], ['S', 'a', 'n', 'g', 'i', 't', 'a', '-', 'E', 'R', 'G'], [⟨['S', 'a', 'n', 'g', 'i', 't', 'a'], ['S', 'a', 'n', 'g', 'i', 't', 'a'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['d', 'e', 'k', 'h', 'i', 'i'], ['s', 'a', 'w'], [⟨['d', 'e', 'k', 'h', 'i', 'i'], ['s', 'a', 'w'], none⟩]⟩]
    context := "Pratap wrongly believes that a ghost in his backyard is in love with him. Sangita sees some animal there, and Pratap is convinced that what she saw was the ghost."
    judgment := .acceptable
    readings := [("opaque", .acceptable)]
    paperFeatures := [("order", "no Condition C")] }

def ex_28c : Datum :=
  { id := "poolekeine2024_28c"
    source := ⟨"poole-keine-2024", "(28c)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "ek bhuutnii jo Pratap-se pyaar kartii hai vo soctaa hai ki Sangita-ne dekhii"
    glossedWords := [⟨['e', 'k'], ['a'], [⟨['e', 'k'], ['a'], none⟩]⟩, ⟨['b', 'h', 'u', 'u', 't', 'n', 'i', 'i'], ['g', 'h', 'o', 's', 't'], [⟨['b', 'h', 'u', 'u', 't', 'n', 'i', 'i'], ['g', 'h', 'o', 's', 't'], none⟩]⟩, ⟨['j', 'o'], ['R', 'E', 'L'], [⟨['j', 'o'], ['R', 'E', 'L'], none⟩]⟩, ⟨['P', 'r', 'a', 't', 'a', 'p', '-', 's', 'e'], ['P', 'r', 'a', 't', 'a', 'p', '-', 'I', 'N', 'S', 'T', 'R'], [⟨['P', 'r', 'a', 't', 'a', 'p'], ['P', 'r', 'a', 't', 'a', 'p'], none⟩, ⟨['s', 'e'], ['I', 'N', 'S', 'T', 'R'], some '-'⟩]⟩, ⟨['p', 'y', 'a', 'a', 'r'], ['l', 'o', 'v', 'e'], [⟨['p', 'y', 'a', 'a', 'r'], ['l', 'o', 'v', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', 't', 'i', 'i'], ['d', 'o'], [⟨['k', 'a', 'r', 't', 'i', 'i'], ['d', 'o'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['v', 'o'], ['h', 'e'], [⟨['v', 'o'], ['h', 'e'], none⟩]⟩, ⟨['s', 'o', 'c', 't', 'a', 'a'], ['t', 'h', 'i', 'n', 'k', 's'], [⟨['s', 'o', 'c', 't', 'a', 'a'], ['t', 'h', 'i', 'n', 'k', 's'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['S', 'a', 'n', 'g', 'i', 't', 'a', '-', 'n', 'e'], ['S', 'a', 'n', 'g', 'i', 't', 'a', '-', 'E', 'R', 'G'], [⟨['S', 'a', 'n', 'g', 'i', 't', 'a'], ['S', 'a', 'n', 'g', 'i', 't', 'a'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['d', 'e', 'k', 'h', 'i', 'i'], ['s', 'a', 'w'], [⟨['d', 'e', 'k', 'h', 'i', 'i'], ['s', 'a', 'w'], none⟩]⟩]
    context := "Pratap wrongly believes that a ghost in his backyard is in love with him. Sangita sees some animal there, and Pratap is convinced that what she saw was the ghost."
    judgment := .unacceptable
    readings := [("opaque", .unacceptable), ("transparent", .acceptable)]
    paperFeatures := [("order", "Condition C")] }

def ex_31b : Datum :=
  { id := "poolekeine2024_31b"
    source := ⟨"poole-keine-2024", "(31b)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "aise bhuut-se jo use pyaar kartaa ho Ram caahtaa hai ki Sita mile"
    glossedWords := [⟨['a', 'i', 's', 'e'], ['s', 'u', 'c', 'h'], [⟨['a', 'i', 's', 'e'], ['s', 'u', 'c', 'h'], none⟩]⟩, ⟨['b', 'h', 'u', 'u', 't', '-', 's', 'e'], ['g', 'h', 'o', 's', 't', '-', 'I', 'N', 'S', 'T', 'R'], [⟨['b', 'h', 'u', 'u', 't'], ['g', 'h', 'o', 's', 't'], none⟩, ⟨['s', 'e'], ['I', 'N', 'S', 'T', 'R'], some '-'⟩]⟩, ⟨['j', 'o'], ['R', 'E', 'L'], [⟨['j', 'o'], ['R', 'E', 'L'], none⟩]⟩, ⟨['u', 's', 'e'], ['h', 'i', 'm'], [⟨['u', 's', 'e'], ['h', 'i', 'm'], none⟩]⟩, ⟨['p', 'y', 'a', 'a', 'r'], ['l', 'o', 'v', 'e'], [⟨['p', 'y', 'a', 'a', 'r'], ['l', 'o', 'v', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', 't', 'a', 'a'], ['d', 'o'], [⟨['k', 'a', 'r', 't', 'a', 'a'], ['d', 'o'], none⟩]⟩, ⟨['h', 'o'], ['A', 'U', 'X', '.', 'S', 'B', 'J', 'V'], [⟨['h', 'o'], ['A', 'U', 'X', '.', 'S', 'B', 'J', 'V'], none⟩]⟩, ⟨['R', 'a', 'm'], ['R', 'a', 'm'], [⟨['R', 'a', 'm'], ['R', 'a', 'm'], none⟩]⟩, ⟨['c', 'a', 'a', 'h', 't', 'a', 'a'], ['w', 'a', 'n', 't', 's'], [⟨['c', 'a', 'a', 'h', 't', 'a', 'a'], ['w', 'a', 'n', 't', 's'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩]⟩, ⟨['m', 'i', 'l', 'e'], ['m', 'e', 'e', 't'], [⟨['m', 'i', 'l', 'e'], ['m', 'e', 'e', 't'], none⟩]⟩]
    context := "Ram wrongly believes that there are ghosts in his house, some of which love him and others of which hate him. He invites Sita over, hoping that she would meet one of the ghosts that love him."
    judgment := .acceptable
    readings := [("opaque", .acceptable)]
    paperFeatures := [("order", "no Condition C")] }

def ex_31c : Datum :=
  { id := "poolekeine2024_31c"
    source := ⟨"poole-keine-2024", "(31c)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "aise bhuut-se jo Ram-ko pyaar kartaa ho vo caahtaa hai ki Sita mile"
    glossedWords := [⟨['a', 'i', 's', 'e'], ['s', 'u', 'c', 'h'], [⟨['a', 'i', 's', 'e'], ['s', 'u', 'c', 'h'], none⟩]⟩, ⟨['b', 'h', 'u', 'u', 't', '-', 's', 'e'], ['g', 'h', 'o', 's', 't', '-', 'I', 'N', 'S', 'T', 'R'], [⟨['b', 'h', 'u', 'u', 't'], ['g', 'h', 'o', 's', 't'], none⟩, ⟨['s', 'e'], ['I', 'N', 'S', 'T', 'R'], some '-'⟩]⟩, ⟨['j', 'o'], ['R', 'E', 'L'], [⟨['j', 'o'], ['R', 'E', 'L'], none⟩]⟩, ⟨['R', 'a', 'm', '-', 'k', 'o'], ['R', 'a', 'm', '-', 'A', 'C', 'C'], [⟨['R', 'a', 'm'], ['R', 'a', 'm'], none⟩, ⟨['k', 'o'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['p', 'y', 'a', 'a', 'r'], ['l', 'o', 'v', 'e'], [⟨['p', 'y', 'a', 'a', 'r'], ['l', 'o', 'v', 'e'], none⟩]⟩, ⟨['k', 'a', 'r', 't', 'a', 'a'], ['d', 'o'], [⟨['k', 'a', 'r', 't', 'a', 'a'], ['d', 'o'], none⟩]⟩, ⟨['h', 'o'], ['A', 'U', 'X', '.', 'S', 'B', 'J', 'V'], [⟨['h', 'o'], ['A', 'U', 'X', '.', 'S', 'B', 'J', 'V'], none⟩]⟩, ⟨['v', 'o'], ['h', 'e'], [⟨['v', 'o'], ['h', 'e'], none⟩]⟩, ⟨['c', 'a', 'a', 'h', 't', 'a', 'a'], ['w', 'a', 'n', 't', 's'], [⟨['c', 'a', 'a', 'h', 't', 'a', 'a'], ['w', 'a', 'n', 't', 's'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩]⟩, ⟨['m', 'i', 'l', 'e'], ['m', 'e', 'e', 't'], [⟨['m', 'i', 'l', 'e'], ['m', 'e', 'e', 't'], none⟩]⟩]
    context := "Ram wrongly believes that there are ghosts in his house, some of which love him and others of which hate him. He invites Sita over, hoping that she would meet one of the ghosts that love him."
    judgment := .ungrammatical
    readings := [("opaque", .ungrammatical)]
    paperFeatures := [("order", "Condition C")] }

def ex_32 : Datum :=
  { id := "poolekeine2024_32"
    source := ⟨"poole-keine-2024", "(32)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "kitnii tasviirẽ jo Sita-ne khĩĩcĩĩ us-ne tay kar liyaa hai ki vo dikhaaegii?"
    glossedWords := [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], none⟩]⟩, ⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], [⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], none⟩]⟩, ⟨['j', 'o'], ['R', 'E', 'L'], [⟨['j', 'o'], ['R', 'E', 'L'], none⟩]⟩, ⟨['S', 'i', 't', 'a', '-', 'n', 'e'], ['S', 'i', 't', 'a', '-', 'E', 'R', 'G'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['k', 'h', 'ĩ', 'ĩ', 'c', 'ĩ', 'ĩ'], ['p', 'u', 'l', 'l', 'e', 'd'], [⟨['k', 'h', 'ĩ', 'ĩ', 'c', 'ĩ', 'ĩ'], ['p', 'u', 'l', 'l', 'e', 'd'], none⟩]⟩, ⟨['u', 's', '-', 'n', 'e'], ['s', 'h', 'e', '-', 'E', 'R', 'G'], [⟨['u', 's'], ['s', 'h', 'e'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['t', 'a', 'y'], ['d', 'e', 'c', 'i', 'd', 'e'], [⟨['t', 'a', 'y'], ['d', 'e', 'c', 'i', 'd', 'e'], none⟩]⟩, ⟨['k', 'a', 'r'], ['d', 'o'], [⟨['k', 'a', 'r'], ['d', 'o'], none⟩]⟩, ⟨['l', 'i', 'y', 'a', 'a'], ['t', 'a', 'k', 'e'], [⟨['l', 'i', 'y', 'a', 'a'], ['t', 'a', 'k', 'e'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['v', 'o'], ['s', 'h', 'e'], [⟨['v', 'o'], ['s', 'h', 'e'], none⟩]⟩, ⟨['d', 'i', 'k', 'h', 'a', 'a', 'e', 'g', 'i', 'i'], ['w', 'i', 'l', 'l', '.', 's', 'h', 'o', 'w'], [⟨['d', 'i', 'k', 'h', 'a', 'a', 'e', 'g', 'i', 'i'], ['w', 'i', 'l', 'l', '.', 's', 'h', 'o', 'w'], none⟩]⟩]
    judgment := .acceptable
    readings := [("surface scope, transparent", .ungrammatical), ("reconstructed scope, transparent", .acceptable), ("reconstructed scope, opaque", .ungrammatical)]
    paperFeatures := [("order", "Condition C")] }

def ex_33 : Datum :=
  { id := "poolekeine2024_33"
    source := ⟨"poole-keine-2024", "(33)"⟩
    method := some .elicitation
    language := "hind1269"
    primaryText := "kitnii tasviirẽ jo us-ne khĩĩcĩĩ Sita-ne tay kar liyaa hai ki vo dikhaaegii?"
    glossedWords := [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], [⟨['k', 'i', 't', 'n', 'i', 'i'], ['h', 'o', 'w', '.', 'm', 'a', 'n', 'y'], none⟩]⟩, ⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], [⟨['t', 'a', 's', 'v', 'i', 'i', 'r', 'ẽ'], ['p', 'i', 'c', 't', 'u', 'r', 'e', 's'], none⟩]⟩, ⟨['j', 'o'], ['R', 'E', 'L'], [⟨['j', 'o'], ['R', 'E', 'L'], none⟩]⟩, ⟨['u', 's', '-', 'n', 'e'], ['s', 'h', 'e', '-', 'E', 'R', 'G'], [⟨['u', 's'], ['s', 'h', 'e'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['k', 'h', 'ĩ', 'ĩ', 'c', 'ĩ', 'ĩ'], ['p', 'u', 'l', 'l', 'e', 'd'], [⟨['k', 'h', 'ĩ', 'ĩ', 'c', 'ĩ', 'ĩ'], ['p', 'u', 'l', 'l', 'e', 'd'], none⟩]⟩, ⟨['S', 'i', 't', 'a', '-', 'n', 'e'], ['S', 'i', 't', 'a', '-', 'E', 'R', 'G'], [⟨['S', 'i', 't', 'a'], ['S', 'i', 't', 'a'], none⟩, ⟨['n', 'e'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['t', 'a', 'y'], ['d', 'e', 'c', 'i', 'd', 'e'], [⟨['t', 'a', 'y'], ['d', 'e', 'c', 'i', 'd', 'e'], none⟩]⟩, ⟨['k', 'a', 'r'], ['d', 'o'], [⟨['k', 'a', 'r'], ['d', 'o'], none⟩]⟩, ⟨['l', 'i', 'y', 'a', 'a'], ['t', 'a', 'k', 'e'], [⟨['l', 'i', 'y', 'a', 'a'], ['t', 'a', 'k', 'e'], none⟩]⟩, ⟨['h', 'a', 'i'], ['A', 'U', 'X'], [⟨['h', 'a', 'i'], ['A', 'U', 'X'], none⟩]⟩, ⟨['k', 'i'], ['t', 'h', 'a', 't'], [⟨['k', 'i'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['v', 'o'], ['s', 'h', 'e'], [⟨['v', 'o'], ['s', 'h', 'e'], none⟩]⟩, ⟨['d', 'i', 'k', 'h', 'a', 'a', 'e', 'g', 'i', 'i'], ['w', 'i', 'l', 'l', '.', 's', 'h', 'o', 'w'], [⟨['d', 'i', 'k', 'h', 'a', 'a', 'e', 'g', 'i', 'i'], ['w', 'i', 'l', 'l', '.', 's', 'h', 'o', 'w'], none⟩]⟩]
    judgment := .acceptable
    readings := [("surface scope, transparent", .ungrammatical), ("reconstructed scope, transparent", .acceptable), ("reconstructed scope, opaque", .acceptable)]
    paperFeatures := [("order", "no Condition C")] }

def all : List Datum := [ex_21, ex_22, ex_26, ex_27, ex_28b, ex_28c, ex_31b, ex_31c, ex_32, ex_33]

/-- The order of a name and the pronoun that corefers with it, where the moved phrase has one of them and the clause that it crosses has the other. A sentence with neither in the moved phrase counts with the second order, since Condition C is not at stake in it. -/
inductive Order where
  /-- Condition C: the moved phrase has the name -/
  | nameFirst
  /-- no Condition C: the moved phrase has the pronoun, or neither -/
  | pronounFirst
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `order`. -/
def order (e : Datum) : Option Order :=
  e.parse? "order" [("Condition C", .nameFirst), ("no Condition C", .pronounFirst)]

/-- The paper's sentences with long scrambling across an attitude verb. -/
inductive Example where
  | ex_21
  | ex_22
  | ex_26
  | ex_27
  | ex_28b
  | ex_28c
  | ex_31b
  | ex_31c
  | ex_32
  | ex_33
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_21, .ex_22, .ex_26, .ex_27, .ex_28b, .ex_28c, .ex_31b, .ex_31c, .ex_32, .ex_33]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_21 => _root_.PooleKeine2024.Examples.ex_21
  | .ex_22 => _root_.PooleKeine2024.Examples.ex_22
  | .ex_26 => _root_.PooleKeine2024.Examples.ex_26
  | .ex_27 => _root_.PooleKeine2024.Examples.ex_27
  | .ex_28b => _root_.PooleKeine2024.Examples.ex_28b
  | .ex_28c => _root_.PooleKeine2024.Examples.ex_28c
  | .ex_31b => _root_.PooleKeine2024.Examples.ex_31b
  | .ex_31c => _root_.PooleKeine2024.Examples.ex_31c
  | .ex_32 => _root_.PooleKeine2024.Examples.ex_32
  | .ex_33 => _root_.PooleKeine2024.Examples.ex_33

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.PooleKeine2024.Examples.all := rfl

/-- The value the example records under `order`. -/
def Example.order : Example → Option Order
  | .ex_21 => some .pronounFirst
  | .ex_22 => some .pronounFirst
  | .ex_26 => some .nameFirst
  | .ex_27 => some .nameFirst
  | .ex_28b => some .pronounFirst
  | .ex_28c => some .nameFirst
  | .ex_31b => some .pronounFirst
  | .ex_31c => some .nameFirst
  | .ex_32 => some .nameFirst
  | .ex_33 => some .pronounFirst

theorem Example.order_datum :
    ∀ x : Example, _root_.PooleKeine2024.Examples.order x.datum = x.order := by
  decide +kernel

end PooleKeine2024.Examples
