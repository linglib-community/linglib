module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `AlonsoOvalleMoghiseh2025b` — typed example data

Auto-generated from `Linglib/Data/Examples/AlonsoOvalleMoghiseh2025b.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace AlonsoOvalleMoghiseh2025b.Examples`.
-/

@[expose] public section

namespace AlonsoOvalleMoghiseh2025b.Examples

def ex_1 : Datum :=
  { id := "alonsoovallemoghiseh2025b_1"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(1)"⟩
    language := "stan1293"
    primaryText := "What book did you buy?"
    judgment := .acceptable
    readings := [("singular answer", .acceptable), ("plural answer", .unacceptable)]
    paperFeatures := [("type", "SCI")] }

def ex_2 : Datum :=
  { id := "alonsoovallemoghiseh2025b_2"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(2)"⟩
    language := "stan1293"
    primaryText := "What did you buy?"
    judgment := .acceptable
    readings := [("singular answer", .acceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "BI")] }

def ex_7 : Datum :=
  { id := "alonsoovallemoghiseh2025b_7"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(7)"⟩
    language := "stan1293"
    primaryText := "What books did you buy?"
    judgment := .acceptable
    readings := [("singular answer", .unacceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "PCI")] }

def ex_20 : Datum :=
  { id := "alonsoovallemoghiseh2025b_20"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(20)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz chi xarid?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], [⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .acceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "SBI")] }

def ex_21 : Datum :=
  { id := "alonsoovallemoghiseh2025b_21"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(21)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz chi-a xarid?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['c', 'h', 'i', '-', 'a'], ['w', 'h', 'a', 't', '.', 'P', 'L'], []⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .unacceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "PBI")] }

def ex_16 : Datum :=
  { id := "alonsoovallemoghiseh2025b_16"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(16)"⟩
    language := "stan1288"
    primaryText := "¿A quién viste?"
    glossedWords := [⟨['A'], ['O', 'B', 'J'], [⟨['A'], ['O', 'B', 'J'], none⟩]⟩, ⟨['q', 'u', 'i', 'é', 'n'], ['w', 'h', 'o', '.', 'S', 'G'], [⟨['q', 'u', 'i', 'é', 'n'], ['w', 'h', 'o', '.', 'S', 'G'], none⟩]⟩, ⟨['v', 'i', 's', 't', 'e'], ['s', 'a', 'w'], [⟨['v', 'i', 's', 't', 'e'], ['s', 'a', 'w'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .acceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "SBI")] }

def ex_17 : Datum :=
  { id := "alonsoovallemoghiseh2025b_17"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(17)"⟩
    language := "stan1288"
    primaryText := "¿A quiénes viste?"
    glossedWords := [⟨['A'], ['O', 'B', 'J'], [⟨['A'], ['O', 'B', 'J'], none⟩]⟩, ⟨['q', 'u', 'i', 'é', 'n', 'e', 's'], ['w', 'h', 'o', '.', 'P', 'L'], [⟨['q', 'u', 'i', 'é', 'n', 'e', 's'], ['w', 'h', 'o', '.', 'P', 'L'], none⟩]⟩, ⟨['v', 'i', 's', 't', 'e'], ['s', 'a', 'w'], [⟨['v', 'i', 's', 't', 'e'], ['s', 'a', 'w'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .unacceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "PBI")] }

def ex_22 : Datum :=
  { id := "alonsoovallemoghiseh2025b_22"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(22)"⟩
    language := "stan1288"
    primaryText := "¿A qué estudiante viste?"
    glossedWords := [⟨['A'], ['O', 'B', 'J'], [⟨['A'], ['O', 'B', 'J'], none⟩]⟩, ⟨['q', 'u', 'é'], ['w', 'h', 'a', 't'], [⟨['q', 'u', 'é'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['e', 's', 't', 'u', 'd', 'i', 'a', 'n', 't', 'e'], ['s', 't', 'u', 'd', 'e', 'n', 't'], [⟨['e', 's', 't', 'u', 'd', 'i', 'a', 'n', 't', 'e'], ['s', 't', 'u', 'd', 'e', 'n', 't'], none⟩]⟩, ⟨['v', 'i', 's', 't', 'e'], ['s', 'a', 'w', '.', 'S', 'G'], [⟨['v', 'i', 's', 't', 'e'], ['s', 'a', 'w', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .acceptable), ("plural answer", .unacceptable)]
    paperFeatures := [("type", "SCI")] }

def ex_23 : Datum :=
  { id := "alonsoovallemoghiseh2025b_23"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(23)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz che ketab-i xarid?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'i'], ['b', 'o', 'o', 'k', '.', 'S', 'G', '.', 'I', 'N', 'D', 'E', 'F'], []⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .acceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "SCI")] }

def ex_24 : Datum :=
  { id := "alonsoovallemoghiseh2025b_24"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(24)"⟩
    language := "stan1288"
    primaryText := "¿A qué estudiantes viste?"
    glossedWords := [⟨['A'], ['O', 'B', 'J'], [⟨['A'], ['O', 'B', 'J'], none⟩]⟩, ⟨['q', 'u', 'é'], ['w', 'h', 'a', 't'], [⟨['q', 'u', 'é'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['e', 's', 't', 'u', 'd', 'i', 'a', 'n', 't', 'e', 's'], ['s', 't', 'u', 'd', 'e', 'n', 't', '.', 'P', 'L'], [⟨['e', 's', 't', 'u', 'd', 'i', 'a', 'n', 't', 'e', 's'], ['s', 't', 'u', 'd', 'e', 'n', 't', '.', 'P', 'L'], none⟩]⟩, ⟨['v', 'i', 's', 't', 'e'], ['s', 'a', 'w', '.', 'S', 'G'], [⟨['v', 'i', 's', 't', 'e'], ['s', 'a', 'w', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .unacceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "PCI")] }

def ex_25 : Datum :=
  { id := "alonsoovallemoghiseh2025b_25"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(25)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz che ketab-a-i xarid?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'a', '-', 'i'], ['b', 'o', 'o', 'k', '.', 'P', 'L', '.', 'I', 'N', 'D', 'E', 'F'], []⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .unacceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "PCI")] }

def ex_26 : Datum :=
  { id := "alonsoovallemoghiseh2025b_26"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(26)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz chi ro xarid?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], [⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .acceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "SBI")] }

def ex_27 : Datum :=
  { id := "alonsoovallemoghiseh2025b_27"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(27)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz che ketab-i ro xarid?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'i'], ['b', 'o', 'o', 'k', '.', 'S', 'G', '.', 'I', 'N', 'D', 'E', 'F'], []⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .acceptable), ("plural answer", .unacceptable)]
    paperFeatures := [("type", "SCI")] }

def ex_28 : Datum :=
  { id := "alonsoovallemoghiseh2025b_28"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(28)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz che ketab-a-i ro xarid?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'a', '-', 'i'], ['b', 'o', 'o', 'k', '.', 'P', 'L', '.', 'I', 'N', 'D', 'E', 'F'], []⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .unacceptable), ("plural answer", .acceptable)]
    paperFeatures := [("type", "PCI")] }

def ex_30 : Datum :=
  { id := "alonsoovallemoghiseh2025b_30"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(30)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya bayad chi bexar-e?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], [⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    judgment := .acceptable
    readings := [("free choice answer", .acceptable)]
    paperFeatures := [("type", "SBI")] }

def ex_31 : Datum :=
  { id := "alonsoovallemoghiseh2025b_31"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(31)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya bayad che ketab-i bexar-e?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'i'], ['b', 'o', 'o', 'k', '.', 'S', 'G', '.', 'I', 'N', 'D', 'E', 'F'], []⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    judgment := .acceptable
    readings := [("free choice answer", .acceptable)]
    paperFeatures := [("type", "SCI")] }

def ex_47 : Datum :=
  { id := "alonsoovallemoghiseh2025b_47"
    source := ⟨"karimi-2003", "p. 92"⟩
    method := some .description
    language := "west2369"
    primaryText := "Kimea aghlab ye sher az Hafez ro bara ma mixun-e."
    glossedWords := [⟨['K', 'i', 'm', 'e', 'a'], ['K', 'i', 'm', 'e', 'a'], [⟨['K', 'i', 'm', 'e', 'a'], ['K', 'i', 'm', 'e', 'a'], none⟩]⟩, ⟨['a', 'g', 'h', 'l', 'a', 'b'], ['o', 'f', 't', 'e', 'n'], [⟨['a', 'g', 'h', 'l', 'a', 'b'], ['o', 'f', 't', 'e', 'n'], none⟩]⟩, ⟨['y', 'e'], ['a'], [⟨['y', 'e'], ['a'], none⟩]⟩, ⟨['s', 'h', 'e', 'r'], ['p', 'o', 'e', 'm'], [⟨['s', 'h', 'e', 'r'], ['p', 'o', 'e', 'm'], none⟩]⟩, ⟨['a', 'z'], ['b', 'y'], [⟨['a', 'z'], ['b', 'y'], none⟩]⟩, ⟨['H', 'a', 'f', 'e', 'z'], ['H', 'a', 'f', 'e', 'z'], [⟨['H', 'a', 'f', 'e', 'z'], ['H', 'a', 'f', 'e', 'z'], none⟩]⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['b', 'a', 'r', 'a'], ['f', 'o', 'r'], [⟨['b', 'a', 'r', 'a'], ['f', 'o', 'r'], none⟩]⟩, ⟨['m', 'a'], ['u', 's'], [⟨['m', 'a'], ['u', 's'], none⟩]⟩, ⟨['m', 'i', 'x', 'u', 'n', '-', 'e'], ['r', 'e', 'a', 'd', '.', '3', 'S', 'G'], []⟩]
    judgment := .acceptable
    paperFeatures := [("inference", "specificity")] }

def ex_56 : Datum :=
  { id := "alonsoovallemoghiseh2025b_56"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(56)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya chi (ro) baham ghati kard?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], [⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['(', 'r', 'o', ')'], ['(', 'A', 'C', 'C', ')'], [⟨['r', 'o'], ['(', 'A', 'C', 'C', ')'], none⟩]⟩, ⟨['b', 'a', 'h', 'a', 'm'], ['t', 'o', 'g', 'e', 't', 'h', 'e', 'r'], [⟨['b', 'a', 'h', 'a', 'm'], ['t', 'o', 'g', 'e', 't', 'h', 'e', 'r'], none⟩]⟩, ⟨['g', 'h', 'a', 't', 'i'], ['m', 'i', 'x'], [⟨['g', 'h', 'a', 't', 'i'], ['m', 'i', 'x'], none⟩]⟩, ⟨['k', 'a', 'r', 'd'], ['d', 'i', 'd'], [⟨['k', 'a', 'r', 'd'], ['d', 'i', 'd'], none⟩]⟩]
    judgment := .acceptable
    readings := [("collective answer", .acceptable)]
    paperFeatures := [("type", "SBI")] }

def ex_57 : Datum :=
  { id := "alonsoovallemoghiseh2025b_57"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(57)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya che rang-i (ro) baham ghati kard?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['r', 'a', 'n', 'g', '-', 'i'], ['c', 'o', 'l', 'o', 'r', '-', 'I', 'N', 'D'], [⟨['r', 'a', 'n', 'g'], ['c', 'o', 'l', 'o', 'r'], none⟩, ⟨['i'], ['I', 'N', 'D'], some '-'⟩]⟩, ⟨['(', 'r', 'o', ')'], ['(', 'A', 'C', 'C', ')'], [⟨['r', 'o'], ['(', 'A', 'C', 'C', ')'], none⟩]⟩, ⟨['b', 'a', 'h', 'a', 'm'], ['t', 'o', 'g', 'e', 't', 'h', 'e', 'r'], [⟨['b', 'a', 'h', 'a', 'm'], ['t', 'o', 'g', 'e', 't', 'h', 'e', 'r'], none⟩]⟩, ⟨['g', 'h', 'a', 't', 'i'], ['m', 'i', 'x'], [⟨['g', 'h', 'a', 't', 'i'], ['m', 'i', 'x'], none⟩]⟩, ⟨['k', 'a', 'r', 'd'], ['d', 'i', 'd'], [⟨['k', 'a', 'r', 'd'], ['d', 'i', 'd'], none⟩]⟩]
    judgment := .unacceptable
    paperFeatures := [("type", "SCI")] }

def ex_60 : Datum :=
  { id := "alonsoovallemoghiseh2025b_60"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(60)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya fahmid Forood bayad chi bexar-e."
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], [⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], none⟩]⟩, ⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], [⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    context := "Forood must buy one of two things / books. He is not required to buy either but permitted to do so. Roya found out that this is the case."
    judgment := .acceptable
    verdict := some true
    paperFeatures := [("type", "SBI")] }

def ex_61 : Datum :=
  { id := "alonsoovallemoghiseh2025b_61"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(61)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya fahmid Forood bayad che ketab-i bexar-e."
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], [⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], none⟩]⟩, ⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'i'], ['b', 'o', 'o', 'k', '.', 'S', 'G', '.', 'I', 'N', 'D', 'E', 'F'], []⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    context := "Forood must buy one of two things / books. He is not required to buy either but permitted to do so. Roya found out that this is the case."
    judgment := .acceptable
    verdict := some true
    paperFeatures := [("type", "SCI")] }

def ex_62 : Datum :=
  { id := "alonsoovallemoghiseh2025b_62"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(62)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya fahmid Forood bayad chi ro bexar-e."
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], [⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], none⟩]⟩, ⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], [⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    context := "Forood must buy one of two things / books. He is not required to buy either but permitted to do so. Roya found out that this is the case."
    judgment := .acceptable
    verdict := some false
    paperFeatures := [("type", "SBI")] }

def ex_63 : Datum :=
  { id := "alonsoovallemoghiseh2025b_63"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(63)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya fahmid Forood bayad che ketab-i ro bexar-e."
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], [⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], none⟩]⟩, ⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'i'], ['b', 'o', 'o', 'k', '.', 'S', 'G', '.', 'I', 'N', 'D', 'E', 'F'], []⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    context := "Forood must buy one of two things / books. He is not required to buy either but permitted to do so. Roya found out that this is the case."
    judgment := .acceptable
    verdict := some false
    paperFeatures := [("type", "SCI")] }

def ex_64 : Datum :=
  { id := "alonsoovallemoghiseh2025b_64"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(64)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Forood bayad chi ro bexar-e?"
    glossedWords := [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], [⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    judgment := .acceptable
    readings := [("free choice answer", .acceptable)]
    paperFeatures := [("type", "SBI")] }

def ex_65 : Datum :=
  { id := "alonsoovallemoghiseh2025b_65"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(65)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Forood bayad che ketab-i ro bexar-e?"
    glossedWords := [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'i'], ['b', 'o', 'o', 'k', '.', 'S', 'G', '.', 'I', 'N', 'D', 'E', 'F'], []⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    judgment := .acceptable
    readings := [("free choice answer", .acceptable)]
    paperFeatures := [("type", "SCI")] }

def ex_66 : Datum :=
  { id := "alonsoovallemoghiseh2025b_66"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(66)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz chi (ro) xarid."
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], [⟨['c', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['(', 'r', 'o', ')'], ['(', 'A', 'C', 'C', ')'], [⟨['r', 'o'], ['(', 'A', 'C', 'C', ')'], none⟩]⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("Maybe this thing", .acceptable), ("Maybe this thing and that thing", .acceptable)]
    paperFeatures := [("type", "SBI"), ("use", "epistemic indefinite")] }

def ex_67 : Datum :=
  { id := "alonsoovallemoghiseh2025b_67"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(67)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz che ketab-i (ro) xarid."
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], [⟨['c', 'h', 'e'], ['w', 'h', 'a', 't'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'i'], ['b', 'o', 'o', 'k', '.', 'S', 'G', '.', 'I', 'N', 'D', 'E', 'F'], []⟩, ⟨['(', 'r', 'o', ')'], ['(', 'A', 'C', 'C', ')'], [⟨['r', 'o'], ['(', 'A', 'C', 'C', ')'], none⟩]⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("Maybe this book", .acceptable), ("Maybe this book and that book", .unacceptable)]
    paperFeatures := [("type", "SCI"), ("use", "epistemic indefinite")] }

def ex_69 : Datum :=
  { id := "alonsoovallemoghiseh2025b_69"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(69)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Forood faramoosh kard-e kodoom ketab ro xarid-e."
    glossedWords := [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], none⟩]⟩, ⟨['f', 'a', 'r', 'a', 'm', 'o', 'o', 's', 'h'], ['f', 'o', 'r', 'g', 'e', 't'], [⟨['f', 'a', 'r', 'a', 'm', 'o', 'o', 's', 'h'], ['f', 'o', 'r', 'g', 'e', 't'], none⟩]⟩, ⟨['k', 'a', 'r', 'd', '-', 'e'], ['d', 'i', 'd', '.', '3', 'S', 'G'], []⟩, ⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], [⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b'], ['b', 'o', 'o', 'k', '.', 'S', 'G'], [⟨['k', 'e', 't', 'a', 'b'], ['b', 'o', 'o', 'k', '.', 'S', 'G'], none⟩]⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['x', 'a', 'r', 'i', 'd', '-', 'e'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], []⟩]
    context := "Forood looks confused. Ava sees him and asks Roya what is going on. Roya replies:"
    judgment := .acceptable
    verdict := some false
    paperFeatures := [("type", "which CI"), ("property", "D-linked")] }

def ex_70a : Datum :=
  { id := "alonsoovallemoghiseh2025b_70a"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(70a)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz kodoom ketab xarid?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], [⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b'], ['b', 'o', 'o', 'k', '.', 'S', 'G'], [⟨['k', 'e', 't', 'a', 'b'], ['b', 'o', 'o', 'k', '.', 'S', 'G'], none⟩]⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("type", "which CI")] }

def ex_70b : Datum :=
  { id := "alonsoovallemoghiseh2025b_70b"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(70b)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya diruz kodoom ketab ro xarid?"
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], [⟨['d', 'i', 'r', 'u', 'z'], ['y', 'e', 's', 't', 'e', 'r', 'd', 'a', 'y'], none⟩]⟩, ⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], [⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b'], ['b', 'o', 'o', 'k', '.', 'S', 'G'], [⟨['k', 'e', 't', 'a', 'b'], ['b', 'o', 'o', 'k', '.', 'S', 'G'], none⟩]⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], [⟨['x', 'a', 'r', 'i', 'd'], ['b', 'o', 'u', 'g', 'h', 't', '.', '3', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    readings := [("singular answer", .acceptable), ("plural answer", .unacceptable)]
    paperFeatures := [("type", "which CI")] }

def ex_73 : Datum :=
  { id := "alonsoovallemoghiseh2025b_73"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(73)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya fahmid Forood bayad kodoom ketab ro bexar-e."
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], [⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], none⟩]⟩, ⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], [⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b'], ['b', 'o', 'o', 'k', '.', 'S', 'G'], [⟨['k', 'e', 't', 'a', 'b'], ['b', 'o', 'o', 'k', '.', 'S', 'G'], none⟩]⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    context := "Forood must buy one of two books. He is not required to buy either but permitted to do so. Roya found out that this is the case."
    judgment := .acceptable
    verdict := some true
    paperFeatures := [("type", "which CI"), ("inference", "free choice")] }

def ex_74 : Datum :=
  { id := "alonsoovallemoghiseh2025b_74"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(74)"⟩
    language := "stan1293"
    primaryText := "Roya found out which book Forood must buy."
    context := "Forood must buy one of two books. He is not required to buy either but permitted to do so. Roya found out that this is the case."
    judgment := .acceptable
    verdict := some false
    paperFeatures := [("type", "which CI")] }

def ex_75 : Datum :=
  { id := "alonsoovallemoghiseh2025b_75"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "(75)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Roya fahmid Forood bayad kodoom ketab-æ ro bexar-e."
    glossedWords := [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], [⟨['R', 'o', 'y', 'a'], ['R', 'o', 'y', 'a'], none⟩]⟩, ⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], [⟨['f', 'a', 'h', 'm', 'i', 'd'], ['f', 'o', 'u', 'n', 'd', '.', 'o', 'u', 't'], none⟩]⟩, ⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], [⟨['F', 'o', 'r', 'o', 'o', 'd'], ['F', 'o', 'r', 'o', 'o', 'd'], none⟩]⟩, ⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], [⟨['b', 'a', 'y', 'a', 'd'], ['m', 'u', 's', 't'], none⟩]⟩, ⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], [⟨['k', 'o', 'd', 'o', 'o', 'm'], ['w', 'h', 'i', 'c', 'h'], none⟩]⟩, ⟨['k', 'e', 't', 'a', 'b', '-', 'æ'], ['b', 'o', 'o', 'k', '.', 'S', 'G', '-', 'æ'], [⟨['k', 'e', 't', 'a', 'b'], ['b', 'o', 'o', 'k', '.', 'S', 'G'], none⟩, ⟨['æ'], ['æ'], some '-'⟩]⟩, ⟨['r', 'o'], ['A', 'C', 'C'], [⟨['r', 'o'], ['A', 'C', 'C'], none⟩]⟩, ⟨['b', 'e', 'x', 'a', 'r', '-', 'e'], ['b', 'u', 'y', '.', '3', 'S', 'G'], []⟩]
    context := "Forood must buy one of two books. He is not required to buy either but permitted to do so. Roya found out that this is the case."
    judgment := .acceptable
    verdict := some false
    paperFeatures := [("type", "which CI")] }

def fn2 : Datum :=
  { id := "alonsoovallemoghiseh2025b_fn2"
    source := ⟨"alonso-ovalle-moghiseh-2025b", "fn. 2 (i)"⟩
    method := some .elicitation
    language := "west2369"
    primaryText := "Chi az roo miz oftad?"
    glossedWords := [⟨['C', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], [⟨['C', 'h', 'i'], ['w', 'h', 'a', 't', '.', 'S', 'G'], none⟩]⟩, ⟨['a', 'z'], ['f', 'r', 'o', 'm'], [⟨['a', 'z'], ['f', 'r', 'o', 'm'], none⟩]⟩, ⟨['r', 'o', 'o'], ['t', 'o', 'p'], [⟨['r', 'o', 'o'], ['t', 'o', 'p'], none⟩]⟩, ⟨['m', 'i', 'z'], ['t', 'a', 'b', 'l', 'e'], [⟨['m', 'i', 'z'], ['t', 'a', 'b', 'l', 'e'], none⟩]⟩, ⟨['o', 'f', 't', 'a', 'd'], ['f', 'e', 'l', 'l', '.', 'S', 'G'], [⟨['o', 'f', 't', 'a', 'd'], ['f', 'e', 'l', 'l', '.', 'S', 'G'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("type", "SBI"), ("agreement", "singular")] }

def all : List Datum := [ex_1, ex_2, ex_7, ex_20, ex_21, ex_16, ex_17, ex_22, ex_23, ex_24, ex_25, ex_26, ex_27, ex_28, ex_30, ex_31, ex_47, ex_56, ex_57, ex_60, ex_61, ex_62, ex_63, ex_64, ex_65, ex_66, ex_67, ex_69, ex_70a, ex_70b, ex_73, ex_74, ex_75, fn2]

/-- The type of interrogative phrase. -/
inductive PhraseType where
  /-- BI: a bare interrogative unmarked for number -/
  | bare
  /-- SBI: a singular bare interrogative -/
  | singularBare
  /-- SCI: a singular complex interrogative -/
  | singularComplex
  /-- PBI: a plural bare interrogative -/
  | pluralBare
  /-- PCI: a plural complex interrogative -/
  | pluralComplex
  /-- which CI: a complex interrogative with *which* -/
  | whichComplex
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `type`. -/
def phraseType (e : Datum) : Option PhraseType :=
  e.parse? "type" [("BI", .bare), ("SBI", .singularBare), ("SCI", .singularComplex), ("PBI", .pluralBare),
    ("PCI", .pluralComplex), ("which CI", .whichComplex)]

end AlonsoOvalleMoghiseh2025b.Examples
