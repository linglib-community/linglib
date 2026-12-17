module

public import Linglib.Data.Examples.Schema

/-!
# `Williams2025` — typed example data

Auto-generated from `Linglib/Data/Examples/Williams2025.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Williams2025.Examples`.
-/

@[expose] public section

namespace Williams2025.Examples

def ex_4 : Datum :=
  { id := "williams2025_4"
    source := ⟨"williams-2025", "(4)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John forgot that he stopped by the flower shop."
    judgment := .acceptable
    paperFeatures := [("reading", "cognition"), ("presupposition", "John stopped by the flower shop")] }

def ex_5 : Datum :=
  { id := "williams2025_5"
    source := ⟨"williams-2025", "(5)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John forgot to stop by the flower shop."
    judgment := .acceptable
    paperFeatures := [("reading", "psych-action"), ("presupposition", "John was supposed to stop by the flower shop"), ("presupposition", "If John stopped by the flowershop, it is because he remembered to do it.")] }

def ex_7a : Datum :=
  { id := "williams2025_7a"
    source := ⟨"williams-2025", "(7a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John forgot stopping by the flowershop but he did not have to stop by the flowershop."
    judgment := .acceptable }

def ex_8a : Datum :=
  { id := "williams2025_8a"
    source := ⟨"williams-2025", "(8a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John forgot having stopped by the flower shop but he did not have to stop by the flower shop"
    judgment := .acceptable }

def ex_9a : Datum :=
  { id := "williams2025_9a"
    source := ⟨"williams-2025", "(9a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John forgot stopping by the flower shop but he didn't stop by the flower shop"
    judgment := .unacceptable }

def ex_10a : Datum :=
  { id := "williams2025_10a"
    source := ⟨"williams-2025", "(10a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John forgot having stopped by the flower shop but he didn't stop by the flower shop"
    judgment := .unacceptable }

def ex_11a : Datum :=
  { id := "williams2025_11a"
    source := ⟨"williams-2025", "(11a)"⟩
    method := some .elicitation
    language := "stan1288"
    primaryText := "Juan olvidó que pasó por la floristería pero no tenía por qué pasar por la floristería"
    glossedWords := [⟨['J', 'u', 'a', 'n'], ['J', 'u', 'a', 'n'], [⟨['J', 'u', 'a', 'n'], ['J', 'u', 'a', 'n'], none⟩]⟩, ⟨['o', 'l', 'v', 'i', 'd', 'ó'], ['f', 'o', 'r', 'g', 'o', 't'], [⟨['o', 'l', 'v', 'i', 'd', 'ó'], ['f', 'o', 'r', 'g', 'o', 't'], none⟩]⟩, ⟨['q', 'u', 'e'], ['t', 'h', 'a', 't'], [⟨['q', 'u', 'e'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['p', 'a', 's', 'ó'], ['h', 'e', '.', 'p', 'a', 's', 's', 'e', 'd'], [⟨['p', 'a', 's', 'ó'], ['h', 'e', '.', 'p', 'a', 's', 's', 'e', 'd'], none⟩]⟩, ⟨['p', 'o', 'r'], ['b', 'y'], [⟨['p', 'o', 'r'], ['b', 'y'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['f', 'l', 'o', 'r', 'i', 's', 't', 'e', 'r', 'í', 'a'], ['f', 'l', 'o', 'w', 'e', 'r', 's', 'h', 'o', 'p'], [⟨['f', 'l', 'o', 'r', 'i', 's', 't', 'e', 'r', 'í', 'a'], ['f', 'l', 'o', 'w', 'e', 'r', 's', 'h', 'o', 'p'], none⟩]⟩, ⟨['p', 'e', 'r', 'o'], ['b', 'u', 't'], [⟨['p', 'e', 'r', 'o'], ['b', 'u', 't'], none⟩]⟩, ⟨['n', 'o'], ['N', 'E', 'G'], [⟨['n', 'o'], ['N', 'E', 'G'], none⟩]⟩, ⟨['t', 'e', 'n', 'í', 'a'], ['h', 'a', 'v', 'e', '.', 't', 'o'], [⟨['t', 'e', 'n', 'í', 'a'], ['h', 'a', 'v', 'e', '.', 't', 'o'], none⟩]⟩, ⟨['p', 'o', 'r'], ['f', 'o', 'r'], [⟨['p', 'o', 'r'], ['f', 'o', 'r'], none⟩]⟩, ⟨['q', 'u', 'é'], ['t', 'h', 'a', 't'], [⟨['q', 'u', 'é'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['p', 'a', 's', 'a', 'r'], ['t', 'o', '.', 'p', 'a', 's', 's'], [⟨['p', 'a', 's', 'a', 'r'], ['t', 'o', '.', 'p', 'a', 's', 's'], none⟩]⟩, ⟨['p', 'o', 'r'], ['b', 'y'], [⟨['p', 'o', 'r'], ['b', 'y'], none⟩]⟩, ⟨['l', 'a'], ['t', 'h', 'e'], [⟨['l', 'a'], ['t', 'h', 'e'], none⟩]⟩, ⟨['f', 'l', 'o', 'r', 'i', 's', 't', 'e', 'r', 'í', 'a'], ['f', 'l', 'o', 'w', 'e', 'r', 's', 'h', 'o', 'p'], [⟨['f', 'l', 'o', 'r', 'i', 's', 't', 'e', 'r', 'í', 'a'], ['f', 'l', 'o', 'w', 'e', 'r', 's', 'h', 'o', 'p'], none⟩]⟩]
    judgment := .acceptable }

def ex_12a : Datum :=
  { id := "williams2025_12a"
    source := ⟨"williams-2025", "(12a)"⟩
    method := some .elicitation
    language := "stan1288"
    primaryText := "Juan olvidó pasar por la floristería pero no tenía por qué pasar por la floristería"
    judgment := .unacceptable }

def ex_13a : Datum :=
  { id := "williams2025_13a"
    source := ⟨"williams-2025", "(13a)"⟩
    method := some .elicitation
    language := "stan1288"
    primaryText := "Juan olvidó haber pasado por la floristería pero no tenía por qué pasar por la floristería"
    judgment := .acceptable }

def ex_14a : Datum :=
  { id := "williams2025_14a"
    source := ⟨"williams-2025", "(14a)"⟩
    method := some .elicitation
    language := "stan1288"
    primaryText := "Juan olvidó haber pasado por la floristería pero no pasó por la floristería"
    judgment := .unacceptable }

def fn5_i : Datum :=
  { id := "williams2025_fn5_i"
    source := ⟨"williams-2025", "fn. 5 (i)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "John forgot to have stopped by the flower shop."
    judgment := .ungrammatical
    contrasts := [("John claimed to have stopped by the flower shop.", .acceptable)] }

def ex_18a : Datum :=
  { id := "williams2025_18a"
    source := ⟨"williams-2025", "(18a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "On Tuesday, Mary forgot that she called back her twin. On Monday, Mary began to call back her twin."
    judgment := .acceptable }

def ex_18b : Datum :=
  { id := "williams2025_18b"
    source := ⟨"williams-2025", "(18b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "On Tuesday, Mary forgot that she called back her twin. On Wednesday, Mary began to call back her twin."
    judgment := .unacceptable }

def ex_19a : Datum :=
  { id := "williams2025_19a"
    source := ⟨"williams-2025", "(19a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "On Tuesday, Mary forgot calling back her twin. On Monday, Mary began to call back her twin."
    judgment := .acceptable }

def ex_19b : Datum :=
  { id := "williams2025_19b"
    source := ⟨"williams-2025", "(19b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "On Tuesday, Mary forgot calling back her twin. On Wednesday, Mary began to call back her twin."
    judgment := .unacceptable }

def ex_20a : Datum :=
  { id := "williams2025_20a"
    source := ⟨"williams-2025", "(20a)"⟩
    method := some .elicitation
    language := "stan1288"
    primaryText := "María olvidó haber devuelto la llamada a su gemela. El lunes, María comenzó a devolverle la llamada a su gemela."
    judgment := .acceptable }

def ex_20b : Datum :=
  { id := "williams2025_20b"
    source := ⟨"williams-2025", "(20b)"⟩
    method := some .elicitation
    language := "stan1288"
    primaryText := "María olvidó haber devuelto la llamada a su gemela. El miércoles, María comenzó a devolverle la llamada a su gemela."
    judgment := .unacceptable }

def ex_21a : Datum :=
  { id := "williams2025_21a"
    source := ⟨"williams-2025", "(21a)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "On Tuesday, Mary forgot to call back her twin. On Monday, Mary's twin told her to call her back."
    judgment := .acceptable }

def ex_21b : Datum :=
  { id := "williams2025_21b"
    source := ⟨"williams-2025", "(21b)"⟩
    method := some .elicitation
    language := "stan1293"
    primaryText := "On Tuesday, Mary forgot to call back her twin. On Wednesday, Mary's twin told her to call her back."
    judgment := .unacceptable }

def all : List Datum := [ex_4, ex_5, ex_7a, ex_8a, ex_9a, ex_10a, ex_11a, ex_12a, ex_13a, ex_14a, fn5_i, ex_18a, ex_18b, ex_19a, ex_19b, ex_20a, ex_20b, ex_21a, ex_21b]

end Williams2025.Examples
