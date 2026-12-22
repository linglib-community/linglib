module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Baker2014` — typed example data

Auto-generated from `Linglib/Data/Examples/Baker2014.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Baker2014.Examples`.
-/

@[expose] public section

namespace Baker2014.Examples

def ex_2a : Datum :=
  { id := "baker2014_2a"
    source := ⟨"baker-2014", "(2a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Maria-nin-ra ochiti noko-ke."
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a', '-', 'n', 'i', 'n', '-', 'r', 'a'], ['M', 'a', 'r', 'i', 'a', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩, ⟨['n', 'i', 'n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['o', 'c', 'h', 'i', 't', 'i'], ['d', 'o', 'g'], [⟨['o', 'c', 'h', 'i', 't', 'i'], ['d', 'o', 'g'], none⟩]⟩, ⟨['n', 'o', 'k', 'o', '-', 'k', 'e'], ['f', 'i', 'n', 'd', '-', 'P', 'R', 'F'], [⟨['n', 'o', 'k', 'o'], ['f', 'i', 'n', 'd'], none⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "theme", none⟩]
    paperFeatures := [("construction", "transitive")] }

def ex_8a_work : Datum :=
  { id := "baker2014_8a_work"
    source := ⟨"baker-2014", "(8a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Joni-bo-ra teet-ai."
    glossedWords := [⟨['J', 'o', 'n', 'i', '-', 'b', 'o', '-', 'r', 'a'], ['p', 'e', 'r', 's', 'o', 'n', '-', 'P', 'L', '-', 'P', 'R', 'T'], [⟨['J', 'o', 'n', 'i'], ['p', 'e', 'r', 's', 'o', 'n'], none⟩, ⟨['b', 'o'], ['P', 'L'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['t', 'e', 'e', 't', '-', 'a', 'i'], ['w', 'o', 'r', 'k', '-', 'I', 'P', 'F', 'V'], [⟨['t', 'e', 'e', 't'], ['w', 'o', 'r', 'k'], none⟩, ⟨['a', 'i'], ['I', 'P', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩]
    paperFeatures := [("construction", "unergative")] }

def ex_8a_sing : Datum :=
  { id := "baker2014_8a_sing"
    source := ⟨"baker-2014", "(8a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Rosa-ra bewa-ke."
    glossedWords := [⟨['R', 'o', 's', 'a', '-', 'r', 'a'], ['R', 'o', 's', 'a', '-', 'P', 'R', 'T'], [⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], none⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['b', 'e', 'w', 'a', '-', 'k', 'e'], ['s', 'i', 'n', 'g', '-', 'P', 'R', 'F'], [⟨['b', 'e', 'w', 'a'], ['s', 'i', 'n', 'g'], none⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩]
    paperFeatures := [("construction", "unergative")] }

def ex_8b_ripen : Datum :=
  { id := "baker2014_8b_ripen"
    source := ⟨"baker-2014", "(8b)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Kokoti-ra joshin-ke."
    glossedWords := [⟨['K', 'o', 'k', 'o', 't', 'i', '-', 'r', 'a'], ['f', 'r', 'u', 'i', 't', '-', 'P', 'R', 'T'], [⟨['K', 'o', 'k', 'o', 't', 'i'], ['f', 'r', 'u', 'i', 't'], none⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['j', 'o', 's', 'h', 'i', 'n', '-', 'k', 'e'], ['r', 'i', 'p', 'e', 'n', '-', 'P', 'R', 'F'], [⟨['j', 'o', 's', 'h', 'i', 'n'], ['r', 'i', 'p', 'e', 'n'], none⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "theme", none⟩]
    paperFeatures := [("construction", "unaccusative")] }

def ex_8b_die : Datum :=
  { id := "baker2014_8b_die"
    source := ⟨"baker-2014", "(8b)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Maria-ra mawa-ke."
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a', '-', 'r', 'a'], ['M', 'a', 'r', 'i', 'a', '-', 'P', 'R', 'T'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['m', 'a', 'w', 'a', '-', 'k', 'e'], ['d', 'i', 'e', '-', 'P', 'R', 'F'], [⟨['m', 'a', 'w', 'a'], ['d', 'i', 'e'], none⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "theme", none⟩]
    paperFeatures := [("construction", "unaccusative")] }

def ex_9a : Datum :=
  { id := "baker2014_9a"
    source := ⟨"baker-2014", "(9a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Joni-baon-ra Rosa tee-xon-ai."
    glossedWords := [⟨['J', 'o', 'n', 'i', '-', 'b', 'a', 'o', 'n', '-', 'r', 'a'], ['t', 'h', 'e', 'y', '-', 'P', 'L', '.', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['J', 'o', 'n', 'i'], ['t', 'h', 'e', 'y'], none⟩, ⟨['b', 'a', 'o', 'n'], ['P', 'L', '.', 'E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], [⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], none⟩]⟩, ⟨['t', 'e', 'e', '-', 'x', 'o', 'n', '-', 'a', 'i'], ['w', 'o', 'r', 'k', '-', 'A', 'P', 'P', 'L', '-', 'I', 'P', 'F', 'V'], [⟨['t', 'e', 'e'], ['w', 'o', 'r', 'k'], none⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['a', 'i'], ['I', 'P', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "goal", none⟩]
    paperFeatures := [("construction", "applicative of unergative")] }

def ex_9b : Datum :=
  { id := "baker2014_9b"
    source := ⟨"baker-2014", "(9b)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Bimi-n-ra Rosa joshin-xon-ke."
    glossedWords := [⟨['B', 'i', 'm', 'i', '-', 'n', '-', 'r', 'a'], ['f', 'r', 'u', 'i', 't', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['B', 'i', 'm', 'i'], ['f', 'r', 'u', 'i', 't'], none⟩, ⟨['n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], [⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], none⟩]⟩, ⟨['j', 'o', 's', 'h', 'i', 'n', '-', 'x', 'o', 'n', '-', 'k', 'e'], ['r', 'i', 'p', 'e', 'n', '-', 'A', 'P', 'P', 'L', '-', 'P', 'R', 'F'], [⟨['j', 'o', 's', 'h', 'i', 'n'], ['r', 'i', 'p', 'e', 'n'], none⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "theme", none⟩, ⟨1, 1, "goal", none⟩]
    paperFeatures := [("construction", "applicative of unaccusative")] }

def ex_9b_abs : Datum :=
  { id := "baker2014_9b_abs"
    source := ⟨"baker-2014", "(9b)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Bimi-ra Rosa joshin-xon-ke."
    glossedWords := [⟨['B', 'i', 'm', 'i', '-', 'r', 'a'], ['f', 'r', 'u', 'i', 't', '-', 'P', 'R', 'T'], [⟨['B', 'i', 'm', 'i'], ['f', 'r', 'u', 'i', 't'], none⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], [⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], none⟩]⟩, ⟨['j', 'o', 's', 'h', 'i', 'n', '-', 'x', 'o', 'n', '-', 'k', 'e'], ['r', 'i', 'p', 'e', 'n', '-', 'A', 'P', 'P', 'L', '-', 'P', 'R', 'F'], [⟨['j', 'o', 's', 'h', 'i', 'n'], ['r', 'i', 'p', 'e', 'n'], none⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨0, 1, "theme", none⟩, ⟨1, 1, "goal", none⟩]
    paperFeatures := [("construction", "applicative of unaccusative")] }

def ex_10 : Datum :=
  { id := "baker2014_10"
    source := ⟨"baker-2014", "(10)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Ja-bo-ra piti meni-anan-ke."
    glossedWords := [⟨['J', 'a', '-', 'b', 'o', '-', 'r', 'a'], ['t', 'h', 'e', 'y', '-', 'P', 'L', '-', 'P', 'R', 'T'], [⟨['J', 'a'], ['t', 'h', 'e', 'y'], none⟩, ⟨['b', 'o'], ['P', 'L'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['p', 'i', 't', 'i'], ['f', 'i', 's', 'h'], [⟨['p', 'i', 't', 'i'], ['f', 'i', 's', 'h'], none⟩]⟩, ⟨['m', 'e', 'n', 'i', '-', 'a', 'n', 'a', 'n', '-', 'k', 'e'], ['g', 'i', 'v', 'e', '-', 'R', 'E', 'C', 'P', '-', 'P', 'R', 'F'], [⟨['m', 'e', 'n', 'i'], ['g', 'i', 'v', 'e'], none⟩, ⟨['a', 'n', 'a', 'n'], ['R', 'E', 'C', 'P'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "goal", none⟩, ⟨1, 1, "theme", none⟩]
    paperFeatures := [("construction", "reciprocal of ditransitive")] }

def ex_11 : Datum :=
  { id := "baker2014_11"
    source := ⟨"baker-2014", "(11)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "José-ra yapa keen-ai."
    glossedWords := [⟨['J', 'o', 's', 'é', '-', 'r', 'a'], ['J', 'o', 's', 'e', '-', 'P', 'R', 'T'], [⟨['J', 'o', 's', 'é'], ['J', 'o', 's', 'e'], none⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['y', 'a', 'p', 'a'], ['f', 'i', 's', 'h'], [⟨['y', 'a', 'p', 'a'], ['f', 'i', 's', 'h'], none⟩]⟩, ⟨['k', 'e', 'e', 'n', '-', 'a', 'i'], ['w', 'a', 'n', 't', '-', 'I', 'P', 'F', 'V'], [⟨['k', 'e', 'e', 'n'], ['w', 'a', 'n', 't'], none⟩, ⟨['a', 'i'], ['I', 'P', 'F', 'V'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "experiencer", none⟩, ⟨1, 1, "theme", none⟩]
    paperFeatures := [("construction", "dyadic unaccusative")] }

def ex_20a : Datum :=
  { id := "baker2014_20a"
    source := ⟨"baker-2014", "(20a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Maria-nin-ra Jose piti meni-ke."
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a', '-', 'n', 'i', 'n', '-', 'r', 'a'], ['M', 'a', 'r', 'i', 'a', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩, ⟨['n', 'i', 'n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['J', 'o', 's', 'e'], ['J', 'o', 's', 'e'], [⟨['J', 'o', 's', 'e'], ['J', 'o', 's', 'e'], none⟩]⟩, ⟨['p', 'i', 't', 'i'], ['f', 'i', 's', 'h'], [⟨['p', 'i', 't', 'i'], ['f', 'i', 's', 'h'], none⟩]⟩, ⟨['m', 'e', 'n', 'i', '-', 'k', 'e'], ['g', 'i', 'v', 'e', '-', 'P', 'R', 'F'], [⟨['m', 'e', 'n', 'i'], ['g', 'i', 'v', 'e'], none⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "goal", none⟩, ⟨2, 1, "theme", none⟩]
    paperFeatures := [("construction", "ditransitive")] }

def ex_20a_erg : Datum :=
  { id := "baker2014_20a_erg"
    source := ⟨"baker-2014", "(20a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Maria-nin-ra Jose-kan piti meni-ke."
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a', '-', 'n', 'i', 'n', '-', 'r', 'a'], ['M', 'a', 'r', 'i', 'a', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩, ⟨['n', 'i', 'n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['J', 'o', 's', 'e', '-', 'k', 'a', 'n'], ['J', 'o', 's', 'e', '-', 'E', 'R', 'G'], [⟨['J', 'o', 's', 'e'], ['J', 'o', 's', 'e'], none⟩, ⟨['k', 'a', 'n'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['p', 'i', 't', 'i'], ['f', 'i', 's', 'h'], [⟨['p', 'i', 't', 'i'], ['f', 'i', 's', 'h'], none⟩]⟩, ⟨['m', 'e', 'n', 'i', '-', 'k', 'e'], ['g', 'i', 'v', 'e', '-', 'P', 'R', 'F'], [⟨['m', 'e', 'n', 'i'], ['g', 'i', 'v', 'e'], none⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "goal", none⟩, ⟨2, 1, "theme", none⟩]
    paperFeatures := [("construction", "ditransitive")] }

def ex_20b : Datum :=
  { id := "baker2014_20b"
    source := ⟨"baker-2014", "(20b)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Rosa-n-ra koriki e-a bichin-ke."
    glossedWords := [⟨['R', 'o', 's', 'a', '-', 'n', '-', 'r', 'a'], ['R', 'o', 's', 'a', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], none⟩, ⟨['n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['k', 'o', 'r', 'i', 'k', 'i'], ['m', 'o', 'n', 'e', 'y'], [⟨['k', 'o', 'r', 'i', 'k', 'i'], ['m', 'o', 'n', 'e', 'y'], none⟩]⟩, ⟨['e', '-', 'a'], ['m', 'e', '-', 'A', 'B', 'S'], [⟨['e'], ['m', 'e'], none⟩, ⟨['a'], ['A', 'B', 'S'], some '-'⟩]⟩, ⟨['b', 'i', 'c', 'h', 'i', 'n', '-', 'k', 'e'], ['t', 'a', 'k', 'e', '-', 'P', 'R', 'F'], [⟨['b', 'i', 'c', 'h', 'i', 'n'], ['t', 'a', 'k', 'e'], none⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "theme", none⟩, ⟨2, 1, "goal", none⟩]
    paperFeatures := [("construction", "ditransitive")] }

def ex_20b_erg : Datum :=
  { id := "baker2014_20b_erg"
    source := ⟨"baker-2014", "(20b)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Rosa-n-ra koriki e-n bichin-ke."
    glossedWords := [⟨['R', 'o', 's', 'a', '-', 'n', '-', 'r', 'a'], ['R', 'o', 's', 'a', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], none⟩, ⟨['n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['k', 'o', 'r', 'i', 'k', 'i'], ['m', 'o', 'n', 'e', 'y'], [⟨['k', 'o', 'r', 'i', 'k', 'i'], ['m', 'o', 'n', 'e', 'y'], none⟩]⟩, ⟨['e', '-', 'n'], ['m', 'e', '-', 'E', 'R', 'G'], [⟨['e'], ['m', 'e'], none⟩, ⟨['n'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['b', 'i', 'c', 'h', 'i', 'n', '-', 'k', 'e'], ['t', 'a', 'k', 'e', '-', 'P', 'R', 'F'], [⟨['b', 'i', 'c', 'h', 'i', 'n'], ['t', 'a', 'k', 'e'], none⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "theme", none⟩, ⟨2, 1, "goal", none⟩]
    paperFeatures := [("construction", "ditransitive")] }

def ex_20c : Datum :=
  { id := "baker2014_20c"
    source := ⟨"baker-2014", "(20c)"⟩
    method := some .description
    language := "ship1254"
    primaryText := "Yobe-kan-ra mayan niwe xontako a-ma-ke."
    glossedWords := [⟨['Y', 'o', 'b', 'e', '-', 'k', 'a', 'n', '-', 'r', 'a'], ['s', 'o', 'r', 'c', 'e', 'r', 'e', 'r', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['Y', 'o', 'b', 'e'], ['s', 'o', 'r', 'c', 'e', 'r', 'e', 'r'], none⟩, ⟨['k', 'a', 'n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['m', 'a', 'y', 'a', 'n', ' ', 'n', 'i', 'w', 'e'], ['w', 'h', 'i', 'r', 'l', 'w', 'i', 'n', 'd'], [⟨['m', 'a', 'y', 'a', 'n', ' ', 'n', 'i', 'w', 'e'], ['w', 'h', 'i', 'r', 'l', 'w', 'i', 'n', 'd'], none⟩]⟩, ⟨['x', 'o', 'n', 't', 'a', 'k', 'o'], ['u', 'n', 'm', 'a', 'r', 'r', 'i', 'e', 'd', '.', 'g', 'i', 'r', 'l'], [⟨['x', 'o', 'n', 't', 'a', 'k', 'o'], ['u', 'n', 'm', 'a', 'r', 'r', 'i', 'e', 'd', '.', 'g', 'i', 'r', 'l'], none⟩]⟩, ⟨['a', '-', 'm', 'a', '-', 'k', 'e'], ['d', 'o', '-', 'C', 'A', 'U', 'S', '-', 'P', 'R', 'F'], [⟨['a'], ['d', 'o'], none⟩, ⟨['m', 'a'], ['C', 'A', 'U', 'S'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "goal", none⟩, ⟨2, 1, "theme", none⟩]
    paperFeatures := [("construction", "causative of transitive")] }

def ex_34a : Datum :=
  { id := "baker2014_34a"
    source := ⟨"baker-2014", "(34a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Nokon awin-ra westiora benbo bake-n-ke."
    glossedWords := [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['a', 'w', 'i', 'n', '-', 'r', 'a'], ['w', 'i', 'f', 'e', '-', 'P', 'R', 'T'], [⟨['a', 'w', 'i', 'n'], ['w', 'i', 'f', 'e'], none⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['w', 'e', 's', 't', 'i', 'o', 'r', 'a'], ['o', 'n', 'e'], [⟨['w', 'e', 's', 't', 'i', 'o', 'r', 'a'], ['o', 'n', 'e'], none⟩]⟩, ⟨['b', 'e', 'n', 'b', 'o'], ['m', 'a', 'l', 'e'], [⟨['b', 'e', 'n', 'b', 'o'], ['m', 'a', 'l', 'e'], none⟩]⟩, ⟨['b', 'a', 'k', 'e', '-', 'n', '-', 'k', 'e'], ['b', 'a', 'b', 'y', '-', 'V', 'B', 'L', 'Z', '-', 'P', 'R', 'F'], [⟨['b', 'a', 'k', 'e'], ['b', 'a', 'b', 'y'], none⟩, ⟨['n'], ['V', 'B', 'L', 'Z'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "experiencer", none⟩, ⟨2, 2, "theme", none⟩]
    paperFeatures := [("construction", "dyadic unaccusative")] }

def ex_34a_erg : Datum :=
  { id := "baker2014_34a_erg"
    source := ⟨"baker-2014", "(34a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Nokon awin-in-ra westiora benbo bake-n-ke."
    glossedWords := [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['a', 'w', 'i', 'n', '-', 'i', 'n', '-', 'r', 'a'], ['w', 'i', 'f', 'e', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['a', 'w', 'i', 'n'], ['w', 'i', 'f', 'e'], none⟩, ⟨['i', 'n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['w', 'e', 's', 't', 'i', 'o', 'r', 'a'], ['o', 'n', 'e'], [⟨['w', 'e', 's', 't', 'i', 'o', 'r', 'a'], ['o', 'n', 'e'], none⟩]⟩, ⟨['b', 'e', 'n', 'b', 'o'], ['m', 'a', 'l', 'e'], [⟨['b', 'e', 'n', 'b', 'o'], ['m', 'a', 'l', 'e'], none⟩]⟩, ⟨['b', 'a', 'k', 'e', '-', 'n', '-', 'k', 'e'], ['b', 'a', 'b', 'y', '-', 'V', 'B', 'L', 'Z', '-', 'P', 'R', 'F'], [⟨['b', 'a', 'k', 'e'], ['b', 'a', 'b', 'y'], none⟩, ⟨['n'], ['V', 'B', 'L', 'Z'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨1, 1, "experiencer", none⟩, ⟨2, 2, "theme", none⟩]
    paperFeatures := [("construction", "dyadic unaccusative")] }

def ex_34b : Datum :=
  { id := "baker2014_34b"
    source := ⟨"baker-2014", "(34b)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Jose-ra nokon bake shinan-beno-ke."
    glossedWords := [⟨['J', 'o', 's', 'e', '-', 'r', 'a'], ['J', 'o', 's', 'e', '-', 'P', 'R', 'T'], [⟨['J', 'o', 's', 'e'], ['J', 'o', 's', 'e'], none⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['n', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], [⟨['n', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['b', 'a', 'k', 'e'], ['c', 'h', 'i', 'l', 'd'], [⟨['b', 'a', 'k', 'e'], ['c', 'h', 'i', 'l', 'd'], none⟩]⟩, ⟨['s', 'h', 'i', 'n', 'a', 'n', '-', 'b', 'e', 'n', 'o', '-', 'k', 'e'], ['t', 'h', 'i', 'n', 'k', '-', 'f', 'o', 'r', 'g', 'e', 't', '-', 'P', 'R', 'F'], [⟨['s', 'h', 'i', 'n', 'a', 'n'], ['t', 'h', 'i', 'n', 'k'], none⟩, ⟨['b', 'e', 'n', 'o'], ['f', 'o', 'r', 'g', 'e', 't'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "experiencer", none⟩, ⟨2, 1, "theme", none⟩]
    paperFeatures := [("construction", "dyadic unaccusative")] }

def ex_44a : Datum :=
  { id := "baker2014_44a"
    source := ⟨"baker-2014", "(44a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Jose-kan-ra Rosa atapa rete-xon-ke."
    glossedWords := [⟨['J', 'o', 's', 'e', '-', 'k', 'a', 'n', '-', 'r', 'a'], ['J', 'o', 's', 'e', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['J', 'o', 's', 'e'], ['J', 'o', 's', 'e'], none⟩, ⟨['k', 'a', 'n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], [⟨['R', 'o', 's', 'a'], ['R', 'o', 's', 'a'], none⟩]⟩, ⟨['a', 't', 'a', 'p', 'a'], ['h', 'e', 'n'], [⟨['a', 't', 'a', 'p', 'a'], ['h', 'e', 'n'], none⟩]⟩, ⟨['r', 'e', 't', 'e', '-', 'x', 'o', 'n', '-', 'k', 'e'], ['k', 'i', 'l', 'l', '-', 'A', 'P', 'P', 'L', '-', 'P', 'R', 'F'], [⟨['r', 'e', 't', 'e'], ['k', 'i', 'l', 'l'], none⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "goal", none⟩, ⟨2, 1, "theme", none⟩]
    paperFeatures := [("construction", "applicative of transitive")] }

def ex_45a : Datum :=
  { id := "baker2014_45a"
    source := ⟨"baker-2014", "(45a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Nokon shino-n-ra e-a mawa-xon-ke."
    glossedWords := [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['s', 'h', 'i', 'n', 'o', '-', 'n', '-', 'r', 'a'], ['m', 'o', 'n', 'k', 'e', 'y', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['s', 'h', 'i', 'n', 'o'], ['m', 'o', 'n', 'k', 'e', 'y'], none⟩, ⟨['n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['e', '-', 'a'], ['m', 'e', '-', 'A', 'B', 'S'], [⟨['e'], ['m', 'e'], none⟩, ⟨['a'], ['A', 'B', 'S'], some '-'⟩]⟩, ⟨['m', 'a', 'w', 'a', '-', 'x', 'o', 'n', '-', 'k', 'e'], ['d', 'i', 'e', '-', 'A', 'P', 'P', 'L', '-', 'P', 'R', 'F'], [⟨['m', 'a', 'w', 'a'], ['d', 'i', 'e'], none⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "theme", none⟩, ⟨2, 1, "goal", none⟩]
    paperFeatures := [("construction", "applicative of unaccusative")] }

def ex_45a_abs : Datum :=
  { id := "baker2014_45a_abs"
    source := ⟨"baker-2014", "(45a)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Nokon shino-ra e-a mawa-xon-ke."
    glossedWords := [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['s', 'h', 'i', 'n', 'o', '-', 'r', 'a'], ['m', 'o', 'n', 'k', 'e', 'y', '.', 'A', 'B', 'S', '-', 'P', 'R', 'T'], [⟨['s', 'h', 'i', 'n', 'o'], ['m', 'o', 'n', 'k', 'e', 'y', '.', 'A', 'B', 'S'], none⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['e', '-', 'a'], ['m', 'e', '-', 'A', 'B', 'S'], [⟨['e'], ['m', 'e'], none⟩, ⟨['a'], ['A', 'B', 'S'], some '-'⟩]⟩, ⟨['m', 'a', 'w', 'a', '-', 'x', 'o', 'n', '-', 'k', 'e'], ['d', 'i', 'e', '-', 'A', 'P', 'P', 'L', '-', 'P', 'R', 'F'], [⟨['m', 'a', 'w', 'a'], ['d', 'i', 'e'], none⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨1, 1, "theme", none⟩, ⟨2, 1, "goal", none⟩]
    paperFeatures := [("construction", "applicative of unaccusative")] }

def ex_45b : Datum :=
  { id := "baker2014_45b"
    source := ⟨"baker-2014", "(45b)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Nato yapa-n-ra Maria payo-xon-ke."
    glossedWords := [⟨['N', 'a', 't', 'o'], ['t', 'h', 'i', 's'], [⟨['N', 'a', 't', 'o'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['y', 'a', 'p', 'a', '-', 'n', '-', 'r', 'a'], ['f', 'i', 's', 'h', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['y', 'a', 'p', 'a'], ['f', 'i', 's', 'h'], none⟩, ⟨['n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['p', 'a', 'y', 'o', '-', 'x', 'o', 'n', '-', 'k', 'e'], ['s', 'p', 'o', 'i', 'l', '-', 'A', 'P', 'P', 'L', '-', 'P', 'R', 'F'], [⟨['p', 'a', 'y', 'o'], ['s', 'p', 'o', 'i', 'l'], none⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "theme", none⟩, ⟨2, 1, "goal", none⟩]
    paperFeatures := [("construction", "applicative of unaccusative")] }

def ex_45b_abs : Datum :=
  { id := "baker2014_45b_abs"
    source := ⟨"baker-2014", "(45b)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Nato yapa-ra Maria payo-xon-ke."
    glossedWords := [⟨['N', 'a', 't', 'o'], ['t', 'h', 'i', 's'], [⟨['N', 'a', 't', 'o'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['y', 'a', 'p', 'a', '-', 'r', 'a'], ['f', 'i', 's', 'h', '.', 'A', 'B', 'S', '-', 'P', 'R', 'T'], [⟨['y', 'a', 'p', 'a'], ['f', 'i', 's', 'h', '.', 'A', 'B', 'S'], none⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩]⟩, ⟨['p', 'a', 'y', 'o', '-', 'x', 'o', 'n', '-', 'k', 'e'], ['s', 'p', 'o', 'i', 'l', '-', 'A', 'P', 'P', 'L', '-', 'P', 'R', 'F'], [⟨['p', 'a', 'y', 'o'], ['s', 'p', 'o', 'i', 'l'], none⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .nearlyUngrammatical
    spans := [⟨1, 1, "theme", none⟩, ⟨2, 1, "goal", none⟩]
    paperFeatures := [("construction", "applicative of unaccusative")] }

def ex_46 : Datum :=
  { id := "baker2014_46"
    source := ⟨"baker-2014", "(46)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Maria-nin-ra nato yapa payo-xon-ke."
    glossedWords := [⟨['M', 'a', 'r', 'i', 'a', '-', 'n', 'i', 'n', '-', 'r', 'a'], ['M', 'a', 'r', 'i', 'a', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['M', 'a', 'r', 'i', 'a'], ['M', 'a', 'r', 'i', 'a'], none⟩, ⟨['n', 'i', 'n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['n', 'a', 't', 'o'], ['t', 'h', 'i', 's'], [⟨['n', 'a', 't', 'o'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['y', 'a', 'p', 'a'], ['f', 'i', 's', 'h'], [⟨['y', 'a', 'p', 'a'], ['f', 'i', 's', 'h'], none⟩]⟩, ⟨['p', 'a', 'y', 'o', '-', 'x', 'o', 'n', '-', 'k', 'e'], ['s', 'p', 'o', 'i', 'l', '-', 'A', 'P', 'P', 'L', '-', 'P', 'R', 'F'], [⟨['p', 'a', 'y', 'o'], ['s', 'p', 'o', 'i', 'l'], none⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨0, 1, "goal", none⟩, ⟨2, 1, "theme", none⟩]
    paperFeatures := [("construction", "applicative of unaccusative")] }

def ex_51 : Datum :=
  { id := "baker2014_51"
    source := ⟨"baker-2014", "(51)"⟩
    method := some .elicitation
    language := "ship1254"
    primaryText := "Nokon awin-in-ra e-a westiora benbo bake-n-xon-ke."
    glossedWords := [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], [⟨['N', 'o', 'k', 'o', 'n'], ['m', 'y', '.', 'G', 'E', 'N'], none⟩]⟩, ⟨['a', 'w', 'i', 'n', '-', 'i', 'n', '-', 'r', 'a'], ['w', 'i', 'f', 'e', '-', 'E', 'R', 'G', '-', 'P', 'R', 'T'], [⟨['a', 'w', 'i', 'n'], ['w', 'i', 'f', 'e'], none⟩, ⟨['i', 'n'], ['E', 'R', 'G'], some '-'⟩, ⟨['r', 'a'], ['P', 'R', 'T'], some '-'⟩]⟩, ⟨['e', '-', 'a'], ['m', 'e', '-', 'A', 'B', 'S'], [⟨['e'], ['m', 'e'], none⟩, ⟨['a'], ['A', 'B', 'S'], some '-'⟩]⟩, ⟨['w', 'e', 's', 't', 'i', 'o', 'r', 'a'], ['o', 'n', 'e'], [⟨['w', 'e', 's', 't', 'i', 'o', 'r', 'a'], ['o', 'n', 'e'], none⟩]⟩, ⟨['b', 'e', 'n', 'b', 'o'], ['m', 'a', 'l', 'e'], [⟨['b', 'e', 'n', 'b', 'o'], ['m', 'a', 'l', 'e'], none⟩]⟩, ⟨['b', 'a', 'k', 'e', '-', 'n', '-', 'x', 'o', 'n', '-', 'k', 'e'], ['c', 'h', 'i', 'l', 'd', '-', 'V', 'B', 'L', 'Z', '-', 'A', 'P', 'P', 'L', '-', 'P', 'R', 'F'], [⟨['b', 'a', 'k', 'e'], ['c', 'h', 'i', 'l', 'd'], none⟩, ⟨['n'], ['V', 'B', 'L', 'Z'], some '-'⟩, ⟨['x', 'o', 'n'], ['A', 'P', 'P', 'L'], some '-'⟩, ⟨['k', 'e'], ['P', 'R', 'F'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "experiencer", none⟩, ⟨2, 1, "goal", none⟩, ⟨3, 2, "theme", none⟩]
    paperFeatures := [("construction", "applicative of dyadic unaccusative")] }

def ex_22 : Datum :=
  { id := "baker2014_22"
    source := ⟨"baker-2014", "(22)"⟩
    method := some .description
    language := "dier1241"
    primaryText := "n̪ulu pulan̪a n̪in̪a putu yiŋki-ṇa wara-yi."
    glossedWords := [⟨['n', '̪', 'u', 'l', 'u'], ['3', 'S', 'G', '.', 'N', 'F', '.', 'E', 'R', 'G'], [⟨['n', '̪', 'u', 'l', 'u'], ['3', 'S', 'G', '.', 'N', 'F', '.', 'E', 'R', 'G'], none⟩]⟩, ⟨['p', 'u', 'l', 'a', 'n', '̪', 'a'], ['3', 'D', 'U', '.', 'A', 'C', 'C'], [⟨['p', 'u', 'l', 'a', 'n', '̪', 'a'], ['3', 'D', 'U', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['n', '̪', 'i', 'n', '̪', 'a'], ['3', 'S', 'G', '.', 'N', 'F', '.', 'A', 'C', 'C'], [⟨['n', '̪', 'i', 'n', '̪', 'a'], ['3', 'S', 'G', '.', 'N', 'F', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['p', 'u', 't', 'u'], ['t', 'h', 'i', 'n', 'g'], [⟨['p', 'u', 't', 'u'], ['t', 'h', 'i', 'n', 'g'], none⟩]⟩, ⟨['y', 'i', 'ŋ', 'k', 'i', '-', 'ṇ', 'a'], ['g', 'i', 'v', 'e', '-', 'P', 'T', 'C', 'P'], [⟨['y', 'i', 'ŋ', 'k', 'i'], ['g', 'i', 'v', 'e'], none⟩, ⟨['ṇ', 'a'], ['P', 'T', 'C', 'P'], some '-'⟩]⟩, ⟨['w', 'a', 'r', 'a', '-', 'y', 'i'], ['A', 'U', 'X', '-', 'P', 'R', 'S'], [⟨['w', 'a', 'r', 'a'], ['A', 'U', 'X'], none⟩, ⟨['y', 'i'], ['P', 'R', 'S'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "goal", none⟩, ⟨2, 2, "theme", none⟩]
    paperFeatures := [("construction", "ditransitive")] }

def ex_30a : Datum :=
  { id := "baker2014_30a"
    source := ⟨"baker-2014", "(30a)"⟩
    language := "kore1280"
    primaryText := "Cheli-ka Mary-lul panci-lul senmwul-ul hay-ss-ta."
    glossedWords := [⟨['C', 'h', 'e', 'l', 'i', '-', 'k', 'a'], ['C', 'h', 'e', 'l', 'i', '-', 'N', 'O', 'M'], [⟨['C', 'h', 'e', 'l', 'i'], ['C', 'h', 'e', 'l', 'i'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['M', 'a', 'r', 'y', '-', 'l', 'u', 'l'], ['M', 'a', 'r', 'y', '-', 'A', 'C', 'C'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['p', 'a', 'n', 'c', 'i', '-', 'l', 'u', 'l'], ['r', 'i', 'n', 'g', '-', 'A', 'C', 'C'], [⟨['p', 'a', 'n', 'c', 'i'], ['r', 'i', 'n', 'g'], none⟩, ⟨['l', 'u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['s', 'e', 'n', 'm', 'w', 'u', 'l', '-', 'u', 'l'], ['g', 'i', 'f', 't', '-', 'A', 'C', 'C'], [⟨['s', 'e', 'n', 'm', 'w', 'u', 'l'], ['g', 'i', 'f', 't'], none⟩, ⟨['u', 'l'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['h', 'a', 'y', '-', 's', 's', '-', 't', 'a'], ['d', 'o', '-', 'P', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['h', 'a', 'y'], ['d', 'o'], none⟩, ⟨['s', 's'], ['P', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "goal", none⟩, ⟨2, 1, "theme", none⟩, ⟨3, 1, "noun", none⟩]
    paperFeatures := [("construction", "light verb, active")] }

def ex_30b : Datum :=
  { id := "baker2014_30b"
    source := ⟨"baker-2014", "(30b)"⟩
    language := "kore1280"
    primaryText := "Mary-ka panci-ka senmwul-i toy-ess-ta."
    glossedWords := [⟨['M', 'a', 'r', 'y', '-', 'k', 'a'], ['M', 'a', 'r', 'y', '-', 'N', 'O', 'M'], [⟨['M', 'a', 'r', 'y'], ['M', 'a', 'r', 'y'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['p', 'a', 'n', 'c', 'i', '-', 'k', 'a'], ['r', 'i', 'n', 'g', '-', 'N', 'O', 'M'], [⟨['p', 'a', 'n', 'c', 'i'], ['r', 'i', 'n', 'g'], none⟩, ⟨['k', 'a'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['s', 'e', 'n', 'm', 'w', 'u', 'l', '-', 'i'], ['g', 'i', 'f', 't', '-', 'N', 'O', 'M'], [⟨['s', 'e', 'n', 'm', 'w', 'u', 'l'], ['g', 'i', 'f', 't'], none⟩, ⟨['i'], ['N', 'O', 'M'], some '-'⟩]⟩, ⟨['t', 'o', 'y', '-', 'e', 's', 's', '-', 't', 'a'], ['d', 'o', '-', 'P', 'S', 'T', '-', 'D', 'E', 'C', 'L'], [⟨['t', 'o', 'y'], ['d', 'o'], none⟩, ⟨['e', 's', 's'], ['P', 'S', 'T'], some '-'⟩, ⟨['t', 'a'], ['D', 'E', 'C', 'L'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "goal", none⟩, ⟨1, 1, "theme", none⟩, ⟨2, 1, "noun", none⟩]
    paperFeatures := [("construction", "light verb, passive")] }

def ex_24a : Datum :=
  { id := "baker2014_24a"
    source := ⟨"baker-2014", "(24a)"⟩
    language := "yaku1245"
    primaryText := "Masha türgennik salamaat sie-te."
    glossedWords := [⟨['M', 'a', 's', 'h', 'a'], ['M', 'a', 's', 'h', 'a'], [⟨['M', 'a', 's', 'h', 'a'], ['M', 'a', 's', 'h', 'a'], none⟩]⟩, ⟨['t', 'ü', 'r', 'g', 'e', 'n', 'n', 'i', 'k'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], [⟨['t', 'ü', 'r', 'g', 'e', 'n', 'n', 'i', 'k'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], none⟩]⟩, ⟨['s', 'a', 'l', 'a', 'm', 'a', 'a', 't'], ['p', 'o', 'r', 'r', 'i', 'd', 'g', 'e'], [⟨['s', 'a', 'l', 'a', 'm', 'a', 'a', 't'], ['p', 'o', 'r', 'r', 'i', 'd', 'g', 'e'], none⟩]⟩, ⟨['s', 'i', 'e', '-', 't', 'e'], ['e', 'a', 't', '-', 'P', 'S', 'T', '.', '3', 'S', 'G', '.', 'S', 'B', 'J'], [⟨['s', 'i', 'e'], ['e', 'a', 't'], none⟩, ⟨['t', 'e'], ['P', 'S', 'T', '.', '3', 'S', 'G', '.', 'S', 'B', 'J'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨2, 1, "theme", none⟩]
    paperFeatures := [("construction", "transitive")] }

def ex_24b : Datum :=
  { id := "baker2014_24b"
    source := ⟨"baker-2014", "(24b)"⟩
    language := "yaku1245"
    primaryText := "Masha salamaat-y türgennik sie-te."
    glossedWords := [⟨['M', 'a', 's', 'h', 'a'], ['M', 'a', 's', 'h', 'a'], [⟨['M', 'a', 's', 'h', 'a'], ['M', 'a', 's', 'h', 'a'], none⟩]⟩, ⟨['s', 'a', 'l', 'a', 'm', 'a', 'a', 't', '-', 'y'], ['p', 'o', 'r', 'r', 'i', 'd', 'g', 'e', '-', 'A', 'C', 'C'], [⟨['s', 'a', 'l', 'a', 'm', 'a', 'a', 't'], ['p', 'o', 'r', 'r', 'i', 'd', 'g', 'e'], none⟩, ⟨['y'], ['A', 'C', 'C'], some '-'⟩]⟩, ⟨['t', 'ü', 'r', 'g', 'e', 'n', 'n', 'i', 'k'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], [⟨['t', 'ü', 'r', 'g', 'e', 'n', 'n', 'i', 'k'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], none⟩]⟩, ⟨['s', 'i', 'e', '-', 't', 'e'], ['e', 'a', 't', '-', 'P', 'S', 'T', '.', '3', 'S', 'G', '.', 'S', 'B', 'J'], [⟨['s', 'i', 'e'], ['e', 'a', 't'], none⟩, ⟨['t', 'e'], ['P', 'S', 'T', '.', '3', 'S', 'G', '.', 'S', 'B', 'J'], some '-'⟩]⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "theme", none⟩]
    paperFeatures := [("construction", "transitive, object shifted")] }

def ex_24b_bare : Datum :=
  { id := "baker2014_24b_bare"
    source := ⟨"baker-2014", "(24b)"⟩
    language := "yaku1245"
    primaryText := "Masha salamaat türgennik sie-te."
    glossedWords := [⟨['M', 'a', 's', 'h', 'a'], ['M', 'a', 's', 'h', 'a'], [⟨['M', 'a', 's', 'h', 'a'], ['M', 'a', 's', 'h', 'a'], none⟩]⟩, ⟨['s', 'a', 'l', 'a', 'm', 'a', 'a', 't'], ['p', 'o', 'r', 'r', 'i', 'd', 'g', 'e'], [⟨['s', 'a', 'l', 'a', 'm', 'a', 'a', 't'], ['p', 'o', 'r', 'r', 'i', 'd', 'g', 'e'], none⟩]⟩, ⟨['t', 'ü', 'r', 'g', 'e', 'n', 'n', 'i', 'k'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], [⟨['t', 'ü', 'r', 'g', 'e', 'n', 'n', 'i', 'k'], ['q', 'u', 'i', 'c', 'k', 'l', 'y'], none⟩]⟩, ⟨['s', 'i', 'e', '-', 't', 'e'], ['e', 'a', 't', '-', 'P', 'S', 'T', '.', '3', 'S', 'G', '.', 'S', 'B', 'J'], [⟨['s', 'i', 'e'], ['e', 'a', 't'], none⟩, ⟨['t', 'e'], ['P', 'S', 'T', '.', '3', 'S', 'G', '.', 'S', 'B', 'J'], some '-'⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "theme", none⟩]
    paperFeatures := [("construction", "transitive, object shifted")] }

def ex_25a : Datum :=
  { id := "baker2014_25a"
    source := ⟨"baker-2014", "(25a)"⟩
    language := "east2774"
    primaryText := "mä t’əkäjəɣlämnä ula mənɣäləm."
    glossedWords := [⟨['m', 'ä'], ['1', 'D', 'U', '.', 'N', 'O', 'M'], [⟨['m', 'ä'], ['1', 'D', 'U', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['t', '’', 'ə', 'k', 'ä', 'j', 'ə', 'ɣ', 'l', 'ä', 'm', 'n', 'ä'], ['y', 'o', 'u', 'n', 'g', 'e', 'r', '.', 's', 'i', 's', 't', 'e', 'r', '-', 'C', 'O', 'M'], []⟩, ⟨['u', 'l', 'a'], ['b', 'e', 'r', 'r', 'y'], [⟨['u', 'l', 'a'], ['b', 'e', 'r', 'r', 'y'], none⟩]⟩, ⟨['m', 'ə', 'n', 'ɣ', 'ä', 'l', 'ə', 'm'], ['p', 'i', 'c', 'k', '-', 'P', 'S', 'T', '-', '1', 'P', 'L', '.', 'S', 'B', 'J'], []⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨2, 1, "theme", none⟩]
    paperFeatures := [("construction", "transitive")] }

def ex_25b : Datum :=
  { id := "baker2014_25b"
    source := ⟨"baker-2014", "(25b)"⟩
    language := "east2774"
    primaryText := "mə-ŋən ləɣə əllə juɣ kanŋa aməɣaloɣ."
    glossedWords := [⟨['m', 'ə', '-', 'ŋ', 'ə', 'n'], ['w', 'e', '-', 'E', 'R', 'G'], [⟨['m', 'ə'], ['w', 'e'], none⟩, ⟨['ŋ', 'ə', 'n'], ['E', 'R', 'G'], some '-'⟩]⟩, ⟨['l', 'ə', 'ɣ', 'ə'], ['t', 'h', 'e', 'm'], [⟨['l', 'ə', 'ɣ', 'ə'], ['t', 'h', 'e', 'm'], none⟩]⟩, ⟨['ə', 'l', 'l', 'ə'], ['l', 'a', 'r', 'g', 'e'], [⟨['ə', 'l', 'l', 'ə'], ['l', 'a', 'r', 'g', 'e'], none⟩]⟩, ⟨['j', 'u', 'ɣ'], ['t', 'r', 'e', 'e'], [⟨['j', 'u', 'ɣ'], ['t', 'r', 'e', 'e'], none⟩]⟩, ⟨['k', 'a', 'n', 'ŋ', 'a'], ['b', 'e', 's', 'i', 'd', 'e'], [⟨['k', 'a', 'n', 'ŋ', 'a'], ['b', 'e', 's', 'i', 'd', 'e'], none⟩]⟩, ⟨['a', 'm', 'ə', 'ɣ', 'a', 'l', 'o', 'ɣ'], ['p', 'u', 't', '-', 'P', 'S', 'T', '-', '3', 'P', 'L', '.', 'O', 'B', 'J', '.', '1', 'P', 'L', '.', 'S', 'B', 'J'], []⟩]
    judgment := .acceptable
    spans := [⟨0, 1, "agent", none⟩, ⟨1, 1, "theme", none⟩]
    paperFeatures := [("construction", "transitive, object shifted")] }

def all : List Datum := [ex_2a, ex_8a_work, ex_8a_sing, ex_8b_ripen, ex_8b_die, ex_9a, ex_9b, ex_9b_abs, ex_10, ex_11, ex_20a, ex_20a_erg, ex_20b, ex_20b_erg, ex_20c, ex_34a, ex_34a_erg, ex_34b, ex_44a, ex_45a, ex_45a_abs, ex_45b, ex_45b_abs, ex_46, ex_51, ex_22, ex_30a, ex_30b, ex_24a, ex_24b, ex_24b_bare, ex_25a, ex_25b]

/-- The constructions whose case the paper derives. -/
inductive Construction where
  /-- unergative: an intransitive verb with an agent -/
  | unergative
  /-- unaccusative: an intransitive verb with a theme -/
  | unaccusative
  /-- transitive: a verb with an agent and an object, the object inside VP -/
  | transitive
  /-- transitive, object shifted: a verb with an agent and an object, the object outside VP -/
  | shiftedTransitive
  /-- ditransitive: a verb with an agent and two objects -/
  | ditransitive
  /-- applicative of unergative: an unergative verb with an applied argument -/
  | unergativeApplicative
  /-- applicative of unaccusative: an unaccusative verb with an applied argument -/
  | unaccusativeApplicative
  /-- applicative of transitive: a transitive verb with an applied argument -/
  | transitiveApplicative
  /-- causative of transitive: the causative of a transitive verb -/
  | transitiveCausative
  /-- reciprocal of ditransitive: a ditransitive verb with the reciprocal suffix -/
  | ditransitiveReciprocal
  /-- dyadic unaccusative: a verb with two internal arguments and no agent, such as 'want' -/
  | dyadicUnaccusative
  /-- applicative of dyadic unaccusative: a dyadic unaccusative with an applied argument -/
  | dyadicUnaccusativeApplicative
  /-- light verb, active: the Korean light verb 'do' with a noun and its two objects -/
  | lightVerbActive
  /-- light verb, passive: the passive of the same -/
  | lightVerbPassive
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `construction`. -/
def construction (e : Datum) : Option Construction :=
  e.parse? "construction" [("unergative", .unergative), ("unaccusative", .unaccusative), ("transitive", .transitive),
    ("transitive, object shifted", .shiftedTransitive), ("ditransitive", .ditransitive),
    ("applicative of unergative", .unergativeApplicative),
    ("applicative of unaccusative", .unaccusativeApplicative),
    ("applicative of transitive", .transitiveApplicative),
    ("causative of transitive", .transitiveCausative),
    ("reciprocal of ditransitive", .ditransitiveReciprocal),
    ("dyadic unaccusative", .dyadicUnaccusative),
    ("applicative of dyadic unaccusative", .dyadicUnaccusativeApplicative),
    ("light verb, active", .lightVerbActive), ("light verb, passive", .lightVerbPassive)]

/-- The noun phrases of a clause, each marked on the words that show its case. -/
inductive SpanLabel where
  /-- agent: the external argument -/
  | agent
  /-- experiencer: the higher argument of a dyadic unaccusative, an experiencer or a source -/
  | experiencer
  /-- goal: the higher of two objects: a goal, a source, an applied argument or a causee -/
  | goal
  /-- theme: the lowest argument of the verb -/
  | theme
  /-- noun: the noun a light verb combines with -/
  | noun
  deriving DecidableEq, Repr, Fintype

/-- The label of a span, where it is a declared one. -/
def label? (p : Datum.Span) : Option SpanLabel :=
  List.lookup p.label [("agent", .agent), ("experiencer", .experiencer), ("goal", .goal), ("theme", .theme), ("noun", .noun)]

/-- The examples of the file. -/
inductive Example where
  | ex_2a
  | ex_8a_work
  | ex_8a_sing
  | ex_8b_ripen
  | ex_8b_die
  | ex_9a
  | ex_9b
  | ex_9b_abs
  | ex_10
  | ex_11
  | ex_20a
  | ex_20a_erg
  | ex_20b
  | ex_20b_erg
  | ex_20c
  | ex_34a
  | ex_34a_erg
  | ex_34b
  | ex_44a
  | ex_45a
  | ex_45a_abs
  | ex_45b
  | ex_45b_abs
  | ex_46
  | ex_51
  | ex_22
  | ex_30a
  | ex_30b
  | ex_24a
  | ex_24b
  | ex_24b_bare
  | ex_25a
  | ex_25b
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_2a, .ex_8a_work, .ex_8a_sing, .ex_8b_ripen, .ex_8b_die, .ex_9a, .ex_9b, .ex_9b_abs,
    .ex_10, .ex_11, .ex_20a, .ex_20a_erg, .ex_20b, .ex_20b_erg, .ex_20c, .ex_34a, .ex_34a_erg,
    .ex_34b, .ex_44a, .ex_45a, .ex_45a_abs, .ex_45b, .ex_45b_abs, .ex_46, .ex_51, .ex_22, .ex_30a,
    .ex_30b, .ex_24a, .ex_24b, .ex_24b_bare, .ex_25a, .ex_25b]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_2a => _root_.Baker2014.Examples.ex_2a
  | .ex_8a_work => _root_.Baker2014.Examples.ex_8a_work
  | .ex_8a_sing => _root_.Baker2014.Examples.ex_8a_sing
  | .ex_8b_ripen => _root_.Baker2014.Examples.ex_8b_ripen
  | .ex_8b_die => _root_.Baker2014.Examples.ex_8b_die
  | .ex_9a => _root_.Baker2014.Examples.ex_9a
  | .ex_9b => _root_.Baker2014.Examples.ex_9b
  | .ex_9b_abs => _root_.Baker2014.Examples.ex_9b_abs
  | .ex_10 => _root_.Baker2014.Examples.ex_10
  | .ex_11 => _root_.Baker2014.Examples.ex_11
  | .ex_20a => _root_.Baker2014.Examples.ex_20a
  | .ex_20a_erg => _root_.Baker2014.Examples.ex_20a_erg
  | .ex_20b => _root_.Baker2014.Examples.ex_20b
  | .ex_20b_erg => _root_.Baker2014.Examples.ex_20b_erg
  | .ex_20c => _root_.Baker2014.Examples.ex_20c
  | .ex_34a => _root_.Baker2014.Examples.ex_34a
  | .ex_34a_erg => _root_.Baker2014.Examples.ex_34a_erg
  | .ex_34b => _root_.Baker2014.Examples.ex_34b
  | .ex_44a => _root_.Baker2014.Examples.ex_44a
  | .ex_45a => _root_.Baker2014.Examples.ex_45a
  | .ex_45a_abs => _root_.Baker2014.Examples.ex_45a_abs
  | .ex_45b => _root_.Baker2014.Examples.ex_45b
  | .ex_45b_abs => _root_.Baker2014.Examples.ex_45b_abs
  | .ex_46 => _root_.Baker2014.Examples.ex_46
  | .ex_51 => _root_.Baker2014.Examples.ex_51
  | .ex_22 => _root_.Baker2014.Examples.ex_22
  | .ex_30a => _root_.Baker2014.Examples.ex_30a
  | .ex_30b => _root_.Baker2014.Examples.ex_30b
  | .ex_24a => _root_.Baker2014.Examples.ex_24a
  | .ex_24b => _root_.Baker2014.Examples.ex_24b
  | .ex_24b_bare => _root_.Baker2014.Examples.ex_24b_bare
  | .ex_25a => _root_.Baker2014.Examples.ex_25a
  | .ex_25b => _root_.Baker2014.Examples.ex_25b

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Baker2014.Examples.all := rfl

/-- The value the example records under `construction`. -/
def Example.construction : Example → Option Construction
  | .ex_2a => some .transitive
  | .ex_8a_work => some .unergative
  | .ex_8a_sing => some .unergative
  | .ex_8b_ripen => some .unaccusative
  | .ex_8b_die => some .unaccusative
  | .ex_9a => some .unergativeApplicative
  | .ex_9b => some .unaccusativeApplicative
  | .ex_9b_abs => some .unaccusativeApplicative
  | .ex_10 => some .ditransitiveReciprocal
  | .ex_11 => some .dyadicUnaccusative
  | .ex_20a => some .ditransitive
  | .ex_20a_erg => some .ditransitive
  | .ex_20b => some .ditransitive
  | .ex_20b_erg => some .ditransitive
  | .ex_20c => some .transitiveCausative
  | .ex_34a => some .dyadicUnaccusative
  | .ex_34a_erg => some .dyadicUnaccusative
  | .ex_34b => some .dyadicUnaccusative
  | .ex_44a => some .transitiveApplicative
  | .ex_45a => some .unaccusativeApplicative
  | .ex_45a_abs => some .unaccusativeApplicative
  | .ex_45b => some .unaccusativeApplicative
  | .ex_45b_abs => some .unaccusativeApplicative
  | .ex_46 => some .unaccusativeApplicative
  | .ex_51 => some .dyadicUnaccusativeApplicative
  | .ex_22 => some .ditransitive
  | .ex_30a => some .lightVerbActive
  | .ex_30b => some .lightVerbPassive
  | .ex_24a => some .transitive
  | .ex_24b => some .shiftedTransitive
  | .ex_24b_bare => some .shiftedTransitive
  | .ex_25a => some .transitive
  | .ex_25b => some .shiftedTransitive

theorem Example.construction_datum :
    ∀ x : Example, _root_.Baker2014.Examples.construction x.datum = x.construction := by
  decide +kernel

end Baker2014.Examples
