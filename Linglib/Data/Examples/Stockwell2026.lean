module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Stockwell2026` — typed example data

Auto-generated from `Linglib/Data/Examples/Stockwell2026.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Stockwell2026.Examples`.
-/

@[expose] public section

namespace Stockwell2026.Examples

def ex_1a : Datum :=
  { id := "stockwell2026_1a"
    source := ⟨"stockwell-2026", "(1a)"⟩
    language := "stan1293"
    primaryText := "Chris didn't come, but I don't know why not."
    glossedWords := [⟨['C', 'h', 'r', 'i', 's'], [], [⟨['C', 'h', 'r', 'i', 's'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['c', 'o', 'm', 'e', ','], [], [⟨['c', 'o', 'm', 'e'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '.'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "come"⟩, ⟨2, 1, "negated", some "come"⟩, ⟨2, 1, "questioned", some "come"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_1b : Datum :=
  { id := "stockwell2026_1b"
    source := ⟨"stockwell-2026", "(1b)"⟩
    language := "stan1293"
    primaryText := "I don't like beans. Why not?"
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['l', 'i', 'k', 'e'], [], [⟨['l', 'i', 'k', 'e'], [], none⟩]⟩, ⟨['b', 'e', 'a', 'n', 's', '.'], [], [⟨['b', 'e', 'a', 'n', 's'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "like"⟩, ⟨2, 1, "negated", some "like"⟩, ⟨2, 1, "questioned", some "like"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_1c : Datum :=
  { id := "stockwell2026_1c"
    source := ⟨"stockwell-2026", "(1c)"⟩
    language := "stan1293"
    primaryText := "I suspected Sam wouldn't come, but I can't recall why not."
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['s', 'u', 's', 'p', 'e', 'c', 't', 'e', 'd'], [], [⟨['s', 'u', 's', 'p', 'e', 'c', 't', 'e', 'd'], [], none⟩]⟩, ⟨['S', 'a', 'm'], [], [⟨['S', 'a', 'm'], [], none⟩]⟩, ⟨['w', 'o', 'u', 'l', 'd', 'n', '\'', 't'], [], [⟨['w', 'o', 'u', 'l', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['c', 'o', 'm', 'e', ','], [], [⟨['c', 'o', 'm', 'e'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['c', 'a', 'n', '\'', 't'], [], [⟨['c', 'a', 'n', '\'', 't'], [], none⟩]⟩, ⟨['r', 'e', 'c', 'a', 'l', 'l'], [], [⟨['r', 'e', 'c', 'a', 'l', 'l'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '.'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "suspect"⟩, ⟨4, 1, "clause", some "come"⟩, ⟨4, 1, "negated", some "come"⟩, ⟨4, 1, "source", some "come"⟩, ⟨4, 1, "questioned", some "come"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_1d : Datum :=
  { id := "stockwell2026_1d"
    source := ⟨"stockwell-2026", "(1d)"⟩
    language := "stan1293"
    primaryText := "Either hand in your homework on time, or explain why not."
    glossedWords := [⟨['E', 'i', 't', 'h', 'e', 'r'], [], [⟨['E', 'i', 't', 'h', 'e', 'r'], [], none⟩]⟩, ⟨['h', 'a', 'n', 'd'], [], [⟨['h', 'a', 'n', 'd'], [], none⟩]⟩, ⟨['i', 'n'], [], [⟨['i', 'n'], [], none⟩]⟩, ⟨['y', 'o', 'u', 'r'], [], [⟨['y', 'o', 'u', 'r'], [], none⟩]⟩, ⟨['h', 'o', 'm', 'e', 'w', 'o', 'r', 'k'], [], [⟨['h', 'o', 'm', 'e', 'w', 'o', 'r', 'k'], [], none⟩]⟩, ⟨['o', 'n'], [], [⟨['o', 'n'], [], none⟩]⟩, ⟨['t', 'i', 'm', 'e', ','], [], [⟨['t', 'i', 'm', 'e'], [], none⟩]⟩, ⟨['o', 'r'], [], [⟨['o', 'r'], [], none⟩]⟩, ⟨['e', 'x', 'p', 'l', 'a', 'i', 'n'], [], [⟨['e', 'x', 'p', 'l', 'a', 'i', 'n'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '.'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 2, "clause", some "handIn"⟩, ⟨1, 2, "negated", some "handIn"⟩, ⟨1, 2, "questioned", some "handIn"⟩]
    paperFeatures := [("negation", "disjunction"), ("remnant", "why not"), ("reading", "negative")] }

def ex_8 : Datum :=
  { id := "stockwell2026_8"
    source := ⟨"stockwell-2026", "(8)"⟩
    language := "stan1293"
    primaryText := "John didn't leave, but I don't know why not."
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['l', 'e', 'a', 'v', 'e', ','], [], [⟨['l', 'e', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '.'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "leave"⟩, ⟨2, 1, "negated", some "leave"⟩, ⟨2, 1, "questioned", some "leave"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_9 : Datum :=
  { id := "stockwell2026_9"
    source := ⟨"stockwell-2026", "(9)"⟩
    language := "stan1293"
    primaryText := "John left, but I don't know why not."
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['l', 'e', 'f', 't', ','], [], [⟨['l', 'e', 'f', 't'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '.'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨1, 1, "clause", some "leave"⟩, ⟨1, 1, "questioned", some "leave"⟩]
    paperFeatures := [("remnant", "why not"), ("reading", "negative")] }

def ex_10b : Datum :=
  { id := "stockwell2026_10b"
    source := ⟨"stockwell-2026", "(10b)"⟩
    language := "stan1293"
    primaryText := "I thought she would arrive on time. Do you know why she didn't?"
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['t', 'h', 'o', 'u', 'g', 'h', 't'], [], [⟨['t', 'h', 'o', 'u', 'g', 'h', 't'], [], none⟩]⟩, ⟨['s', 'h', 'e'], [], [⟨['s', 'h', 'e'], [], none⟩]⟩, ⟨['w', 'o', 'u', 'l', 'd'], [], [⟨['w', 'o', 'u', 'l', 'd'], [], none⟩]⟩, ⟨['a', 'r', 'r', 'i', 'v', 'e'], [], [⟨['a', 'r', 'r', 'i', 'v', 'e'], [], none⟩]⟩, ⟨['o', 'n'], [], [⟨['o', 'n'], [], none⟩]⟩, ⟨['t', 'i', 'm', 'e', '.'], [], [⟨['t', 'i', 'm', 'e'], [], none⟩]⟩, ⟨['D', 'o'], [], [⟨['D', 'o'], [], none⟩]⟩, ⟨['y', 'o', 'u'], [], [⟨['y', 'o', 'u'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['s', 'h', 'e'], [], [⟨['s', 'h', 'e'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't', '?'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩]
    context := "I'm very disappointed by Mary."
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "think"⟩, ⟨4, 1, "clause", some "arrive"⟩, ⟨4, 1, "source", some "arrive"⟩, ⟨4, 1, "questioned", some "arrive"⟩]
    paperFeatures := [("remnant", "why VPE"), ("reading", "negative")] }

def ex_10c : Datum :=
  { id := "stockwell2026_10c"
    source := ⟨"stockwell-2026", "(10c)"⟩
    language := "stan1293"
    primaryText := "I thought she would arrive on time. Do you know why not?"
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['t', 'h', 'o', 'u', 'g', 'h', 't'], [], [⟨['t', 'h', 'o', 'u', 'g', 'h', 't'], [], none⟩]⟩, ⟨['s', 'h', 'e'], [], [⟨['s', 'h', 'e'], [], none⟩]⟩, ⟨['w', 'o', 'u', 'l', 'd'], [], [⟨['w', 'o', 'u', 'l', 'd'], [], none⟩]⟩, ⟨['a', 'r', 'r', 'i', 'v', 'e'], [], [⟨['a', 'r', 'r', 'i', 'v', 'e'], [], none⟩]⟩, ⟨['o', 'n'], [], [⟨['o', 'n'], [], none⟩]⟩, ⟨['t', 'i', 'm', 'e', '.'], [], [⟨['t', 'i', 'm', 'e'], [], none⟩]⟩, ⟨['D', 'o'], [], [⟨['D', 'o'], [], none⟩]⟩, ⟨['y', 'o', 'u'], [], [⟨['y', 'o', 'u'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    context := "I'm very disappointed by Mary."
    judgment := .ungrammatical
    spans := [⟨1, 1, "clause", some "think"⟩, ⟨4, 1, "clause", some "arrive"⟩, ⟨4, 1, "source", some "arrive"⟩, ⟨4, 1, "questioned", some "arrive"⟩]
    paperFeatures := [("remnant", "why not"), ("reading", "negative")] }

def fn2_who : Datum :=
  { id := "stockwell2026_fn2_who"
    source := ⟨"stockwell-2026", "fn. 2 (i)"⟩
    language := "stan1293"
    primaryText := "I thought Mary would arrive on time. Do you know who with?"
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['t', 'h', 'o', 'u', 'g', 'h', 't'], [], [⟨['t', 'h', 'o', 'u', 'g', 'h', 't'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'o', 'u', 'l', 'd'], [], [⟨['w', 'o', 'u', 'l', 'd'], [], none⟩]⟩, ⟨['a', 'r', 'r', 'i', 'v', 'e'], [], [⟨['a', 'r', 'r', 'i', 'v', 'e'], [], none⟩]⟩, ⟨['o', 'n'], [], [⟨['o', 'n'], [], none⟩]⟩, ⟨['t', 'i', 'm', 'e', '.'], [], [⟨['t', 'i', 'm', 'e'], [], none⟩]⟩, ⟨['D', 'o'], [], [⟨['D', 'o'], [], none⟩]⟩, ⟨['y', 'o', 'u'], [], [⟨['y', 'o', 'u'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'o'], [], [⟨['w', 'h', 'o'], [], none⟩]⟩, ⟨['w', 'i', 't', 'h', '?'], [], [⟨['w', 'i', 't', 'h'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "think"⟩, ⟨4, 1, "clause", some "arrive"⟩, ⟨4, 1, "source", some "arrive"⟩, ⟨4, 1, "questioned", some "arrive"⟩]
    paperFeatures := [("remnant", "wh"), ("reading", "positive")] }

def fn2_when : Datum :=
  { id := "stockwell2026_fn2_when"
    source := ⟨"stockwell-2026", "fn. 2 (i)"⟩
    language := "stan1293"
    primaryText := "I thought Mary would arrive on time. Do you know when exactly?"
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['t', 'h', 'o', 'u', 'g', 'h', 't'], [], [⟨['t', 'h', 'o', 'u', 'g', 'h', 't'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'o', 'u', 'l', 'd'], [], [⟨['w', 'o', 'u', 'l', 'd'], [], none⟩]⟩, ⟨['a', 'r', 'r', 'i', 'v', 'e'], [], [⟨['a', 'r', 'r', 'i', 'v', 'e'], [], none⟩]⟩, ⟨['o', 'n'], [], [⟨['o', 'n'], [], none⟩]⟩, ⟨['t', 'i', 'm', 'e', '.'], [], [⟨['t', 'i', 'm', 'e'], [], none⟩]⟩, ⟨['D', 'o'], [], [⟨['D', 'o'], [], none⟩]⟩, ⟨['y', 'o', 'u'], [], [⟨['y', 'o', 'u'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'e', 'n'], [], [⟨['w', 'h', 'e', 'n'], [], none⟩]⟩, ⟨['e', 'x', 'a', 'c', 't', 'l', 'y', '?'], [], [⟨['e', 'x', 'a', 'c', 't', 'l', 'y'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "think"⟩, ⟨4, 1, "clause", some "arrive"⟩, ⟨4, 1, "source", some "arrive"⟩, ⟨4, 1, "questioned", some "arrive"⟩]
    paperFeatures := [("remnant", "wh"), ("reading", "positive")] }

def ex_11 : Datum :=
  { id := "stockwell2026_11"
    source := ⟨"stockwell-2026", "(11)"⟩
    language := "stan1293"
    primaryText := "John didn't leave. Why not?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['l', 'e', 'a', 'v', 'e', '.'], [], [⟨['l', 'e', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "leave"⟩, ⟨2, 1, "negated", some "leave"⟩, ⟨2, 1, "questioned", some "leave"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_11_double : Datum :=
  { id := "stockwell2026_11_double"
    source := ⟨"stockwell-2026", "(11)"⟩
    language := "stan1293"
    primaryText := "John didn't leave. Why not?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['l', 'e', 'a', 'v', 'e', '.'], [], [⟨['l', 'e', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .unacceptable
    spans := [⟨2, 1, "clause", some "leave"⟩, ⟨2, 1, "negated", some "leave"⟩, ⟨2, 1, "questioned", some "leave"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "positive")] }

def ex_12 : Datum :=
  { id := "stockwell2026_12"
    source := ⟨"stockwell-2026", "(12)"⟩
    language := "stan1293"
    primaryText := "John didn't leave. Why?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['l', 'e', 'a', 'v', 'e', '.'], [], [⟨['l', 'e', 'a', 'v', 'e'], [], none⟩]⟩, ⟨['W', 'h', 'y', '?'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "leave"⟩, ⟨2, 1, "negated", some "leave"⟩, ⟨2, 1, "questioned", some "leave"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "wh"), ("reading", "negative")] }

def ex_13R : Datum :=
  { id := "stockwell2026_13R"
    source := ⟨"stockwell-2026", "(13) R"⟩
    language := "stan1293"
    primaryText := "John didn't tell Mary he was going. Why?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['t', 'e', 'l', 'l'], [], [⟨['t', 'e', 'l', 'l'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['h', 'e'], [], [⟨['h', 'e'], [], none⟩]⟩, ⟨['w', 'a', 's'], [], [⟨['w', 'a', 's'], [], none⟩]⟩, ⟨['g', 'o', 'i', 'n', 'g', '.'], [], [⟨['g', 'o', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['W', 'h', 'y', '?'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "tell"⟩, ⟨6, 1, "clause", some "go"⟩, ⟨2, 1, "negated", some "tell"⟩, ⟨2, 1, "questioned", some "tell"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "wh"), ("reading", "negative")] }

def ex_13Rp : Datum :=
  { id := "stockwell2026_13Rp"
    source := ⟨"stockwell-2026", "(13) R′"⟩
    language := "stan1293"
    primaryText := "John didn't tell Mary he was going. Why not?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['t', 'e', 'l', 'l'], [], [⟨['t', 'e', 'l', 'l'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['h', 'e'], [], [⟨['h', 'e'], [], none⟩]⟩, ⟨['w', 'a', 's'], [], [⟨['w', 'a', 's'], [], none⟩]⟩, ⟨['g', 'o', 'i', 'n', 'g', '.'], [], [⟨['g', 'o', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "tell"⟩, ⟨6, 1, "clause", some "go"⟩, ⟨2, 1, "negated", some "tell"⟩, ⟨2, 1, "questioned", some "tell"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_14R_tell : Datum :=
  { id := "stockwell2026_14R_tell"
    source := ⟨"stockwell-2026", "(14) R"⟩
    language := "stan1293"
    primaryText := "John told Mary he didn't go. Why?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['t', 'o', 'l', 'd'], [], [⟨['t', 'o', 'l', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['h', 'e'], [], [⟨['h', 'e'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['g', 'o', '.'], [], [⟨['g', 'o'], [], none⟩]⟩, ⟨['W', 'h', 'y', '?'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩]
    context := "In truth, John went to the party."
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "tell"⟩, ⟨5, 1, "clause", some "go"⟩, ⟨5, 1, "negated", some "go"⟩, ⟨1, 1, "questioned", some "tell"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "wh"), ("reading", "positive")] }

def ex_14R_go : Datum :=
  { id := "stockwell2026_14R_go"
    source := ⟨"stockwell-2026", "(14) R"⟩
    language := "stan1293"
    primaryText := "John told Mary he didn't go. Why?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['t', 'o', 'l', 'd'], [], [⟨['t', 'o', 'l', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['h', 'e'], [], [⟨['h', 'e'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['g', 'o', '.'], [], [⟨['g', 'o'], [], none⟩]⟩, ⟨['W', 'h', 'y', '?'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩]
    context := "In truth, John went to the party."
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "tell"⟩, ⟨5, 1, "clause", some "go"⟩, ⟨5, 1, "negated", some "go"⟩, ⟨5, 1, "questioned", some "go"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "wh"), ("reading", "negative")] }

def ex_14Rp_tell : Datum :=
  { id := "stockwell2026_14Rp_tell"
    source := ⟨"stockwell-2026", "(14) R′"⟩
    language := "stan1293"
    primaryText := "John told Mary he didn't go. Why not?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['t', 'o', 'l', 'd'], [], [⟨['t', 'o', 'l', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['h', 'e'], [], [⟨['h', 'e'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['g', 'o', '.'], [], [⟨['g', 'o'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    context := "In truth, John went to the party."
    judgment := .ungrammatical
    spans := [⟨1, 1, "clause", some "tell"⟩, ⟨5, 1, "clause", some "go"⟩, ⟨5, 1, "negated", some "go"⟩, ⟨1, 1, "questioned", some "tell"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "positive")] }

def ex_14Rp_go : Datum :=
  { id := "stockwell2026_14Rp_go"
    source := ⟨"stockwell-2026", "(14) R′"⟩
    language := "stan1293"
    primaryText := "John told Mary he didn't go. Why not?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['t', 'o', 'l', 'd'], [], [⟨['t', 'o', 'l', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['h', 'e'], [], [⟨['h', 'e'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['g', 'o', '.'], [], [⟨['g', 'o'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    context := "In truth, John went to the party."
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "tell"⟩, ⟨5, 1, "clause", some "go"⟩, ⟨5, 1, "negated", some "go"⟩, ⟨5, 1, "questioned", some "go"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_15R_tell : Datum :=
  { id := "stockwell2026_15R_tell"
    source := ⟨"stockwell-2026", "(15) R"⟩
    language := "stan1293"
    primaryText := "John told Mary who didn't go. Why?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['t', 'o', 'l', 'd'], [], [⟨['t', 'o', 'l', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'h', 'o'], [], [⟨['w', 'h', 'o'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['g', 'o', '.'], [], [⟨['g', 'o'], [], none⟩]⟩, ⟨['W', 'h', 'y', '?'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "tell"⟩, ⟨5, 1, "clause", some "go"⟩, ⟨5, 1, "negated", some "go"⟩, ⟨5, 1, "island", some "go"⟩, ⟨1, 1, "questioned", some "tell"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "wh"), ("reading", "positive")] }

def ex_15R_go : Datum :=
  { id := "stockwell2026_15R_go"
    source := ⟨"stockwell-2026", "(15) R"⟩
    language := "stan1293"
    primaryText := "John told Mary who didn't go. Why?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['t', 'o', 'l', 'd'], [], [⟨['t', 'o', 'l', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'h', 'o'], [], [⟨['w', 'h', 'o'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['g', 'o', '.'], [], [⟨['g', 'o'], [], none⟩]⟩, ⟨['W', 'h', 'y', '?'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨1, 1, "clause", some "tell"⟩, ⟨5, 1, "clause", some "go"⟩, ⟨5, 1, "negated", some "go"⟩, ⟨5, 1, "island", some "go"⟩, ⟨5, 1, "questioned", some "go"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "wh"), ("reading", "negative")] }

def ex_15Rp_tell : Datum :=
  { id := "stockwell2026_15Rp_tell"
    source := ⟨"stockwell-2026", "(15) R′"⟩
    language := "stan1293"
    primaryText := "John told Mary who didn't go. Why not?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['t', 'o', 'l', 'd'], [], [⟨['t', 'o', 'l', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'h', 'o'], [], [⟨['w', 'h', 'o'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['g', 'o', '.'], [], [⟨['g', 'o'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨1, 1, "clause", some "tell"⟩, ⟨5, 1, "clause", some "go"⟩, ⟨5, 1, "negated", some "go"⟩, ⟨5, 1, "island", some "go"⟩, ⟨1, 1, "questioned", some "tell"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "positive")] }

def ex_15Rp_go : Datum :=
  { id := "stockwell2026_15Rp_go"
    source := ⟨"stockwell-2026", "(15) R′"⟩
    language := "stan1293"
    primaryText := "John told Mary who didn't go. Why not?"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['t', 'o', 'l', 'd'], [], [⟨['t', 'o', 'l', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'h', 'o'], [], [⟨['w', 'h', 'o'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['g', 'o', '.'], [], [⟨['g', 'o'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨1, 1, "clause", some "tell"⟩, ⟨5, 1, "clause", some "go"⟩, ⟨5, 1, "negated", some "go"⟩, ⟨5, 1, "island", some "go"⟩, ⟨5, 1, "questioned", some "go"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_16 : Datum :=
  { id := "stockwell2026_16"
    source := ⟨"stockwell-2026", "(16)"⟩
    language := "stan1293"
    primaryText := "Is Alfonso not coming to the party? No."
    glossedWords := [⟨['I', 's'], [], [⟨['I', 's'], [], none⟩]⟩, ⟨['A', 'l', 'f', 'o', 'n', 's', 'o'], [], [⟨['A', 'l', 'f', 'o', 'n', 's', 'o'], [], none⟩]⟩, ⟨['n', 'o', 't'], [], [⟨['n', 'o', 't'], [], none⟩]⟩, ⟨['c', 'o', 'm', 'i', 'n', 'g'], [], [⟨['c', 'o', 'm', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['t', 'h', 'e'], [], [⟨['t', 'h', 'e'], [], none⟩]⟩, ⟨['p', 'a', 'r', 't', 'y', '?'], [], [⟨['p', 'a', 'r', 't', 'y'], [], none⟩]⟩, ⟨['N', 'o', '.'], [], [⟨['N', 'o'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨3, 1, "clause", some "come"⟩, ⟨3, 1, "negated", some "come"⟩, ⟨3, 1, "questioned", some "come"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "no"), ("reading", "negative")] }

def ex_21_double : Datum :=
  { id := "stockwell2026_21_double"
    source := ⟨"stockwell-2026", "(21)"⟩
    language := "stan1293"
    primaryText := "Is Alfonso not coming to the party? No."
    glossedWords := [⟨['I', 's'], [], [⟨['I', 's'], [], none⟩]⟩, ⟨['A', 'l', 'f', 'o', 'n', 's', 'o'], [], [⟨['A', 'l', 'f', 'o', 'n', 's', 'o'], [], none⟩]⟩, ⟨['n', 'o', 't'], [], [⟨['n', 'o', 't'], [], none⟩]⟩, ⟨['c', 'o', 'm', 'i', 'n', 'g'], [], [⟨['c', 'o', 'm', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['t', 'h', 'e'], [], [⟨['t', 'h', 'e'], [], none⟩]⟩, ⟨['p', 'a', 'r', 't', 'y', '?'], [], [⟨['p', 'a', 'r', 't', 'y'], [], none⟩]⟩, ⟨['N', 'o', '.'], [], [⟨['N', 'o'], [], none⟩]⟩]
    judgment := .unacceptable
    spans := [⟨3, 1, "clause", some "come"⟩, ⟨3, 1, "negated", some "come"⟩, ⟨3, 1, "questioned", some "come"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "no"), ("reading", "positive")] }

def ex_23 : Datum :=
  { id := "stockwell2026_23"
    source := ⟨"stockwell-2026", "(23)"⟩
    language := "stan1293"
    primaryText := "Is Alfonso coming to the party? No."
    glossedWords := [⟨['I', 's'], [], [⟨['I', 's'], [], none⟩]⟩, ⟨['A', 'l', 'f', 'o', 'n', 's', 'o'], [], [⟨['A', 'l', 'f', 'o', 'n', 's', 'o'], [], none⟩]⟩, ⟨['c', 'o', 'm', 'i', 'n', 'g'], [], [⟨['c', 'o', 'm', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['t', 'h', 'e'], [], [⟨['t', 'h', 'e'], [], none⟩]⟩, ⟨['p', 'a', 'r', 't', 'y', '?'], [], [⟨['p', 'a', 'r', 't', 'y'], [], none⟩]⟩, ⟨['N', 'o', '.'], [], [⟨['N', 'o'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "come"⟩, ⟨2, 1, "questioned", some "come"⟩]
    paperFeatures := [("remnant", "no"), ("reading", "negative")] }

def ex_26b : Datum :=
  { id := "stockwell2026_26b"
    source := ⟨"stockwell-2026", "(26b)"⟩
    language := "stan1293"
    primaryText := "I know why Mary wants to move to LA, but I don't know why she doesn't."
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'a', 'n', 't', 's'], [], [⟨['w', 'a', 'n', 't', 's'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['m', 'o', 'v', 'e'], [], [⟨['m', 'o', 'v', 'e'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['L', 'A', ','], [], [⟨['L', 'A'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['s', 'h', 'e'], [], [⟨['s', 'h', 'e'], [], none⟩]⟩, ⟨['d', 'o', 'e', 's', 'n', '\'', 't', '.'], [], [⟨['d', 'o', 'e', 's', 'n', '\'', 't'], [], none⟩]⟩]
    context := "Mary is undecided about moving to LA. She's drawn up a list of pros and cons. I've seen her pros list but not her cons list."
    judgment := .acceptable
    spans := [⟨4, 1, "clause", some "want"⟩, ⟨4, 1, "questioned", some "want"⟩]
    paperFeatures := [("remnant", "why VPE"), ("reading", "negative")] }

def ex_26c : Datum :=
  { id := "stockwell2026_26c"
    source := ⟨"stockwell-2026", "(26c)"⟩
    language := "stan1293"
    primaryText := "I know why Mary wants to move to LA, but I don't know why not."
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'a', 'n', 't', 's'], [], [⟨['w', 'a', 'n', 't', 's'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['m', 'o', 'v', 'e'], [], [⟨['m', 'o', 'v', 'e'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['L', 'A', ','], [], [⟨['L', 'A'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '.'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    context := "Mary is undecided about moving to LA. She's drawn up a list of pros and cons. I've seen her pros list but not her cons list."
    judgment := .ungrammatical
    spans := [⟨4, 1, "clause", some "want"⟩, ⟨4, 1, "questioned", some "want"⟩]
    paperFeatures := [("remnant", "why not"), ("reading", "negative")] }

def fn7_when : Datum :=
  { id := "stockwell2026_fn7_when"
    source := ⟨"stockwell-2026", "fn. 7 (i)"⟩
    language := "stan1293"
    primaryText := "I know why Mary wants to move to LA, but I don't know when."
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'a', 'n', 't', 's'], [], [⟨['w', 'a', 'n', 't', 's'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['m', 'o', 'v', 'e'], [], [⟨['m', 'o', 'v', 'e'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['L', 'A', ','], [], [⟨['L', 'A'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'e', 'n', '.'], [], [⟨['w', 'h', 'e', 'n'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨4, 1, "clause", some "want"⟩, ⟨4, 1, "questioned", some "want"⟩]
    paperFeatures := [("remnant", "wh"), ("reading", "positive")] }

def fn7_who : Datum :=
  { id := "stockwell2026_fn7_who"
    source := ⟨"stockwell-2026", "fn. 7 (i)"⟩
    language := "stan1293"
    primaryText := "I know why Mary wants to move to LA, but I don't know who with."
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'a', 'n', 't', 's'], [], [⟨['w', 'a', 'n', 't', 's'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['m', 'o', 'v', 'e'], [], [⟨['m', 'o', 'v', 'e'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['L', 'A', ','], [], [⟨['L', 'A'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'o'], [], [⟨['w', 'h', 'o'], [], none⟩]⟩, ⟨['w', 'i', 't', 'h', '.'], [], [⟨['w', 'i', 't', 'h'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨4, 1, "clause", some "want"⟩, ⟨4, 1, "questioned", some "want"⟩]
    paperFeatures := [("remnant", "wh"), ("reading", "positive")] }

def fn7_long : Datum :=
  { id := "stockwell2026_fn7_long"
    source := ⟨"stockwell-2026", "fn. 7 (i)"⟩
    language := "stan1293"
    primaryText := "I know why Mary wants to move to LA, but I don't know for how long."
    glossedWords := [⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'a', 'n', 't', 's'], [], [⟨['w', 'a', 'n', 't', 's'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['m', 'o', 'v', 'e'], [], [⟨['m', 'o', 'v', 'e'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['L', 'A', ','], [], [⟨['L', 'A'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['h', 'o', 'w'], [], [⟨['h', 'o', 'w'], [], none⟩]⟩, ⟨['l', 'o', 'n', 'g', '.'], [], [⟨['l', 'o', 'n', 'g'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨4, 1, "clause", some "want"⟩, ⟨4, 1, "questioned", some "want"⟩]
    paperFeatures := [("remnant", "wh"), ("reading", "positive")] }

def fn8 : Datum :=
  { id := "stockwell2026_fn8"
    source := ⟨"stockwell-2026", "fn. 8 (i)"⟩
    language := "stan1293"
    primaryText := "John said Mary wasn't coming. No John said Mary wasn't coming. But he was lying, she is coming."
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['s', 'a', 'i', 'd'], [], [⟨['s', 'a', 'i', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'a', 's', 'n', '\'', 't'], [], [⟨['w', 'a', 's', 'n', '\'', 't'], [], none⟩]⟩, ⟨['c', 'o', 'm', 'i', 'n', 'g', '.'], [], [⟨['c', 'o', 'm', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['N', 'o'], [], [⟨['N', 'o'], [], none⟩]⟩, ⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['s', 'a', 'i', 'd'], [], [⟨['s', 'a', 'i', 'd'], [], none⟩]⟩, ⟨['M', 'a', 'r', 'y'], [], [⟨['M', 'a', 'r', 'y'], [], none⟩]⟩, ⟨['w', 'a', 's', 'n', '\'', 't'], [], [⟨['w', 'a', 's', 'n', '\'', 't'], [], none⟩]⟩, ⟨['c', 'o', 'm', 'i', 'n', 'g', '.'], [], [⟨['c', 'o', 'm', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['B', 'u', 't'], [], [⟨['B', 'u', 't'], [], none⟩]⟩, ⟨['h', 'e'], [], [⟨['h', 'e'], [], none⟩]⟩, ⟨['w', 'a', 's'], [], [⟨['w', 'a', 's'], [], none⟩]⟩, ⟨['l', 'y', 'i', 'n', 'g', ','], [], [⟨['l', 'y', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['s', 'h', 'e'], [], [⟨['s', 'h', 'e'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['c', 'o', 'm', 'i', 'n', 'g', '.'], [], [⟨['c', 'o', 'm', 'i', 'n', 'g'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "say"⟩, ⟨4, 1, "clause", some "come"⟩, ⟨4, 1, "negated", some "come"⟩, ⟨1, 1, "questioned", some "say"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "no"), ("reading", "positive")] }

def ex_31 : Datum :=
  { id := "stockwell2026_31"
    source := ⟨"stockwell-2026", "(31)"⟩
    language := "stan1293"
    primaryText := "John cooked beans for dinner, not lentils!"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['c', 'o', 'o', 'k', 'e', 'd'], [], [⟨['c', 'o', 'o', 'k', 'e', 'd'], [], none⟩]⟩, ⟨['b', 'e', 'a', 'n', 's'], [], [⟨['b', 'e', 'a', 'n', 's'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['d', 'i', 'n', 'n', 'e', 'r', ','], [], [⟨['d', 'i', 'n', 'n', 'e', 'r'], [], none⟩]⟩, ⟨['n', 'o', 't'], [], [⟨['n', 'o', 't'], [], none⟩]⟩, ⟨['l', 'e', 'n', 't', 'i', 'l', 's', '!'], [], [⟨['l', 'e', 'n', 't', 'i', 'l', 's'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "cook"⟩, ⟨1, 1, "questioned", some "cook"⟩]
    paperFeatures := [("remnant", "not XP"), ("reading", "negative")] }

def ex_32 : Datum :=
  { id := "stockwell2026_32"
    source := ⟨"stockwell-2026", "(32)"⟩
    language := "stan1293"
    primaryText := "John didn't cook lentils for dinner. No, John didn't cook chicken for dinner, not lentils!"
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['c', 'o', 'o', 'k'], [], [⟨['c', 'o', 'o', 'k'], [], none⟩]⟩, ⟨['l', 'e', 'n', 't', 'i', 'l', 's'], [], [⟨['l', 'e', 'n', 't', 'i', 'l', 's'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['d', 'i', 'n', 'n', 'e', 'r', '.'], [], [⟨['d', 'i', 'n', 'n', 'e', 'r'], [], none⟩]⟩, ⟨['N', 'o', ','], [], [⟨['N', 'o'], [], none⟩]⟩, ⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['c', 'o', 'o', 'k'], [], [⟨['c', 'o', 'o', 'k'], [], none⟩]⟩, ⟨['c', 'h', 'i', 'c', 'k', 'e', 'n'], [], [⟨['c', 'h', 'i', 'c', 'k', 'e', 'n'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['d', 'i', 'n', 'n', 'e', 'r', ','], [], [⟨['d', 'i', 'n', 'n', 'e', 'r'], [], none⟩]⟩, ⟨['n', 'o', 't'], [], [⟨['n', 'o', 't'], [], none⟩]⟩, ⟨['l', 'e', 'n', 't', 'i', 'l', 's', '!'], [], [⟨['l', 'e', 'n', 't', 'i', 'l', 's'], [], none⟩]⟩]
    context := "John almost always cooks both chicken and lentils for dinner. But last night he was feeling lazy and only cooked one."
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "cook"⟩, ⟨2, 1, "negated", some "cook"⟩, ⟨2, 1, "questioned", some "cook"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "not XP"), ("reading", "positive")] }

def ex_33 : Datum :=
  { id := "stockwell2026_33"
    source := ⟨"stockwell-2026", "(33)"⟩
    language := "stan1293"
    primaryText := "You said John cooked beans for dinner (but) not lentils."
    glossedWords := [⟨['Y', 'o', 'u'], [], [⟨['Y', 'o', 'u'], [], none⟩]⟩, ⟨['s', 'a', 'i', 'd'], [], [⟨['s', 'a', 'i', 'd'], [], none⟩]⟩, ⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['c', 'o', 'o', 'k', 'e', 'd'], [], [⟨['c', 'o', 'o', 'k', 'e', 'd'], [], none⟩]⟩, ⟨['b', 'e', 'a', 'n', 's'], [], [⟨['b', 'e', 'a', 'n', 's'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['d', 'i', 'n', 'n', 'e', 'r'], [], [⟨['d', 'i', 'n', 'n', 'e', 'r'], [], none⟩]⟩, ⟨['(', 'b', 'u', 't', ')'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['n', 'o', 't'], [], [⟨['n', 'o', 't'], [], none⟩]⟩, ⟨['l', 'e', 'n', 't', 'i', 'l', 's', '.'], [], [⟨['l', 'e', 'n', 't', 'i', 'l', 's'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "say"⟩, ⟨3, 1, "clause", some "cook"⟩, ⟨1, 1, "questioned", some "say"⟩]
    paperFeatures := [("remnant", "not XP"), ("reading", "negative")] }

def ex_36 : Datum :=
  { id := "stockwell2026_36"
    source := ⟨"stockwell-2026", "(36)"⟩
    language := "stan1293"
    primaryText := "John didn't cook beans for dinner, but I don't know why not."
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['d', 'i', 'd', 'n', '\'', 't'], [], [⟨['d', 'i', 'd', 'n', '\'', 't'], [], none⟩]⟩, ⟨['c', 'o', 'o', 'k'], [], [⟨['c', 'o', 'o', 'k'], [], none⟩]⟩, ⟨['b', 'e', 'a', 'n', 's'], [], [⟨['b', 'e', 'a', 'n', 's'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['d', 'i', 'n', 'n', 'e', 'r', ','], [], [⟨['d', 'i', 'n', 'n', 'e', 'r'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '.'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "cook"⟩, ⟨2, 1, "negated", some "cook"⟩, ⟨2, 1, "questioned", some "cook"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_38 : Datum :=
  { id := "stockwell2026_38"
    source := ⟨"stockwell-2026", "(38)"⟩
    language := "stan1293"
    primaryText := "John cooked a dish that wasn't made of beans for dinner, but I don't know why not."
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['c', 'o', 'o', 'k', 'e', 'd'], [], [⟨['c', 'o', 'o', 'k', 'e', 'd'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['d', 'i', 's', 'h'], [], [⟨['d', 'i', 's', 'h'], [], none⟩]⟩, ⟨['t', 'h', 'a', 't'], [], [⟨['t', 'h', 'a', 't'], [], none⟩]⟩, ⟨['w', 'a', 's', 'n', '\'', 't'], [], [⟨['w', 'a', 's', 'n', '\'', 't'], [], none⟩]⟩, ⟨['m', 'a', 'd', 'e'], [], [⟨['m', 'a', 'd', 'e'], [], none⟩]⟩, ⟨['o', 'f'], [], [⟨['o', 'f'], [], none⟩]⟩, ⟨['b', 'e', 'a', 'n', 's'], [], [⟨['b', 'e', 'a', 'n', 's'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['d', 'i', 'n', 'n', 'e', 'r', ','], [], [⟨['d', 'i', 'n', 'n', 'e', 'r'], [], none⟩]⟩, ⟨['b', 'u', 't'], [], [⟨['b', 'u', 't'], [], none⟩]⟩, ⟨['I'], [], [⟨['I'], [], none⟩]⟩, ⟨['d', 'o', 'n', '\'', 't'], [], [⟨['d', 'o', 'n', '\'', 't'], [], none⟩]⟩, ⟨['k', 'n', 'o', 'w'], [], [⟨['k', 'n', 'o', 'w'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '.'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    context := "John's cooking makes heavy use of beans."
    judgment := .ungrammatical
    spans := [⟨1, 1, "clause", some "cook"⟩, ⟨6, 2, "clause", some "makeOf"⟩, ⟨6, 2, "negated", some "makeOf"⟩, ⟨6, 2, "island", some "makeOf"⟩, ⟨6, 2, "questioned", some "makeOf"⟩]
    paperFeatures := [("negation", "not"), ("remnant", "why not"), ("reading", "negative")] }

def ex_39_nobody : Datum :=
  { id := "stockwell2026_39_nobody"
    source := ⟨"stockwell-2026", "(39)"⟩
    language := "stan1293"
    primaryText := "Nobody left. Why not?"
    glossedWords := [⟨['N', 'o', 'b', 'o', 'd', 'y'], [], [⟨['N', 'o', 'b', 'o', 'd', 'y'], [], none⟩]⟩, ⟨['l', 'e', 'f', 't', '.'], [], [⟨['l', 'e', 'f', 't'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨1, 1, "clause", some "leave"⟩, ⟨1, 1, "negated", some "leave"⟩, ⟨1, 1, "questioned", some "leave"⟩]
    paperFeatures := [("negation", "negative word"), ("tag", "neither"), ("remnant", "why not"), ("reading", "negative")] }

def ex_39_no : Datum :=
  { id := "stockwell2026_39_no"
    source := ⟨"stockwell-2026", "(39)"⟩
    language := "stan1293"
    primaryText := "No students left. Why not?"
    glossedWords := [⟨['N', 'o'], [], [⟨['N', 'o'], [], none⟩]⟩, ⟨['s', 't', 'u', 'd', 'e', 'n', 't', 's'], [], [⟨['s', 't', 'u', 'd', 'e', 'n', 't', 's'], [], none⟩]⟩, ⟨['l', 'e', 'f', 't', '.'], [], [⟨['l', 'e', 'f', 't'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "leave"⟩, ⟨2, 1, "negated", some "leave"⟩, ⟨2, 1, "questioned", some "leave"⟩]
    paperFeatures := [("negation", "negative word"), ("tag", "neither"), ("remnant", "why not"), ("reading", "negative")] }

def ex_39_never : Datum :=
  { id := "stockwell2026_39_never"
    source := ⟨"stockwell-2026", "(39)"⟩
    language := "stan1293"
    primaryText := "Chris never left. Why not?"
    glossedWords := [⟨['C', 'h', 'r', 'i', 's'], [], [⟨['C', 'h', 'r', 'i', 's'], [], none⟩]⟩, ⟨['n', 'e', 'v', 'e', 'r'], [], [⟨['n', 'e', 'v', 'e', 'r'], [], none⟩]⟩, ⟨['l', 'e', 'f', 't', '.'], [], [⟨['l', 'e', 'f', 't'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨2, 1, "clause", some "leave"⟩, ⟨2, 1, "negated", some "leave"⟩, ⟨2, 1, "questioned", some "leave"⟩]
    paperFeatures := [("negation", "negative word"), ("tag", "neither"), ("remnant", "why not"), ("reading", "negative")] }

def ex_40b : Datum :=
  { id := "stockwell2026_40b"
    source := ⟨"stockwell-2026", "(40b)"⟩
    language := "stan1293"
    primaryText := "Either the board grants the license by December 15, or it explains why not."
    glossedWords := [⟨['E', 'i', 't', 'h', 'e', 'r'], [], [⟨['E', 'i', 't', 'h', 'e', 'r'], [], none⟩]⟩, ⟨['t', 'h', 'e'], [], [⟨['t', 'h', 'e'], [], none⟩]⟩, ⟨['b', 'o', 'a', 'r', 'd'], [], [⟨['b', 'o', 'a', 'r', 'd'], [], none⟩]⟩, ⟨['g', 'r', 'a', 'n', 't', 's'], [], [⟨['g', 'r', 'a', 'n', 't', 's'], [], none⟩]⟩, ⟨['t', 'h', 'e'], [], [⟨['t', 'h', 'e'], [], none⟩]⟩, ⟨['l', 'i', 'c', 'e', 'n', 's', 'e'], [], [⟨['l', 'i', 'c', 'e', 'n', 's', 'e'], [], none⟩]⟩, ⟨['b', 'y'], [], [⟨['b', 'y'], [], none⟩]⟩, ⟨['D', 'e', 'c', 'e', 'm', 'b', 'e', 'r'], [], [⟨['D', 'e', 'c', 'e', 'm', 'b', 'e', 'r'], [], none⟩]⟩, ⟨['1', '5', ','], [], [⟨['1', '5'], [], none⟩]⟩, ⟨['o', 'r'], [], [⟨['o', 'r'], [], none⟩]⟩, ⟨['i', 't'], [], [⟨['i', 't'], [], none⟩]⟩, ⟨['e', 'x', 'p', 'l', 'a', 'i', 'n', 's'], [], [⟨['e', 'x', 'p', 'l', 'a', 'i', 'n', 's'], [], none⟩]⟩, ⟨['w', 'h', 'y'], [], [⟨['w', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '.'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .acceptable
    spans := [⟨3, 1, "clause", some "grant"⟩, ⟨3, 1, "negated", some "grant"⟩, ⟨3, 1, "questioned", some "grant"⟩]
    paperFeatures := [("negation", "disjunction"), ("remnant", "why not"), ("reading", "negative")] }

def fn12_atMostTwo : Datum :=
  { id := "stockwell2026_fn12_atMostTwo"
    source := ⟨"stockwell-2026", "fn. 12 (i)"⟩
    language := "stan1293"
    primaryText := "At most two students left. Why not?"
    glossedWords := [⟨['A', 't'], [], [⟨['A', 't'], [], none⟩]⟩, ⟨['m', 'o', 's', 't'], [], [⟨['m', 'o', 's', 't'], [], none⟩]⟩, ⟨['t', 'w', 'o'], [], [⟨['t', 'w', 'o'], [], none⟩]⟩, ⟨['s', 't', 'u', 'd', 'e', 'n', 't', 's'], [], [⟨['s', 't', 'u', 'd', 'e', 'n', 't', 's'], [], none⟩]⟩, ⟨['l', 'e', 'f', 't', '.'], [], [⟨['l', 'e', 'f', 't'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨4, 1, "clause", some "leave"⟩, ⟨4, 1, "negated", some "leave"⟩, ⟨4, 1, "questioned", some "leave"⟩]
    paperFeatures := [("negation", "downward entailing"), ("tag", "so"), ("remnant", "why not"), ("reading", "negative")] }

def fn12_few : Datum :=
  { id := "stockwell2026_fn12_few"
    source := ⟨"stockwell-2026", "fn. 12 (i)"⟩
    language := "stan1293"
    primaryText := "Few students left. Why not?"
    glossedWords := [⟨['F', 'e', 'w'], [], [⟨['F', 'e', 'w'], [], none⟩]⟩, ⟨['s', 't', 'u', 'd', 'e', 'n', 't', 's'], [], [⟨['s', 't', 'u', 'd', 'e', 'n', 't', 's'], [], none⟩]⟩, ⟨['l', 'e', 'f', 't', '.'], [], [⟨['l', 'e', 'f', 't'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨2, 1, "clause", some "leave"⟩, ⟨2, 1, "negated", some "leave"⟩, ⟨2, 1, "questioned", some "leave"⟩]
    paperFeatures := [("negation", "downward entailing"), ("tag", "so"), ("remnant", "why not"), ("reading", "negative")] }

def fn12_unhappy : Datum :=
  { id := "stockwell2026_fn12_unhappy"
    source := ⟨"stockwell-2026", "fn. 12 (iia)"⟩
    language := "stan1293"
    primaryText := "Sarah is unhappy. Why not?"
    glossedWords := [⟨['S', 'a', 'r', 'a', 'h'], [], [⟨['S', 'a', 'r', 'a', 'h'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['u', 'n', 'h', 'a', 'p', 'p', 'y', '.'], [], [⟨['u', 'n', 'h', 'a', 'p', 'p', 'y'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨2, 1, "clause", some "happy"⟩, ⟨2, 1, "negated", some "happy"⟩, ⟨2, 1, "questioned", some "happy"⟩]
    paperFeatures := [("negation", "lexical"), ("tag", "so"), ("remnant", "why not"), ("reading", "negative")] }

def fn12_lacks : Datum :=
  { id := "stockwell2026_fn12_lacks"
    source := ⟨"stockwell-2026", "fn. 12 (iib)"⟩
    language := "stan1293"
    primaryText := "Elliot lacks an excuse. Why not?"
    glossedWords := [⟨['E', 'l', 'l', 'i', 'o', 't'], [], [⟨['E', 'l', 'l', 'i', 'o', 't'], [], none⟩]⟩, ⟨['l', 'a', 'c', 'k', 's'], [], [⟨['l', 'a', 'c', 'k', 's'], [], none⟩]⟩, ⟨['a', 'n'], [], [⟨['a', 'n'], [], none⟩]⟩, ⟨['e', 'x', 'c', 'u', 's', 'e', '.'], [], [⟨['e', 'x', 'c', 'u', 's', 'e'], [], none⟩]⟩, ⟨['W', 'h', 'y'], [], [⟨['W', 'h', 'y'], [], none⟩]⟩, ⟨['n', 'o', 't', '?'], [], [⟨['n', 'o', 't'], [], none⟩]⟩]
    judgment := .ungrammatical
    spans := [⟨1, 1, "clause", some "lack"⟩, ⟨1, 1, "negated", some "lack"⟩, ⟨1, 1, "questioned", some "lack"⟩]
    paperFeatures := [("negation", "lexical"), ("tag", "so"), ("remnant", "why not"), ("reading", "negative")] }

def all : List Datum := [ex_1a, ex_1b, ex_1c, ex_1d, ex_8, ex_9, ex_10b, ex_10c, fn2_who, fn2_when, ex_11, ex_11_double, ex_12, ex_13R, ex_13Rp, ex_14R_tell, ex_14R_go, ex_14Rp_tell, ex_14Rp_go, ex_15R_tell, ex_15R_go, ex_15Rp_tell, ex_15Rp_go, ex_16, ex_21_double, ex_23, ex_26b, ex_26c, fn7_when, fn7_who, fn7_long, fn8, ex_31, ex_32, ex_33, ex_36, ex_38, ex_39_nobody, ex_39_no, ex_39_never, ex_40b, fn12_atMostTwo, fn12_few, fn12_unhappy, fn12_lacks]

/-- How the antecedent clause is negative. -/
inductive Negation where
  /-- not: *not* or its contraction -/
  | not
  /-- negative word: *nobody*, *no students*, or *never* -/
  | negativeWord
  /-- disjunction: the first disjunct of an exclusive disjunction, false where the second is considered -/
  | disjunction
  /-- downward entailing: the downward-entailing quantifiers *at most two* and *few* -/
  | downwardEntailing
  /-- lexical: the lexical negations *unhappy* and *lack* -/
  | lexical
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `negation`. -/
def negation (e : Datum) : Option Negation :=
  e.parse? "negation" [("not", .not), ("negative word", .negativeWord), ("disjunction", .disjunction),
    ("downward entailing", .downwardEntailing), ("lexical", .lexical)]

/-- The tag that can continue the antecedent, Klima's test for sentential negation. -/
inductive Tag where
  /-- neither: *neither did Sam* -/
  | neither
  /-- so: *so did Sam* -/
  | so
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `tag`. -/
def tag (e : Datum) : Option Tag :=
  e.parse? "tag" [("neither", .neither), ("so", .so)]

/-- What is left of the elliptical clause. -/
inductive Remnant where
  /-- why not: *why not* -/
  | whyNot
  /-- wh: a wh-phrase, such as *why* -/
  | wh
  /-- why VPE: *why* and a clause with VP-ellipsis, *why she didn't* -/
  | whyVPE
  /-- no: the response particle *no* -/
  | no
  /-- not XP: *not* and a focused phrase, negative stripping -/
  | notXP
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `remnant`. -/
def remnant (e : Datum) : Option Remnant :=
  e.parse? "remnant" [("why not", .whyNot), ("wh", .wh), ("why VPE", .whyVPE), ("no", .no), ("not XP", .notXP)]

/-- The polarity of that clause in the reading. -/
inductive Polarity where
  /-- positive: the clause is positive -/
  | positive
  /-- negative: the clause is negative -/
  | negative
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `reading`. -/
def reading (e : Datum) : Option Polarity :=
  e.parse? "reading" [("positive", .positive), ("negative", .negative)]

/-- The marks on the predicates of the antecedent sentence. -/
inductive Mark where
  /-- clause: the predicate of a clause of the antecedent sentence -/
  | clause
  /-- negated: the predicate of a clause that is negated or downward entailing -/
  | negated
  /-- island: the predicate of a clause that is an island -/
  | island
  /-- source: the predicate of the highest clause in the ellipsis site, where that is not the highest clause of the antecedent sentence -/
  | source
  /-- questioned: the predicate of the clause that the reading questions, or that the response asserts -/
  | questioned
  deriving DecidableEq, Repr, Fintype

/-- The label of a span, where it is a declared one. -/
def label? (p : Datum.Span) : Option Mark :=
  List.lookup p.label [("clause", .clause), ("negated", .negated), ("island", .island), ("source", .source), ("questioned", .questioned)]

/-- The predicates of the clauses of the antecedent sentences. -/
inductive Predicate where
  /-- leave: *leave* -/
  | leave
  /-- like: *like* -/
  | like
  /-- suspect: *suspect* -/
  | suspect
  /-- come: *come* -/
  | come
  /-- handIn: *hand in* -/
  | handIn
  /-- think: *think* -/
  | think
  /-- arrive: *arrive* -/
  | arrive
  /-- tell: *tell* -/
  | tell
  /-- go: *go* -/
  | go
  /-- say: *say* -/
  | say
  /-- want: *want* -/
  | want
  /-- cook: *cook* -/
  | cook
  /-- makeOf: *made of* -/
  | makeOf
  /-- grant: *grant* -/
  | grant
  /-- happy: *happy* -/
  | happy
  /-- lack: *lack* -/
  | lack
  deriving DecidableEq, Repr, Fintype

/-- The lexeme a span is a form of, where it names a declared one. -/
def lexeme? (p : Datum.Span) : Option Predicate :=
  p.lexeme.bind (List.lookup · [("leave", .leave), ("like", .like), ("suspect", .suspect), ("come", .come), ("handIn", .handIn), ("think", .think), ("arrive", .arrive), ("tell", .tell), ("go", .go), ("say", .say), ("want", .want), ("cook", .cook), ("makeOf", .makeOf), ("grant", .grant), ("happy", .happy), ("lack", .lack)])

/-- The examples with a reading of an elliptical clause, in sections 1 to 5. -/
inductive Example where
  | ex_1a
  | ex_1b
  | ex_1c
  | ex_1d
  | ex_8
  | ex_9
  | ex_10b
  | ex_10c
  | fn2_who
  | fn2_when
  | ex_11
  | ex_11_double
  | ex_12
  | ex_13R
  | ex_13Rp
  | ex_14R_tell
  | ex_14R_go
  | ex_14Rp_tell
  | ex_14Rp_go
  | ex_15R_tell
  | ex_15R_go
  | ex_15Rp_tell
  | ex_15Rp_go
  | ex_16
  | ex_21_double
  | ex_23
  | ex_26b
  | ex_26c
  | fn7_when
  | fn7_who
  | fn7_long
  | fn8
  | ex_31
  | ex_32
  | ex_33
  | ex_36
  | ex_38
  | ex_39_nobody
  | ex_39_no
  | ex_39_never
  | ex_40b
  | fn12_atMostTwo
  | fn12_few
  | fn12_unhappy
  | fn12_lacks
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex_1a, .ex_1b, .ex_1c, .ex_1d, .ex_8, .ex_9, .ex_10b, .ex_10c, .fn2_who, .fn2_when, .ex_11,
    .ex_11_double, .ex_12, .ex_13R, .ex_13Rp, .ex_14R_tell, .ex_14R_go, .ex_14Rp_tell,
    .ex_14Rp_go, .ex_15R_tell, .ex_15R_go, .ex_15Rp_tell, .ex_15Rp_go, .ex_16, .ex_21_double,
    .ex_23, .ex_26b, .ex_26c, .fn7_when, .fn7_who, .fn7_long, .fn8, .ex_31, .ex_32, .ex_33,
    .ex_36, .ex_38, .ex_39_nobody, .ex_39_no, .ex_39_never, .ex_40b, .fn12_atMostTwo, .fn12_few,
    .fn12_unhappy, .fn12_lacks]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex_1a => _root_.Stockwell2026.Examples.ex_1a
  | .ex_1b => _root_.Stockwell2026.Examples.ex_1b
  | .ex_1c => _root_.Stockwell2026.Examples.ex_1c
  | .ex_1d => _root_.Stockwell2026.Examples.ex_1d
  | .ex_8 => _root_.Stockwell2026.Examples.ex_8
  | .ex_9 => _root_.Stockwell2026.Examples.ex_9
  | .ex_10b => _root_.Stockwell2026.Examples.ex_10b
  | .ex_10c => _root_.Stockwell2026.Examples.ex_10c
  | .fn2_who => _root_.Stockwell2026.Examples.fn2_who
  | .fn2_when => _root_.Stockwell2026.Examples.fn2_when
  | .ex_11 => _root_.Stockwell2026.Examples.ex_11
  | .ex_11_double => _root_.Stockwell2026.Examples.ex_11_double
  | .ex_12 => _root_.Stockwell2026.Examples.ex_12
  | .ex_13R => _root_.Stockwell2026.Examples.ex_13R
  | .ex_13Rp => _root_.Stockwell2026.Examples.ex_13Rp
  | .ex_14R_tell => _root_.Stockwell2026.Examples.ex_14R_tell
  | .ex_14R_go => _root_.Stockwell2026.Examples.ex_14R_go
  | .ex_14Rp_tell => _root_.Stockwell2026.Examples.ex_14Rp_tell
  | .ex_14Rp_go => _root_.Stockwell2026.Examples.ex_14Rp_go
  | .ex_15R_tell => _root_.Stockwell2026.Examples.ex_15R_tell
  | .ex_15R_go => _root_.Stockwell2026.Examples.ex_15R_go
  | .ex_15Rp_tell => _root_.Stockwell2026.Examples.ex_15Rp_tell
  | .ex_15Rp_go => _root_.Stockwell2026.Examples.ex_15Rp_go
  | .ex_16 => _root_.Stockwell2026.Examples.ex_16
  | .ex_21_double => _root_.Stockwell2026.Examples.ex_21_double
  | .ex_23 => _root_.Stockwell2026.Examples.ex_23
  | .ex_26b => _root_.Stockwell2026.Examples.ex_26b
  | .ex_26c => _root_.Stockwell2026.Examples.ex_26c
  | .fn7_when => _root_.Stockwell2026.Examples.fn7_when
  | .fn7_who => _root_.Stockwell2026.Examples.fn7_who
  | .fn7_long => _root_.Stockwell2026.Examples.fn7_long
  | .fn8 => _root_.Stockwell2026.Examples.fn8
  | .ex_31 => _root_.Stockwell2026.Examples.ex_31
  | .ex_32 => _root_.Stockwell2026.Examples.ex_32
  | .ex_33 => _root_.Stockwell2026.Examples.ex_33
  | .ex_36 => _root_.Stockwell2026.Examples.ex_36
  | .ex_38 => _root_.Stockwell2026.Examples.ex_38
  | .ex_39_nobody => _root_.Stockwell2026.Examples.ex_39_nobody
  | .ex_39_no => _root_.Stockwell2026.Examples.ex_39_no
  | .ex_39_never => _root_.Stockwell2026.Examples.ex_39_never
  | .ex_40b => _root_.Stockwell2026.Examples.ex_40b
  | .fn12_atMostTwo => _root_.Stockwell2026.Examples.fn12_atMostTwo
  | .fn12_few => _root_.Stockwell2026.Examples.fn12_few
  | .fn12_unhappy => _root_.Stockwell2026.Examples.fn12_unhappy
  | .fn12_lacks => _root_.Stockwell2026.Examples.fn12_lacks

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Stockwell2026.Examples.all := rfl

/-- The value the example records under `negation`. -/
def Example.negation : Example → Option Negation
  | .ex_1a => some .not
  | .ex_1b => some .not
  | .ex_1c => some .not
  | .ex_1d => some .disjunction
  | .ex_8 => some .not
  | .ex_9 => none
  | .ex_10b => none
  | .ex_10c => none
  | .fn2_who => none
  | .fn2_when => none
  | .ex_11 => some .not
  | .ex_11_double => some .not
  | .ex_12 => some .not
  | .ex_13R => some .not
  | .ex_13Rp => some .not
  | .ex_14R_tell => some .not
  | .ex_14R_go => some .not
  | .ex_14Rp_tell => some .not
  | .ex_14Rp_go => some .not
  | .ex_15R_tell => some .not
  | .ex_15R_go => some .not
  | .ex_15Rp_tell => some .not
  | .ex_15Rp_go => some .not
  | .ex_16 => some .not
  | .ex_21_double => some .not
  | .ex_23 => none
  | .ex_26b => none
  | .ex_26c => none
  | .fn7_when => none
  | .fn7_who => none
  | .fn7_long => none
  | .fn8 => some .not
  | .ex_31 => none
  | .ex_32 => some .not
  | .ex_33 => none
  | .ex_36 => some .not
  | .ex_38 => some .not
  | .ex_39_nobody => some .negativeWord
  | .ex_39_no => some .negativeWord
  | .ex_39_never => some .negativeWord
  | .ex_40b => some .disjunction
  | .fn12_atMostTwo => some .downwardEntailing
  | .fn12_few => some .downwardEntailing
  | .fn12_unhappy => some .lexical
  | .fn12_lacks => some .lexical

theorem Example.negation_datum :
    ∀ x : Example, _root_.Stockwell2026.Examples.negation x.datum = x.negation := by
  decide +kernel

/-- The value the example records under `tag`. -/
def Example.tag : Example → Option Tag
  | .ex_1a => none
  | .ex_1b => none
  | .ex_1c => none
  | .ex_1d => none
  | .ex_8 => none
  | .ex_9 => none
  | .ex_10b => none
  | .ex_10c => none
  | .fn2_who => none
  | .fn2_when => none
  | .ex_11 => none
  | .ex_11_double => none
  | .ex_12 => none
  | .ex_13R => none
  | .ex_13Rp => none
  | .ex_14R_tell => none
  | .ex_14R_go => none
  | .ex_14Rp_tell => none
  | .ex_14Rp_go => none
  | .ex_15R_tell => none
  | .ex_15R_go => none
  | .ex_15Rp_tell => none
  | .ex_15Rp_go => none
  | .ex_16 => none
  | .ex_21_double => none
  | .ex_23 => none
  | .ex_26b => none
  | .ex_26c => none
  | .fn7_when => none
  | .fn7_who => none
  | .fn7_long => none
  | .fn8 => none
  | .ex_31 => none
  | .ex_32 => none
  | .ex_33 => none
  | .ex_36 => none
  | .ex_38 => none
  | .ex_39_nobody => some .neither
  | .ex_39_no => some .neither
  | .ex_39_never => some .neither
  | .ex_40b => none
  | .fn12_atMostTwo => some .so
  | .fn12_few => some .so
  | .fn12_unhappy => some .so
  | .fn12_lacks => some .so

theorem Example.tag_datum :
    ∀ x : Example, _root_.Stockwell2026.Examples.tag x.datum = x.tag := by
  decide +kernel

/-- The value the example records under `remnant`. -/
def Example.remnant : Example → Option Remnant
  | .ex_1a => some .whyNot
  | .ex_1b => some .whyNot
  | .ex_1c => some .whyNot
  | .ex_1d => some .whyNot
  | .ex_8 => some .whyNot
  | .ex_9 => some .whyNot
  | .ex_10b => some .whyVPE
  | .ex_10c => some .whyNot
  | .fn2_who => some .wh
  | .fn2_when => some .wh
  | .ex_11 => some .whyNot
  | .ex_11_double => some .whyNot
  | .ex_12 => some .wh
  | .ex_13R => some .wh
  | .ex_13Rp => some .whyNot
  | .ex_14R_tell => some .wh
  | .ex_14R_go => some .wh
  | .ex_14Rp_tell => some .whyNot
  | .ex_14Rp_go => some .whyNot
  | .ex_15R_tell => some .wh
  | .ex_15R_go => some .wh
  | .ex_15Rp_tell => some .whyNot
  | .ex_15Rp_go => some .whyNot
  | .ex_16 => some .no
  | .ex_21_double => some .no
  | .ex_23 => some .no
  | .ex_26b => some .whyVPE
  | .ex_26c => some .whyNot
  | .fn7_when => some .wh
  | .fn7_who => some .wh
  | .fn7_long => some .wh
  | .fn8 => some .no
  | .ex_31 => some .notXP
  | .ex_32 => some .notXP
  | .ex_33 => some .notXP
  | .ex_36 => some .whyNot
  | .ex_38 => some .whyNot
  | .ex_39_nobody => some .whyNot
  | .ex_39_no => some .whyNot
  | .ex_39_never => some .whyNot
  | .ex_40b => some .whyNot
  | .fn12_atMostTwo => some .whyNot
  | .fn12_few => some .whyNot
  | .fn12_unhappy => some .whyNot
  | .fn12_lacks => some .whyNot

theorem Example.remnant_datum :
    ∀ x : Example, _root_.Stockwell2026.Examples.remnant x.datum = x.remnant := by
  decide +kernel

/-- The value the example records under `reading`. -/
def Example.reading : Example → Option Polarity
  | .ex_1a => some .negative
  | .ex_1b => some .negative
  | .ex_1c => some .negative
  | .ex_1d => some .negative
  | .ex_8 => some .negative
  | .ex_9 => some .negative
  | .ex_10b => some .negative
  | .ex_10c => some .negative
  | .fn2_who => some .positive
  | .fn2_when => some .positive
  | .ex_11 => some .negative
  | .ex_11_double => some .positive
  | .ex_12 => some .negative
  | .ex_13R => some .negative
  | .ex_13Rp => some .negative
  | .ex_14R_tell => some .positive
  | .ex_14R_go => some .negative
  | .ex_14Rp_tell => some .positive
  | .ex_14Rp_go => some .negative
  | .ex_15R_tell => some .positive
  | .ex_15R_go => some .negative
  | .ex_15Rp_tell => some .positive
  | .ex_15Rp_go => some .negative
  | .ex_16 => some .negative
  | .ex_21_double => some .positive
  | .ex_23 => some .negative
  | .ex_26b => some .negative
  | .ex_26c => some .negative
  | .fn7_when => some .positive
  | .fn7_who => some .positive
  | .fn7_long => some .positive
  | .fn8 => some .positive
  | .ex_31 => some .negative
  | .ex_32 => some .positive
  | .ex_33 => some .negative
  | .ex_36 => some .negative
  | .ex_38 => some .negative
  | .ex_39_nobody => some .negative
  | .ex_39_no => some .negative
  | .ex_39_never => some .negative
  | .ex_40b => some .negative
  | .fn12_atMostTwo => some .negative
  | .fn12_few => some .negative
  | .fn12_unhappy => some .negative
  | .fn12_lacks => some .negative

theorem Example.reading_datum :
    ∀ x : Example, _root_.Stockwell2026.Examples.reading x.datum = x.reading := by
  decide +kernel

/-- The lexemes the spans of the example name, each with the span's label, in order. -/
def Example.labelledLexemes : Example → List (Mark × Predicate)
  | .ex_1a => [(.clause, .come), (.negated, .come), (.questioned, .come)]
  | .ex_1b => [(.clause, .like), (.negated, .like), (.questioned, .like)]
  | .ex_1c => [(.clause, .suspect), (.clause, .come), (.negated, .come), (.source, .come), (.questioned, .come)]
  | .ex_1d => [(.clause, .handIn), (.negated, .handIn), (.questioned, .handIn)]
  | .ex_8 => [(.clause, .leave), (.negated, .leave), (.questioned, .leave)]
  | .ex_9 => [(.clause, .leave), (.questioned, .leave)]
  | .ex_10b => [(.clause, .think), (.clause, .arrive), (.source, .arrive), (.questioned, .arrive)]
  | .ex_10c => [(.clause, .think), (.clause, .arrive), (.source, .arrive), (.questioned, .arrive)]
  | .fn2_who => [(.clause, .think), (.clause, .arrive), (.source, .arrive), (.questioned, .arrive)]
  | .fn2_when => [(.clause, .think), (.clause, .arrive), (.source, .arrive), (.questioned, .arrive)]
  | .ex_11 => [(.clause, .leave), (.negated, .leave), (.questioned, .leave)]
  | .ex_11_double => [(.clause, .leave), (.negated, .leave), (.questioned, .leave)]
  | .ex_12 => [(.clause, .leave), (.negated, .leave), (.questioned, .leave)]
  | .ex_13R => [(.clause, .tell), (.clause, .go), (.negated, .tell), (.questioned, .tell)]
  | .ex_13Rp => [(.clause, .tell), (.clause, .go), (.negated, .tell), (.questioned, .tell)]
  | .ex_14R_tell => [(.clause, .tell), (.clause, .go), (.negated, .go), (.questioned, .tell)]
  | .ex_14R_go => [(.clause, .tell), (.clause, .go), (.negated, .go), (.questioned, .go)]
  | .ex_14Rp_tell => [(.clause, .tell), (.clause, .go), (.negated, .go), (.questioned, .tell)]
  | .ex_14Rp_go => [(.clause, .tell), (.clause, .go), (.negated, .go), (.questioned, .go)]
  | .ex_15R_tell => [(.clause, .tell), (.clause, .go), (.negated, .go), (.island, .go), (.questioned, .tell)]
  | .ex_15R_go => [(.clause, .tell), (.clause, .go), (.negated, .go), (.island, .go), (.questioned, .go)]
  | .ex_15Rp_tell => [(.clause, .tell), (.clause, .go), (.negated, .go), (.island, .go), (.questioned, .tell)]
  | .ex_15Rp_go => [(.clause, .tell), (.clause, .go), (.negated, .go), (.island, .go), (.questioned, .go)]
  | .ex_16 => [(.clause, .come), (.negated, .come), (.questioned, .come)]
  | .ex_21_double => [(.clause, .come), (.negated, .come), (.questioned, .come)]
  | .ex_23 => [(.clause, .come), (.questioned, .come)]
  | .ex_26b => [(.clause, .want), (.questioned, .want)]
  | .ex_26c => [(.clause, .want), (.questioned, .want)]
  | .fn7_when => [(.clause, .want), (.questioned, .want)]
  | .fn7_who => [(.clause, .want), (.questioned, .want)]
  | .fn7_long => [(.clause, .want), (.questioned, .want)]
  | .fn8 => [(.clause, .say), (.clause, .come), (.negated, .come), (.questioned, .say)]
  | .ex_31 => [(.clause, .cook), (.questioned, .cook)]
  | .ex_32 => [(.clause, .cook), (.negated, .cook), (.questioned, .cook)]
  | .ex_33 => [(.clause, .say), (.clause, .cook), (.questioned, .say)]
  | .ex_36 => [(.clause, .cook), (.negated, .cook), (.questioned, .cook)]
  | .ex_38 => [(.clause, .cook), (.clause, .makeOf), (.negated, .makeOf), (.island, .makeOf), (.questioned, .makeOf)]
  | .ex_39_nobody => [(.clause, .leave), (.negated, .leave), (.questioned, .leave)]
  | .ex_39_no => [(.clause, .leave), (.negated, .leave), (.questioned, .leave)]
  | .ex_39_never => [(.clause, .leave), (.negated, .leave), (.questioned, .leave)]
  | .ex_40b => [(.clause, .grant), (.negated, .grant), (.questioned, .grant)]
  | .fn12_atMostTwo => [(.clause, .leave), (.negated, .leave), (.questioned, .leave)]
  | .fn12_few => [(.clause, .leave), (.negated, .leave), (.questioned, .leave)]
  | .fn12_unhappy => [(.clause, .happy), (.negated, .happy), (.questioned, .happy)]
  | .fn12_lacks => [(.clause, .lack), (.negated, .lack), (.questioned, .lack)]

/-- The lexemes the spans of the example labelled `l` name, in order. -/
def Example.lexemes (x : Example) (l : Mark) : List Predicate :=
  (x.labelledLexemes.filter (·.1 = l)).map (·.2)

theorem Example.lexemes_datum : ∀ (x : Example) (l : Mark),
    (x.datum.spans.filter (_root_.Stockwell2026.Examples.label? · = some l)).filterMap _root_.Stockwell2026.Examples.lexeme? =
      x.lexemes l := by
  decide +kernel

end Stockwell2026.Examples
