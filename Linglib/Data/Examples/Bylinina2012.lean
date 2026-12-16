module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Bylinina2012` — typed example data

Auto-generated from `Linglib/Data/Examples/Bylinina2012.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Bylinina2012.Examples`.
-/

@[expose] public section

namespace Bylinina2012.Examples

def ex_27a : Datum :=
  { id := "bylinina2012_27a"
    source := ⟨"bylinina-2012", "(27a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "John is slightly tall for a basketball player."
    glossedTokens := [("John", ""), ("is", ""), ("slightly", ""), ("tall", ""), ("for", ""), ("a", ""), ("basketball", ""), ("player.", "")]
    glossedWords := [⟨['J', 'o', 'h', 'n'], [], [⟨['J', 'o', 'h', 'n'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], [⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], none⟩]⟩, ⟨['t', 'a', 'l', 'l'], [], [⟨['t', 'a', 'l', 'l'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['b', 'a', 's', 'k', 'e', 't', 'b', 'a', 'l', 'l'], [], [⟨['b', 'a', 's', 'k', 'e', 't', 'b', 'a', 'l', 'l'], [], none⟩]⟩, ⟨['p', 'l', 'a', 'y', 'e', 'r', '.'], [], [⟨['p', 'l', 'a', 'y', 'e', 'r'], [], none⟩]⟩]
    context := ""
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "comparison class")] }

def ex_27b : Datum :=
  { id := "bylinina2012_27b"
    source := ⟨"bylinina-2012", "(27b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This soup is slightly tasty for me."
    glossedTokens := [("This", ""), ("soup", ""), ("is", ""), ("slightly", ""), ("tasty", ""), ("for", ""), ("me.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['s', 'o', 'u', 'p'], [], [⟨['s', 'o', 'u', 'p'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], [⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], none⟩]⟩, ⟨['t', 'a', 's', 't', 'y'], [], [⟨['t', 'a', 's', 't', 'y'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['m', 'e', '.'], [], [⟨['m', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .questionable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "judge")] }

def ex_28a_slightly : Datum :=
  { id := "bylinina2012_28a_slightly"
    source := ⟨"bylinina-2012", "(28a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This swimming pool is slightly deep for a 3-year old."
    glossedTokens := [("This", ""), ("swimming", ""), ("pool", ""), ("is", ""), ("slightly", ""), ("deep", ""), ("for", ""), ("a", ""), ("3-year", ""), ("old.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['s', 'w', 'i', 'm', 'm', 'i', 'n', 'g'], [], [⟨['s', 'w', 'i', 'm', 'm', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['p', 'o', 'o', 'l'], [], [⟨['p', 'o', 'o', 'l'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], [⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], none⟩]⟩, ⟨['d', 'e', 'e', 'p'], [], [⟨['d', 'e', 'e', 'p'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['3', '-', 'y', 'e', 'a', 'r'], [], [⟨['3'], [], none⟩, ⟨['y', 'e', 'a', 'r'], [], some '-'⟩]⟩, ⟨['o', 'l', 'd', '.'], [], [⟨['o', 'l', 'd'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "functional standard")] }

def ex_28a_a_little_bit : Datum :=
  { id := "bylinina2012_28a_a_little_bit"
    source := ⟨"bylinina-2012", "(28a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This swimming pool is a little bit deep for a 3-year old."
    glossedTokens := [("This", ""), ("swimming", ""), ("pool", ""), ("is", ""), ("a", ""), ("little", ""), ("bit", ""), ("deep", ""), ("for", ""), ("a", ""), ("3-year", ""), ("old.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['s', 'w', 'i', 'm', 'm', 'i', 'n', 'g'], [], [⟨['s', 'w', 'i', 'm', 'm', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['p', 'o', 'o', 'l'], [], [⟨['p', 'o', 'o', 'l'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['l', 'i', 't', 't', 'l', 'e'], [], [⟨['l', 'i', 't', 't', 'l', 'e'], [], none⟩]⟩, ⟨['b', 'i', 't'], [], [⟨['b', 'i', 't'], [], none⟩]⟩, ⟨['d', 'e', 'e', 'p'], [], [⟨['d', 'e', 'e', 'p'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['3', '-', 'y', 'e', 'a', 'r'], [], [⟨['3'], [], none⟩, ⟨['y', 'e', 'a', 'r'], [], some '-'⟩]⟩, ⟨['o', 'l', 'd', '.'], [], [⟨['o', 'l', 'd'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "functional standard")] }

def ex_28a_somewhat : Datum :=
  { id := "bylinina2012_28a_somewhat"
    source := ⟨"bylinina-2012", "(28a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This swimming pool is somewhat deep for a 3-year old."
    glossedTokens := [("This", ""), ("swimming", ""), ("pool", ""), ("is", ""), ("somewhat", ""), ("deep", ""), ("for", ""), ("a", ""), ("3-year", ""), ("old.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['s', 'w', 'i', 'm', 'm', 'i', 'n', 'g'], [], [⟨['s', 'w', 'i', 'm', 'm', 'i', 'n', 'g'], [], none⟩]⟩, ⟨['p', 'o', 'o', 'l'], [], [⟨['p', 'o', 'o', 'l'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['s', 'o', 'm', 'e', 'w', 'h', 'a', 't'], [], [⟨['s', 'o', 'm', 'e', 'w', 'h', 'a', 't'], [], none⟩]⟩, ⟨['d', 'e', 'e', 'p'], [], [⟨['d', 'e', 'e', 'p'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['3', '-', 'y', 'e', 'a', 'r'], [], [⟨['3'], [], none⟩, ⟨['y', 'e', 'a', 'r'], [], some '-'⟩]⟩, ⟨['o', 'l', 'd', '.'], [], [⟨['o', 'l', 'd'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "functional standard")] }

def ex_28b_slightly : Datum :=
  { id := "bylinina2012_28b_slightly"
    source := ⟨"bylinina-2012", "(28b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This mountain is slightly far for me."
    glossedTokens := [("This", ""), ("mountain", ""), ("is", ""), ("slightly", ""), ("far", ""), ("for", ""), ("me.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [], [⟨['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], [⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], none⟩]⟩, ⟨['f', 'a', 'r'], [], [⟨['f', 'a', 'r'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['m', 'e', '.'], [], [⟨['m', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "functional standard")] }

def ex_28b_a_little_bit : Datum :=
  { id := "bylinina2012_28b_a_little_bit"
    source := ⟨"bylinina-2012", "(28b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This mountain is a little bit far for me."
    glossedTokens := [("This", ""), ("mountain", ""), ("is", ""), ("a", ""), ("little", ""), ("bit", ""), ("far", ""), ("for", ""), ("me.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [], [⟨['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['l', 'i', 't', 't', 'l', 'e'], [], [⟨['l', 'i', 't', 't', 'l', 'e'], [], none⟩]⟩, ⟨['b', 'i', 't'], [], [⟨['b', 'i', 't'], [], none⟩]⟩, ⟨['f', 'a', 'r'], [], [⟨['f', 'a', 'r'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['m', 'e', '.'], [], [⟨['m', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "functional standard")] }

def ex_28b_somewhat : Datum :=
  { id := "bylinina2012_28b_somewhat"
    source := ⟨"bylinina-2012", "(28b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This mountain is somewhat far for me."
    glossedTokens := [("This", ""), ("mountain", ""), ("is", ""), ("somewhat", ""), ("far", ""), ("for", ""), ("me.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [], [⟨['m', 'o', 'u', 'n', 't', 'a', 'i', 'n'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['s', 'o', 'm', 'e', 'w', 'h', 'a', 't'], [], [⟨['s', 'o', 'm', 'e', 'w', 'h', 'a', 't'], [], none⟩]⟩, ⟨['f', 'a', 'r'], [], [⟨['f', 'a', 'r'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['m', 'e', '.'], [], [⟨['m', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "functional standard")] }

def ex_28c_slightly : Datum :=
  { id := "bylinina2012_28c_slightly"
    source := ⟨"bylinina-2012", "(28c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This car is slightly expensive for someone like me."
    glossedTokens := [("This", ""), ("car", ""), ("is", ""), ("slightly", ""), ("expensive", ""), ("for", ""), ("someone", ""), ("like", ""), ("me.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['c', 'a', 'r'], [], [⟨['c', 'a', 'r'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], [⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], none⟩]⟩, ⟨['e', 'x', 'p', 'e', 'n', 's', 'i', 'v', 'e'], [], [⟨['e', 'x', 'p', 'e', 'n', 's', 'i', 'v', 'e'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['s', 'o', 'm', 'e', 'o', 'n', 'e'], [], [⟨['s', 'o', 'm', 'e', 'o', 'n', 'e'], [], none⟩]⟩, ⟨['l', 'i', 'k', 'e'], [], [⟨['l', 'i', 'k', 'e'], [], none⟩]⟩, ⟨['m', 'e', '.'], [], [⟨['m', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "functional standard")] }

def ex_28c_a_little_bit : Datum :=
  { id := "bylinina2012_28c_a_little_bit"
    source := ⟨"bylinina-2012", "(28c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This car is a little bit expensive for someone like me."
    glossedTokens := [("This", ""), ("car", ""), ("is", ""), ("a", ""), ("little", ""), ("bit", ""), ("expensive", ""), ("for", ""), ("someone", ""), ("like", ""), ("me.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['c', 'a', 'r'], [], [⟨['c', 'a', 'r'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['l', 'i', 't', 't', 'l', 'e'], [], [⟨['l', 'i', 't', 't', 'l', 'e'], [], none⟩]⟩, ⟨['b', 'i', 't'], [], [⟨['b', 'i', 't'], [], none⟩]⟩, ⟨['e', 'x', 'p', 'e', 'n', 's', 'i', 'v', 'e'], [], [⟨['e', 'x', 'p', 'e', 'n', 's', 'i', 'v', 'e'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['s', 'o', 'm', 'e', 'o', 'n', 'e'], [], [⟨['s', 'o', 'm', 'e', 'o', 'n', 'e'], [], none⟩]⟩, ⟨['l', 'i', 'k', 'e'], [], [⟨['l', 'i', 'k', 'e'], [], none⟩]⟩, ⟨['m', 'e', '.'], [], [⟨['m', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "functional standard")] }

def ex_28c_somewhat : Datum :=
  { id := "bylinina2012_28c_somewhat"
    source := ⟨"bylinina-2012", "(28c)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "This car is somewhat expensive for someone like me."
    glossedTokens := [("This", ""), ("car", ""), ("is", ""), ("somewhat", ""), ("expensive", ""), ("for", ""), ("someone", ""), ("like", ""), ("me.", "")]
    glossedWords := [⟨['T', 'h', 'i', 's'], [], [⟨['T', 'h', 'i', 's'], [], none⟩]⟩, ⟨['c', 'a', 'r'], [], [⟨['c', 'a', 'r'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['s', 'o', 'm', 'e', 'w', 'h', 'a', 't'], [], [⟨['s', 'o', 'm', 'e', 'w', 'h', 'a', 't'], [], none⟩]⟩, ⟨['e', 'x', 'p', 'e', 'n', 's', 'i', 'v', 'e'], [], [⟨['e', 'x', 'p', 'e', 'n', 's', 'i', 'v', 'e'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['s', 'o', 'm', 'e', 'o', 'n', 'e'], [], [⟨['s', 'o', 'm', 'e', 'o', 'n', 'e'], [], none⟩]⟩, ⟨['l', 'i', 'k', 'e'], [], [⟨['l', 'i', 'k', 'e'], [], none⟩]⟩, ⟨['m', 'e', '.'], [], [⟨['m', 'e'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "functional standard")] }

def ex_39a : Datum :=
  { id := "bylinina2012_39a"
    source := ⟨"bylinina-2012", "(39a)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Middlemarch is a slightly long book to assign."
    glossedTokens := [("Middlemarch", ""), ("is", ""), ("a", ""), ("slightly", ""), ("long", ""), ("book", ""), ("to", ""), ("assign.", "")]
    glossedWords := [⟨['M', 'i', 'd', 'd', 'l', 'e', 'm', 'a', 'r', 'c', 'h'], [], [⟨['M', 'i', 'd', 'd', 'l', 'e', 'm', 'a', 'r', 'c', 'h'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], [⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], none⟩]⟩, ⟨['l', 'o', 'n', 'g'], [], [⟨['l', 'o', 'n', 'g'], [], none⟩]⟩, ⟨['b', 'o', 'o', 'k'], [], [⟨['b', 'o', 'o', 'k'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['a', 's', 's', 'i', 'g', 'n', '.'], [], [⟨['a', 's', 's', 'i', 'g', 'n'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "attributive with infinitive")] }

def ex_39b : Datum :=
  { id := "bylinina2012_39b"
    source := ⟨"bylinina-2012", "(39b)"⟩
    reportedIn := none
    language := "stan1293"
    primaryText := "Bob is a slightly short guy for the Lakers to draft."
    glossedTokens := [("Bob", ""), ("is", ""), ("a", ""), ("slightly", ""), ("short", ""), ("guy", ""), ("for", ""), ("the", ""), ("Lakers", ""), ("to", ""), ("draft.", "")]
    glossedWords := [⟨['B', 'o', 'b'], [], [⟨['B', 'o', 'b'], [], none⟩]⟩, ⟨['i', 's'], [], [⟨['i', 's'], [], none⟩]⟩, ⟨['a'], [], [⟨['a'], [], none⟩]⟩, ⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], [⟨['s', 'l', 'i', 'g', 'h', 't', 'l', 'y'], [], none⟩]⟩, ⟨['s', 'h', 'o', 'r', 't'], [], [⟨['s', 'h', 'o', 'r', 't'], [], none⟩]⟩, ⟨['g', 'u', 'y'], [], [⟨['g', 'u', 'y'], [], none⟩]⟩, ⟨['f', 'o', 'r'], [], [⟨['f', 'o', 'r'], [], none⟩]⟩, ⟨['t', 'h', 'e'], [], [⟨['t', 'h', 'e'], [], none⟩]⟩, ⟨['L', 'a', 'k', 'e', 'r', 's'], [], [⟨['L', 'a', 'k', 'e', 'r', 's'], [], none⟩]⟩, ⟨['t', 'o'], [], [⟨['t', 'o'], [], none⟩]⟩, ⟨['d', 'r', 'a', 'f', 't', '.'], [], [⟨['d', 'r', 'a', 'f', 't'], [], none⟩]⟩]
    context := ""
    judgment := .acceptable
    contrasts := []
    readings := []
    paperFeatures := [("construction", "attributive with infinitive")] }

def all : List Datum := [ex_27a, ex_27b, ex_28a_slightly, ex_28a_a_little_bit, ex_28a_somewhat, ex_28b_slightly, ex_28b_a_little_bit, ex_28b_somewhat, ex_28c_slightly, ex_28c_a_little_bit, ex_28c_somewhat, ex_39a, ex_39b]

/-- The constructions whose standards the paper compares. -/
inductive Construction where
  /-- comparison class: a *for*-phrase giving the class the subject is compared with -/
  | comparisonClass
  /-- judge: a *for*-phrase giving the person whose taste is at issue -/
  | judge
  /-- functional standard: a *for*-phrase that supplies a purpose -/
  | functionalStandard
  /-- attributive with infinitive: an attributive adjective with an infinitival clause that gives a purpose -/
  | attributiveInfinitive
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `construction`. -/
def construction (e : Datum) : Option Construction :=
  e.parse? "construction" [("comparison class", .comparisonClass), ("judge", .judge),
    ("functional standard", .functionalStandard),
    ("attributive with infinitive", .attributiveInfinitive)]

end Bylinina2012.Examples
