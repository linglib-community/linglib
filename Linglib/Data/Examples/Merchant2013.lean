module

public import Linglib.Data.Examples.Schema

/-!
# `Merchant2013` — typed example data

Auto-generated from `Linglib/Data/Examples/Merchant2013.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Merchant2013.Examples`.
-/

@[expose] public section

namespace Merchant2013.Examples

def ex1a : Datum :=
  { id := "merchant2013_ex1a"
    source := ⟨"merchant-2013", "(1a)"⟩
    language := "stan1293"
    primaryText := "The janitor must remove the trash whenever it is apparent that it should be."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex1b : Datum :=
  { id := "merchant2013_ex1b"
    source := ⟨"merchant-2013", "(1b)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "It engaged them in a way that I did not think they could be that early in the morning."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex1c : Datum :=
  { id := "merchant2013_ex1c"
    source := ⟨"merchant-2013", "(1c)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "No-one can hypnotize me. Usually the people who are certain they can’t be are the easiest to do it to."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex1d : Datum :=
  { id := "merchant2013_ex1d"
    source := ⟨"merchant-2013", "(1d)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "There was really no one at the meeting who could answer the question the way it should be."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex1e : Datum :=
  { id := "merchant2013_ex1e"
    source := ⟨"merchant-2013", "(1e)"⟩
    language := "stan1293"
    primaryText := "Proposing to reduce their numbers to save money would be endangering them even more than they are."
    context := "Prison guards deserve their good salaries."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex1f : Datum :=
  { id := "merchant2013_ex1f"
    source := ⟨"kehler-2002", "p. 53"⟩
    language := "stan1293"
    primaryText := "Actually, I have implemented it with a manager, but it doesn’t have to be."
    context := "it = a computer system"
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex1g : Datum :=
  { id := "merchant2013_ex1g"
    source := ⟨"kehler-2002", "p. 53"⟩
    language := "stan1293"
    primaryText := "Steve asked me to send the set by courier through my company insured, and it was."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex1h : Datum :=
  { id := "merchant2013_ex1h"
    source := ⟨"merchant-2013", "(1h)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "Nevertheless, I shouldn’t have brought you into this. It seems I already am, thought the piano tuner, but he was silent."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex1i : Datum :=
  { id := "merchant2013_ex1i"
    source := ⟨"merchant-2013", "(1i)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "I was disappointed that the author did not include as a source Polish-American Jesuit Walter Ciszek, who spent 23 years in Stalin’s prisons and camps, although the memoirs of American Alexander Dolgun are."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex1j : Datum :=
  { id := "merchant2013_ex1j"
    source := ⟨"merchant-2013", "(1j)"⟩
    language := "stan1293"
    primaryText := "We also use the xpdf package in our examples, so you may want to install that now if it isn’t already."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex2a : Datum :=
  { id := "merchant2013_ex2a"
    source := ⟨"merchant-2013", "(2a)"⟩
    language := "stan1293"
    primaryText := "The system can be used by anyone who wants to."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2b : Datum :=
  { id := "merchant2013_ex2b"
    source := ⟨"merchant-2013", "(2b)"⟩
    language := "stan1293"
    primaryText := "Has this ever been tested? There’s never been a reason to."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2c : Datum :=
  { id := "merchant2013_ex2c"
    source := ⟨"merchant-2013", "(2c)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "Curacao lies outside the hurricane belt, but can still occasionally be smitten by hurricanes, as for example Omar did in 2008."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2d : Datum :=
  { id := "merchant2013_ex2d"
    source := ⟨"merchant-2013", "(2d)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "‘Slippery slope’ arguments can be framed by consequentialists (though I wouldn’t in this case)."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2e : Datum :=
  { id := "merchant2013_ex2e"
    source := ⟨"merchant-2013", "(2e)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "This obviously has never been faced or solved properly before and somehow we have to."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2f : Datum :=
  { id := "merchant2013_ex2f"
    source := ⟨"merchant-2013", "(2f)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "The members are, technically speaking, separate lexemes since partly idiosyncratic morphological changes mark the verbal forms, and must therefore be listed separately in any truly informative dictionary, as indeed Jacobson’s dictionary does."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2g : Datum :=
  { id := "merchant2013_ex2g"
    source := ⟨"merchant-2013", "(2g)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "This guy’s tape obviously should be scrutinized more than you did."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2h : Datum :=
  { id := "merchant2013_ex2h"
    source := ⟨"merchant-2013", "(2h)"⟩
    method := some .corpus
    language := "stan1293"
    primaryText := "Bad food, eaten when you could."
    context := "The Watch was"
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2i : Datum :=
  { id := "merchant2013_ex2i"
    source := ⟨"hardt-1993", "p. 37"⟩
    language := "stan1293"
    primaryText := "This information could have been released by Gorbachev, but he chose not to."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2j : Datum :=
  { id := "merchant2013_ex2j"
    source := ⟨"kehler-2002", "p. 53"⟩
    language := "stan1293"
    primaryText := "This problem was to have been looked into, but obviously nobody did."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex2k : Datum :=
  { id := "merchant2013_ex2k"
    source := ⟨"merchant-2013", "(2k)"⟩
    language := "stan1293"
    primaryText := "Please read the message, phrased better than I could, below, as we look for respondents for a workshop with Prof Michael Fishbane."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex3a : Datum :=
  { id := "merchant2013_ex3a"
    source := ⟨"sag-1976", "p. 17"⟩
    language := "stan1293"
    primaryText := "Paul denied the charge, but the charge wasn’t by his friends."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "pseudogapping"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex3b : Datum :=
  { id := "merchant2013_ex3b"
    source := ⟨"sag-1976", "p. 17"⟩
    language := "stan1293"
    primaryText := "John had observed many of the enemy’s soldiers, but hadn’t been by them."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "pseudogapping"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex5a : Datum :=
  { id := "merchant2013_ex5a"
    source := ⟨"merchant-2013", "(5a)"⟩
    language := "stan1293"
    primaryText := "Joe was murdered, but we don’t know who."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex5b : Datum :=
  { id := "merchant2013_ex5b"
    source := ⟨"merchant-2013", "(5b)"⟩
    language := "stan1293"
    primaryText := "Someone murdered Joe, but we don’t know who by."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex24a : Datum :=
  { id := "merchant2013_ex24a"
    source := ⟨"merchant-2013", "(24a)"⟩
    language := "stan1293"
    primaryText := "Someone murdered Joe, but we don’t know by whom."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex6a : Datum :=
  { id := "merchant2013_ex6a"
    source := ⟨"merchant-2013", "(6a)"⟩
    language := "stan1295"
    primaryText := "Erika hat jemanden ermordet, aber sie wissen nicht, wer."
    glossedWords := [⟨['E', 'r', 'i', 'k', 'a'], ['E', 'r', 'i', 'k', 'a'], [⟨['E', 'r', 'i', 'k', 'a'], ['E', 'r', 'i', 'k', 'a'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['j', 'e', 'm', 'a', 'n', 'd', 'e', 'n'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['j', 'e', 'm', 'a', 'n', 'd', 'e', 'n'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't', ','], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], [⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], [⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['n', 'i', 'c', 'h', 't', ','], ['n', 'o', 't'], [⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['w', 'e', 'r', '.'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['w', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex6b : Datum :=
  { id := "merchant2013_ex6b"
    source := ⟨"merchant-2013", "(6b)"⟩
    language := "stan1295"
    primaryText := "Peter wurde von jemandem ermordet, aber sie wissen nicht, wer."
    glossedWords := [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['j', 'e', 'm', 'a', 'n', 'd', 'e', 'm'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['j', 'e', 'm', 'a', 'n', 'd', 'e', 'm'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't', ','], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], [⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], [⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['n', 'i', 'c', 'h', 't', ','], ['n', 'o', 't'], [⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['w', 'e', 'r', '.'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['w', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex7a : Datum :=
  { id := "merchant2013_ex7a"
    source := ⟨"merchant-2013", "(7a)"⟩
    language := "stan1295"
    primaryText := "Jemand hat Peter ermordet, aber sie wissen nicht, von wem."
    glossedWords := [⟨['J', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['J', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't', ','], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], [⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], [⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['n', 'i', 'c', 'h', 't', ','], ['n', 'o', 't'], [⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['w', 'e', 'm', '.'], ['w', 'h', 'o', '.', 'D', 'A', 'T'], [⟨['w', 'e', 'm'], ['w', 'h', 'o', '.', 'D', 'A', 'T'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex7b : Datum :=
  { id := "merchant2013_ex7b"
    source := ⟨"merchant-2013", "(7b)"⟩
    language := "stan1295"
    primaryText := "Jemand wurde von Erika ermordet, aber sie wissen nicht, wen."
    glossedWords := [⟨['J', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['J', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['E', 'r', 'i', 'k', 'a'], ['E', 'r', 'i', 'k', 'a'], [⟨['E', 'r', 'i', 'k', 'a'], ['E', 'r', 'i', 'k', 'a'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't', ','], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], [⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], [⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['n', 'i', 'c', 'h', 't', ','], ['n', 'o', 't'], [⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['w', 'e', 'n', '.'], ['w', 'h', 'o', '.', 'A', 'C', 'C'], [⟨['w', 'e', 'n'], ['w', 'h', 'o', '.', 'A', 'C', 'C'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex25a : Datum :=
  { id := "merchant2013_ex25a"
    source := ⟨"merchant-2013", "(25a)"⟩
    language := "mode1248"
    primaryText := "O Jannis skotose kapjon, ala ðen kserume pjos."
    glossedWords := [⟨['O'], ['t', 'h', 'e'], [⟨['O'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'a', 'n', 'n', 'i', 's'], ['G', 'i', 'a', 'n', 'n', 'i', 's', '.', 'N', 'O', 'M'], [⟨['J', 'a', 'n', 'n', 'i', 's'], ['G', 'i', 'a', 'n', 'n', 'i', 's', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'k', 'o', 't', 'o', 's', 'e'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'A', 'C', 'T'], [⟨['s', 'k', 'o', 't', 'o', 's', 'e'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'A', 'C', 'T'], none⟩]⟩, ⟨['k', 'a', 'p', 'j', 'o', 'n', ','], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'A', 'C', 'C'], [⟨['k', 'a', 'p', 'j', 'o', 'n'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'l', 'a'], ['b', 'u', 't'], [⟨['a', 'l', 'a'], ['b', 'u', 't'], none⟩]⟩, ⟨['ð', 'e', 'n'], ['n', 'o', 't'], [⟨['ð', 'e', 'n'], ['n', 'o', 't'], none⟩]⟩, ⟨['k', 's', 'e', 'r', 'u', 'm', 'e'], ['w', 'e', '.', 'k', 'n', 'o', 'w'], [⟨['k', 's', 'e', 'r', 'u', 'm', 'e'], ['w', 'e', '.', 'k', 'n', 'o', 'w'], none⟩]⟩, ⟨['p', 'j', 'o', 's', '.'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['p', 'j', 'o', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex25b : Datum :=
  { id := "merchant2013_ex25b"
    source := ⟨"merchant-2013", "(25b)"⟩
    language := "mode1248"
    primaryText := "O Jannis skotoθike, ala ðen kserume pjos."
    glossedWords := [⟨['O'], ['t', 'h', 'e'], [⟨['O'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'a', 'n', 'n', 'i', 's'], ['G', 'i', 'a', 'n', 'n', 'i', 's', '.', 'N', 'O', 'M'], [⟨['J', 'a', 'n', 'n', 'i', 's'], ['G', 'i', 'a', 'n', 'n', 'i', 's', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'k', 'o', 't', 'o', 'θ', 'i', 'k', 'e', ','], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'P', 'A', 'S', 'S'], [⟨['s', 'k', 'o', 't', 'o', 'θ', 'i', 'k', 'e'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'P', 'A', 'S', 'S'], none⟩]⟩, ⟨['a', 'l', 'a'], ['b', 'u', 't'], [⟨['a', 'l', 'a'], ['b', 'u', 't'], none⟩]⟩, ⟨['ð', 'e', 'n'], ['n', 'o', 't'], [⟨['ð', 'e', 'n'], ['n', 'o', 't'], none⟩]⟩, ⟨['k', 's', 'e', 'r', 'u', 'm', 'e'], ['w', 'e', '.', 'k', 'n', 'o', 'w'], [⟨['k', 's', 'e', 'r', 'u', 'm', 'e'], ['w', 'e', '.', 'k', 'n', 'o', 'w'], none⟩]⟩, ⟨['p', 'j', 'o', 's', '.'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['p', 'j', 'o', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex8 : Datum :=
  { id := "merchant2013_ex8"
    source := ⟨"merchant-2013", "(8)"⟩
    language := "stan1293"
    primaryText := "Who is sending you to Iraq? By Bush."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "fragmentAnswer"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex9a : Datum :=
  { id := "merchant2013_ex9a"
    source := ⟨"merchant-2013", "(9a)"⟩
    language := "stan1295"
    primaryText := "Wer hat den Jungen untersucht? Von einer Psychologin."
    glossedWords := [⟨['W', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['W', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e', 'n'], ['b', 'o', 'y'], [⟨['J', 'u', 'n', 'g', 'e', 'n'], ['b', 'o', 'y'], none⟩]⟩, ⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't', '?'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], [⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], none⟩]⟩, ⟨['V', 'o', 'n'], ['b', 'y'], [⟨['V', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['e', 'i', 'n', 'e', 'r'], ['a'], [⟨['e', 'i', 'n', 'e', 'r'], ['a'], none⟩]⟩, ⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n', '.'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'D', 'A', 'T'], [⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'D', 'A', 'T'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "fragmentAnswer"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex9b : Datum :=
  { id := "merchant2013_ex9b"
    source := ⟨"merchant-2013", "(9b)"⟩
    language := "stan1295"
    primaryText := "Von wem wurde der Junge untersucht? Eine Psychologin."
    glossedWords := [⟨['V', 'o', 'n'], ['b', 'y'], [⟨['V', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['w', 'e', 'm'], ['w', 'h', 'o', '.', 'D', 'A', 'T'], [⟨['w', 'e', 'm'], ['w', 'h', 'o', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['d', 'e', 'r'], ['t', 'h', 'e'], [⟨['d', 'e', 'r'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], [⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], none⟩]⟩, ⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't', '?'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], [⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], none⟩]⟩, ⟨['E', 'i', 'n', 'e'], ['a'], [⟨['E', 'i', 'n', 'e'], ['a'], none⟩]⟩, ⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n', '.'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'N', 'O', 'M'], [⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "fragmentAnswer"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex10a : Datum :=
  { id := "merchant2013_ex10a"
    source := ⟨"merchant-2013", "(10a)"⟩
    language := "stan1293"
    primaryText := "Some bring roses and lilies by others."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "gapping"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex10b : Datum :=
  { id := "merchant2013_ex10b"
    source := ⟨"merchant-2013", "(10b)"⟩
    language := "stan1293"
    primaryText := "Lilies are brought by some and others roses."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "gapping"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex11a : Datum :=
  { id := "merchant2013_ex11a"
    source := ⟨"merchant-2013", "(11a)"⟩
    language := "stan1293"
    primaryText := "MAX brought the roses, not by AMY!"
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "stripping"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex11b : Datum :=
  { id := "merchant2013_ex11b"
    source := ⟨"merchant-2013", "(11b)"⟩
    language := "stan1295"
    primaryText := "Der Junge wurde von einer Psychologin untersucht, und ein Kinderarzt auch."
    glossedWords := [⟨['D', 'e', 'r'], ['t', 'h', 'e'], [⟨['D', 'e', 'r'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], [⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['e', 'i', 'n', 'e', 'r'], ['a'], [⟨['e', 'i', 'n', 'e', 'r'], ['a'], none⟩]⟩, ⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'D', 'A', 'T'], [⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't', ','], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], [⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], none⟩]⟩, ⟨['u', 'n', 'd'], ['a', 'n', 'd'], [⟨['u', 'n', 'd'], ['a', 'n', 'd'], none⟩]⟩, ⟨['e', 'i', 'n'], ['a'], [⟨['e', 'i', 'n'], ['a'], none⟩]⟩, ⟨['K', 'i', 'n', 'd', 'e', 'r', 'a', 'r', 'z', 't'], ['p', 'e', 'd', 'i', 'a', 't', 'r', 'i', 'c', 'i', 'a', 'n', '.', 'N', 'O', 'M'], [⟨['K', 'i', 'n', 'd', 'e', 'r', 'a', 'r', 'z', 't'], ['p', 'e', 'd', 'i', 'a', 't', 'r', 'i', 'c', 'i', 'a', 'n', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['a', 'u', 'c', 'h', '.'], ['t', 'o', 'o'], [⟨['a', 'u', 'c', 'h'], ['t', 'o', 'o'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "stripping"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex12a : Datum :=
  { id := "merchant2013_ex12a"
    source := ⟨"merchant-2013", "(12a)"⟩
    language := "stan1293"
    primaryText := "Joe was murdered, but we don’t know who murdered Joe."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex12b : Datum :=
  { id := "merchant2013_ex12b"
    source := ⟨"merchant-2013", "(12b)"⟩
    language := "stan1293"
    primaryText := "Someone murdered Joe, but we don’t know who Joe was murdered by."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex13a : Datum :=
  { id := "merchant2013_ex13a"
    source := ⟨"merchant-2013", "(13a)"⟩
    language := "stan1295"
    primaryText := "Erika hat jemanden ermordet, aber sie wissen nicht, wer von ihr ermordet wurde."
    glossedWords := [⟨['E', 'r', 'i', 'k', 'a'], ['E', 'r', 'i', 'k', 'a'], [⟨['E', 'r', 'i', 'k', 'a'], ['E', 'r', 'i', 'k', 'a'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['j', 'e', 'm', 'a', 'n', 'd', 'e', 'n'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['j', 'e', 'm', 'a', 'n', 'd', 'e', 'n'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't', ','], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], [⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], [⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['n', 'i', 'c', 'h', 't', ','], ['n', 'o', 't'], [⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['w', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['w', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['i', 'h', 'r'], ['h', 'e', 'r'], [⟨['i', 'h', 'r'], ['h', 'e', 'r'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e', '.'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex13b : Datum :=
  { id := "merchant2013_ex13b"
    source := ⟨"merchant-2013", "(13b)"⟩
    language := "stan1295"
    primaryText := "Peter wurde von jemandem ermordet, aber sie wissen nicht, wer ihn ermordet hat."
    glossedWords := [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['j', 'e', 'm', 'a', 'n', 'd', 'e', 'm'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['j', 'e', 'm', 'a', 'n', 'd', 'e', 'm'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't', ','], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], [⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], [⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['n', 'i', 'c', 'h', 't', ','], ['n', 'o', 't'], [⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['w', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['w', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['i', 'h', 'n'], ['h', 'i', 'm'], [⟨['i', 'h', 'n'], ['h', 'i', 'm'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['h', 'a', 't', '.'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex13c : Datum :=
  { id := "merchant2013_ex13c"
    source := ⟨"merchant-2013", "(13c)"⟩
    language := "stan1295"
    primaryText := "Jemand hat Peter ermordet, aber sie wissen nicht, von wem er ermordet wurde."
    glossedWords := [⟨['J', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['J', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], [⟨['P', 'e', 't', 'e', 'r'], ['P', 'e', 't', 'e', 'r'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't', ','], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], [⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], [⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['n', 'i', 'c', 'h', 't', ','], ['n', 'o', 't'], [⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['w', 'e', 'm'], ['w', 'h', 'o', '.', 'D', 'A', 'T'], [⟨['w', 'e', 'm'], ['w', 'h', 'o', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['e', 'r'], ['h', 'e'], [⟨['e', 'r'], ['h', 'e'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e', '.'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex13d : Datum :=
  { id := "merchant2013_ex13d"
    source := ⟨"merchant-2013", "(13d)"⟩
    language := "stan1295"
    primaryText := "Jemand wurde von Erika ermordet, aber sie wissen nicht, wen sie ermordet hat."
    glossedWords := [⟨['J', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], [⟨['J', 'e', 'm', 'a', 'n', 'd'], ['s', 'o', 'm', 'e', 'o', 'n', 'e'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['E', 'r', 'i', 'k', 'a'], ['E', 'r', 'i', 'k', 'a'], [⟨['E', 'r', 'i', 'k', 'a'], ['E', 'r', 'i', 'k', 'a'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't', ','], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], [⟨['a', 'b', 'e', 'r'], ['b', 'u', 't'], none⟩]⟩, ⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], [⟨['s', 'i', 'e'], ['t', 'h', 'e', 'y'], none⟩]⟩, ⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], [⟨['w', 'i', 's', 's', 'e', 'n'], ['k', 'n', 'o', 'w'], none⟩]⟩, ⟨['n', 'i', 'c', 'h', 't', ','], ['n', 'o', 't'], [⟨['n', 'i', 'c', 'h', 't'], ['n', 'o', 't'], none⟩]⟩, ⟨['w', 'e', 'n'], ['w', 'h', 'o', '.', 'A', 'C', 'C'], [⟨['w', 'e', 'n'], ['w', 'h', 'o', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['s', 'i', 'e'], ['s', 'h', 'e'], [⟨['s', 'i', 'e'], ['s', 'h', 'e'], none⟩]⟩, ⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], [⟨['e', 'r', 'm', 'o', 'r', 'd', 'e', 't'], ['m', 'u', 'r', 'd', 'e', 'r', 'e', 'd'], none⟩]⟩, ⟨['h', 'a', 't', '.'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex14a : Datum :=
  { id := "merchant2013_ex14a"
    source := ⟨"merchant-2013", "(14a)"⟩
    language := "stan1293"
    primaryText := "Who is sending you to Iraq? I’m being sent by Bush."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex14b_i : Datum :=
  { id := "merchant2013_ex14b_i"
    source := ⟨"merchant-2013", "(14b.i)"⟩
    language := "stan1295"
    primaryText := "Wer hat den Jungen untersucht? Er wurde von einer Psychologin untersucht."
    glossedWords := [⟨['W', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['W', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e', 'n'], ['b', 'o', 'y'], [⟨['J', 'u', 'n', 'g', 'e', 'n'], ['b', 'o', 'y'], none⟩]⟩, ⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't', '?'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], [⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], none⟩]⟩, ⟨['E', 'r'], ['h', 'e'], [⟨['E', 'r'], ['h', 'e'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['e', 'i', 'n', 'e', 'r'], ['a'], [⟨['e', 'i', 'n', 'e', 'r'], ['a'], none⟩]⟩, ⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'D', 'A', 'T'], [⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't', '.'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], [⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex14b_ii : Datum :=
  { id := "merchant2013_ex14b_ii"
    source := ⟨"merchant-2013", "(14b.ii)"⟩
    language := "stan1295"
    primaryText := "Von wem wurde der Junge untersucht? Eine Psychologin hat ihn untersucht."
    glossedWords := [⟨['V', 'o', 'n'], ['b', 'y'], [⟨['V', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['w', 'e', 'm'], ['w', 'h', 'o', '.', 'D', 'A', 'T'], [⟨['w', 'e', 'm'], ['w', 'h', 'o', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['d', 'e', 'r'], ['t', 'h', 'e'], [⟨['d', 'e', 'r'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], [⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], none⟩]⟩, ⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't', '?'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], [⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], none⟩]⟩, ⟨['E', 'i', 'n', 'e'], ['a'], [⟨['E', 'i', 'n', 'e'], ['a'], none⟩]⟩, ⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'N', 'O', 'M'], [⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['i', 'h', 'n'], ['h', 'i', 'm'], [⟨['i', 'h', 'n'], ['h', 'i', 'm'], none⟩]⟩, ⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't', '.'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], [⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex15a : Datum :=
  { id := "merchant2013_ex15a"
    source := ⟨"merchant-2013", "(15a)"⟩
    language := "stan1293"
    primaryText := "Some bring roses and lilies are brought by others."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex15b : Datum :=
  { id := "merchant2013_ex15b"
    source := ⟨"merchant-2013", "(15b)"⟩
    language := "stan1293"
    primaryText := "Lilies are brought by some but others bring roses."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex16a : Datum :=
  { id := "merchant2013_ex16a"
    source := ⟨"merchant-2013", "(16a)"⟩
    language := "stan1293"
    primaryText := "MAX brought the roses—they weren’t brought by AMY!"
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex16b : Datum :=
  { id := "merchant2013_ex16b"
    source := ⟨"merchant-2013", "(16b)"⟩
    language := "stan1295"
    primaryText := "Der Junge wurde von einer Psychologin untersucht, und ein Kinderarzt hat ihn auch untersucht."
    glossedWords := [⟨['D', 'e', 'r'], ['t', 'h', 'e'], [⟨['D', 'e', 'r'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], [⟨['J', 'u', 'n', 'g', 'e'], ['b', 'o', 'y'], none⟩]⟩, ⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], [⟨['w', 'u', 'r', 'd', 'e'], ['w', 'a', 's'], none⟩]⟩, ⟨['v', 'o', 'n'], ['b', 'y'], [⟨['v', 'o', 'n'], ['b', 'y'], none⟩]⟩, ⟨['e', 'i', 'n', 'e', 'r'], ['a'], [⟨['e', 'i', 'n', 'e', 'r'], ['a'], none⟩]⟩, ⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'D', 'A', 'T'], [⟨['P', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 'n'], ['p', 's', 'y', 'c', 'h', 'o', 'l', 'o', 'g', 'i', 's', 't', '.', 'D', 'A', 'T'], none⟩]⟩, ⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't', ','], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], [⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], none⟩]⟩, ⟨['u', 'n', 'd'], ['a', 'n', 'd'], [⟨['u', 'n', 'd'], ['a', 'n', 'd'], none⟩]⟩, ⟨['e', 'i', 'n'], ['a'], [⟨['e', 'i', 'n'], ['a'], none⟩]⟩, ⟨['K', 'i', 'n', 'd', 'e', 'r', 'a', 'r', 'z', 't'], ['p', 'e', 'd', 'i', 'a', 't', 'r', 'i', 'c', 'i', 'a', 'n', '.', 'N', 'O', 'M'], [⟨['K', 'i', 'n', 'd', 'e', 'r', 'a', 'r', 'z', 't'], ['p', 'e', 'd', 'i', 'a', 't', 'r', 'i', 'c', 'i', 'a', 'n', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['i', 'h', 'n'], ['h', 'i', 'm'], [⟨['i', 'h', 'n'], ['h', 'i', 'm'], none⟩]⟩, ⟨['a', 'u', 'c', 'h'], ['t', 'o', 'o'], [⟨['a', 'u', 'c', 'h'], ['t', 'o', 'o'], none⟩]⟩, ⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't', '.'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], [⟨['u', 'n', 't', 'e', 'r', 's', 'u', 'c', 'h', 't'], ['e', 'x', 'a', 'm', 'i', 'n', 'e', 'd'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex26a : Datum :=
  { id := "merchant2013_ex26a"
    source := ⟨"merchant-2013", "(26a)"⟩
    language := "mode1248"
    primaryText := "O Jannis skotose kapjon, ala ðen kserume pjos skotoθike."
    glossedWords := [⟨['O'], ['t', 'h', 'e'], [⟨['O'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'a', 'n', 'n', 'i', 's'], ['G', 'i', 'a', 'n', 'n', 'i', 's', '.', 'N', 'O', 'M'], [⟨['J', 'a', 'n', 'n', 'i', 's'], ['G', 'i', 'a', 'n', 'n', 'i', 's', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'k', 'o', 't', 'o', 's', 'e'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'A', 'C', 'T'], [⟨['s', 'k', 'o', 't', 'o', 's', 'e'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'A', 'C', 'T'], none⟩]⟩, ⟨['k', 'a', 'p', 'j', 'o', 'n', ','], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'A', 'C', 'C'], [⟨['k', 'a', 'p', 'j', 'o', 'n'], ['s', 'o', 'm', 'e', 'o', 'n', 'e', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'l', 'a'], ['b', 'u', 't'], [⟨['a', 'l', 'a'], ['b', 'u', 't'], none⟩]⟩, ⟨['ð', 'e', 'n'], ['n', 'o', 't'], [⟨['ð', 'e', 'n'], ['n', 'o', 't'], none⟩]⟩, ⟨['k', 's', 'e', 'r', 'u', 'm', 'e'], ['w', 'e', '.', 'k', 'n', 'o', 'w'], [⟨['k', 's', 'e', 'r', 'u', 'm', 'e'], ['w', 'e', '.', 'k', 'n', 'o', 'w'], none⟩]⟩, ⟨['p', 'j', 'o', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['p', 'j', 'o', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'k', 'o', 't', 'o', 'θ', 'i', 'k', 'e', '.'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'P', 'A', 'S', 'S'], [⟨['s', 'k', 'o', 't', 'o', 'θ', 'i', 'k', 'e'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'P', 'A', 'S', 'S'], none⟩]⟩]
    judgment := .marginal
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "active"), ("targetVoice", "passive")] }

def ex26b : Datum :=
  { id := "merchant2013_ex26b"
    source := ⟨"merchant-2013", "(26b)"⟩
    language := "mode1248"
    primaryText := "O Jannis skotoθike, ala ðen kserume pjos ton skotose."
    glossedWords := [⟨['O'], ['t', 'h', 'e'], [⟨['O'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'a', 'n', 'n', 'i', 's'], ['G', 'i', 'a', 'n', 'n', 'i', 's', '.', 'N', 'O', 'M'], [⟨['J', 'a', 'n', 'n', 'i', 's'], ['G', 'i', 'a', 'n', 'n', 'i', 's', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['s', 'k', 'o', 't', 'o', 'θ', 'i', 'k', 'e', ','], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'P', 'A', 'S', 'S'], [⟨['s', 'k', 'o', 't', 'o', 'θ', 'i', 'k', 'e'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'P', 'A', 'S', 'S'], none⟩]⟩, ⟨['a', 'l', 'a'], ['b', 'u', 't'], [⟨['a', 'l', 'a'], ['b', 'u', 't'], none⟩]⟩, ⟨['ð', 'e', 'n'], ['n', 'o', 't'], [⟨['ð', 'e', 'n'], ['n', 'o', 't'], none⟩]⟩, ⟨['k', 's', 'e', 'r', 'u', 'm', 'e'], ['w', 'e', '.', 'k', 'n', 'o', 'w'], [⟨['k', 's', 'e', 'r', 'u', 'm', 'e'], ['w', 'e', '.', 'k', 'n', 'o', 'w'], none⟩]⟩, ⟨['p', 'j', 'o', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['p', 'j', 'o', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['t', 'o', 'n'], ['h', 'i', 'm', '.', 'A', 'C', 'C'], [⟨['t', 'o', 'n'], ['h', 'i', 'm', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['s', 'k', 'o', 't', 'o', 's', 'e', '.'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'A', 'C', 'T'], [⟨['s', 'k', 'o', 't', 'o', 's', 'e'], ['k', 'i', 'l', 'l', 'e', 'd', '.', 'A', 'C', 'T'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("ellipsis", "none"), ("antecedentVoice", "passive"), ("targetVoice", "active")] }

def ex30a : Datum :=
  { id := "merchant2013_ex30a"
    source := ⟨"johnson-2004", "p. 7"⟩
    language := "stan1293"
    primaryText := "This can freeze. Please do."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentV", "unaccusative"), ("targetV", "transitive")] }

def ex30b : Datum :=
  { id := "merchant2013_ex30b"
    source := ⟨"sag-1976", "(2.3.48)"⟩
    language := "stan1293"
    primaryText := "Bill melted the copper vase, and the magnesium vase did, too."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentV", "transitive"), ("targetV", "unaccusative")] }

def ex30c : Datum :=
  { id := "merchant2013_ex30c"
    source := ⟨"houser-mikkelsen-toosarvandani-2007", "p. 188"⟩
    language := "stan1293"
    primaryText := "Maria still tried to break the vase even though it wouldn’t."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentV", "transitive"), ("targetV", "unaccusative")] }

def ex31a : Datum :=
  { id := "merchant2013_ex31a"
    source := ⟨"merchant-2013", "(31a)"⟩
    language := "mode1248"
    primaryText := "Eklisan ena ðromo, alla ðen ksero pjos."
    glossedWords := [⟨['E', 'k', 'l', 'i', 's', 'a', 'n'], ['c', 'l', 'o', 's', 'e', 'd', '.', '3', 'P', 'L'], [⟨['E', 'k', 'l', 'i', 's', 'a', 'n'], ['c', 'l', 'o', 's', 'e', 'd', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['e', 'n', 'a'], ['a', '.', 'A', 'C', 'C'], [⟨['e', 'n', 'a'], ['a', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['ð', 'r', 'o', 'm', 'o', ','], ['r', 'o', 'a', 'd', '.', 'A', 'C', 'C'], [⟨['ð', 'r', 'o', 'm', 'o'], ['r', 'o', 'a', 'd', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'l', 'l', 'a'], ['b', 'u', 't'], [⟨['a', 'l', 'l', 'a'], ['b', 'u', 't'], none⟩]⟩, ⟨['ð', 'e', 'n'], ['n', 'o', 't'], [⟨['ð', 'e', 'n'], ['n', 'o', 't'], none⟩]⟩, ⟨['k', 's', 'e', 'r', 'o'], ['k', 'n', 'o', 'w', '.', '1', 'S', 'G'], [⟨['k', 's', 'e', 'r', 'o'], ['k', 'n', 'o', 'w', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['p', 'j', 'o', 's', '.'], ['w', 'h', 'i', 'c', 'h', '.', 'N', 'O', 'M'], [⟨['p', 'j', 'o', 's'], ['w', 'h', 'i', 'c', 'h', '.', 'N', 'O', 'M'], none⟩]⟩]
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "transitive"), ("targetV", "unaccusative")] }

def ex31b : Datum :=
  { id := "merchant2013_ex31b"
    source := ⟨"merchant-2013", "(31b)"⟩
    language := "mode1248"
    primaryText := "Eklisan ena ðromo, alla ðen ksero pjon."
    glossedWords := [⟨['E', 'k', 'l', 'i', 's', 'a', 'n'], ['c', 'l', 'o', 's', 'e', 'd', '.', '3', 'P', 'L'], [⟨['E', 'k', 'l', 'i', 's', 'a', 'n'], ['c', 'l', 'o', 's', 'e', 'd', '.', '3', 'P', 'L'], none⟩]⟩, ⟨['e', 'n', 'a'], ['a', '.', 'A', 'C', 'C'], [⟨['e', 'n', 'a'], ['a', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['ð', 'r', 'o', 'm', 'o', ','], ['r', 'o', 'a', 'd', '.', 'A', 'C', 'C'], [⟨['ð', 'r', 'o', 'm', 'o'], ['r', 'o', 'a', 'd', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['a', 'l', 'l', 'a'], ['b', 'u', 't'], [⟨['a', 'l', 'l', 'a'], ['b', 'u', 't'], none⟩]⟩, ⟨['ð', 'e', 'n'], ['n', 'o', 't'], [⟨['ð', 'e', 'n'], ['n', 'o', 't'], none⟩]⟩, ⟨['k', 's', 'e', 'r', 'o'], ['k', 'n', 'o', 'w', '.', '1', 'S', 'G'], [⟨['k', 's', 'e', 'r', 'o'], ['k', 'n', 'o', 'w', '.', '1', 'S', 'G'], none⟩]⟩, ⟨['p', 'j', 'o', 'n', '.'], ['w', 'h', 'i', 'c', 'h', '.', 'A', 'C', 'C'], [⟨['p', 'j', 'o', 'n'], ['w', 'h', 'i', 'c', 'h', '.', 'A', 'C', 'C'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "transitive"), ("targetV", "transitive")] }

def ex35a : Datum :=
  { id := "merchant2013_ex35a"
    source := ⟨"merchant-2013", "(35a)"⟩
    language := "stan1293"
    primaryText := "They market ethanol well in the Midwest, but regular gas doesn’t."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentV", "transitive"), ("targetV", "middle")] }

def ex35b : Datum :=
  { id := "merchant2013_ex35b"
    source := ⟨"merchant-2013", "(35b)"⟩
    language := "stan1293"
    primaryText := "They sell Hyundais in Greece because Hondas don’t."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentV", "transitive"), ("targetV", "middle")] }

def ex35c : Datum :=
  { id := "merchant2013_ex35c"
    source := ⟨"merchant-2013", "(35c)"⟩
    language := "stan1293"
    primaryText := "Studios generally release action films in the summer, and big-name comedies generally do as well."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentV", "transitive"), ("targetV", "middle")] }

def ex36a : Datum :=
  { id := "merchant2013_ex36a"
    source := ⟨"merchant-2013", "(36a)"⟩
    language := "stan1293"
    primaryText := "Ethanol markets well in the Midwest, though they don’t in the South."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentV", "middle"), ("targetV", "transitive")] }

def ex36b : Datum :=
  { id := "merchant2013_ex36b"
    source := ⟨"merchant-2013", "(36b)"⟩
    language := "stan1293"
    primaryText := "Hyundais don’t sell in Greece because dealers don’t."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentV", "middle"), ("targetV", "transitive")] }

def ex36c : Datum :=
  { id := "merchant2013_ex36c"
    source := ⟨"merchant-2013", "(36c)"⟩
    language := "stan1293"
    primaryText := "This kind of movie generally releases in the summer, though a studio might in the winter if it’s Christmas-themed."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "vpEllipsis"), ("antecedentV", "middle"), ("targetV", "transitive")] }

def ex38a : Datum :=
  { id := "merchant2013_ex38a"
    source := ⟨"merchant-2013", "(38a)"⟩
    language := "stan1293"
    primaryText := "They served the guests something, but I don’t know what."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "doubleObject"), ("targetV", "doubleObject")] }

def ex38b : Datum :=
  { id := "merchant2013_ex38b"
    source := ⟨"merchant-2013", "(38b)"⟩
    language := "stan1293"
    primaryText := "They served something to the guests, but I don’t know what."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "applicativeTo"), ("targetV", "applicativeTo")] }

def ex38c : Datum :=
  { id := "merchant2013_ex38c"
    source := ⟨"merchant-2013", "(38c)"⟩
    language := "stan1293"
    primaryText := "They served someone the meal, but I don’t know who."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "doubleObject"), ("targetV", "doubleObject")] }

def ex39a : Datum :=
  { id := "merchant2013_ex39a"
    source := ⟨"merchant-2013", "(39a)"⟩
    language := "stan1293"
    primaryText := "They served someone the meal, but I don’t know to whom."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "doubleObject"), ("targetV", "applicativeTo")] }

def ex40a : Datum :=
  { id := "merchant2013_ex40a"
    source := ⟨"merchant-2013", "(40a)"⟩
    language := "stan1293"
    primaryText := "Mary was flirting, but they wouldn’t say with who."
    judgment := .acceptable
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "plain"), ("targetV", "plain")] }

def ex40b : Datum :=
  { id := "merchant2013_ex40b"
    source := ⟨"merchant-2013", "(40b)"⟩
    language := "stan1293"
    primaryText := "Mary was flirting, but they wouldn’t say who."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "plain"), ("targetV", "applicativeWith")] }

def ex41a : Datum :=
  { id := "merchant2013_ex41a"
    source := ⟨"merchant-2013", "(41a)"⟩
    language := "stan1293"
    primaryText := "They sent the package—find out who to!"
    judgment := .acceptable
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "plain"), ("targetV", "plain")] }

def ex41b : Datum :=
  { id := "merchant2013_ex41b"
    source := ⟨"merchant-2013", "(41b)"⟩
    language := "stan1293"
    primaryText := "They sent the package—find out who!"
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "plain"), ("targetV", "applicativeTo")] }

def ex43a : Datum :=
  { id := "merchant2013_ex43a"
    source := ⟨"merchant-2013", "(43a)"⟩
    language := "stan1293"
    primaryText := "They embroidered something with peace signs, but I don’t know what on."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "applicativeWith"), ("targetV", "applicativeOn")] }

def ex43b : Datum :=
  { id := "merchant2013_ex43b"
    source := ⟨"merchant-2013", "(43b)"⟩
    language := "stan1293"
    primaryText := "They embroidered something on their jackets, but I don’t know with what."
    context := "On the image impression reading of with what, not the manner reading."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "sluicing"), ("antecedentV", "applicativeOn"), ("targetV", "applicativeWith")] }

def ex44 : Datum :=
  { id := "merchant2013_ex44"
    source := ⟨"merchant-2013", "(44)"⟩
    language := "stan1293"
    primaryText := "She embroiders peace signs on jackets more often than she does with swastikas."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "pseudogapping"), ("antecedentV", "applicativeOn"), ("targetV", "applicativeWith")] }

def ex45a : Datum :=
  { id := "merchant2013_ex45a"
    source := ⟨"merchant-2013", "(45a)"⟩
    language := "stan1293"
    primaryText := "Abby flirted more often in general than Beth did Max."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "pseudogapping"), ("antecedentV", "plain"), ("targetV", "applicativeWith")] }

def ex45b : Datum :=
  { id := "merchant2013_ex45b"
    source := ⟨"merchant-2013", "(45b)"⟩
    language := "stan1293"
    primaryText := "Abby flirted with Ben more often than she did Ryan."
    judgment := .marginal
    paperFeatures := [("ellipsis", "pseudogapping"), ("antecedentV", "applicativeWith"), ("targetV", "applicativeWith")] }

def ex46a : Datum :=
  { id := "merchant2013_ex46a"
    source := ⟨"merchant-2013", "(46a)"⟩
    language := "stan1293"
    primaryText := "He’d give Yale money more readily than he would to charity."
    judgment := .ungrammatical
    paperFeatures := [("ellipsis", "pseudogapping"), ("antecedentV", "doubleObject"), ("targetV", "applicativeTo")] }

def ex46b : Datum :=
  { id := "merchant2013_ex46b"
    source := ⟨"merchant-2013", "(46b)"⟩
    language := "stan1293"
    primaryText := "He’d give money more readily to Yale than he would charity."
    judgment := .marginal
    paperFeatures := [("ellipsis", "pseudogapping"), ("antecedentV", "applicativeTo"), ("targetV", "applicativeTo")] }

def ex49a : Datum :=
  { id := "merchant2013_ex49a"
    source := ⟨"merchant-2013", "(49a)"⟩
    language := "stan1293"
    primaryText := "The door was closed. The wind blew the door open and no one closed it. Finally, Maribel did again."
    judgment := .ungrammatical
    readings := [("restitutive", .ungrammatical)]
    paperFeatures := [("ellipsis", "vpEllipsis")] }

def all : List Datum := [ex1a, ex1b, ex1c, ex1d, ex1e, ex1f, ex1g, ex1h, ex1i, ex1j, ex2a, ex2b, ex2c, ex2d, ex2e, ex2f, ex2g, ex2h, ex2i, ex2j, ex2k, ex3a, ex3b, ex5a, ex5b, ex24a, ex6a, ex6b, ex7a, ex7b, ex25a, ex25b, ex8, ex9a, ex9b, ex10a, ex10b, ex11a, ex11b, ex12a, ex12b, ex13a, ex13b, ex13c, ex13d, ex14a, ex14b_i, ex14b_ii, ex15a, ex15b, ex16a, ex16b, ex26a, ex26b, ex30a, ex30b, ex30c, ex31a, ex31b, ex35a, ex35b, ex35c, ex36a, ex36b, ex36c, ex38a, ex38b, ex38c, ex39a, ex40a, ex40b, ex41a, ex41b, ex43a, ex43b, ex44, ex45a, ex45b, ex46a, ex46b, ex49a]

end Merchant2013.Examples
