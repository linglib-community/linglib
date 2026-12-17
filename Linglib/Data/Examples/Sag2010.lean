module

public import Linglib.Data.Examples.Schema

/-!
# `Sag2010` — typed example data

Auto-generated from `Linglib/Data/Examples/Sag2010.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Sag2010.Examples`.
-/

@[expose] public section

namespace Sag2010.Examples

def ex7a : Datum :=
  { id := "sag2010_ex7a"
    source := ⟨"sag-2010", "(7a)"⟩
    language := "stan1293"
    primaryText := "My bagels, she likes."
    judgment := .acceptable
    paperFeatures := [("construction", "topicalized"), ("parameter", "distinguished")] }

def ex7b : Datum :=
  { id := "sag2010_ex7b"
    source := ⟨"sag-2010", "(7b)"⟩
    language := "stan1293"
    primaryText := "What (books) do they like?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "distinguished"), ("whForm", "what"), ("whCategory", "np")] }

def ex7c : Datum :=
  { id := "sag2010_ex7c"
    source := ⟨"sag-2010", "(7c)"⟩
    language := "stan1293"
    primaryText := "(the person) who(se book) they like ..."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "distinguished"), ("whForm", "who"), ("whCategory", "np")] }

def ex7d : Datum :=
  { id := "sag2010_ex7d"
    source := ⟨"sag-2010", "(7d)"⟩
    language := "stan1293"
    primaryText := "What a play he wrote!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "distinguished"), ("whForm", "whatA"), ("whCategory", "detSing")] }

def ex7e : Datum :=
  { id := "sag2010_ex7e"
    source := ⟨"sag-2010", "(7e)"⟩
    language := "stan1293"
    primaryText := "the more books they read ..."
    judgment := .acceptable
    paperFeatures := [("construction", "theClause"), ("parameter", "distinguished"), ("the", "true")] }

def ex8a : Datum :=
  { id := "sag2010_ex8a"
    source := ⟨"sag-2010", "(8a)"⟩
    language := "stan1293"
    primaryText := "Which bagels, she likes."
    judgment := .ungrammatical
    paperFeatures := [("construction", "topicalized"), ("parameter", "distinguished"), ("whForm", "which"), ("whCategory", "det")] }

def ex8a_ii : Datum :=
  { id := "sag2010_ex8a_ii"
    source := ⟨"sag-2010", "(8a)"⟩
    language := "stan1293"
    primaryText := "Who, she likes."
    judgment := .ungrammatical
    paperFeatures := [("construction", "topicalized"), ("parameter", "distinguished"), ("whForm", "who"), ("whCategory", "np")] }

def ex8b : Datum :=
  { id := "sag2010_ex8b"
    source := ⟨"sag-2010", "(8b)"⟩
    language := "stan1293"
    primaryText := "What a book do they like?"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "distinguished"), ("whForm", "whatA"), ("whCategory", "detSing")] }

def ex8c : Datum :=
  { id := "sag2010_ex8c"
    source := ⟨"sag-2010", "(8c)"⟩
    language := "stan1293"
    primaryText := "the thing what they like ..."
    judgment := .marginal
    paperFeatures := [("construction", "whRelative"), ("parameter", "distinguished"), ("whForm", "what"), ("whCategory", "np")] }

def ex8d : Datum :=
  { id := "sag2010_ex8d"
    source := ⟨"sag-2010", "(8d)"⟩
    language := "stan1293"
    primaryText := "Which bagels she likes!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "distinguished"), ("whForm", "which"), ("whCategory", "det")] }

def ex8d_ii : Datum :=
  { id := "sag2010_ex8d_ii"
    source := ⟨"sag-2010", "(8d)"⟩
    language := "stan1293"
    primaryText := "What she likes!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "distinguished"), ("whForm", "what"), ("whCategory", "np")] }

def ex8e : Datum :=
  { id := "sag2010_ex8e"
    source := ⟨"sag-2010", "(8e)"⟩
    language := "stan1293"
    primaryText := "which books they read, the more they learn."
    judgment := .ungrammatical
    paperFeatures := [("construction", "theClause"), ("parameter", "distinguished"), ("whForm", "which"), ("whCategory", "det")] }

def ex9a : Datum :=
  { id := "sag2010_ex9a"
    source := ⟨"sag-2010", "(9a)"⟩
    language := "stan1293"
    primaryText := "Who did they visit?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "who"), ("whCategory", "np")] }

def ex9b : Datum :=
  { id := "sag2010_ex9b"
    source := ⟨"sag-2010", "(9b)"⟩
    language := "stan1293"
    primaryText := "Who they visited!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "who"), ("whCategory", "np")] }

def ex9c : Datum :=
  { id := "sag2010_ex9c"
    source := ⟨"sag-2010", "(9c)"⟩
    language := "stan1293"
    primaryText := "The person who they visited ..."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "who"), ("whCategory", "np")] }

def ex10a : Datum :=
  { id := "sag2010_ex10a"
    source := ⟨"sag-2010", "(10a)"⟩
    language := "stan1293"
    primaryText := "Whose book did she read?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "whose"), ("whCategory", "det")] }

def ex10b : Datum :=
  { id := "sag2010_ex10b"
    source := ⟨"sag-2010", "(10b)"⟩
    language := "stan1293"
    primaryText := "Whose book she read!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "whose"), ("whCategory", "det")] }

def ex10c : Datum :=
  { id := "sag2010_ex10c"
    source := ⟨"sag-2010", "(10c)"⟩
    language := "stan1293"
    primaryText := "The person whose book she read ..."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "whose"), ("whCategory", "det")] }

def ex11a : Datum :=
  { id := "sag2010_ex11a"
    source := ⟨"sag-2010", "(11a)"⟩
    language := "stan1293"
    primaryText := "What did she read?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "np")] }

def ex11b : Datum :=
  { id := "sag2010_ex11b"
    source := ⟨"sag-2010", "(11b)"⟩
    language := "stan1293"
    primaryText := "What she read!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "np")] }

def ex11c : Datum :=
  { id := "sag2010_ex11c"
    source := ⟨"sag-2010", "(11c)"⟩
    language := "stan1293"
    primaryText := "The only book what she read ..."
    judgment := .marginal
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "np")] }

def ex12a : Datum :=
  { id := "sag2010_ex12a"
    source := ⟨"sag-2010", "(12a)"⟩
    language := "stan1293"
    primaryText := "What book did she read?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "detSing")] }

def ex12b : Datum :=
  { id := "sag2010_ex12b"
    source := ⟨"sag-2010", "(12b)"⟩
    language := "stan1293"
    primaryText := "What book she read!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "detSing")] }

def ex12c : Datum :=
  { id := "sag2010_ex12c"
    source := ⟨"sag-2010", "(12c)"⟩
    language := "stan1293"
    primaryText := "The only one what book she read ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "detSing")] }

def ex13a : Datum :=
  { id := "sag2010_ex13a"
    source := ⟨"sag-2010", "(13a)"⟩
    language := "stan1293"
    primaryText := "What books did she read?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "detPl")] }

def ex13b : Datum :=
  { id := "sag2010_ex13b"
    source := ⟨"sag-2010", "(13b)"⟩
    language := "stan1293"
    primaryText := "What books she read!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "detPl")] }

def ex13c : Datum :=
  { id := "sag2010_ex13c"
    source := ⟨"sag-2010", "(13c)"⟩
    language := "stan1293"
    primaryText := "The only ones what books she read ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "detPl")] }

def ex14a : Datum :=
  { id := "sag2010_ex14a"
    source := ⟨"sag-2010", "(14a)"⟩
    language := "stan1293"
    primaryText := "What fun did they manage to have?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "degree")] }

def ex14b : Datum :=
  { id := "sag2010_ex14b"
    source := ⟨"sag-2010", "(14b)"⟩
    language := "stan1293"
    primaryText := "What fun they managed to have!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "degree")] }

def ex14c : Datum :=
  { id := "sag2010_ex14c"
    source := ⟨"sag-2010", "(14c)"⟩
    language := "stan1293"
    primaryText := "The only thing what fun they managed to have ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "what"), ("whCategory", "degree")] }

def ex15a : Datum :=
  { id := "sag2010_ex15a"
    source := ⟨"sag-2010", "(15a)"⟩
    language := "stan1293"
    primaryText := "What a good time did they manage to have?"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "whatA"), ("whCategory", "detSing")] }

def ex15b : Datum :=
  { id := "sag2010_ex15b"
    source := ⟨"sag-2010", "(15b)"⟩
    language := "stan1293"
    primaryText := "What a good time they managed to have!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "whatA"), ("whCategory", "detSing")] }

def ex15c : Datum :=
  { id := "sag2010_ex15c"
    source := ⟨"sag-2010", "(15c)"⟩
    language := "stan1293"
    primaryText := "The only thing what a good time they managed to have ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "whatA"), ("whCategory", "detSing")] }

def ex16a : Datum :=
  { id := "sag2010_ex16a"
    source := ⟨"sag-2010", "(16a)"⟩
    language := "stan1293"
    primaryText := "Which did she read?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "which"), ("whCategory", "det")] }

def ex16b : Datum :=
  { id := "sag2010_ex16b"
    source := ⟨"sag-2010", "(16b)"⟩
    language := "stan1293"
    primaryText := "Which she read!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "which"), ("whCategory", "np")] }

def ex16c : Datum :=
  { id := "sag2010_ex16c"
    source := ⟨"sag-2010", "(16c)"⟩
    language := "stan1293"
    primaryText := "The only book which she read ..."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "which"), ("whCategory", "np")] }

def ex17a : Datum :=
  { id := "sag2010_ex17a"
    source := ⟨"sag-2010", "(17a)"⟩
    language := "stan1293"
    primaryText := "Which book did she read?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "which"), ("whCategory", "det")] }

def ex17b : Datum :=
  { id := "sag2010_ex17b"
    source := ⟨"sag-2010", "(17b)"⟩
    language := "stan1293"
    primaryText := "Which book she read!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "which"), ("whCategory", "det")] }

def ex17c : Datum :=
  { id := "sag2010_ex17c"
    source := ⟨"sag-2010", "(17c)"⟩
    language := "stan1293"
    primaryText := "The only one which book she read ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "which"), ("whCategory", "det")] }

def ex18a : Datum :=
  { id := "sag2010_ex18a"
    source := ⟨"sag-2010", "(18a)"⟩
    language := "stan1293"
    primaryText := "How did the bird irritate the wolf?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "how"), ("whCategory", "advpManner")] }

def ex18b : Datum :=
  { id := "sag2010_ex18b"
    source := ⟨"sag-2010", "(18b)"⟩
    language := "stan1293"
    primaryText := "How the bird irritated the wolf!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "how"), ("whCategory", "advpManner")] }

def ex18c : Datum :=
  { id := "sag2010_ex18c"
    source := ⟨"sag-2010", "(18c)"⟩
    language := "stan1293"
    primaryText := "The way how the bird irritated the wolf ..."
    judgment := .marginal
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "how"), ("whCategory", "advpManner")] }

def ex19a : Datum :=
  { id := "sag2010_ex19a"
    source := ⟨"sag-2010", "(19a)"⟩
    language := "stan1293"
    primaryText := "How was it?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "how"), ("whCategory", "ap")] }

def ex19b : Datum :=
  { id := "sag2010_ex19b"
    source := ⟨"sag-2010", "(19b)"⟩
    language := "stan1293"
    primaryText := "How it was!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "how"), ("whCategory", "ap")] }

def ex19c : Datum :=
  { id := "sag2010_ex19c"
    source := ⟨"sag-2010", "(19c)"⟩
    language := "stan1293"
    primaryText := "The color how it was ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "how"), ("whCategory", "ap")] }

def ex20a : Datum :=
  { id := "sag2010_ex20a"
    source := ⟨"sag-2010", "(20a)"⟩
    language := "stan1293"
    primaryText := "How tall did they get?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "how"), ("whCategory", "degree")] }

def ex20b : Datum :=
  { id := "sag2010_ex20b"
    source := ⟨"sag-2010", "(20b)"⟩
    language := "stan1293"
    primaryText := "How tall they got!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "how"), ("whCategory", "degree")] }

def ex20c : Datum :=
  { id := "sag2010_ex20c"
    source := ⟨"sag-2010", "(20c)"⟩
    language := "stan1293"
    primaryText := "The extent how tall they got ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "how"), ("whCategory", "degree")] }

def ex21a : Datum :=
  { id := "sag2010_ex21a"
    source := ⟨"sag-2010", "(21a)"⟩
    language := "stan1293"
    primaryText := "When did they do that?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "when"), ("whCategory", "ppTime")] }

def ex21b : Datum :=
  { id := "sag2010_ex21b"
    source := ⟨"sag-2010", "(21b)"⟩
    language := "stan1293"
    primaryText := "When they did that!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "when"), ("whCategory", "ppTime")] }

def ex21c : Datum :=
  { id := "sag2010_ex21c"
    source := ⟨"sag-2010", "(21c)"⟩
    language := "stan1293"
    primaryText := "The time when they did that ..."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "when"), ("whCategory", "ppTime")] }

def ex22a : Datum :=
  { id := "sag2010_ex22a"
    source := ⟨"sag-2010", "(22a)"⟩
    language := "stan1293"
    primaryText := "Where did they do that?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "where"), ("whCategory", "ppPlace")] }

def ex22b : Datum :=
  { id := "sag2010_ex22b"
    source := ⟨"sag-2010", "(22b)"⟩
    language := "stan1293"
    primaryText := "Where they did that!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "where"), ("whCategory", "ppPlace")] }

def ex22c : Datum :=
  { id := "sag2010_ex22c"
    source := ⟨"sag-2010", "(22c)"⟩
    language := "stan1293"
    primaryText := "The place where they did that ..."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "where"), ("whCategory", "ppPlace")] }

def ex23a : Datum :=
  { id := "sag2010_ex23a"
    source := ⟨"sag-2010", "(23a)"⟩
    language := "stan1293"
    primaryText := "Why did they do that?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inventory"), ("whForm", "why"), ("whCategory", "ppReason")] }

def ex23b : Datum :=
  { id := "sag2010_ex23b"
    source := ⟨"sag-2010", "(23b)"⟩
    language := "stan1293"
    primaryText := "Why they did that!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inventory"), ("whForm", "why"), ("whCategory", "ppReason")] }

def ex23c : Datum :=
  { id := "sag2010_ex23c"
    source := ⟨"sag-2010", "(23c)"⟩
    language := "stan1293"
    primaryText := "The reason why they did that ..."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "inventory"), ("whForm", "why"), ("whCategory", "ppReason")] }

def ex4a : Datum :=
  { id := "sag2010_ex4a"
    source := ⟨"sag-2010", "(4a)"⟩
    language := "stan1293"
    primaryText := "(I met the person) who they nominated."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "fillerCategory"), ("filler", "NP"), ("embedded", "true")] }

def ex4b : Datum :=
  { id := "sag2010_ex4b"
    source := ⟨"sag-2010", "(4b)"⟩
    language := "stan1293"
    primaryText := "(I'm looking for a bank) in which to place my trust."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "fillerCategory"), ("filler", "PP"), ("finite", "false"), ("embedded", "true")] }

def ex26a : Datum :=
  { id := "sag2010_ex26a"
    source := ⟨"sag-2010", "(26a)"⟩
    language := "stan1293"
    primaryText := "the person happy with whom Kim is ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "fillerCategory"), ("filler", "AP"), ("embedded", "true")] }

def ex26b : Datum :=
  { id := "sag2010_ex26b"
    source := ⟨"sag-2010", "(26b)"⟩
    language := "stan1293"
    primaryText := "visit what a mansion they did!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "fillerCategory"), ("filler", "VP")] }

def ex26c : Datum :=
  { id := "sag2010_ex26c"
    source := ⟨"sag-2010", "(26c)"⟩
    language := "stan1293"
    primaryText := "the more write books she does(, the more people listen)."
    judgment := .ungrammatical
    paperFeatures := [("construction", "theClause"), ("parameter", "fillerCategory"), ("filler", "VP")] }

def ex26d : Datum :=
  { id := "sag2010_ex26d"
    source := ⟨"sag-2010", "(26d)"⟩
    language := "stan1293"
    primaryText := "the people who(m) to confer with ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "fillerCategory"), ("filler", "NP"), ("finite", "false"), ("embedded", "true")] }

def ex63a : Datum :=
  { id := "sag2010_ex63a"
    source := ⟨"sag-2010", "(63a)"⟩
    language := "stan1293"
    primaryText := "Bagels, I like."
    judgment := .acceptable
    paperFeatures := [("construction", "topicalized"), ("parameter", "fillerCategory"), ("filler", "NP")] }

def ex63b : Datum :=
  { id := "sag2010_ex63b"
    source := ⟨"sag-2010", "(63b)"⟩
    language := "stan1293"
    primaryText := "Onto the table, they managed to throw seven books."
    judgment := .acceptable
    paperFeatures := [("construction", "topicalized"), ("parameter", "fillerCategory"), ("filler", "PP")] }

def ex63c : Datum :=
  { id := "sag2010_ex63c"
    source := ⟨"sag-2010", "(63c)"⟩
    language := "stan1293"
    primaryText := "Happy, I'm not."
    judgment := .acceptable
    paperFeatures := [("construction", "topicalized"), ("parameter", "fillerCategory"), ("filler", "AP")] }

def ex63d : Datum :=
  { id := "sag2010_ex63d"
    source := ⟨"sag-2010", "(63d)"⟩
    language := "stan1293"
    primaryText := "Carefully, she rotated the timing device."
    judgment := .acceptable
    paperFeatures := [("construction", "topicalized"), ("parameter", "fillerCategory"), ("filler", "AdvP")] }

def ex76a : Datum :=
  { id := "sag2010_ex76a"
    source := ⟨"sag-2010", "(76a)"⟩
    language := "stan1293"
    primaryText := "What an interesting person Kim wrote about!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "fillerCategory"), ("filler", "NP")] }

def ex76b : Datum :=
  { id := "sag2010_ex76b"
    source := ⟨"sag-2010", "(76b)"⟩
    language := "stan1293"
    primaryText := "How happy Kim is!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "fillerCategory"), ("filler", "AP")] }

def ex76c : Datum :=
  { id := "sag2010_ex76c"
    source := ⟨"sag-2010", "(76c)"⟩
    language := "stan1293"
    primaryText := "How quickly they forget!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "fillerCategory"), ("filler", "AdvP")] }

def ex76d : Datum :=
  { id := "sag2010_ex76d"
    source := ⟨"sag-2010", "(76d)"⟩
    language := "stan1293"
    primaryText := "How under the weather she appears to be!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "fillerCategory"), ("filler", "PP")] }

def ex76e : Datum :=
  { id := "sag2010_ex76e"
    source := ⟨"sag-2010", "(76e)"⟩
    language := "stan1293"
    primaryText := "Go to what a fine store he would!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "fillerCategory"), ("filler", "VP")] }

def ex76f : Datum :=
  { id := "sag2010_ex76f"
    source := ⟨"sag-2010", "(76f)"⟩
    language := "stan1293"
    primaryText := "Go to the store how often he would!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "fillerCategory"), ("filler", "VP")] }

def ex86a : Datum :=
  { id := "sag2010_ex86a"
    source := ⟨"sag-2010", "(86a)"⟩
    language := "stan1293"
    primaryText := "Who did you see?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "fillerCategory"), ("filler", "NP"), ("inverted", "true")] }

def ex86b : Datum :=
  { id := "sag2010_ex86b"
    source := ⟨"sag-2010", "(86b)"⟩
    language := "stan1293"
    primaryText := "To whom did you send the letter?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "fillerCategory"), ("filler", "PP"), ("inverted", "true")] }

def ex86c : Datum :=
  { id := "sag2010_ex86c"
    source := ⟨"sag-2010", "(86c)"⟩
    language := "stan1293"
    primaryText := "How happy are they?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "fillerCategory"), ("filler", "AP"), ("inverted", "true")] }

def ex86d : Datum :=
  { id := "sag2010_ex86d"
    source := ⟨"sag-2010", "(86d)"⟩
    language := "stan1293"
    primaryText := "How quickly do you think you can do that?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "fillerCategory"), ("filler", "AdvP"), ("inverted", "true")] }

def ex87 : Datum :=
  { id := "sag2010_ex87"
    source := ⟨"sag-2010", "(87)"⟩
    language := "stan1293"
    primaryText := "Go to which store would they not?"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "fillerCategory"), ("filler", "VP"), ("inverted", "true")] }

def ex96a : Datum :=
  { id := "sag2010_ex96a"
    source := ⟨"sag-2010", "(96a)"⟩
    language := "stan1293"
    primaryText := "people with whom to confer"
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "fillerCategory"), ("filler", "PP"), ("finite", "false"), ("embedded", "true")] }

def ex96b : Datum :=
  { id := "sag2010_ex96b"
    source := ⟨"sag-2010", "(96b)"⟩
    language := "stan1293"
    primaryText := "people who(m) to confer with"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "fillerCategory"), ("filler", "NP"), ("finite", "false"), ("embedded", "true")] }

def ex96c : Datum :=
  { id := "sag2010_ex96c"
    source := ⟨"sag-2010", "(96c)"⟩
    language := "stan1293"
    primaryText := "the degree how happy to remain"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "fillerCategory"), ("filler", "AP"), ("finite", "false"), ("embedded", "true")] }

def ex96d : Datum :=
  { id := "sag2010_ex96d"
    source := ⟨"sag-2010", "(96d)"⟩
    language := "stan1293"
    primaryText := "the degree how happily to agree"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "fillerCategory"), ("filler", "AdvP"), ("finite", "false"), ("embedded", "true")] }

def ex96e : Datum :=
  { id := "sag2010_ex96e"
    source := ⟨"sag-2010", "(96e)"⟩
    language := "stan1293"
    primaryText := "the people talk to whom to dare to ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "fillerCategory"), ("filler", "VP"), ("finite", "false"), ("embedded", "true")] }

def ex27a : Datum :=
  { id := "sag2010_ex27a"
    source := ⟨"sag-2010", "(27a)"⟩
    language := "stan1293"
    primaryText := "Bagels, that I like."
    judgment := .ungrammatical
    paperFeatures := [("construction", "topicalized"), ("parameter", "headCategory"), ("head", "CP")] }

def ex27a_ii : Datum :=
  { id := "sag2010_ex27a_ii"
    source := ⟨"sag-2010", "(27a)"⟩
    language := "stan1293"
    primaryText := "who/which/what stuff that they like."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "headCategory"), ("head", "CP"), ("embedded", "true")] }

def ex27a_iii : Datum :=
  { id := "sag2010_ex27a_iii"
    source := ⟨"sag-2010", "(27a)"⟩
    language := "stan1293"
    primaryText := "who/which/what stuff that they like."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "headCategory"), ("head", "CP"), ("embedded", "true")] }

def ex27a_iiii : Datum :=
  { id := "sag2010_ex27a_iiii"
    source := ⟨"sag-2010", "(27a)"⟩
    language := "stan1293"
    primaryText := "who/which/what stuff that they like."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "headCategory"), ("head", "CP")] }

def ex28a : Datum :=
  { id := "sag2010_ex28a"
    source := ⟨"sag-2010", "(28a)"⟩
    language := "stan1293"
    primaryText := "How tall is Kim?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inversion"), ("filler", "AP"), ("inverted", "true")] }

def ex28a_ii : Datum :=
  { id := "sag2010_ex28a_ii"
    source := ⟨"sag-2010", "(28a)"⟩
    language := "stan1293"
    primaryText := "I wonder how tall is Kim."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inversion"), ("filler", "AP"), ("inverted", "true"), ("embedded", "true")] }

def ex28b : Datum :=
  { id := "sag2010_ex28b"
    source := ⟨"sag-2010", "(28b)"⟩
    language := "stan1293"
    primaryText := "Bagels, do they like?"
    judgment := .ungrammatical
    paperFeatures := [("construction", "topicalized"), ("parameter", "inversion"), ("inverted", "true")] }

def ex28b_ii : Datum :=
  { id := "sag2010_ex28b_ii"
    source := ⟨"sag-2010", "(28b)"⟩
    language := "stan1293"
    primaryText := "the one who did he see ..."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whRelative"), ("parameter", "inversion"), ("inverted", "true"), ("embedded", "true")] }

def ex28b_iii : Datum :=
  { id := "sag2010_ex28b_iii"
    source := ⟨"sag-2010", "(28b)"⟩
    language := "stan1293"
    primaryText := "How tall is Kim!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inversion"), ("filler", "AP"), ("inverted", "true")] }

def ex28b_iiii : Datum :=
  { id := "sag2010_ex28b_iiii"
    source := ⟨"sag-2010", "(28b)"⟩
    language := "stan1293"
    primaryText := "What a nice person is Kim talking to!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inversion"), ("inverted", "true")] }

def ex28c : Datum :=
  { id := "sag2010_ex28c"
    source := ⟨"sag-2010", "(28c)"⟩
    language := "stan1293"
    primaryText := "The more my head has ached, the more have I indulged in humor."
    judgment := .acceptable
    paperFeatures := [("construction", "theClause"), ("parameter", "inversion"), ("inverted", "true")] }

def ex28c_ii : Datum :=
  { id := "sag2010_ex28c_ii"
    source := ⟨"sag-2010", "(28c)"⟩
    language := "stan1293"
    primaryText := "The more my head has ached, the more I have indulged in humor."
    judgment := .acceptable
    paperFeatures := [("construction", "theClause"), ("parameter", "inversion")] }

def ex71a : Datum :=
  { id := "sag2010_ex71a"
    source := ⟨"sag-2010", "(71a)"⟩
    language := "stan1293"
    primaryText := "It's amazing what a nice person Sandy is."
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inversion"), ("embedded", "true")] }

def ex71a_ii : Datum :=
  { id := "sag2010_ex71a_ii"
    source := ⟨"sag-2010", "(71a)"⟩
    language := "stan1293"
    primaryText := "It's amazing what a nice person is Sandy."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inversion"), ("inverted", "true"), ("embedded", "true")] }

def ex71b : Datum :=
  { id := "sag2010_ex71b"
    source := ⟨"sag-2010", "(71b)"⟩
    language := "stan1293"
    primaryText := "What a nice person Sandy is!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inversion")] }

def ex71b_ii : Datum :=
  { id := "sag2010_ex71b_ii"
    source := ⟨"sag-2010", "(71b)"⟩
    language := "stan1293"
    primaryText := "What a nice person is Sandy!"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "inversion"), ("inverted", "true")] }

def ex84a : Datum :=
  { id := "sag2010_ex84a"
    source := ⟨"sag-2010", "(84a)"⟩
    language := "stan1293"
    primaryText := "Who will you visit?"
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inversion"), ("inverted", "true")] }

def ex84b : Datum :=
  { id := "sag2010_ex84b"
    source := ⟨"sag-2010", "(84b)"⟩
    language := "stan1293"
    primaryText := "Who you will visit?"
    judgment := .ungrammatical
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inversion")] }

def ex84c : Datum :=
  { id := "sag2010_ex84c"
    source := ⟨"sag-2010", "(84c)"⟩
    language := "stan1293"
    primaryText := "They don't know who you will visit."
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inversion"), ("embedded", "true")] }

def ex84d : Datum :=
  { id := "sag2010_ex84d"
    source := ⟨"sag-2010", "(84d)"⟩
    language := "stan1293"
    primaryText := "They don't know who will you visit."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "inversion"), ("inverted", "true"), ("embedded", "true")] }

def ex29a : Datum :=
  { id := "sag2010_ex29a"
    source := ⟨"sag-2010", "(29a)"⟩
    language := "stan1293"
    primaryText := "Bagels, (for us) to like."
    judgment := .ungrammatical
    paperFeatures := [("construction", "topicalized"), ("parameter", "finiteness"), ("finite", "false")] }

def ex29a_ii : Datum :=
  { id := "sag2010_ex29a_ii"
    source := ⟨"sag-2010", "(29a)"⟩
    language := "stan1293"
    primaryText := "It's amazing what a dunce (for them) to talk to."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "finiteness"), ("finite", "false"), ("embedded", "true")] }

def ex29a_iii : Datum :=
  { id := "sag2010_ex29a_iii"
    source := ⟨"sag-2010", "(29a)"⟩
    language := "stan1293"
    primaryText := "The harder (for them) to come, the harder (for them) to fall."
    judgment := .ungrammatical
    paperFeatures := [("construction", "theClause"), ("parameter", "finiteness"), ("filler", "AP"), ("finite", "false")] }

def ex29b : Datum :=
  { id := "sag2010_ex29b"
    source := ⟨"sag-2010", "(29b)"⟩
    language := "stan1293"
    primaryText := "I know how much time to take."
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "finiteness"), ("finite", "false"), ("embedded", "true")] }

def ex29b_ii : Datum :=
  { id := "sag2010_ex29b_ii"
    source := ⟨"sag-2010", "(29b)"⟩
    language := "stan1293"
    primaryText := "The time in which to finish ..."
    judgment := .acceptable
    paperFeatures := [("construction", "whRelative"), ("parameter", "finiteness"), ("filler", "PP"), ("finite", "false"), ("embedded", "true")] }

def ex71c : Datum :=
  { id := "sag2010_ex71c"
    source := ⟨"sag-2010", "(71c)"⟩
    language := "stan1293"
    primaryText := "It's amazing what a nice person (for) Sandy to be."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "finiteness"), ("finite", "false"), ("embedded", "true")] }

def ex85 : Datum :=
  { id := "sag2010_ex85"
    source := ⟨"sag-2010", "(85)"⟩
    language := "stan1293"
    primaryText := "It was unclear which museum to visit."
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "finiteness"), ("finite", "false"), ("embedded", "true")] }

def ex31a : Datum :=
  { id := "sag2010_ex31a"
    source := ⟨"sag-2010", "(31a)"⟩
    language := "stan1293"
    primaryText := "It's amazing what a nice guy Kim is."
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "independence"), ("embedded", "true")] }

def ex31b : Datum :=
  { id := "sag2010_ex31b"
    source := ⟨"sag-2010", "(31b)"⟩
    language := "stan1293"
    primaryText := "What a nice guy Kim is!"
    judgment := .acceptable
    paperFeatures := [("construction", "whExclamative"), ("parameter", "independence")] }

def ex67 : Datum :=
  { id := "sag2010_ex67"
    source := ⟨"sag-2010", "(67)"⟩
    language := "stan1293"
    primaryText := "How many of the visitors did he say that bagels, he would give to?"
    judgment := .ungrammatical
    paperFeatures := [("construction", "topicalized"), ("parameter", "island")] }

def ex74 : Datum :=
  { id := "sag2010_ex74"
    source := ⟨"sag-2010", "(74)"⟩
    language := "stan1293"
    primaryText := "This is the person that it's amazing what a nice present they gave to."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whExclamative"), ("parameter", "island")] }

def ex88a : Datum :=
  { id := "sag2010_ex88a"
    source := ⟨"sag-2010", "(88a)"⟩
    language := "stan1293"
    primaryText := "He's the kind of relative that I never know what sort of present to give to."
    judgment := .acceptable
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "island"), ("finite", "false"), ("embedded", "true")] }

def ex88b : Datum :=
  { id := "sag2010_ex88b"
    source := ⟨"sag-2010", "(88b)"⟩
    language := "stan1293"
    primaryText := "He's the kind of relative that I never know what sort of present I should give to."
    judgment := .marginal
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "island"), ("embedded", "true")] }

def ex88c : Datum :=
  { id := "sag2010_ex88c"
    source := ⟨"sag-2010", "(88c)"⟩
    language := "stan1293"
    primaryText := "He's the kind of relative that I don't know what sort of present they gave to."
    judgment := .ungrammatical
    paperFeatures := [("construction", "whInterrogative"), ("parameter", "island"), ("embedded", "true")] }

def all : List Datum := [ex7a, ex7b, ex7c, ex7d, ex7e, ex8a, ex8a_ii, ex8b, ex8c, ex8d, ex8d_ii, ex8e, ex9a, ex9b, ex9c, ex10a, ex10b, ex10c, ex11a, ex11b, ex11c, ex12a, ex12b, ex12c, ex13a, ex13b, ex13c, ex14a, ex14b, ex14c, ex15a, ex15b, ex15c, ex16a, ex16b, ex16c, ex17a, ex17b, ex17c, ex18a, ex18b, ex18c, ex19a, ex19b, ex19c, ex20a, ex20b, ex20c, ex21a, ex21b, ex21c, ex22a, ex22b, ex22c, ex23a, ex23b, ex23c, ex4a, ex4b, ex26a, ex26b, ex26c, ex26d, ex63a, ex63b, ex63c, ex63d, ex76a, ex76b, ex76c, ex76d, ex76e, ex76f, ex86a, ex86b, ex86c, ex86d, ex87, ex96a, ex96b, ex96c, ex96d, ex96e, ex27a, ex27a_ii, ex27a_iii, ex27a_iiii, ex28a, ex28a_ii, ex28b, ex28b_ii, ex28b_iii, ex28b_iiii, ex28c, ex28c_ii, ex71a, ex71a_ii, ex71b, ex71b_ii, ex84a, ex84b, ex84c, ex84d, ex29a, ex29a_ii, ex29a_iii, ex29b, ex29b_ii, ex71c, ex85, ex31a, ex31b, ex67, ex74, ex88a, ex88b, ex88c]

end Sag2010.Examples
