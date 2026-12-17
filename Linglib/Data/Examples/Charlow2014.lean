module

public import Linglib.Data.Examples.Schema

/-!
# `Charlow2014` — typed example data

Auto-generated from `Linglib/Data/Examples/Charlow2014.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Charlow2014.Examples`.
-/

@[expose] public section

namespace Charlow2014.Examples

def ex4_1a : Datum :=
  { id := "charlow2014_ex4_1a"
    source := ⟨"charlow-2014", "(4.1a)"⟩
    language := "stan1293"
    primaryText := "If a relative of mine dies, I'll inherit a house."
    context := "A single rich relative has put the speaker in her will, though the speaker may not know who."
    judgment := .acceptable
    readings := [("∃ > if", .acceptable)] }

def ex4_1b : Datum :=
  { id := "charlow2014_ex4_1b"
    source := ⟨"charlow-2014", "(4.1b)"⟩
    language := "stan1293"
    primaryText := "If every relative of mine dies, I'll inherit a house."
    judgment := .acceptable
    readings := [("∀ > if", .unacceptable)] }

def ex4_1c : Datum :=
  { id := "charlow2014_ex4_1c"
    source := ⟨"charlow-2014", "(4.1c)"⟩
    language := "stan1293"
    primaryText := "If no relative of mine dies, I'll inherit a house."
    judgment := .acceptable
    readings := [("¬∃ > if", .unacceptable)] }

def ex4_2a : Datum :=
  { id := "charlow2014_ex4_2a"
    source := ⟨"charlow-2014", "(4.2a)"⟩
    language := "stan1293"
    primaryText := "No student read every book that a teacher of his recommended."
    context := "Teachers vary with students but not with books."
    judgment := .acceptable
    readings := [("no > ∃ > every (intermediate)", .acceptable)] }

def ex4_4 : Datum :=
  { id := "charlow2014_ex4_4"
    source := ⟨"schwarz-2001", "(25)"⟩
    language := "stan1293"
    primaryText := "No candidate submitted a paper he had written."
    judgment := .acceptable
    readings := [("∃ > no (pronoun bound)", .unacceptable)] }

def ex4_6 : Datum :=
  { id := "charlow2014_ex4_6"
    source := ⟨"charlow-2014", "(4.6)"⟩
    language := "stan1293"
    primaryText := "I didn't read a book by a famous linguist."
    judgment := .acceptable
    readings := [("a book > not > a famous linguist", .unacceptable)] }

def ex4_18b : Datum :=
  { id := "charlow2014_ex4_18b"
    source := ⟨"charlow-2014", "(4.18b)"⟩
    language := "stan1293"
    primaryText := "If a persuasive lawyer visits a relative of mine, I'll inherit a house."
    context := "For some relative of mine, if some persuasive lawyer or other visits them, I'll inherit a house; continue with 'she lives in Highland Park'."
    judgment := .acceptable
    readings := [("a relative > if > a lawyer", .acceptable)] }

def ex4_23a : Datum :=
  { id := "charlow2014_ex4_23a"
    source := ⟨"rooth-partee-1982", "(21c)"⟩
    language := "stan1293"
    primaryText := "Bill hopes that someone will hire a maid or a cook."
    context := "Bill either hopes de dicto that someone hires a maid, or hopes de dicto that someone hires a cook."
    judgment := .acceptable
    readings := [("or > hopes, indefinites de dicto", .acceptable)] }

def ex4_23b : Datum :=
  { id := "charlow2014_ex4_23b"
    source := ⟨"rooth-partee-1982", "(21a)"⟩
    language := "stan1293"
    primaryText := "Bill hopes that someone will hire a maid and a cook."
    judgment := .acceptable
    readings := [("and > hopes", .unacceptable)] }

def ex4_24b : Datum :=
  { id := "charlow2014_ex4_24b"
    source := ⟨"charlow-2014", "(4.24b)"⟩
    language := "stan1293"
    primaryText := "Either everyone ate a steak or a hamburger. (I've forgotten which.)"
    judgment := .acceptable
    readings := [("either everyone ate a steak, or everyone ate a hamburger (or > every > a)", .acceptable)] }

def ex4_25b : Datum :=
  { id := "charlow2014_ex4_25b"
    source := ⟨"charlow-2014", "(4.25b)"⟩
    language := "stan1293"
    primaryText := "If a farmer owns a donkey or a horse, he beats it."
    judgment := .acceptable
    readings := [("every farmer beats every donkey or horse he owns", .acceptable)] }

def ex5_7a : Datum :=
  { id := "charlow2014_ex5_7a"
    source := ⟨"charlow-2014", "(5.7a)"⟩
    language := "stan1293"
    primaryText := "If everyone thinks John will come, we'll have to invite him. If everyone thinks BILL will come, we WON'T have to invite him."
    context := "Sloppy reading of the elided pronoun: we won't have to invite Bill."
    judgment := .acceptable
    readings := [("sloppy (him = Bill)", .acceptable)] }

def ex5_22 : Datum :=
  { id := "charlow2014_ex5_22"
    source := ⟨"charlow-2014", "(5.22)"⟩
    language := "stan1293"
    primaryText := "Everyone heard the rumor that at least six senators supported Cruz's filibuster. It turned out to be erroneous: they numbered at most three."
    context := "'they' refers to the senators who supported the filibuster."
    judgment := .acceptable
    readings := [("they = maximal refset", .acceptable)] }

def ex5_23 : Datum :=
  { id := "charlow2014_ex5_23"
    source := ⟨"charlow-2014", "(5.23)"⟩
    language := "stan1293"
    primaryText := "It's absolutely false that no senators admire Cruz. But even so, they're all very junior."
    context := "'they' refers to the senators who admire Cruz."
    judgment := .acceptable
    readings := [("they = maximal refset", .acceptable)] }

def ex5_27b : Datum :=
  { id := "charlow2014_ex5_27b"
    source := ⟨"charlow-2014", "(5.27b)"⟩
    language := "stan1293"
    primaryText := "He also only introduced BILL to SUE."
    context := "Reply to 'John only introduced BILL to Mary' at a party where Mary met only Bill and Sue also met only Bill."
    judgment := .acceptable
    readings := [("also > SUE > only > BILL", .acceptable)] }

def all : List Datum := [ex4_1a, ex4_1b, ex4_1c, ex4_2a, ex4_4, ex4_6, ex4_18b, ex4_23a, ex4_23b, ex4_24b, ex4_25b, ex5_7a, ex5_22, ex5_23, ex5_27b]

end Charlow2014.Examples
