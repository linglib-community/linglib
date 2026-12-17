module

public import Linglib.Data.Examples.Schema
public import Linglib.Data.Examples.Readers
public import Mathlib.Tactic.DeriveFintype

/-!
# `Kratzer1998` — typed example data

Auto-generated from `Linglib/Data/Examples/Kratzer1998.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Kratzer1998.Examples`.
-/

@[expose] public section

namespace Kratzer1998.Examples

def ex01 : Datum :=
  { id := "kratzer1998_ex01"
    source := ⟨"abusch-1988", "WCCFL 7 SOT example"⟩
    language := "stan1293"
    primaryText := "John decided a week ago that in ten days he would say to his mother that they were having their last meal together."
    context := "Showcases that the underlined past tense \"were\" need not be interpreted as semantically past — the meal time is in the future of utterance, not the past."
    judgment := .acceptable
    readings := [("uninterpreted-past (SOT)", .acceptable)] }

def ex02 : Datum :=
  { id := "kratzer1998_ex02"
    source := ⟨"ogihara-1989", "ch. 2, (37)"⟩
    language := "stan1293"
    primaryText := "John said he would buy a fish that was still alive."
    context := "Past tense \"was\" inside the future-complement \"would buy\" — the alive-time is the future buying time, not the saying-time and not the utterance time."
    judgment := .acceptable
    readings := [("alive-at-buying (later-than-saying)", .acceptable), ("alive-at-saying", .acceptable)] }

def ex03 : Datum :=
  { id := "kratzer1998_ex03"
    source := ⟨"kratzer-1998", "(3)"⟩
    language := "stan1293"
    primaryText := "Mary predicted that she would know that she was pregnant the minute she got pregnant."
    context := "Multi-embedded SOT with two underlined past forms (\"was\", \"got\") both referring to future-of-utterance times."
    judgment := .acceptable
    readings := [("pregnancy-at-knowing (future-of-utterance)", .acceptable)] }

def ex05 : Datum :=
  { id := "kratzer1998_ex05"
    source := ⟨"kratzer-1998", "(5)"⟩
    language := "stan1293"
    primaryText := "He will marry a woman who went to Harvard."
    context := "The past tense \"went\" need not refer to a time before the utterance time: will shifts the evaluation time into the future and the embedded past takes us back from there, so the past cannot be analyzed as a pronoun."
    judgment := .acceptable
    readings := [("going-to-Harvard before the marrying time, not necessarily before utterance", .acceptable)] }

def ex29 : Datum :=
  { id := "kratzer1998_ex29"
    source := ⟨"kratzer-1998", "(29)"⟩
    language := "stan1293"
    primaryText := "John thinks that it is 10 o'clock."
    context := "Uttered at, say, 11 o'clock. John self-locates at 10 o'clock; his belief is not that the time of utterance is 10."
    judgment := .acceptable
    readings := [("de se (John self-locates at 10)", .acceptable), ("indexical (John thinks 11 is 10)", .marginal)] }

def ex30 : Datum :=
  { id := "kratzer1998_ex30"
    source := ⟨"kratzer-1998", "(30)"⟩
    language := "stan1293"
    primaryText := "John thinks that he has a headache."
    context := "Embedded present-under-present. John self-locates at a time when he has a headache."
    judgment := .acceptable
    readings := [("de se (headache at John's now)", .acceptable)] }

def ex32a : Datum :=
  { id := "kratzer1998_ex32a"
    source := ⟨"kratzer-1998", "(32a)"⟩
    language := "stan1293"
    primaryText := "John bought a fish that was still alive."
    context := "Relative clause past tense under a matrix past. The relative-clause tense can be zero-bound (simultaneous with buying) or independently past."
    judgment := .acceptable
    readings := [("simultaneous (alive-at-buying, zero tense in RC)", .acceptable), ("independent past (alive-before-buying, past in RC)", .acceptable)] }

def ex33a : Datum :=
  { id := "kratzer1998_ex33a"
    source := ⟨"kratzer-1998", "(33a)"⟩
    language := "stan1293"
    primaryText := "John said he would buy a fish that was still alive."
    context := "Same surface form as (2)/ex02, re-analyzed in Section 5 with zero-tense in the RC. Kratzer's own multi-LF variant (not attributed to Ogihara below this ex number in the paper)."
    judgment := .acceptable
    readings := [("RC zero-tense (alive-at-buying)", .acceptable), ("RC past-tense (alive-at-saying)", .acceptable)] }

def ex34a : Datum :=
  { id := "kratzer1998_ex34a"
    source := ⟨"kratzer-1998", "(34a)"⟩
    language := "stan1293"
    primaryText := "John thought two days ago that you would be sick yesterday."
    context := "Sickness is at yesterday (between thought-time two-days-ago and utterance). \"Would\" makes the relative future-from-thought reachable."
    judgment := .acceptable
    readings := [("sickness yesterday, after the self-located thought time (de se)", .acceptable)] }

def ex35a : Datum :=
  { id := "kratzer1998_ex35a"
    source := ⟨"kratzer-1998", "(35a)"⟩
    language := "stan1293"
    primaryText := "John thought two days ago that you were sick yesterday."
    context := "Without \"would\", the embedded past forces sickness at the thought-time (two days ago), which conflicts with the adverbial \"yesterday\"."
    judgment := .ungrammatical
    readings := [("sickness-at-thought-time", .ungrammatical)] }

def ex36a : Datum :=
  { id := "kratzer1998_ex36a"
    source := ⟨"kratzer-1998", "(36a)"⟩
    language := "stan1293"
    primaryText := "The ultrasound picture indicated that Mary is pregnant."
    context := "Past matrix with present embedded. Embedded present can be de re about a present state of Mary that the past ultrasound picture is about."
    judgment := .acceptable
    readings := [("de re on present state", .marginal)] }

def ex36b : Datum :=
  { id := "kratzer1998_ex36b"
    source := ⟨"kratzer-1998", "(36b)"⟩
    language := "stan1293"
    primaryText := "The ultrasound picture indicated of a present state of Mary's that it is a pregnancy."
    context := "Ogihara-style paraphrase that makes the temporal de re explicit."
    judgment := .acceptable
    readings := [("de re on present state (explicit)", .acceptable)] }

def ex40a : Datum :=
  { id := "kratzer1998_ex40a"
    source := ⟨"kratzer-1998", "(40a)"⟩
    language := "stan1293"
    primaryText := "Who built this Church? Borromini built this church."
    context := "Looking at churches in Italy, no previous discourse. English simple past acceptable out of the blue."
    judgment := .acceptable
    paperFeatures := [("form", "simple past"), ("context", "out of the blue")] }

def ex40b : Datum :=
  { id := "kratzer1998_ex40b"
    source := ⟨"kratzer-1998", "(40b)"⟩
    language := "stan1295"
    primaryText := "Wer baute diese Kirche? Borromini baute diese Kirche."
    glossedWords := [⟨['W', 'e', 'r'], ['W', 'h', 'o'], [⟨['W', 'e', 'r'], ['W', 'h', 'o'], none⟩]⟩, ⟨['b', 'a', 'u', 't', 'e'], ['b', 'u', 'i', 'l', 't'], [⟨['b', 'a', 'u', 't', 'e'], ['b', 'u', 'i', 'l', 't'], none⟩]⟩, ⟨['d', 'i', 'e', 's', 'e'], ['t', 'h', 'i', 's'], [⟨['d', 'i', 'e', 's', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['K', 'i', 'r', 'c', 'h', 'e'], ['c', 'h', 'u', 'r', 'c', 'h'], [⟨['K', 'i', 'r', 'c', 'h', 'e'], ['c', 'h', 'u', 'r', 'c', 'h'], none⟩]⟩, ⟨['B', 'o', 'r', 'r', 'o', 'm', 'i', 'n', 'i'], ['B', 'o', 'r', 'r', 'o', 'm', 'i', 'n', 'i'], [⟨['B', 'o', 'r', 'r', 'o', 'm', 'i', 'n', 'i'], ['B', 'o', 'r', 'r', 'o', 'm', 'i', 'n', 'i'], none⟩]⟩, ⟨['b', 'a', 'u', 't', 'e'], ['b', 'u', 'i', 'l', 't'], [⟨['b', 'a', 'u', 't', 'e'], ['b', 'u', 'i', 'l', 't'], none⟩]⟩, ⟨['d', 'i', 'e', 's', 'e'], ['t', 'h', 'i', 's'], [⟨['d', 'i', 'e', 's', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['K', 'i', 'r', 'c', 'h', 'e'], ['c', 'h', 'u', 'r', 'c', 'h'], [⟨['K', 'i', 'r', 'c', 'h', 'e'], ['c', 'h', 'u', 'r', 'c', 'h'], none⟩]⟩]
    context := "Looking at churches in Italy, no previous discourse. German simple past (Präteritum) infelicitous out of the blue."
    judgment := .ungrammatical
    paperFeatures := [("form", "Präteritum"), ("context", "out of the blue")] }

def ex40c : Datum :=
  { id := "kratzer1998_ex40c"
    source := ⟨"kratzer-1998", "(40c)"⟩
    language := "stan1295"
    primaryText := "Wer hat diese Kirche gebaut? Borromini hat diese Kirche gebaut."
    glossedWords := [⟨['W', 'e', 'r'], ['W', 'h', 'o'], [⟨['W', 'e', 'r'], ['W', 'h', 'o'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['d', 'i', 'e', 's', 'e'], ['t', 'h', 'i', 's'], [⟨['d', 'i', 'e', 's', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['K', 'i', 'r', 'c', 'h', 'e'], ['c', 'h', 'u', 'r', 'c', 'h'], [⟨['K', 'i', 'r', 'c', 'h', 'e'], ['c', 'h', 'u', 'r', 'c', 'h'], none⟩]⟩, ⟨['g', 'e', 'b', 'a', 'u', 't'], ['b', 'u', 'i', 'l', 't'], [⟨['g', 'e', 'b', 'a', 'u', 't'], ['b', 'u', 'i', 'l', 't'], none⟩]⟩, ⟨['B', 'o', 'r', 'r', 'o', 'm', 'i', 'n', 'i'], ['B', 'o', 'r', 'r', 'o', 'm', 'i', 'n', 'i'], [⟨['B', 'o', 'r', 'r', 'o', 'm', 'i', 'n', 'i'], ['B', 'o', 'r', 'r', 'o', 'm', 'i', 'n', 'i'], none⟩]⟩, ⟨['h', 'a', 't'], ['h', 'a', 's'], [⟨['h', 'a', 't'], ['h', 'a', 's'], none⟩]⟩, ⟨['d', 'i', 'e', 's', 'e'], ['t', 'h', 'i', 's'], [⟨['d', 'i', 'e', 's', 'e'], ['t', 'h', 'i', 's'], none⟩]⟩, ⟨['K', 'i', 'r', 'c', 'h', 'e'], ['c', 'h', 'u', 'r', 'c', 'h'], [⟨['K', 'i', 'r', 'c', 'h', 'e'], ['c', 'h', 'u', 'r', 'c', 'h'], none⟩]⟩, ⟨['g', 'e', 'b', 'a', 'u', 't'], ['b', 'u', 'i', 'l', 't'], [⟨['g', 'e', 'b', 'a', 'u', 't'], ['b', 'u', 'i', 'l', 't'], none⟩]⟩]
    context := "Same out-of-the-blue Italy-church scenario. Standard German Perfekt is felicitous where simple past is not."
    judgment := .acceptable
    paperFeatures := [("form", "Perfekt"), ("context", "out of the blue")] }

def ex41a : Datum :=
  { id := "kratzer1998_ex41a"
    source := ⟨"kratzer-1998", "(41a)"⟩
    language := "stan1293"
    primaryText := "We will answer every letter that we got."
    context := "English simple past in a relative clause inside a future matrix. Felicitous even without a contextually salient past interval."
    judgment := .acceptable
    paperFeatures := [("form", "simple past")] }

def ex41b : Datum :=
  { id := "kratzer1998_ex41b"
    source := ⟨"kratzer-1998", "(41b)"⟩
    language := "stan1295"
    primaryText := "Wir werden jeden Brief beantworten, den wir bekamen."
    glossedWords := [⟨['W', 'i', 'r'], ['W', 'e'], [⟨['W', 'i', 'r'], ['W', 'e'], none⟩]⟩, ⟨['w', 'e', 'r', 'd', 'e', 'n'], ['w', 'i', 'l', 'l'], [⟨['w', 'e', 'r', 'd', 'e', 'n'], ['w', 'i', 'l', 'l'], none⟩]⟩, ⟨['j', 'e', 'd', 'e', 'n'], ['e', 'v', 'e', 'r', 'y'], [⟨['j', 'e', 'd', 'e', 'n'], ['e', 'v', 'e', 'r', 'y'], none⟩]⟩, ⟨['B', 'r', 'i', 'e', 'f'], ['l', 'e', 't', 't', 'e', 'r'], [⟨['B', 'r', 'i', 'e', 'f'], ['l', 'e', 't', 't', 'e', 'r'], none⟩]⟩, ⟨['b', 'e', 'a', 'n', 't', 'w', 'o', 'r', 't', 'e', 'n'], ['a', 'n', 's', 'w', 'e', 'r'], [⟨['b', 'e', 'a', 'n', 't', 'w', 'o', 'r', 't', 'e', 'n'], ['a', 'n', 's', 'w', 'e', 'r'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'a', 't'], [⟨['d', 'e', 'n'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['w', 'i', 'r'], ['w', 'e'], [⟨['w', 'i', 'r'], ['w', 'e'], none⟩]⟩, ⟨['b', 'e', 'k', 'a', 'm', 'e', 'n'], ['r', 'e', 'c', 'e', 'i', 'v', 'e', 'd'], [⟨['b', 'e', 'k', 'a', 'm', 'e', 'n'], ['r', 'e', 'c', 'e', 'i', 'v', 'e', 'd'], none⟩]⟩]
    context := "Same content as (41a) in Standard German Präteritum. Needs a contextually salient past time to be acceptable."
    judgment := .acceptable
    paperFeatures := [("form", "Präteritum")] }

def ex41c : Datum :=
  { id := "kratzer1998_ex41c"
    source := ⟨"kratzer-1998", "(41c)"⟩
    language := "stan1295"
    primaryText := "Wir werden jeden Brief beantworten, den wir bekommen haben."
    glossedWords := [⟨['W', 'i', 'r'], ['W', 'e'], [⟨['W', 'i', 'r'], ['W', 'e'], none⟩]⟩, ⟨['w', 'e', 'r', 'd', 'e', 'n'], ['w', 'i', 'l', 'l'], [⟨['w', 'e', 'r', 'd', 'e', 'n'], ['w', 'i', 'l', 'l'], none⟩]⟩, ⟨['j', 'e', 'd', 'e', 'n'], ['e', 'v', 'e', 'r', 'y'], [⟨['j', 'e', 'd', 'e', 'n'], ['e', 'v', 'e', 'r', 'y'], none⟩]⟩, ⟨['B', 'r', 'i', 'e', 'f'], ['l', 'e', 't', 't', 'e', 'r'], [⟨['B', 'r', 'i', 'e', 'f'], ['l', 'e', 't', 't', 'e', 'r'], none⟩]⟩, ⟨['b', 'e', 'a', 'n', 't', 'w', 'o', 'r', 't', 'e', 'n'], ['a', 'n', 's', 'w', 'e', 'r'], [⟨['b', 'e', 'a', 'n', 't', 'w', 'o', 'r', 't', 'e', 'n'], ['a', 'n', 's', 'w', 'e', 'r'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'a', 't'], [⟨['d', 'e', 'n'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['w', 'i', 'r'], ['w', 'e'], [⟨['w', 'i', 'r'], ['w', 'e'], none⟩]⟩, ⟨['b', 'e', 'k', 'o', 'm', 'm', 'e', 'n'], ['g', 'o', 't', 't', 'e', 'n'], [⟨['b', 'e', 'k', 'o', 'm', 'm', 'e', 'n'], ['g', 'o', 't', 't', 'e', 'n'], none⟩]⟩, ⟨['h', 'a', 'b', 'e', 'n'], ['h', 'a', 'v', 'e'], [⟨['h', 'a', 'b', 'e', 'n'], ['h', 'a', 'v', 'e'], none⟩]⟩]
    context := "Same content as (41a/b) but with German Perfekt in the RC. Felicitous without a salient past time."
    judgment := .acceptable
    paperFeatures := [("form", "Perfekt")] }

def ex42a : Datum :=
  { id := "kratzer1998_ex42a"
    source := ⟨"kratzer-1998", "(42a)"⟩
    language := "stan1293"
    primaryText := "John dreamed about eating a fish that he caught himself."
    context := "RC past \"caught\" can have either an anaphoric reading (relative to the dream-time) or an independent backward-shifted reading."
    judgment := .acceptable
    readings := [("anaphoric (caught-before-dreaming)", .acceptable), ("backward-shifted (caught-before-eating)", .acceptable)] }

def ex42b : Datum :=
  { id := "kratzer1998_ex42b"
    source := ⟨"kratzer-1998", "(42b)"⟩
    language := "stan1295"
    primaryText := "Hans träumte davon, einen Fisch zu essen, den er selber fing."
    glossedWords := [⟨['H', 'a', 'n', 's'], ['H', 'a', 'n', 's'], [⟨['H', 'a', 'n', 's'], ['H', 'a', 'n', 's'], none⟩]⟩, ⟨['t', 'r', 'ä', 'u', 'm', 't', 'e'], ['d', 'r', 'e', 'a', 'm', 'e', 'd'], [⟨['t', 'r', 'ä', 'u', 'm', 't', 'e'], ['d', 'r', 'e', 'a', 'm', 'e', 'd'], none⟩]⟩, ⟨['d', 'a', 'v', 'o', 'n'], ['o', 'f', ' ', 'i', 't'], [⟨['d', 'a', 'v', 'o', 'n'], ['o', 'f', ' ', 'i', 't'], none⟩]⟩, ⟨['e', 'i', 'n', 'e', 'n'], ['a'], [⟨['e', 'i', 'n', 'e', 'n'], ['a'], none⟩]⟩, ⟨['F', 'i', 's', 'c', 'h'], ['f', 'i', 's', 'h'], [⟨['F', 'i', 's', 'c', 'h'], ['f', 'i', 's', 'h'], none⟩]⟩, ⟨['z', 'u'], ['t', 'o'], [⟨['z', 'u'], ['t', 'o'], none⟩]⟩, ⟨['e', 's', 's', 'e', 'n'], ['e', 'a', 't'], [⟨['e', 's', 's', 'e', 'n'], ['e', 'a', 't'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'a', 't'], [⟨['d', 'e', 'n'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['e', 'r'], ['h', 'e'], [⟨['e', 'r'], ['h', 'e'], none⟩]⟩, ⟨['s', 'e', 'l', 'b', 'e', 'r'], ['h', 'i', 'm', 's', 'e', 'l', 'f'], [⟨['s', 'e', 'l', 'b', 'e', 'r'], ['h', 'i', 'm', 's', 'e', 'l', 'f'], none⟩]⟩, ⟨['f', 'i', 'n', 'g'], ['c', 'a', 'u', 'g', 'h', 't'], [⟨['f', 'i', 'n', 'g'], ['c', 'a', 'u', 'g', 'h', 't'], none⟩]⟩]
    context := "Same content as (42a) with German Präteritum in the RC. Per Kratzer, the past tense must be anaphoric (no backward-shifted reading)."
    judgment := .acceptable
    readings := [("anaphoric (caught-at-dreaming-time)", .acceptable), ("backward-shifted (caught-before-eating)", .unacceptable)] }

def ex42c : Datum :=
  { id := "kratzer1998_ex42c"
    source := ⟨"kratzer-1998", "(42c)"⟩
    language := "stan1295"
    primaryText := "Hans träumte davon, einen Fisch zu essen, den er selber gefangen hatte."
    glossedWords := [⟨['H', 'a', 'n', 's'], ['H', 'a', 'n', 's'], [⟨['H', 'a', 'n', 's'], ['H', 'a', 'n', 's'], none⟩]⟩, ⟨['t', 'r', 'ä', 'u', 'm', 't', 'e'], ['d', 'r', 'e', 'a', 'm', 'e', 'd'], [⟨['t', 'r', 'ä', 'u', 'm', 't', 'e'], ['d', 'r', 'e', 'a', 'm', 'e', 'd'], none⟩]⟩, ⟨['d', 'a', 'v', 'o', 'n'], ['o', 'f', ' ', 'i', 't'], [⟨['d', 'a', 'v', 'o', 'n'], ['o', 'f', ' ', 'i', 't'], none⟩]⟩, ⟨['e', 'i', 'n', 'e', 'n'], ['a'], [⟨['e', 'i', 'n', 'e', 'n'], ['a'], none⟩]⟩, ⟨['F', 'i', 's', 'c', 'h'], ['f', 'i', 's', 'h'], [⟨['F', 'i', 's', 'c', 'h'], ['f', 'i', 's', 'h'], none⟩]⟩, ⟨['z', 'u'], ['t', 'o'], [⟨['z', 'u'], ['t', 'o'], none⟩]⟩, ⟨['e', 's', 's', 'e', 'n'], ['e', 'a', 't'], [⟨['e', 's', 's', 'e', 'n'], ['e', 'a', 't'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'a', 't'], [⟨['d', 'e', 'n'], ['t', 'h', 'a', 't'], none⟩]⟩, ⟨['e', 'r'], ['h', 'e'], [⟨['e', 'r'], ['h', 'e'], none⟩]⟩, ⟨['s', 'e', 'l', 'b', 'e', 'r'], ['h', 'i', 'm', 's', 'e', 'l', 'f'], [⟨['s', 'e', 'l', 'b', 'e', 'r'], ['h', 'i', 'm', 's', 'e', 'l', 'f'], none⟩]⟩, ⟨['g', 'e', 'f', 'a', 'n', 'g', 'e', 'n'], ['c', 'a', 'u', 'g', 'h', 't'], [⟨['g', 'e', 'f', 'a', 'n', 'g', 'e', 'n'], ['c', 'a', 'u', 'g', 'h', 't'], none⟩]⟩, ⟨['h', 'a', 't', 't', 'e'], ['h', 'a', 'd'], [⟨['h', 'a', 't', 't', 'e'], ['h', 'a', 'd'], none⟩]⟩]
    context := "To recover the backward-shifted reading in German, the past perfect (Plusquamperfekt) is required."
    judgment := .acceptable
    readings := [("backward-shifted (caught-before-eating)", .acceptable)] }

def all : List Datum := [ex01, ex02, ex03, ex05, ex29, ex30, ex32a, ex33a, ex34a, ex35a, ex36a, ex36b, ex40a, ex40b, ex40c, ex41a, ex41b, ex41c, ex42a, ex42b, ex42c]

/-- The tense form of the sentence. -/
inductive Form where
  /-- simple past: the English simple past -/
  | simplePast
  /-- Präteritum: the German Präteritum -/
  | praeteritum
  /-- Perfekt: the German Perfekt -/
  | perfekt
  deriving DecidableEq, Repr, Fintype

/-- The value a row records under `form`. -/
def form (e : Datum) : Option Form :=
  e.parse? "form" [("simple past", .simplePast), ("Präteritum", .praeteritum), ("Perfekt", .perfekt)]

end Kratzer1998.Examples
