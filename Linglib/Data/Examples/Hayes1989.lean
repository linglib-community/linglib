module

public import Linglib.Data.Examples.Schema
public import Mathlib.Tactic.DeriveFintype

/-!
# `Hayes1989` — typed example data

Auto-generated from `Linglib/Data/Examples/Hayes1989.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Hayes1989.Examples`.
-/

@[expose] public section

namespace Hayes1989.Examples

def ex12b1 : Datum :=
  { id := "hayes1989_ex12b1"
    source := ⟨"hayes-1989", "(12b)"⟩
    language := "lati1261"
    primaryText := "*kasnus > kaːnus"
    glossedWords := [⟨['*', 'k', 'a', 's', 'n', 'u', 's'], [], [⟨['*', 'k', 'a', 's', 'n', 'u', 's'], [], none⟩]⟩, ⟨['k', 'a', 'ː', 'n', 'u', 's'], [], [⟨['k', 'a', 'ː', 'n', 'u', 's'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "3"), ("type", "classical")] }

def ex12b2 : Datum :=
  { id := "hayes1989_ex12b2"
    source := ⟨"hayes-1989", "(12b)"⟩
    language := "lati1261"
    primaryText := "*kosmis > koːmis"
    glossedWords := [⟨['*', 'k', 'o', 's', 'm', 'i', 's'], [], [⟨['*', 'k', 'o', 's', 'm', 'i', 's'], [], none⟩]⟩, ⟨['k', 'o', 'ː', 'm', 'i', 's'], [], [⟨['k', 'o', 'ː', 'm', 'i', 's'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "3"), ("type", "classical")] }

def ex12b3 : Datum :=
  { id := "hayes1989_ex12b3"
    source := ⟨"hayes-1989", "(12b)"⟩
    language := "lati1261"
    primaryText := "*fideslia > fideːlia"
    glossedWords := [⟨['*', 'f', 'i', 'd', 'e', 's', 'l', 'i', 'a'], [], [⟨['*', 'f', 'i', 'd', 'e', 's', 'l', 'i', 'a'], [], none⟩]⟩, ⟨['f', 'i', 'd', 'e', 'ː', 'l', 'i', 'a'], [], [⟨['f', 'i', 'd', 'e', 'ː', 'l', 'i', 'a'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "3"), ("type", "classical")] }

def ex14a : Datum :=
  { id := "hayes1989_ex14a"
    source := ⟨"hayes-1989", "(14)"⟩
    language := "lati1261"
    primaryText := "*smereoː > mereoː"
    glossedWords := [⟨['*', 's', 'm', 'e', 'r', 'e', 'o', 'ː'], [], [⟨['*', 's', 'm', 'e', 'r', 'e', 'o', 'ː'], [], none⟩]⟩, ⟨['m', 'e', 'r', 'e', 'o', 'ː'], [], [⟨['m', 'e', 'r', 'e', 'o', 'ː'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "3"), ("type", "onset deletion")] }

def ex14b : Datum :=
  { id := "hayes1989_ex14b"
    source := ⟨"hayes-1989", "(14)"⟩
    language := "lati1261"
    primaryText := "*snurus > nurus"
    glossedWords := [⟨['*', 's', 'n', 'u', 'r', 'u', 's'], [], [⟨['*', 's', 'n', 'u', 'r', 'u', 's'], [], none⟩]⟩, ⟨['n', 'u', 'r', 'u', 's'], [], [⟨['n', 'u', 'r', 'u', 's'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "3"), ("type", "onset deletion")] }

def ex14c : Datum :=
  { id := "hayes1989_ex14c"
    source := ⟨"hayes-1989", "(14)"⟩
    language := "lati1261"
    primaryText := "*sluːbrikus > luːbrikus"
    glossedWords := [⟨['*', 's', 'l', 'u', 'ː', 'b', 'r', 'i', 'k', 'u', 's'], [], [⟨['*', 's', 'l', 'u', 'ː', 'b', 'r', 'i', 'k', 'u', 's'], [], none⟩]⟩, ⟨['l', 'u', 'ː', 'b', 'r', 'i', 'k', 'u', 's'], [], [⟨['l', 'u', 'ː', 'b', 'r', 'i', 'k', 'u', 's'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "3"), ("type", "onset deletion")] }

def ex19a : Datum :=
  { id := "hayes1989_ex19a"
    source := ⟨"hayes-1989", "(19)"⟩
    language := "anci1242"
    primaryText := "*woikos > oikos"
    glossedWords := [⟨['*', 'w', 'o', 'i', 'k', 'o', 's'], [], [⟨['*', 'w', 'o', 'i', 'k', 'o', 's'], [], none⟩]⟩, ⟨['o', 'i', 'k', 'o', 's'], [], [⟨['o', 'i', 'k', 'o', 's'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.1"), ("type", "onset deletion")] }

def ex19b : Datum :=
  { id := "hayes1989_ex19b"
    source := ⟨"hayes-1989", "(19)"⟩
    language := "anci1242"
    primaryText := "*newos > neos"
    glossedWords := [⟨['*', 'n', 'e', 'w', 'o', 's'], [], [⟨['*', 'n', 'e', 'w', 'o', 's'], [], none⟩]⟩, ⟨['n', 'e', 'o', 's'], [], [⟨['n', 'e', 'o', 's'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.1"), ("type", "onset deletion")] }

def ex19c : Datum :=
  { id := "hayes1989_ex19c"
    source := ⟨"hayes-1989", "(19)"⟩
    language := "anci1242"
    primaryText := "*odwos > oːdos"
    glossedWords := [⟨['*', 'o', 'd', 'w', 'o', 's'], [], [⟨['*', 'o', 'd', 'w', 'o', 's'], [], none⟩]⟩, ⟨['o', 'ː', 'd', 'o', 's'], [], [⟨['o', 'ː', 'd', 'o', 's'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.1"), ("type", "double flop")] }

def tale : Datum :=
  { id := "hayes1989_tale"
    source := ⟨"hayes-1989", "§4.2"⟩
    language := "midd1317"
    primaryText := "talə > taːl"
    glossedWords := [⟨['t', 'a', 'l', 'ə'], [], [⟨['t', 'a', 'l', 'ə'], [], none⟩]⟩, ⟨['t', 'a', 'ː', 'l'], [], [⟨['t', 'a', 'ː', 'l'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.2"), ("type", "vowel loss")] }

def ex27a1 : Datum :=
  { id := "hayes1989_ex27a1"
    source := ⟨"hayes-1989", "(27a)"⟩
    language := "ilok1237"
    primaryText := "lúto ~ luttw-én, lutw-én"
    glossedWords := [⟨['l', 'ú', 't', 'o'], [], [⟨['l', 'ú', 't', 'o'], [], none⟩]⟩, ⟨['l', 'u', 't', 't', 'w', '-', 'é', 'n'], [], [⟨['l', 'u', 't', 't', 'w'], [], none⟩, ⟨['é', 'n'], [], some '-'⟩]⟩, ⟨['l', 'u', 't', 'w', '-', 'é', 'n'], [], [⟨['l', 'u', 't', 'w'], [], none⟩, ⟨['é', 'n'], [], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.3.1"), ("type", "glide formation"), ("consonant", "obstruent"), ("gemination", "usual")] }

def ex27a4 : Datum :=
  { id := "hayes1989_ex27a4"
    source := ⟨"hayes-1989", "(27a)"⟩
    language := "ilok1237"
    primaryText := "bági ~ baggy-én, bagy-én"
    glossedWords := [⟨['b', 'á', 'g', 'i'], [], [⟨['b', 'á', 'g', 'i'], [], none⟩]⟩, ⟨['b', 'a', 'g', 'g', 'y', '-', 'é', 'n'], [], [⟨['b', 'a', 'g', 'g', 'y'], [], none⟩, ⟨['é', 'n'], [], some '-'⟩]⟩, ⟨['b', 'a', 'g', 'y', '-', 'é', 'n'], [], [⟨['b', 'a', 'g', 'y'], [], none⟩, ⟨['é', 'n'], [], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.3.1"), ("type", "glide formation"), ("consonant", "obstruent"), ("gemination", "usual")] }

def ex27b1 : Datum :=
  { id := "hayes1989_ex27b1"
    source := ⟨"hayes-1989", "(27b)"⟩
    language := "ilok1237"
    primaryText := "dámo ~ damw-én"
    glossedWords := [⟨['d', 'á', 'm', 'o'], [], [⟨['d', 'á', 'm', 'o'], [], none⟩]⟩, ⟨['d', 'a', 'm', 'w', '-', 'é', 'n'], [], [⟨['d', 'a', 'm', 'w'], [], none⟩, ⟨['é', 'n'], [], some '-'⟩]⟩]
    judgment := .acceptable
    contrasts := [("dámo ~ dammw-én", .marginal)]
    paperFeatures := [("section", "4.3.1"), ("type", "glide formation"), ("consonant", "nasal"), ("gemination", "sporadic")] }

def ex27c2 : Datum :=
  { id := "hayes1989_ex27c2"
    source := ⟨"hayes-1989", "(27c)"⟩
    language := "ilok1237"
    primaryText := "káro ~ karw-án"
    glossedWords := [⟨['k', 'á', 'r', 'o'], [], [⟨['k', 'á', 'r', 'o'], [], none⟩]⟩, ⟨['k', 'a', 'r', 'w', '-', 'á', 'n'], [], [⟨['k', 'a', 'r', 'w'], [], none⟩, ⟨['á', 'n'], [], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.3.1"), ("type", "glide formation"), ("consonant", "r"), ("gemination", "never")] }

def ex27d1 : Datum :=
  { id := "hayes1989_ex27d1"
    source := ⟨"hayes-1989", "(27d)"⟩
    language := "ilok1237"
    primaryText := "sakdó ~ pag-sakdw-án"
    glossedWords := [⟨['s', 'a', 'k', 'd', 'ó'], [], [⟨['s', 'a', 'k', 'd', 'ó'], [], none⟩]⟩, ⟨['p', 'a', 'g', '-', 's', 'a', 'k', 'd', 'w', '-', 'á', 'n'], [], [⟨['p', 'a', 'g'], [], none⟩, ⟨['s', 'a', 'k', 'd', 'w'], [], some '-'⟩, ⟨['á', 'n'], [], some '-'⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.3.1"), ("type", "glide formation"), ("consonant", "cluster"), ("gemination", "never")] }

def ex28 : Datum :=
  { id := "hayes1989_ex28"
    source := ⟨"hayes-1989", "(28)"⟩
    language := "ilok1237"
    primaryText := "botélya"
    glossedWords := [⟨['b', 'o', 't', 'é', 'l', 'y', 'a'], [], [⟨['b', 'o', 't', 'é', 'l', 'y', 'a'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.3.1"), ("gemination", "never")] }

def ex42 : Datum :=
  { id := "hayes1989_ex42"
    source := ⟨"hayes-1989", "(42)"⟩
    language := "ilok1237"
    primaryText := "punnó ~ punnwán, punwán"
    glossedWords := [⟨['p', 'u', 'n', 'n', 'ó'], [], [⟨['p', 'u', 'n', 'n', 'ó'], [], none⟩]⟩, ⟨['p', 'u', 'n', 'n', 'w', 'á', 'n'], [], [⟨['p', 'u', 'n', 'n', 'w', 'á', 'n'], [], none⟩]⟩, ⟨['p', 'u', 'n', 'w', 'á', 'n'], [], [⟨['p', 'u', 'n', 'w', 'á', 'n'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.3.1"), ("degemination", "yes")] }

def ex46 : Datum :=
  { id := "hayes1989_ex46"
    source := ⟨"hayes-1989", "(46)"⟩
    language := "stan1293"
    primaryText := "patience: pasiəns > paːsyəns"
    glossedWords := [⟨['p', 'a', 's', 'i', 'ə', 'n', 's'], [], [⟨['p', 'a', 's', 'i', 'ə', 'n', 's'], [], none⟩]⟩, ⟨['p', 'a', 'ː', 's', 'y', 'ə', 'n', 's'], [], [⟨['p', 'a', 'ː', 's', 'y', 'ə', 'n', 's'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "4.3.2"), ("type", "glide formation")] }

def ex50 : Datum :=
  { id := "hayes1989_ex50"
    source := ⟨"hayes-1989", "(50)"⟩
    language := ""
    primaryText := "tia > tyaː"
    glossedWords := [⟨['t', 'i', 'a'], [], [⟨['t', 'i', 'a'], [], none⟩]⟩, ⟨['t', 'y', 'a', 'ː'], [], [⟨['t', 'y', 'a', 'ː'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "5.1.3"), ("type", "glide formation")] }

def ex55a : Datum :=
  { id := "hayes1989_ex55a"
    source := ⟨"hayes-1989", "(55a)"⟩
    language := "gand1255"
    primaryText := "aika > akka"
    glossedWords := [⟨['a', 'i', 'k', 'a'], [], [⟨['a', 'i', 'k', 'a'], [], none⟩]⟩, ⟨['a', 'k', 'k', 'a'], [], [⟨['a', 'k', 'k', 'a'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "5.1.7"), ("type", "inverse")] }

def ex57 : Datum :=
  { id := "hayes1989_ex57"
    source := ⟨"hayes-1989", "(57)"⟩
    language := "lati1261"
    primaryText := "#sa, osa: no #a:, oa:, o:a"
    judgment := .acceptable
    paperFeatures := [("section", "5.2.1"), ("type", "onset deletion")] }

def turkish1 : Datum :=
  { id := "hayes1989_turkish1"
    source := ⟨"hayes-1989", "§5.2.1"⟩
    language := "nucl1301"
    primaryText := "savmak > saːmak"
    glossedWords := [⟨['s', 'a', 'v', 'm', 'a', 'k'], [], [⟨['s', 'a', 'v', 'm', 'a', 'k'], [], none⟩]⟩, ⟨['s', 'a', 'ː', 'm', 'a', 'k'], [], [⟨['s', 'a', 'ː', 'm', 'a', 'k'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "5.2.1"), ("type", "classical")] }

def turkish2 : Datum :=
  { id := "hayes1989_turkish2"
    source := ⟨"hayes-1989", "§5.2.1"⟩
    language := "nucl1301"
    primaryText := "davul > daul"
    glossedWords := [⟨['d', 'a', 'v', 'u', 'l'], [], [⟨['d', 'a', 'v', 'u', 'l'], [], none⟩]⟩, ⟨['d', 'a', 'u', 'l'], [], [⟨['d', 'a', 'u', 'l'], [], none⟩]⟩]
    judgment := .acceptable
    contrasts := [("davul > daːul", .ungrammatical)]
    paperFeatures := [("section", "5.2.1"), ("type", "onset deletion")] }

def ex61 : Datum :=
  { id := "hayes1989_ex61"
    source := ⟨"hayes-1989", "(61)"⟩
    language := "lati1261"
    primaryText := "#əla: no #laː"
    judgment := .acceptable
    paperFeatures := [("section", "5.2.2"), ("type", "vowel loss")] }

def ex73a : Datum :=
  { id := "hayes1989_ex73a"
    source := ⟨"hayes-1989", "§7"⟩
    language := "komi1268"
    primaryText := "sul.ta.li > suːtali"
    glossedWords := [⟨['s', 'u', 'l', '.', 't', 'a', '.', 'l', 'i'], [], [⟨['s', 'u', 'l', 't', 'a', 'l', 'i'], [], none⟩]⟩, ⟨['s', 'u', 'ː', 't', 'a', 'l', 'i'], [], [⟨['s', 'u', 'ː', 't', 'a', 'l', 'i'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7"), ("type", "classical")] }

def ex73b : Datum :=
  { id := "hayes1989_ex73b"
    source := ⟨"hayes-1989", "(73)"⟩
    language := "komi1268"
    primaryText := "sult.nɨ > sutnɨ"
    glossedWords := [⟨['s', 'u', 'l', 't', '.', 'n', 'ɨ'], [], [⟨['s', 'u', 'l', 't', 'n', 'ɨ'], [], none⟩]⟩, ⟨['s', 'u', 't', 'n', 'ɨ'], [], [⟨['s', 'u', 't', 'n', 'ɨ'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7"), ("type", "no lengthening")] }

def ex74 : Datum :=
  { id := "hayes1989_ex74"
    source := ⟨"hayes-1989", "(74)"⟩
    language := "germ1287"
    primaryText := "*θaŋxta > θaːxta"
    glossedWords := [⟨['*', 'θ', 'a', 'ŋ', 'x', 't', 'a'], [], [⟨['*', 'θ', 'a', 'ŋ', 'x', 't', 'a'], [], none⟩]⟩, ⟨['θ', 'a', 'ː', 'x', 't', 'a'], [], [⟨['θ', 'a', 'ː', 'x', 't', 'a'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7"), ("type", "classical"), ("trimoraic", "yes")] }

def ex76a : Datum :=
  { id := "hayes1989_ex76a"
    source := ⟨"hayes-1989", "(76a)"⟩
    language := "stan1295"
    primaryText := "*sprikst > sprekst"
    glossedWords := [⟨['*', 's', 'p', 'r', 'i', 'k', 's', 't'], [], [⟨['*', 's', 'p', 'r', 'i', 'k', 's', 't'], [], none⟩]⟩, ⟨['s', 'p', 'r', 'e', 'k', 's', 't'], [], [⟨['s', 'p', 'r', 'e', 'k', 's', 't'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7"), ("length", "V")] }

def ex76b : Datum :=
  { id := "hayes1989_ex76b"
    source := ⟨"hayes-1989", "(76b)"⟩
    language := "stan1295"
    primaryText := "*sprekn̩ > spreːkn̩"
    glossedWords := [⟨['*', 's', 'p', 'r', 'e', 'k', 'n', '̩'], [], [⟨['*', 's', 'p', 'r', 'e', 'k', 'n', '̩'], [], none⟩]⟩, ⟨['s', 'p', 'r', 'e', 'ː', 'k', 'n', '̩'], [], [⟨['s', 'p', 'r', 'e', 'ː', 'k', 'n', '̩'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7"), ("length", "Vː")] }

def ex76c : Datum :=
  { id := "hayes1989_ex76c"
    source := ⟨"hayes-1989", "(76c)"⟩
    language := "stan1295"
    primaryText := "*sprekə > spreːkə > spreːːk"
    glossedWords := [⟨['*', 's', 'p', 'r', 'e', 'k', 'ə'], [], [⟨['*', 's', 'p', 'r', 'e', 'k', 'ə'], [], none⟩]⟩, ⟨['s', 'p', 'r', 'e', 'ː', 'k', 'ə'], [], [⟨['s', 'p', 'r', 'e', 'ː', 'k', 'ə'], [], none⟩]⟩, ⟨['s', 'p', 'r', 'e', 'ː', 'ː', 'k'], [], [⟨['s', 'p', 'r', 'e', 'ː', 'ː', 'k'], [], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("section", "7"), ("length", "Vːː"), ("type", "vowel loss")] }

def all : List Datum := [ex12b1, ex12b2, ex12b3, ex14a, ex14b, ex14c, ex19a, ex19b, ex19c, tale, ex27a1, ex27a4, ex27b1, ex27c2, ex27d1, ex28, ex42, ex46, ex50, ex55a, ex57, turkish1, turkish2, ex61, ex73a, ex73b, ex74, ex76a, ex76b, ex76c]

/-- The examples of the file. -/
inductive Example where
  | ex12b1
  | ex12b2
  | ex12b3
  | ex14a
  | ex14b
  | ex14c
  | ex19a
  | ex19b
  | ex19c
  | tale
  | ex27a1
  | ex27a4
  | ex27b1
  | ex27c2
  | ex27d1
  | ex28
  | ex42
  | ex46
  | ex50
  | ex55a
  | ex57
  | turkish1
  | turkish2
  | ex61
  | ex73a
  | ex73b
  | ex74
  | ex76a
  | ex76b
  | ex76c
  deriving DecidableEq, Repr, Fintype

/-- Every example of the file, in its order. -/
def Example.all : List Example :=
  [.ex12b1, .ex12b2, .ex12b3, .ex14a, .ex14b, .ex14c, .ex19a, .ex19b, .ex19c, .tale, .ex27a1,
    .ex27a4, .ex27b1, .ex27c2, .ex27d1, .ex28, .ex42, .ex46, .ex50, .ex55a, .ex57, .turkish1,
    .turkish2, .ex61, .ex73a, .ex73b, .ex74, .ex76a, .ex76b, .ex76c]

/-- The row of an example. -/
def Example.datum : Example → Datum
  | .ex12b1 => _root_.Hayes1989.Examples.ex12b1
  | .ex12b2 => _root_.Hayes1989.Examples.ex12b2
  | .ex12b3 => _root_.Hayes1989.Examples.ex12b3
  | .ex14a => _root_.Hayes1989.Examples.ex14a
  | .ex14b => _root_.Hayes1989.Examples.ex14b
  | .ex14c => _root_.Hayes1989.Examples.ex14c
  | .ex19a => _root_.Hayes1989.Examples.ex19a
  | .ex19b => _root_.Hayes1989.Examples.ex19b
  | .ex19c => _root_.Hayes1989.Examples.ex19c
  | .tale => _root_.Hayes1989.Examples.tale
  | .ex27a1 => _root_.Hayes1989.Examples.ex27a1
  | .ex27a4 => _root_.Hayes1989.Examples.ex27a4
  | .ex27b1 => _root_.Hayes1989.Examples.ex27b1
  | .ex27c2 => _root_.Hayes1989.Examples.ex27c2
  | .ex27d1 => _root_.Hayes1989.Examples.ex27d1
  | .ex28 => _root_.Hayes1989.Examples.ex28
  | .ex42 => _root_.Hayes1989.Examples.ex42
  | .ex46 => _root_.Hayes1989.Examples.ex46
  | .ex50 => _root_.Hayes1989.Examples.ex50
  | .ex55a => _root_.Hayes1989.Examples.ex55a
  | .ex57 => _root_.Hayes1989.Examples.ex57
  | .turkish1 => _root_.Hayes1989.Examples.turkish1
  | .turkish2 => _root_.Hayes1989.Examples.turkish2
  | .ex61 => _root_.Hayes1989.Examples.ex61
  | .ex73a => _root_.Hayes1989.Examples.ex73a
  | .ex73b => _root_.Hayes1989.Examples.ex73b
  | .ex74 => _root_.Hayes1989.Examples.ex74
  | .ex76a => _root_.Hayes1989.Examples.ex76a
  | .ex76b => _root_.Hayes1989.Examples.ex76b
  | .ex76c => _root_.Hayes1989.Examples.ex76c

theorem Example.map_datum_all :
    Example.all.map Example.datum = _root_.Hayes1989.Examples.all := rfl

end Hayes1989.Examples
