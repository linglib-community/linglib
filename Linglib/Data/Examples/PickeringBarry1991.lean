module

public import Linglib.Data.Examples.Schema

/-!
# `PickeringBarry1991` — typed example data

Auto-generated from `Linglib/Data/Examples/PickeringBarry1991.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace PickeringBarry1991.Examples`.
-/

@[expose] public section

namespace PickeringBarry1991.Examples

def ex15 : Datum :=
  { id := "pickeringbarry1991_ex15"
    source := ⟨"pickering-barry-1991", "(15)"⟩
    language := "stan1293"
    primaryText := "In which box did you put the very large and beautifully decorated wedding cake bought from the expensive bakery?"
    judgment := .acceptable }

def ex16 : Datum :=
  { id := "pickeringbarry1991_ex16"
    source := ⟨"pickering-barry-1991", "(16)"⟩
    language := "stan1293"
    primaryText := "Which box did you put the very large and beautifully decorated wedding cake bought from the expensive bakery in?"
    judgment := .acceptable
    paperFeatures := [("difficulty", "hard")] }

def ex42 : Datum :=
  { id := "pickeringbarry1991_ex42"
    source := ⟨"pickering-barry-1991", "(42)"⟩
    language := "stan1293"
    primaryText := "John found the saucer on which Mary put the cup into which I poured the tea."
    judgment := .acceptable }

def ex44 : Datum :=
  { id := "pickeringbarry1991_ex44"
    source := ⟨"pickering-barry-1991", "(44)"⟩
    language := "stan1293"
    primaryText := "I saw the farmer who owned the dog which chased the cat."
    judgment := .acceptable }

def ex45 : Datum :=
  { id := "pickeringbarry1991_ex45"
    source := ⟨"pickering-barry-1991", "(45)"⟩
    language := "stan1293"
    primaryText := "The cat which the dog which the farmer owned chased fled."
    judgment := .acceptable
    paperFeatures := [("difficulty", "hard")] }

def ex48 : Datum :=
  { id := "pickeringbarry1991_ex48"
    source := ⟨"pickering-barry-1991", "(48)"⟩
    language := "stan1295"
    primaryText := "Der Bauer der das Mädchen das den Jungen küßte schlug ging."
    glossedWords := [⟨['D', 'e', 'r'], ['T', 'h', 'e'], [⟨['D', 'e', 'r'], ['T', 'h', 'e'], none⟩]⟩, ⟨['B', 'a', 'u', 'e', 'r'], ['f', 'a', 'r', 'm', 'e', 'r', '.', 'N', 'O', 'M'], [⟨['B', 'a', 'u', 'e', 'r'], ['f', 'a', 'r', 'm', 'e', 'r', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['d', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['d', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['d', 'a', 's'], ['t', 'h', 'e'], [⟨['d', 'a', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['M', 'ä', 'd', 'c', 'h', 'e', 'n'], ['g', 'i', 'r', 'l', '.', 'A', 'C', 'C'], [⟨['M', 'ä', 'd', 'c', 'h', 'e', 'n'], ['g', 'i', 'r', 'l', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['d', 'a', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['d', 'a', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e', 'n'], ['b', 'o', 'y', '.', 'A', 'C', 'C'], [⟨['J', 'u', 'n', 'g', 'e', 'n'], ['b', 'o', 'y', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['k', 'ü', 'ß', 't', 'e'], ['k', 'i', 's', 's', 'e', 'd'], [⟨['k', 'ü', 'ß', 't', 'e'], ['k', 'i', 's', 's', 'e', 'd'], none⟩]⟩, ⟨['s', 'c', 'h', 'l', 'u', 'g'], ['h', 'i', 't'], [⟨['s', 'c', 'h', 'l', 'u', 'g'], ['h', 'i', 't'], none⟩]⟩, ⟨['g', 'i', 'n', 'g'], ['w', 'e', 'n', 't'], [⟨['g', 'i', 'n', 'g'], ['w', 'e', 'n', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("difficulty", "hard")] }

def ex51 : Datum :=
  { id := "pickeringbarry1991_ex51"
    source := ⟨"pickering-barry-1991", "(51)"⟩
    language := "stan1293"
    primaryText := "I saw the farmer who owned the dog which chased the cat which scratched the girl."
    judgment := .acceptable }

def ex52 : Datum :=
  { id := "pickeringbarry1991_ex52"
    source := ⟨"pickering-barry-1991", "(52)"⟩
    language := "stan1293"
    primaryText := "The girl who the cat which the dog which the farmer owned chased scratched fled."
    judgment := .acceptable
    paperFeatures := [("difficulty", "hard")] }

def ex53 : Datum :=
  { id := "pickeringbarry1991_ex53"
    source := ⟨"pickering-barry-1991", "(53)"⟩
    language := "stan1295"
    primaryText := "Der Bauer der das Mädchen das den Jungen der die Katze streichelte küßte schlug ging."
    glossedWords := [⟨['D', 'e', 'r'], ['T', 'h', 'e'], [⟨['D', 'e', 'r'], ['T', 'h', 'e'], none⟩]⟩, ⟨['B', 'a', 'u', 'e', 'r'], ['f', 'a', 'r', 'm', 'e', 'r', '.', 'N', 'O', 'M'], [⟨['B', 'a', 'u', 'e', 'r'], ['f', 'a', 'r', 'm', 'e', 'r', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['d', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['d', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['d', 'a', 's'], ['t', 'h', 'e'], [⟨['d', 'a', 's'], ['t', 'h', 'e'], none⟩]⟩, ⟨['M', 'ä', 'd', 'c', 'h', 'e', 'n'], ['g', 'i', 'r', 'l', '.', 'A', 'C', 'C'], [⟨['M', 'ä', 'd', 'c', 'h', 'e', 'n'], ['g', 'i', 'r', 'l', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['d', 'a', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['d', 'a', 's'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['d', 'e', 'n'], ['t', 'h', 'e'], [⟨['d', 'e', 'n'], ['t', 'h', 'e'], none⟩]⟩, ⟨['J', 'u', 'n', 'g', 'e', 'n'], ['b', 'o', 'y', '.', 'A', 'C', 'C'], [⟨['J', 'u', 'n', 'g', 'e', 'n'], ['b', 'o', 'y', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['d', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], [⟨['d', 'e', 'r'], ['w', 'h', 'o', '.', 'N', 'O', 'M'], none⟩]⟩, ⟨['d', 'i', 'e'], ['t', 'h', 'e'], [⟨['d', 'i', 'e'], ['t', 'h', 'e'], none⟩]⟩, ⟨['K', 'a', 't', 'z', 'e'], ['c', 'a', 't', '.', 'A', 'C', 'C'], [⟨['K', 'a', 't', 'z', 'e'], ['c', 'a', 't', '.', 'A', 'C', 'C'], none⟩]⟩, ⟨['s', 't', 'r', 'e', 'i', 'c', 'h', 'e', 'l', 't', 'e'], ['s', 't', 'r', 'o', 'k', 'e', 'd'], [⟨['s', 't', 'r', 'e', 'i', 'c', 'h', 'e', 'l', 't', 'e'], ['s', 't', 'r', 'o', 'k', 'e', 'd'], none⟩]⟩, ⟨['k', 'ü', 'ß', 't', 'e'], ['k', 'i', 's', 's', 'e', 'd'], [⟨['k', 'ü', 'ß', 't', 'e'], ['k', 'i', 's', 's', 'e', 'd'], none⟩]⟩, ⟨['s', 'c', 'h', 'l', 'u', 'g'], ['h', 'i', 't'], [⟨['s', 'c', 'h', 'l', 'u', 'g'], ['h', 'i', 't'], none⟩]⟩, ⟨['g', 'i', 'n', 'g'], ['w', 'e', 'n', 't'], [⟨['g', 'i', 'n', 'g'], ['w', 'e', 'n', 't'], none⟩]⟩]
    judgment := .acceptable
    paperFeatures := [("difficulty", "hard")] }

def ex54 : Datum :=
  { id := "pickeringbarry1991_ex54"
    source := ⟨"pickering-barry-1991", "(54)"⟩
    language := "stan1293"
    primaryText := "Sue found the tray upon which John placed the saucer on which Mary put the cup into which I poured the tea."
    judgment := .acceptable }

def ex55 : Datum :=
  { id := "pickeringbarry1991_ex55"
    source := ⟨"pickering-barry-1991", "(55)"⟩
    language := "stan1293"
    primaryText := "Jane opened the cupboard in which Bill left the box from which Sue took the tray upon which John placed the saucer on which Mary put the cup into which I poured the tea."
    judgment := .acceptable }

def ex60 : Datum :=
  { id := "pickeringbarry1991_ex60"
    source := ⟨"pickering-barry-1991", "(60)"⟩
    language := "stan1293"
    primaryText := "John found the saucer which Mary put the cup which I poured the tea into on."
    judgment := .acceptable
    paperFeatures := [("difficulty", "hard")] }

def ex62 : Datum :=
  { id := "pickeringbarry1991_ex62"
    source := ⟨"pickering-barry-1991", "(62)"⟩
    language := "stan1293"
    primaryText := "John suggested the punishment which Mary gave the slave who Tom sold the nobleman."
    judgment := .acceptable }

def ex82a : Datum :=
  { id := "pickeringbarry1991_ex82a"
    source := ⟨"pickering-barry-1991", "(82a)"⟩
    language := "stan1293"
    primaryText := "Sue wonders who saw Mary."
    judgment := .acceptable }

def ex82b : Datum :=
  { id := "pickeringbarry1991_ex82b"
    source := ⟨"pickering-barry-1991", "(82b)"⟩
    language := "stan1293"
    primaryText := "Sue wonders whom John saw."
    judgment := .acceptable }

def ex82c : Datum :=
  { id := "pickeringbarry1991_ex82c"
    source := ⟨"pickering-barry-1991", "(82c)"⟩
    language := "stan1293"
    primaryText := "Sue wonders whom John talked to."
    judgment := .acceptable }

def ex82d : Datum :=
  { id := "pickeringbarry1991_ex82d"
    source := ⟨"pickering-barry-1991", "(82d)"⟩
    language := "stan1293"
    primaryText := "Sue wonders who John saw Mary."
    judgment := .ungrammatical }

def ex93 : Datum :=
  { id := "pickeringbarry1991_ex93"
    source := ⟨"pickering-barry-1991", "(93)"⟩
    language := "stan1293"
    primaryText := "A bone was given a dog which was given a man."
    judgment := .acceptable }

def all : List Datum := [ex15, ex16, ex42, ex44, ex45, ex48, ex51, ex52, ex53, ex54, ex55, ex60, ex62, ex82a, ex82b, ex82c, ex82d, ex93]

end PickeringBarry1991.Examples
