module

public import Linglib.Data.Examples.Schema

/-!
# `Fox2007` — typed example data

Auto-generated from `Linglib/Data/Examples/Fox2007.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Fox2007.Examples`.
-/

@[expose] public section

namespace Fox2007.Examples

def ex16 : Datum :=
  { id := "fox2007_ex16"
    source := ⟨"fox-2007", "(16)"⟩
    language := "stan1293"
    primaryText := "You're allowed to eat the cake or the ice-cream."
    judgment := .acceptable
    readings := [("free choice", .acceptable)] }

def ex21 : Datum :=
  { id := "fox2007_ex21"
    source := ⟨"fox-2007", "(21)"⟩
    language := "stan1293"
    primaryText := "No one is allowed to eat the cake or the ice-cream."
    judgment := .acceptable
    readings := [("free choice", .unacceptable)] }

def ex25 : Datum :=
  { id := "fox2007_ex25"
    source := ⟨"fox-2007", "(25)"⟩
    language := "stan1293"
    primaryText := "You are not required to both clear the table and do the dishes."
    judgment := .acceptable
    readings := [("free choice", .acceptable)] }

def ex28a : Datum :=
  { id := "fox2007_ex28a"
    source := ⟨"fox-2007", "(28a)"⟩
    language := "stan1293"
    primaryText := "The book might be on the desk or in the drawer."
    judgment := .acceptable
    readings := [("free choice", .acceptable)] }

def ex28b : Datum :=
  { id := "fox2007_ex28b"
    source := ⟨"fox-2007", "(28b)"⟩
    language := "stan1293"
    primaryText := "He is a very talented man. He can climb Mount Everest or ski the Matterhorn."
    judgment := .acceptable
    readings := [("free choice", .acceptable)] }

def ex29a : Datum :=
  { id := "fox2007_ex29a"
    source := ⟨"fox-2007", "(29a)"⟩
    language := "stan1293"
    primaryText := "There is beer in the fridge or the ice-bucket."
    judgment := .acceptable
    readings := [("free choice", .acceptable)]
    paperFeatures := [("number", "mass")] }

def ex29b : Datum :=
  { id := "fox2007_ex29b"
    source := ⟨"fox-2007", "(29b)"⟩
    language := "stan1293"
    primaryText := "Most people walk to the park, but some people take the highway or the scenic route."
    judgment := .acceptable
    readings := [("free choice", .acceptable)]
    paperFeatures := [("number", "plural")] }

def ex29c : Datum :=
  { id := "fox2007_ex29c"
    source := ⟨"fox-2007", "(29c)"⟩
    language := "stan1293"
    primaryText := "This course is very difficult. In the past, some students waited 3 semesters to complete it or never finished it at all."
    judgment := .acceptable
    readings := [("free choice", .acceptable)]
    paperFeatures := [("number", "plural")] }

def ex30a : Datum :=
  { id := "fox2007_ex30a"
    source := ⟨"fox-2007", "(30a)"⟩
    language := "stan1293"
    primaryText := "There is a bottle of beer in the fridge or the ice-bucket."
    judgment := .acceptable
    readings := [("free choice", .unacceptable)]
    paperFeatures := [("number", "singular")] }

def ex30c : Datum :=
  { id := "fox2007_ex30c"
    source := ⟨"fox-2007", "(30b)"⟩
    language := "stan1293"
    primaryText := "Someone took the highway or the scenic route."
    judgment := .acceptable
    readings := [("free choice", .unacceptable)]
    paperFeatures := [("number", "singular")] }

def ex30d : Datum :=
  { id := "fox2007_ex30d"
    source := ⟨"fox-2007", "(30c)"⟩
    language := "stan1293"
    primaryText := "This course is very difficult. In the past, some student waited 3 semesters to complete it or never finished it at all."
    judgment := .acceptable
    readings := [("free choice", .unacceptable)]
    paperFeatures := [("number", "singular")] }

def ex32 : Datum :=
  { id := "fox2007_ex32"
    source := ⟨"fox-2007", "(32)"⟩
    language := "stan1293"
    primaryText := "We didn't give every student of ours both a stipend and a tuition waiver."
    judgment := .acceptable
    readings := [("free choice", .acceptable)] }

def ex34a : Datum :=
  { id := "fox2007_ex34a"
    source := ⟨"fox-2007", "(34a)"⟩
    language := "stan1293"
    primaryText := "I didn't talk to both John and Bill."
    judgment := .acceptable
    readings := [("free choice", .unacceptable)] }

def ex34b : Datum :=
  { id := "fox2007_ex34b"
    source := ⟨"fox-2007", "(34b)"⟩
    language := "stan1293"
    primaryText := "We didn't give both a stipend and a tuition waiver to every student."
    judgment := .acceptable
    readings := [("free choice", .unacceptable)] }

def ex48 : Datum :=
  { id := "fox2007_ex48"
    source := ⟨"fox-2007", "(48)"⟩
    language := "stan1293"
    primaryText := "You're required to talk to Mary or Sue."
    judgment := .acceptable
    readings := [("not required to talk to Mary", .acceptable), ("not required to talk to Sue", .acceptable)] }

def ex49 : Datum :=
  { id := "fox2007_ex49"
    source := ⟨"fox-2007", "(49)"⟩
    language := "stan1293"
    primaryText := "Every friend of mine has a boy friend or a girl friend."
    judgment := .acceptable
    readings := [("not every friend has a boy friend", .acceptable), ("not every friend has a girl friend", .acceptable)] }

def ex59 : Datum :=
  { id := "fox2007_ex59"
    source := ⟨"fox-2007", "(59)"⟩
    language := "stan1293"
    primaryText := "Some GIRL"
    context := "There are three girls, Mary, Sue, and Jane, and no non-girls."
    judgment := .acceptable
    readings := [("exactly one girl", .acceptable)] }

def ex69 : Datum :=
  { id := "fox2007_ex69"
    source := ⟨"fox-2007", "(69)"⟩
    language := "stan1293"
    primaryText := "I ate the cake or the ice-cream."
    judgment := .acceptable
    readings := [("exclusive or", .acceptable)] }

def ex82a : Datum :=
  { id := "fox2007_ex82a"
    source := ⟨"fox-2007", "(82a)"⟩
    language := "stan1293"
    primaryText := "There is a bottle of beer in the fridge."
    judgment := .acceptable
    readings := [("not two bottles", .acceptable)]
    paperFeatures := [("number", "singular")] }

def ex82b : Datum :=
  { id := "fox2007_ex82b"
    source := ⟨"fox-2007", "(82b)"⟩
    language := "stan1293"
    primaryText := "Some student talked to Mary"
    judgment := .acceptable
    readings := [("not two students", .acceptable)]
    paperFeatures := [("number", "singular")] }

def ex89 : Datum :=
  { id := "fox2007_ex89"
    source := ⟨"simons-2005", ""⟩
    language := "stan1293"
    primaryText := "Jane may sing or dance."
    judgment := .acceptable
    readings := [("free choice", .acceptable)] }

def ex91a : Datum :=
  { id := "fox2007_ex91a"
    source := ⟨"fox-2007", "(91a)"⟩
    language := "stan1293"
    primaryText := "We may either eat the cake or the ice-cream."
    judgment := .acceptable
    readings := [("free choice", .acceptable)]
    paperFeatures := [("scope", "narrow")] }

def ex91b : Datum :=
  { id := "fox2007_ex91b"
    source := ⟨"fox-2007", "(91b)"⟩
    language := "stan1293"
    primaryText := "Either we may eat the cake or the ice-cream."
    judgment := .acceptable
    readings := [("free choice", .unacceptable)]
    paperFeatures := [("scope", "wide")] }

def ex92 : Datum :=
  { id := "fox2007_ex92"
    source := ⟨"zimmermann-2000", ""⟩
    language := "stan1293"
    primaryText := "You may eat the cake or you may eat the ice-cream."
    judgment := .acceptable
    readings := [("free choice", .acceptable)]
    paperFeatures := [("scope", "wide")] }

def ex93a : Datum :=
  { id := "fox2007_ex93a"
    source := ⟨"fox-2007", "(93a)"⟩
    language := "stan1293"
    primaryText := "Some students waited 3 semesters to complete this course or never finished it at all."
    judgment := .acceptable
    readings := [("free choice", .acceptable)]
    paperFeatures := [("number", "plural"), ("scope", "narrow")] }

def ex93b : Datum :=
  { id := "fox2007_ex93b"
    source := ⟨"fox-2007", "(93b)"⟩
    language := "stan1293"
    primaryText := "Some students either waited 3 semesters to complete this course or never finished it at all."
    judgment := .acceptable
    readings := [("free choice", .acceptable)]
    paperFeatures := [("number", "plural"), ("scope", "narrow")] }

def ex93c : Datum :=
  { id := "fox2007_ex93c"
    source := ⟨"fox-2007", "(93c)"⟩
    language := "stan1293"
    primaryText := "(Either) Some students waited 3 semesters to complete this course or some students never finished it at all."
    judgment := .acceptable
    readings := [("free choice", .unacceptable)]
    paperFeatures := [("number", "plural"), ("scope", "wide")] }

def all : List Datum := [ex16, ex21, ex25, ex28a, ex28b, ex29a, ex29b, ex29c, ex30a, ex30c, ex30d, ex32, ex34a, ex34b, ex48, ex49, ex59, ex69, ex82a, ex82b, ex89, ex91a, ex91b, ex92, ex93a, ex93b, ex93c]

end Fox2007.Examples
