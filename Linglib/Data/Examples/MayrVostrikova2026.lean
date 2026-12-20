module

public import Linglib.Data.Examples.Schema

/-!
# `MayrVostrikova2026` — typed example data

Auto-generated from `Linglib/Data/Examples/MayrVostrikova2026.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace MayrVostrikova2026.Examples`.
-/

@[expose] public section

namespace MayrVostrikova2026.Examples

def ex_1_but : Datum :=
  { id := "mayrvostrikova2026_1_but"
    source := ⟨"mayr-vostrikova-2026", "(1)"⟩
    language := "stan1293"
    primaryText := "Every student but Ann passed."
    judgment := .acceptable
    readings := [("Every student who is not Ann passed", .acceptable), ("Ann didn't pass", .acceptable), ("Ann is a student", .acceptable)] }

def ex_1_except : Datum :=
  { id := "mayrvostrikova2026_1_except"
    source := ⟨"mayr-vostrikova-2026", "(1)"⟩
    language := "stan1293"
    primaryText := "Every student except Ann passed."
    judgment := .acceptable
    readings := [("Every student who is not Ann passed", .acceptable), ("Ann didn't pass", .acceptable), ("Ann is a student", .acceptable)] }

def ex_1_besides : Datum :=
  { id := "mayrvostrikova2026_1_besides"
    source := ⟨"mayr-vostrikova-2026", "(1)"⟩
    language := "stan1293"
    primaryText := "Every student besides Ann passed."
    judgment := .acceptable
    readings := [("Every student who is not Ann passed", .acceptable), ("Ann didn't pass", .acceptable), ("Ann is a student", .acceptable)] }

def ex_2_but : Datum :=
  { id := "mayrvostrikova2026_2_but"
    source := ⟨"mayr-vostrikova-2026", "(2)"⟩
    language := "stan1293"
    primaryText := "No student but Ann passed."
    judgment := .acceptable
    readings := [("No student who is not Ann passed", .acceptable), ("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_2_except : Datum :=
  { id := "mayrvostrikova2026_2_except"
    source := ⟨"mayr-vostrikova-2026", "(2)"⟩
    language := "stan1293"
    primaryText := "No student except Ann passed."
    judgment := .acceptable
    readings := [("No student who is not Ann passed", .acceptable), ("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_2_besides : Datum :=
  { id := "mayrvostrikova2026_2_besides"
    source := ⟨"mayr-vostrikova-2026", "(2)"⟩
    language := "stan1293"
    primaryText := "No student besides Ann passed."
    judgment := .acceptable
    readings := [("No student who is not Ann passed", .acceptable), ("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_3a_but : Datum :=
  { id := "mayrvostrikova2026_3a_but"
    source := ⟨"mayr-vostrikova-2026", "(3a)"⟩
    language := "stan1293"
    primaryText := "Some student but Ann passed."
    judgment := .ungrammatical }

def ex_3b_but_atLeast : Datum :=
  { id := "mayrvostrikova2026_3b_but_atLeast"
    source := ⟨"mayr-vostrikova-2026", "(3b)"⟩
    language := "stan1293"
    primaryText := "At least one student but Ann passed."
    judgment := .ungrammatical }

def ex_3b_but_exactly : Datum :=
  { id := "mayrvostrikova2026_3b_but_exactly"
    source := ⟨"mayr-vostrikova-2026", "(3b)"⟩
    language := "stan1293"
    primaryText := "Exactly one student but Ann passed."
    judgment := .ungrammatical }

def ex_3c_but_atMost : Datum :=
  { id := "mayrvostrikova2026_3c_but_atMost"
    source := ⟨"mayr-vostrikova-2026", "(3c)"⟩
    language := "stan1293"
    primaryText := "At most one student but Ann passed."
    judgment := .ungrammatical }

def ex_3c_but_moreThan : Datum :=
  { id := "mayrvostrikova2026_3c_but_moreThan"
    source := ⟨"mayr-vostrikova-2026", "(3c)"⟩
    language := "stan1293"
    primaryText := "More than one student but Ann passed."
    judgment := .ungrammatical }

def ex_3a_except : Datum :=
  { id := "mayrvostrikova2026_3a_except"
    source := ⟨"mayr-vostrikova-2026", "(3a)"⟩
    language := "stan1293"
    primaryText := "Some student except Ann passed."
    judgment := .ungrammatical }

def ex_3b_except_atLeast : Datum :=
  { id := "mayrvostrikova2026_3b_except_atLeast"
    source := ⟨"mayr-vostrikova-2026", "(3b)"⟩
    language := "stan1293"
    primaryText := "At least one student except Ann passed."
    judgment := .ungrammatical }

def ex_3b_except_exactly : Datum :=
  { id := "mayrvostrikova2026_3b_except_exactly"
    source := ⟨"mayr-vostrikova-2026", "(3b)"⟩
    language := "stan1293"
    primaryText := "Exactly one student except Ann passed."
    judgment := .ungrammatical }

def ex_3c_except_atMost : Datum :=
  { id := "mayrvostrikova2026_3c_except_atMost"
    source := ⟨"mayr-vostrikova-2026", "(3c)"⟩
    language := "stan1293"
    primaryText := "At most one student except Ann passed."
    judgment := .ungrammatical }

def ex_3c_except_moreThan : Datum :=
  { id := "mayrvostrikova2026_3c_except_moreThan"
    source := ⟨"mayr-vostrikova-2026", "(3c)"⟩
    language := "stan1293"
    primaryText := "More than one student except Ann passed."
    judgment := .ungrammatical }

def ex_4 : Datum :=
  { id := "mayrvostrikova2026_4"
    source := ⟨"mayr-vostrikova-2026", "(4)"⟩
    language := "stan1293"
    primaryText := "Some student besides Ann passed."
    judgment := .acceptable
    readings := [("Some student(s) who is not Ann passed", .acceptable), ("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_5_at_least : Datum :=
  { id := "mayrvostrikova2026_5_at_least"
    source := ⟨"mayr-vostrikova-2026", "(5)"⟩
    language := "stan1293"
    primaryText := "At least one student besides Ann passed."
    judgment := .acceptable
    readings := [("At least one student who is not Ann passed", .acceptable), ("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_5_more_than : Datum :=
  { id := "mayrvostrikova2026_5_more_than"
    source := ⟨"mayr-vostrikova-2026", "(5)"⟩
    language := "stan1293"
    primaryText := "More than one student besides Ann passed."
    judgment := .acceptable
    readings := [("More than one student who is not Ann passed", .acceptable), ("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_5_exactly : Datum :=
  { id := "mayrvostrikova2026_5_exactly"
    source := ⟨"mayr-vostrikova-2026", "(5)"⟩
    language := "stan1293"
    primaryText := "Exactly one student besides Ann passed."
    judgment := .acceptable
    readings := [("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_6_at_most : Datum :=
  { id := "mayrvostrikova2026_6_at_most"
    source := ⟨"mayr-vostrikova-2026", "(6)"⟩
    language := "stan1293"
    primaryText := "At most two students besides Ann passed."
    judgment := .acceptable
    readings := [("At most two students who is not Ann passed", .acceptable), ("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_6_fewer_than : Datum :=
  { id := "mayrvostrikova2026_6_fewer_than"
    source := ⟨"mayr-vostrikova-2026", "(6)"⟩
    language := "stan1293"
    primaryText := "Fewer than two students besides Ann passed."
    judgment := .acceptable
    readings := [("Fewer than two students who is not Ann passed", .acceptable), ("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_7a_but : Datum :=
  { id := "mayrvostrikova2026_7a_but"
    source := ⟨"mayr-vostrikova-2026", "(7a)"⟩
    language := "stan1293"
    primaryText := "Which students but Ann passed?"
    judgment := .ungrammatical }

def ex_7a_except : Datum :=
  { id := "mayrvostrikova2026_7a_except"
    source := ⟨"mayr-vostrikova-2026", "(7a)"⟩
    language := "stan1293"
    primaryText := "Which students except Ann passed?"
    judgment := .ungrammatical }

def ex_7b : Datum :=
  { id := "mayrvostrikova2026_7b"
    source := ⟨"mayr-vostrikova-2026", "(7b)"⟩
    language := "stan1293"
    primaryText := "Which students besides Ann passed?"
    judgment := .acceptable
    readings := [("Which student(s) who is not Ann passed?", .acceptable), ("Ann passed", .acceptable), ("Ann is a student", .acceptable)] }

def ex_43a : Datum :=
  { id := "mayrvostrikova2026_43a"
    source := ⟨"mayr-vostrikova-2026", "(43a)"⟩
    language := "stan1293"
    primaryText := "Every student besides Ann and Bill passed."
    judgment := .acceptable
    readings := [("Ann and Bill both did not pass", .acceptable)] }

def all : List Datum := [ex_1_but, ex_1_except, ex_1_besides, ex_2_but, ex_2_except, ex_2_besides, ex_3a_but, ex_3b_but_atLeast, ex_3b_but_exactly, ex_3c_but_atMost, ex_3c_but_moreThan, ex_3a_except, ex_3b_except_atLeast, ex_3b_except_exactly, ex_3c_except_atMost, ex_3c_except_moreThan, ex_4, ex_5_at_least, ex_5_more_than, ex_5_exactly, ex_6_at_most, ex_6_fewer_than, ex_7a_but, ex_7a_except, ex_7b, ex_43a]

end MayrVostrikova2026.Examples
