module

public import Linglib.Data.Examples.Schema

/-!
# `Ladusaw1979` — typed example data

Auto-generated from `Linglib/Data/Examples/Ladusaw1979.json` by
`scripts/gen_examples.py`. Do not edit by hand; edit the JSON and re-run
the generator. Consumers (the paper's study file, test-suite hubs) import
this module; declarations live in `namespace Ladusaw1979.Examples`.
-/

@[expose] public section

namespace Ladusaw1979.Examples

def i_1 : Datum :=
  { id := "ladusaw1979_i_1"
    source := ⟨"ladusaw-1979", "p. 1 (1)"⟩
    language := "stan1293"
    primaryText := "John has talked to any of the students"
    judgment := .ungrammatical
    paperFeatures := [("item", "any")] }

def i_2 : Datum :=
  { id := "ladusaw1979_i_2"
    source := ⟨"ladusaw-1979", "p. 1 (2)"⟩
    language := "stan1293"
    primaryText := "John hasn't talked to any of the students"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "not")] }

def i_3 : Datum :=
  { id := "ladusaw1979_i_3"
    source := ⟨"ladusaw-1979", "p. 1 (3)"⟩
    language := "stan1293"
    primaryText := "John has already talked to some of the students"
    judgment := .acceptable
    paperFeatures := [("item", "already")] }

def i_4 : Datum :=
  { id := "ladusaw1979_i_4"
    source := ⟨"ladusaw-1979", "p. 1 (4)"⟩
    language := "stan1293"
    primaryText := "John hasn't already talked to some of the students"
    judgment := .marginal
    paperFeatures := [("item", "already"), ("functor", "not"), ("denial", "true")] }

def iv_4c : Datum :=
  { id := "ladusaw1979_iv_4c"
    source := ⟨"ladusaw-1979", "p. 91 (4c)"⟩
    language := "stan1293"
    primaryText := "John didn't talk to some students"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "not"), ("wide", "true")] }

def iv_4d : Datum :=
  { id := "ladusaw1979_iv_4d"
    source := ⟨"ladusaw-1979", "p. 91 (4d)"⟩
    language := "stan1293"
    primaryText := "John didn't talk to any students"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "not"), ("wide", "true")] }

def iv_34 : Datum :=
  { id := "ladusaw1979_iv_34"
    source := ⟨"ladusaw-1979", "p. 111 (34)"⟩
    language := "stan1293"
    primaryText := "anyone hasn't arrived yet"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "not"), ("order", "follows")] }

def iv_35 : Datum :=
  { id := "ladusaw1979_iv_35"
    source := ⟨"ladusaw-1979", "p. 111 (35)"⟩
    language := "stan1293"
    primaryText := "no one has arrived yet"
    judgment := .acceptable
    paperFeatures := [("item", "yet"), ("functor", "no")] }

def iv_37 : Datum :=
  { id := "ladusaw1979_iv_37"
    source := ⟨"ladusaw-1979", "p. 111 (37)"⟩
    language := "stan1293"
    primaryText := "rarely is anyone audited by the IRS"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "few")] }

def iv_38 : Datum :=
  { id := "ladusaw1979_iv_38"
    source := ⟨"ladusaw-1979", "p. 111 (38)"⟩
    language := "stan1293"
    primaryText := "anyone is rarely audited by the IRS"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "few"), ("order", "follows")] }

def iv_40a : Datum :=
  { id := "ladusaw1979_iv_40a"
    source := ⟨"ladusaw-1979", "p. 111 (40a)"⟩
    language := "stan1293"
    primaryText := "No student did any homework"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "no")] }

def iv_40b : Datum :=
  { id := "ladusaw1979_iv_40b"
    source := ⟨"ladusaw-1979", "p. 111 (40b)"⟩
    language := "stan1293"
    primaryText := "Any student did no homework"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "no"), ("order", "follows")] }

def iv_40c : Datum :=
  { id := "ladusaw1979_iv_40c"
    source := ⟨"ladusaw-1979", "p. 111 (40c)"⟩
    language := "stan1293"
    primaryText := "John assigned few students any homework"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "few")] }

def iv_40d : Datum :=
  { id := "ladusaw1979_iv_40d"
    source := ⟨"ladusaw-1979", "p. 111 (40d)"⟩
    language := "stan1293"
    primaryText := "John assigned any homework to few students"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "few"), ("order", "follows")] }

def iv_40e : Datum :=
  { id := "ladusaw1979_iv_40e"
    source := ⟨"ladusaw-1979", "p. 111 (40e)"⟩
    language := "stan1293"
    primaryText := "John assigned any students no homework"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "no"), ("order", "follows")] }

def iv_40f : Datum :=
  { id := "ladusaw1979_iv_40f"
    source := ⟨"ladusaw-1979", "p. 111 (40f)"⟩
    language := "stan1293"
    primaryText := "John assigned no homework to any students"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "no")] }

def iv_41 : Datum :=
  { id := "ladusaw1979_iv_41"
    source := ⟨"ladusaw-1979", "p. 112 (41)"⟩
    language := "stan1293"
    primaryText := "that anyone has finished yet isn't likely"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "not"), ("clause", "true"), ("order", "follows")] }

def iv_42 : Datum :=
  { id := "ladusaw1979_iv_42"
    source := ⟨"ladusaw-1979", "p. 112 (42)"⟩
    language := "stan1293"
    primaryText := "for John to have found any unicorns isn't possible"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "not"), ("clause", "true"), ("order", "follows")] }

def iv_44 : Datum :=
  { id := "ladusaw1979_iv_44"
    source := ⟨"ladusaw-1979", "p. 112 (44)"⟩
    language := "stan1293"
    primaryText := "that someone has finished already isn't likely"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "not"), ("clause", "true"), ("order", "follows")] }

def iv_45 : Datum :=
  { id := "ladusaw1979_iv_45"
    source := ⟨"ladusaw-1979", "p. 112 (45)"⟩
    language := "stan1293"
    primaryText := "for John to have found some unicorns isn't possible"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "not"), ("clause", "true"), ("order", "follows")] }

def iv_46 : Datum :=
  { id := "ladusaw1979_iv_46"
    source := ⟨"ladusaw-1979", "p. 112 (46)"⟩
    language := "stan1293"
    primaryText := "for someone to win all six races wouldn't be likely"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "not"), ("clause", "true"), ("order", "follows")] }

def vi_7a : Datum :=
  { id := "ladusaw1979_vi_7a"
    source := ⟨"ladusaw-1979", "p. 135 (7a)"⟩
    language := "stan1293"
    primaryText := "I am sure that he ever speaks to her"
    judgment := .ungrammatical
    paperFeatures := [("item", "ever"), ("functor", "upward"), ("clause", "true")] }

def vi_7b : Datum :=
  { id := "ladusaw1979_vi_7b"
    source := ⟨"ladusaw-1979", "p. 135 (7b)"⟩
    language := "stan1293"
    primaryText := "It's not true that I'm not sure that he ever speaks to her."
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "upward"), ("over", "not"), ("over2", "not"), ("clause", "true")] }

def vi_48a : Datum :=
  { id := "ladusaw1979_vi_48a"
    source := ⟨"ladusaw-1979", "p. 149 (48a)"⟩
    language := "stan1293"
    primaryText := "no student who had ever read anything on phrenology attended the lectures"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "no-det")] }

def vi_48b : Datum :=
  { id := "ladusaw1979_vi_48b"
    source := ⟨"ladusaw-1979", "p. 149 (48b)"⟩
    language := "stan1293"
    primaryText := "every student who had ever read anything on phrenology attended the lectures"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "every-det")] }

def vi_48c : Datum :=
  { id := "ladusaw1979_vi_48c"
    source := ⟨"ladusaw-1979", "p. 149 (48c)"⟩
    language := "stan1293"
    primaryText := "some students who had ever read anything on phrenology attended the lectures"
    judgment := .ungrammatical
    paperFeatures := [("item", "ever"), ("functor", "some-det")] }

def vi_49a : Datum :=
  { id := "ladusaw1979_vi_49a"
    source := ⟨"ladusaw-1979", "p. 150 (49a)"⟩
    language := "stan1293"
    primaryText := "no student who attended the lecture had ever read anything about phrenology"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "no")] }

def vi_49b : Datum :=
  { id := "ladusaw1979_vi_49b"
    source := ⟨"ladusaw-1979", "p. 150 (49b)"⟩
    language := "stan1293"
    primaryText := "every student who attended the lecture had ever read anything about phrenology"
    judgment := .ungrammatical
    paperFeatures := [("item", "ever"), ("functor", "every")] }

def vi_49c : Datum :=
  { id := "ladusaw1979_vi_49c"
    source := ⟨"ladusaw-1979", "p. 150 (49c)"⟩
    language := "stan1293"
    primaryText := "some students who attended the lecture had ever read anything about phrenology"
    judgment := .ungrammatical
    paperFeatures := [("item", "ever"), ("functor", "some")] }

def vi_52a : Datum :=
  { id := "ladusaw1979_vi_52a"
    source := ⟨"ladusaw-1979", "p. 151 (52a)"⟩
    language := "stan1293"
    primaryText := "at most three students who had ever read anything about phrenology attended any of the lectures"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "atMost-det"), ("item2", "any"), ("functor2", "atMost")] }

def vi_52b : Datum :=
  { id := "ladusaw1979_vi_52b"
    source := ⟨"ladusaw-1979", "p. 151 (52b)"⟩
    language := "stan1293"
    primaryText := "at least three students who had ever read anything about phrenology attended any of the lectures"
    judgment := .ungrammatical
    paperFeatures := [("item", "ever"), ("functor", "atLeast-det"), ("item2", "any"), ("functor2", "atLeast")] }

def vi_53a : Datum :=
  { id := "ladusaw1979_vi_53a"
    source := ⟨"ladusaw-1979", "p. 152 (53a)"⟩
    language := "stan1293"
    primaryText := "few students who had ever read anything about phrenology attended the lecture"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "few-det")] }

def vi_53c : Datum :=
  { id := "ladusaw1979_vi_53c"
    source := ⟨"ladusaw-1979", "p. 152 (53c)"⟩
    language := "stan1293"
    primaryText := "most students who had ever read anything about phrenology attended the lecture"
    judgment := .ungrammatical
    paperFeatures := [("item", "ever"), ("functor", "most-det")] }

def vi_61a : Datum :=
  { id := "ladusaw1979_vi_61a"
    source := ⟨"ladusaw-1979", "p. 153 (61a)"⟩
    language := "stan1293"
    primaryText := "few students who attended the lectures had ever read anything about phrenology"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "few")] }

def vi_61c : Datum :=
  { id := "ladusaw1979_vi_61c"
    source := ⟨"ladusaw-1979", "p. 153 (61c)"⟩
    language := "stan1293"
    primaryText := "most students who attended the lectures had ever read anything about phrenology"
    judgment := .ungrammatical
    paperFeatures := [("item", "ever"), ("functor", "most")] }

def vi_97a : Datum :=
  { id := "ladusaw1979_vi_97a"
    source := ⟨"ladusaw-1979", "p. 161 (97a)"⟩
    language := "stan1293"
    primaryText := "John is too tired to do anything to help"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "tooTo")] }

def vi_97b : Datum :=
  { id := "ladusaw1979_vi_97b"
    source := ⟨"ladusaw-1979", "p. 161 (97b)"⟩
    language := "stan1293"
    primaryText := "John is tired enough to do anything to help"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "upward")] }

def vi_105a : Datum :=
  { id := "ladusaw1979_vi_105a"
    source := ⟨"ladusaw-1979", "p. 163 (105a)"⟩
    language := "stan1293"
    primaryText := "John finished his project without any help"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "without")] }

def vi_105b : Datum :=
  { id := "ladusaw1979_vi_105b"
    source := ⟨"ladusaw-1979", "p. 163 (105b)"⟩
    language := "stan1293"
    primaryText := "John finished his project with any help"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "upward")] }

def vi_108 : Datum :=
  { id := "ladusaw1979_vi_108"
    source := ⟨"ladusaw-1979", "p. 164 (108)"⟩
    language := "stan1293"
    primaryText := "without any help John finished any of his papers"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "without"), ("item2", "any")] }

def vi_112b : Datum :=
  { id := "ladusaw1979_vi_112b"
    source := ⟨"ladusaw-1979", "p. 164 (112b)"⟩
    language := "stan1293"
    primaryText := "John left without bothering to buy anything"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "without")] }

def vi_112c : Datum :=
  { id := "ladusaw1979_vi_112c"
    source := ⟨"ladusaw-1979", "p. 164 (112c)"⟩
    language := "stan1293"
    primaryText := "John was in favor of bothering to buy anything"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "upward")] }

def vi_117 : Datum :=
  { id := "ladusaw1979_vi_117"
    source := ⟨"ladusaw-1979", "p. 165 (117)"⟩
    language := "stan1293"
    primaryText := "Only the students who had ever read anything about phrenology attended the lectures"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "only-np")] }

def vi_120 : Datum :=
  { id := "ladusaw1979_vi_120"
    source := ⟨"ladusaw-1979", "p. 166 (120)"⟩
    language := "stan1293"
    primaryText := "Only John had ever read anything about phrenology"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "only")] }

def vi_125a : Datum :=
  { id := "ladusaw1979_vi_125a"
    source := ⟨"ladusaw-1979", "p. 167 (125a)"⟩
    language := "stan1293"
    primaryText := "Mary arrived after anyone left the party"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "upward"), ("clause", "true")] }

def vi_125b : Datum :=
  { id := "ladusaw1979_vi_125b"
    source := ⟨"ladusaw-1979", "p. 167 (125b)"⟩
    language := "stan1293"
    primaryText := "Mary arrived before anyone left the party"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "before"), ("clause", "true")] }

def vi_126a : Datum :=
  { id := "ladusaw1979_vi_126a"
    source := ⟨"ladusaw-1979", "p. 167 (126a)"⟩
    language := "stan1293"
    primaryText := "If anyone ever catches on to us, we're in trouble"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "if"), ("clause", "true")] }

def vi_126b : Datum :=
  { id := "ladusaw1979_vi_126b"
    source := ⟨"ladusaw-1979", "p. 167 (126b)"⟩
    language := "stan1293"
    primaryText := "If Mary spills the beans, then anyone will ever stop us"
    judgment := .ungrammatical
    paperFeatures := [("item", "any"), ("functor", "upward"), ("clause", "true")] }

def vi_132a : Datum :=
  { id := "ladusaw1979_vi_132a"
    source := ⟨"ladusaw-1979", "p. 169 (132a)"⟩
    language := "stan1293"
    primaryText := "I didn't suspect that someone had already fed the cat"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "upward"), ("over", "not"), ("clause", "true")] }

def vi_132b : Datum :=
  { id := "ladusaw1979_vi_132b"
    source := ⟨"ladusaw-1979", "p. 169 (132b)"⟩
    language := "stan1293"
    primaryText := "I didn't suspect that anyone had fed the cat yet"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "upward"), ("over", "not"), ("clause", "true")] }

def vi_133a : Datum :=
  { id := "ladusaw1979_vi_133a"
    source := ⟨"ladusaw-1979", "p. 169 (133a)"⟩
    language := "stan1293"
    primaryText := "I doubt that someone has already fed the cat"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "doubt"), ("clause", "true")] }

def vi_133b : Datum :=
  { id := "ladusaw1979_vi_133b"
    source := ⟨"ladusaw-1979", "p. 169 (133b)"⟩
    language := "stan1293"
    primaryText := "I doubt that anyone has fed the cat yet"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "doubt"), ("clause", "true")] }

def vi_134 : Datum :=
  { id := "ladusaw1979_vi_134"
    source := ⟨"ladusaw-1979", "p. 169 (134)"⟩
    language := "stan1293"
    primaryText := "John didn't eat some soup"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "not"), ("wide", "true")] }

def vi_135a : Datum :=
  { id := "ladusaw1979_vi_135a"
    source := ⟨"ladusaw-1979", "p. 169 (135a)"⟩
    language := "stan1293"
    primaryText := "John failed to eat some soup"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "not"), ("clause", "true")] }

def vi_135b : Datum :=
  { id := "ladusaw1979_vi_135b"
    source := ⟨"ladusaw-1979", "p. 169 (135b)"⟩
    language := "stan1293"
    primaryText := "John didn't manage to eat some soup"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "upward"), ("over", "not"), ("clause", "true")] }

def vi_136a : Datum :=
  { id := "ladusaw1979_vi_136a"
    source := ⟨"ladusaw-1979", "p. 169 (136a)"⟩
    language := "stan1293"
    primaryText := "John failed to eat any soup"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "not"), ("clause", "true")] }

def vi_136b : Datum :=
  { id := "ladusaw1979_vi_136b"
    source := ⟨"ladusaw-1979", "p. 169 (136b)"⟩
    language := "stan1293"
    primaryText := "John didn't manage to eat any soup"
    judgment := .acceptable
    paperFeatures := [("item", "any"), ("functor", "upward"), ("over", "not"), ("clause", "true")] }

def vi_138a : Datum :=
  { id := "ladusaw1979_vi_138a"
    source := ⟨"ladusaw-1979", "p. 170 (138a)"⟩
    language := "stan1293"
    primaryText := "John never talks to someone about his problems"
    judgment := .ungrammatical
    paperFeatures := [("item", "someone"), ("functor", "no")] }

def vi_138b : Datum :=
  { id := "ladusaw1979_vi_138b"
    source := ⟨"ladusaw-1979", "p. 170 (138b)"⟩
    language := "stan1293"
    primaryText := "John hardly ever talks to someone about his problems"
    judgment := .questionable
    paperFeatures := [("item", "someone"), ("functor", "few")] }

def vi_138c : Datum :=
  { id := "ladusaw1979_vi_138c"
    source := ⟨"ladusaw-1979", "p. 170 (138c)"⟩
    language := "stan1293"
    primaryText := "John seldom talks to someone about his problems"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "few")] }

def vi_139a : Datum :=
  { id := "ladusaw1979_vi_139a"
    source := ⟨"ladusaw-1979", "p. 170 (139a)"⟩
    language := "stan1293"
    primaryText := "No one ate some of the soup"
    judgment := .ungrammatical
    paperFeatures := [("item", "someone"), ("functor", "no")] }

def vi_139b : Datum :=
  { id := "ladusaw1979_vi_139b"
    source := ⟨"ladusaw-1979", "p. 170 (139b)"⟩
    language := "stan1293"
    primaryText := "Hardly anyone ate some of the soup"
    judgment := .questionable
    paperFeatures := [("item", "someone"), ("functor", "few")] }

def vi_139c : Datum :=
  { id := "ladusaw1979_vi_139c"
    source := ⟨"ladusaw-1979", "p. 170 (139c)"⟩
    language := "stan1293"
    primaryText := "Few people ate some of the soup"
    judgment := .marginal
    paperFeatures := [("item", "someone"), ("functor", "few")] }

def vi_139d : Datum :=
  { id := "ladusaw1979_vi_139d"
    source := ⟨"ladusaw-1979", "p. 170 (139d)"⟩
    language := "stan1293"
    primaryText := "At most three people ate some of the soup"
    judgment := .acceptable
    paperFeatures := [("item", "someone"), ("functor", "atMost")] }

def vi_140a : Datum :=
  { id := "ladusaw1979_vi_140a"
    source := ⟨"ladusaw-1979", "p. 170 (140a)"⟩
    language := "stan1293"
    primaryText := "No one has already finished his exam"
    judgment := .ungrammatical
    paperFeatures := [("item", "already"), ("functor", "no")] }

def vi_140b : Datum :=
  { id := "ladusaw1979_vi_140b"
    source := ⟨"ladusaw-1979", "p. 170 (140b)"⟩
    language := "stan1293"
    primaryText := "Few people have already finished their exams"
    judgment := .acceptable
    paperFeatures := [("item", "already"), ("functor", "few")] }

def vi_140c : Datum :=
  { id := "ladusaw1979_vi_140c"
    source := ⟨"ladusaw-1979", "p. 170 (140c)"⟩
    language := "stan1293"
    primaryText := "Hardly anyone has already finished the exam"
    judgment := .marginal
    paperFeatures := [("item", "already"), ("functor", "few")] }

def vi_140d : Datum :=
  { id := "ladusaw1979_vi_140d"
    source := ⟨"ladusaw-1979", "p. 170 (140d)"⟩
    language := "stan1293"
    primaryText := "At most three people have already finished the exam"
    judgment := .acceptable
    paperFeatures := [("item", "already"), ("functor", "atMost")] }

def vi_141a : Datum :=
  { id := "ladusaw1979_vi_141a"
    source := ⟨"ladusaw-1979", "p. 170 (141a)"⟩
    language := "stan1293"
    primaryText := "No one would rather be in Cleveland"
    judgment := .ungrammatical
    paperFeatures := [("item", "rather"), ("functor", "no")] }

def vi_141b : Datum :=
  { id := "ladusaw1979_vi_141b"
    source := ⟨"ladusaw-1979", "p. 170 (141b)"⟩
    language := "stan1293"
    primaryText := "Few people would rather be in Cleveland"
    judgment := .acceptable
    paperFeatures := [("item", "rather"), ("functor", "few")] }

def vi_141c : Datum :=
  { id := "ladusaw1979_vi_141c"
    source := ⟨"ladusaw-1979", "p. 170 (141c)"⟩
    language := "stan1293"
    primaryText := "Hardly anyone would rather be in Cleveland"
    judgment := .acceptable
    paperFeatures := [("item", "rather"), ("functor", "few")] }

def vi_141d : Datum :=
  { id := "ladusaw1979_vi_141d"
    source := ⟨"ladusaw-1979", "p. 170 (141d)"⟩
    language := "stan1293"
    primaryText := "At most three people would rather be in Cleveland"
    judgment := .acceptable
    paperFeatures := [("item", "rather"), ("functor", "atMost")] }

def vi_142a : Datum :=
  { id := "ladusaw1979_vi_142a"
    source := ⟨"ladusaw-1979", "p. 170 (142a)"⟩
    language := "stan1293"
    primaryText := "Someone hasn't eaten some of his soup"
    judgment := .marginal
    paperFeatures := [("item", "someone"), ("functor", "not"), ("denial", "true")] }

def vi_142b : Datum :=
  { id := "ladusaw1979_vi_142b"
    source := ⟨"ladusaw-1979", "p. 170 (142b)"⟩
    language := "stan1293"
    primaryText := "John hasn't already finished the exam"
    judgment := .marginal
    paperFeatures := [("item", "already"), ("functor", "not"), ("denial", "true")] }

def vi_142c : Datum :=
  { id := "ladusaw1979_vi_142c"
    source := ⟨"ladusaw-1979", "p. 170 (142c)"⟩
    language := "stan1293"
    primaryText := "John wouldn't rather be in Cleveland"
    judgment := .marginal
    paperFeatures := [("item", "rather"), ("functor", "not"), ("denial", "true")] }

def ix_21a : Datum :=
  { id := "ladusaw1979_ix_21a"
    source := ⟨"ladusaw-1979", "p. 206 (21a)"⟩
    language := "stan1293"
    primaryText := "no student who ever goes to Europe has enough money"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "no-det")] }

def ix_21b : Datum :=
  { id := "ladusaw1979_ix_21b"
    source := ⟨"ladusaw-1979", "p. 206 (21b)"⟩
    language := "stan1293"
    primaryText := "every student who ever reads anything about phrenology is captivated by it"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "every-det")] }

def ix_22a : Datum :=
  { id := "ladusaw1979_ix_22a"
    source := ⟨"ladusaw-1979", "p. 206 (22a)"⟩
    language := "stan1293"
    primaryText := "No student ever has any money"
    judgment := .acceptable
    paperFeatures := [("item", "ever"), ("functor", "no")] }

def ix_22b : Datum :=
  { id := "ladusaw1979_ix_22b"
    source := ⟨"ladusaw-1979", "p. 206 (22b)"⟩
    language := "stan1293"
    primaryText := "Every student ever has any money"
    judgment := .ungrammatical
    paperFeatures := [("item", "ever"), ("functor", "every")] }

def all : List Datum := [i_1, i_2, i_3, i_4, iv_4c, iv_4d, iv_34, iv_35, iv_37, iv_38, iv_40a, iv_40b, iv_40c, iv_40d, iv_40e, iv_40f, iv_41, iv_42, iv_44, iv_45, iv_46, vi_7a, vi_7b, vi_48a, vi_48b, vi_48c, vi_49a, vi_49b, vi_49c, vi_52a, vi_52b, vi_53a, vi_53c, vi_61a, vi_61c, vi_97a, vi_97b, vi_105a, vi_105b, vi_108, vi_112b, vi_112c, vi_117, vi_120, vi_125a, vi_125b, vi_126a, vi_126b, vi_132a, vi_132b, vi_133a, vi_133b, vi_134, vi_135a, vi_135b, vi_136a, vi_136b, vi_138a, vi_138b, vi_138c, vi_139a, vi_139b, vi_139c, vi_139d, vi_140a, vi_140b, vi_140c, vi_140d, vi_141a, vi_141b, vi_141c, vi_141d, vi_142a, vi_142b, vi_142c, ix_21a, ix_21b, ix_22a, ix_22b]

end Ladusaw1979.Examples
