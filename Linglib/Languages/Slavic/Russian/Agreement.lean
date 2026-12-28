module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Linglib.Syntax.Agreement.Target
public import Linglib.Languages.Slavic.Russian.Case
public import Linglib.Languages.Slavic.Russian.Gender

/-!
# Russian agreement targets

This file defines the Russian agreement targets whose forms Wade's grammar tabulates, the long
and the short adjective and the nonpast and the past finite verb, by their endings in each cell,
and derives what each inflects for.

A cell gives a person, a number, a gender with its animacy subgender and a case, Russian having
no definiteness. The long adjective is attributive and predicative and inflects for gender,
number and case, its subgender showing in the accusative. The short adjective is predicative and
inflects for gender and number. The nonpast verb of either conjugation inflects for person and
number, and the past tense for gender and number but not person, so that the two tenses of the
verb differ in what they agree in, as Corbett observes.

## Implementation notes

Whether an inflected value is copied from a controller is a question about a position and is
left to the studies: a predicative long form is inflected for case, but its case is fixed by
the copula, nominative or instrumental (Wade §156), rather than shared with the subject.

The feminine instrumental singular of the long adjective has a variant *-oju*, which survives
mainly in poetry (Wade §145) and which the table leaves out.

## References

* [wade-2020]
* [corbett-1998]
-/

@[expose] public section

namespace Russian.Agreement

open _root_.Agreement Function
open Number (SgPl)

/-! ### Cells -/

/-- The values Russian distinguishes in each dimension are the three persons,
the singular and the plural, the genders with their subgenders, and the six cases,
and it distinguishes no definiteness. -/
abbrev Value := Values SgPl (Gender.Value × Gender.Animacy) Case

/-! ### The long adjective -/

/-- The endings of the hard-stem long adjective. -/
inductive LongEnding where
  /-- *-yj* (-ый). -/
  | yj
  /-- *-aja* (-ая). -/
  | aja
  /-- *-oe* (-ое). -/
  | oe
  /-- *-ye* (-ые). -/
  | ye
  /-- *-ogo* (-ого). -/
  | ogo
  /-- *-uju* (-ую). -/
  | uju
  /-- *-oj* (-ой). -/
  | oj
  /-- *-omu* (-ому). -/
  | omu
  /-- *-ym* (-ым). -/
  | ym
  /-- *-om* (-ом). -/
  | om
  /-- *-yx* (-ых). -/
  | yx
  /-- *-ymi* (-ыми). -/
  | ymi
  deriving DecidableEq, Repr, Fintype

/-- `e.form` is the ending `e` in transliteration. -/
def LongEnding.form : LongEnding → String
  | .yj => "yj"
  | .aja => "aja"
  | .oe => "oe"
  | .ye => "ye"
  | .ogo => "ogo"
  | .uju => "uju"
  | .oj => "oj"
  | .omu => "omu"
  | .ym => "ym"
  | .om => "om"
  | .yx => "yx"
  | .ymi => "ymi"

/-- The ending of the hard-stem long adjective *nóvyj* 'new' by the gender and subgender of its
controller, its number and its case, the table of [wade-2020] §145. -/
def longEnding : Gender.Value → Gender.Animacy → SgPl → Case → LongEnding
  | .masc, _, .singular, .nom => .yj
  | .masc, .animate, .singular, .acc => .ogo
  | .masc, .inanimate, .singular, .acc => .yj
  | .fem, _, .singular, .nom => .aja
  | .fem, _, .singular, .acc => .uju
  | .fem, _, .singular, _ => .oj
  | .neut, _, .singular, .nom | .neut, _, .singular, .acc => .oe
  | _, _, .singular, .gen => .ogo
  | _, _, .singular, .dat => .omu
  | _, _, .singular, .inst => .ym
  | _, _, .singular, .loc => .om
  | _, _, .plural, .nom => .ye
  | _, .animate, .plural, .acc => .yx
  | _, .inanimate, .plural, .acc => .ye
  | _, _, .plural, .gen | _, _, .plural, .loc => .yx
  | _, _, .plural, .dat => .ym
  | _, _, .plural, .inst => .ymi

/-- The long adjective, used attributively and predicatively ([wade-2020] §155, §156), inflects
for gender, number and case. -/
def longAdjective : Target Value LongEnding where
  positions := {.attributive, .predicate}
  form x := longEnding (x .gender).1 (x .gender).2 (x .number) (x .case)
  inflection := {.gender, .number, .case}
  mem_inflection := by decide +kernel

/-- The animate accusative of the long adjective is its genitive exactly in the masculine
singular and the plural ([wade-2020] §47). -/
theorem longEnding_animate_acc_eq_gen_iff (g : Gender.Value) (n : SgPl) :
    longEnding g .animate n .acc = longEnding g .animate n .gen ↔ g = .masc ∨ n = .plural := by
  revert g n
  decide

theorem longEnding_inanimate_acc_eq_nom_iff (g : Gender.Value) (n : SgPl) :
    longEnding g .inanimate n .acc = longEnding g .inanimate n .nom ↔
      g ≠ .fem ∨ n = .plural := by
  revert g n
  decide

theorem injective_longEnding_nom (a : Gender.Animacy) :
    Injective (longEnding · a .singular .nom) := by
  cases a <;> decide

/-! ### The short adjective -/

/-- The endings of the short adjective. -/
inductive ShortEnding where
  /-- No ending. -/
  | zero
  /-- *-a* (-а). -/
  | a
  /-- *-o* (-о). -/
  | o
  /-- *-y* (-ы). -/
  | y
  deriving DecidableEq, Repr, Fintype

/-- The ending of the short adjective *suróv* 'severe' by gender and number ([wade-2020] §159). -/
def shortEnding : Gender.Value → SgPl → ShortEnding
  | .masc, .singular => .zero
  | .fem, .singular => .a
  | .neut, .singular => .o
  | _, .plural => .y

/-- The short adjective, used predicatively ([wade-2020] §144), inflects for gender and
number. -/
def shortAdjective : Target Value ShortEnding where
  positions := {.predicate}
  form x := shortEnding (x .gender).1 (x .number)
  inflection := {.gender, .number}
  mem_inflection := by decide +kernel

/-! ### The finite verb -/

/-- The two conjugations, of the endings in *-e-* and in *-i-* ([wade-2020] §213). -/
inductive Conjugation where
  | first
  | second
  deriving DecidableEq, Repr, Fintype

/-- The endings of the nonpast. -/
inductive NonpastEnding where
  /-- *-u* (-ю, or -у after a consonant). -/
  | u
  /-- *-eš'* (-ешь). -/
  | eš'
  /-- *-et* (-ет). -/
  | et
  /-- *-em* (-ем). -/
  | em
  /-- *-ete* (-ете). -/
  | ete
  /-- *-ut* (-ют, or -ут after a consonant). -/
  | ut
  /-- *-iš'* (-ишь). -/
  | iš'
  /-- *-it* (-ит). -/
  | it
  /-- *-im* (-им). -/
  | im
  /-- *-ite* (-ите). -/
  | ite
  /-- *-at* (-ят, or -ат after a palatal sibilant). -/
  | at
  deriving DecidableEq, Repr, Fintype

/-- The nonpast ending by conjugation, person and number ([wade-2020] §213). -/
def nonpastEnding : Conjugation → Person → SgPl → NonpastEnding
  | .first, .second, .singular => .eš'
  | .first, .third, .singular => .et
  | .second, .second, .singular => .iš'
  | .second, .third, .singular => .it
  | _, _, .singular => .u
  | .first, .second, .plural => .ete
  | .first, .third, .plural => .ut
  | .first, _, .plural => .em
  | .second, .second, .plural => .ite
  | .second, .third, .plural => .at
  | .second, _, .plural => .im

/-- The nonpast finite verb of each conjugation is predicative and inflects for person and
number. -/
def nonpastVerb (k : Conjugation) : Target Value NonpastEnding where
  positions := {.predicate}
  form x := nonpastEnding k (x .person) (x .number)
  inflection := {.person, .number}
  mem_inflection := by cases k <;> decide +kernel

/-- The endings of the past tense, added to its *-l-*. -/
inductive PastEnding where
  /-- No ending. -/
  | zero
  /-- *-a* (-а). -/
  | a
  /-- *-o* (-о). -/
  | o
  /-- *-i* (-и). -/
  | i
  deriving DecidableEq, Repr, Fintype

/-- The past ending by gender and number ([wade-2020] §230). -/
def pastEnding : Gender.Value → SgPl → PastEnding
  | .masc, .singular => .zero
  | .fem, .singular => .a
  | .neut, .singular => .o
  | _, .plural => .i

/-- The past finite verb is predicative and inflects for gender and number, *ja pisal* or *ja
pisala* 'I was writing' by the speaker's gender ([wade-2020] §230). -/
def pastVerb : Target Value PastEnding where
  positions := {.predicate}
  form x := pastEnding (x .gender).1 (x .number)
  inflection := {.gender, .number}
  mem_inflection := by decide +kernel

theorem injective_pastEnding : Injective (pastEnding · .singular) := by
  decide

end Russian.Agreement
