module

public import Linglib.Morphology.Morphotactics.Template.Basic
public import Linglib.Languages.Finnish.Declension
public import Linglib.Languages.Finnish.Infinitives
public import Linglib.Languages.Finnish.Possession
public import Linglib.Morphology.Realization.Basic

/-!
# Finnish morphotactics

A Finnish nominal takes number, case and possessive endings and clitics, always in that order,
as *pullo-i-ssa-nne-kin* 'in your bottles too' (Karlsson §3.1), and a non-finite verb form puts
the function ending of its infinitive before them, as *sano-e-ssa-ni* 'while I say' (§3.3). The
plural is -t in the nominative and -i elsewhere, -j between two vowels, and clitics come last,
more than one occasionally, as *on-ko-han* (§25.6).

Some endings determine more than their own position. The nominative plural -t stands on the
border between number and case, so no case ending follows it. The comitative -ine contains a
fossilized plural -i, so no number ending precedes it, and on a noun a possessive ending always
follows it (§16.4). Infinitives are never marked for number, each takes only its own cases
(`Finnish.Infinitive.cases`), and the translative of the A infinitive takes a possessive
ending (§22.2.2).

Before a possessive ending the final consonant of an ending is dropped, so that the nominative
and the genitive coincide, as in *ove-mme* 'our door, of our door', and the illative loses its
-n, as in *auto-o-ni* 'into my car'. The translative is -kse. After a case ending in a short
vowel the third person is usually -Vn, as in *talo-ssa-an* 'in his house', beside the older
-nsA, except after a partitive -A that follows a stem-final A, as in *kala-a-nsa* (§14.1).

## Main definitions

* `Finnish.Clitic`: the common clitics.
* `Finnish.Nominal.Slot`, `Finnish.Nominal.Exponent`, `Finnish.Nominal.template`: the positions,
  their exponents and their order.
* `Finnish.Nominal.WellFormed`: the strings of endings that make a word.
* `Finnish.Nominal.realize`: the surface forms of a stem with a string of endings.
* `Finnish.Nominal.endings`: the endings of a number and a case.
* `Finnish.Infinitive.endings`: the endings of an infinitive in a case.

## Main results

* `Finnish.Nominal.not_wellFormed_nominativePlural_case`,
  `Finnish.Nominal.not_wellFormed_comitative`: the nominative plural takes no case ending and a
  comitative needs a possessive ending.
* `Finnish.Nominal.realize_plural_ill`: the plural illatives in -in, -hin and -siin.
* `Finnish.Nominal.continuations_third`: the third-person possessive ending after the inessive
  and after the illative.
* `Finnish.Nominal.realize_gen_possessive`: with a possessive ending the genitive is the
  nominative.

## Implementation notes

The genitive plural -ten, which follows the consonant stem of the singular without the plural
-i, as in *nais-ten* 'of the women', is not represented, nor the rarer clitics -kA and -s, nor
the passive of the E infinitive. A stem that does not settle which ending it takes has a form with
each (`Finnish.Declension`).

## References

* [karlsson-2017]
* [hakulinen-etal-2004]
-/

@[expose] public section

namespace Finnish

open Phonology Agreement
open Number (SgPl)

/-- The common clitics (§25.6). -/
inductive Clitic where
  /-- -kO, of yes-no questions. -/
  | kO
  /-- -kin 'also, too'. -/
  | kin
  /-- -kAAn '(not) either', -kin of negative sentences. -/
  | kAAn
  /-- -hAn, emphasis. -/
  | hAn
  /-- -pA, emphasis. -/
  | pA
  deriving DecidableEq, Repr

/-- The form of a clitic. -/
def Clitic.form : Clitic → List Segment
  | .kO => [k, O]
  | .kin => [k, i, n]
  | .kAAn => [k, A, A, n]
  | .hAn => [h, A, n]
  | .pA => [p, A]

namespace Nominal

/-- The positions of the endings of a nominal and of a non-finite verb form. -/
inductive Slot where
  /-- The function ending of an infinitive. -/
  | function
  /-- The plural. -/
  | number
  /-- The case ending. -/
  | case
  /-- The possessive ending. -/
  | possession
  /-- The clitics. -/
  | clitic
  deriving DecidableEq, Repr

/-- The endings of each position. -/
inductive Exponent : Slot → Type where
  /-- The function ending of an infinitive. -/
  | infinitive (i : Infinitive) : Exponent .function
  /-- The nominative plural -t. -/
  | nominativePlural : Exponent .number
  /-- The plural -i of the cases other than the nominative. -/
  | plural : Exponent .number
  /-- A case ending, the nominative's being empty. -/
  | case (c : Case) : Exponent .case
  /-- A possessive ending, a cell of `Finnish.Possession.endings`. -/
  | possessive (p : Features) : Exponent .possession
  /-- A clitic. -/
  | clitic (c : Clitic) : Exponent .clitic
  deriving DecidableEq

/-- The endings come in the order function, number, case and possessive, each of which a word may
lack, and are followed by any number of clitics (§3.1, §3.3). -/
def template : Morphotactics.Template Slot where
  suffixSlots := [.function, .number, .case, .possession, .clitic]
  stacking := {.clitic}

variable {σ : Slot}

/-- An ending determines the value of its own position, and the nominative plural also determines
the case, the comitative the number, and an infinitive the number, which is never marked. A clitic
determines none. -/
def Exponent.fills : Exponent σ → List Slot
  | .infinitive _ => [.function, .number]
  | .nominativePlural => [.number, .case]
  | .plural => [.number]
  | .case .com => [.case, .number]
  | .case _ => [.case]
  | .possessive _ => [.possession]
  | .clitic _ => []

/-- The case an ending realizes. -/
def Exponent.case? : Exponent σ → Option Case
  | .nominativePlural => some .nom
  | .case c => some c
  | _ => none

/-- The infinitive an ending is the function ending of. -/
def Exponent.infinitive? : Exponent σ → Option Infinitive
  | .infinitive i => some i
  | _ => none

/-- The case of a string of endings, the one its first ending realizing a case realizes. -/
def caseOf (es : List (Σ σ, Exponent σ)) : Case := (es.findSome? (·.2.case?)).getD .nom

/-- The string of endings has a possessive ending. -/
def HasPossessive (es : List (Σ σ, Exponent σ)) : Prop := ∃ e ∈ es, e.1 = .possession

instance (es : List (Σ σ, Exponent σ)) : Decidable (HasPossessive es) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- A string of endings makes a word when they are in the order of the template, every position
is determined at most once and the case exactly once, the nominative singular by its empty ending,
a comitative is followed by a possessive ending, and an infinitive is in one of its cases, its
translative with a possessive ending. -/
def WellFormed (es : List (Σ σ, Exponent σ)) : Prop :=
  template.Licensed es ∧ (es.flatMap (·.2.fills)).Nodup ∧ .case ∈ es.flatMap (·.2.fills) ∧
    (caseOf es = .com → HasPossessive es) ∧
    ∀ i ∈ es.findSome? (·.2.infinitive?),
      caseOf es ∈ i.cases ∧ (i = .a ∧ caseOf es = .transl → HasPossessive es)

instance : DecidablePred WellFormed := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The nominative plural takes no case ending, so *pullo-t* is a word and *pullo-t-ssa* is
not. -/
theorem not_wellFormed_nominativePlural_case (c : Case) :
    ¬ WellFormed [⟨_, .nominativePlural⟩, ⟨_, .case c⟩] := by
  intro h
  have := h.2.1
  cases c <;> simp_all [Exponent.fills]

/-- A comitative needs a possessive ending, so *vaimo-ine-ni* is a word and *vaimo-ine* is
not. -/
theorem not_wellFormed_comitative : ¬ WellFormed [⟨_, .case .com⟩] := by
  decide

/-- Dropping the possessive ending of *vaimo-ine-ni* leaves a string the template admits but no
word: a template can forbid an ending, not require one. -/
theorem not_isSublistClosed_wellFormed : ¬ Language.IsSublistClosed {es | WellFormed es} := fun h ↦
  not_wellFormed_comitative <| h (w := [⟨_, .case .com⟩,
    ⟨_, .possessive (.personNumber .first .singular)⟩]) (by simp) (show WellFormed _ by decide)

/-! ### Realization -/

/-- Before a possessive ending the translative -ksi is -kse, and a final consonant is dropped. -/
def beforePossessive (x : List Segment) : List Segment :=
  if x = [k, s, i] then [k, s, e]
  else if ∀ y ∈ x.getLast?, y.IsVowel then x else x.dropLast

/-- The forms of the possessive ending of the cell `p` after the word `w`, whose last case ending is
`x`: after a case ending in a vowel the third person is -Vn or -nsA, except after a partitive -A
that follows a stem-final A. -/
def possessiveForms (p : Features) (x w : List Segment) : List (List Segment) :=
  if p.person = ↑Person.third ∧ (∃ y ∈ x.getLast?, y.IsVowel) ∧
      ¬ (x = [A] ∧ (w.rtake 2 = [a, A] ∨ w.rtake 2 = [ä, A])) then
    [[V, n], [n, s, A]]
  else (Possession.endings.realize p).toList

/-- The stem `w` in the number `num` before the case ending `x`. In the plural an -i follows it,
which is -j between two vowels (§5.4), and before the -i a long vowel shortens and another -i is
lost, so that *maa-* 'country' and *hai-* 'shark' give *ma-i-* and *ha-i-*. -/
def beforeEnding (w : List Segment) (num : SgPl) (x : List Segment) : List Segment :=
  match num with
  | .singular => w
  | .plural =>
    let u := if EndsInLongVowel w ∨ w.getLast? = some i then w.dropLast else w
    u ++ [if (∃ y ∈ u.getLast?, y.IsVowel) ∧ ∃ y ∈ x.head?, y.IsVowel then j else i]

/-- The next ending is a possessive ending. -/
def BeforePossessive (es : List (Σ σ, Exponent σ)) : Prop := ∃ e ∈ es.head?, e.1 = .possession

instance (es : List (Σ σ, Exponent σ)) : Decidable (BeforePossessive es) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- The underlying forms of the word `w` followed by the endings `es`, where `num` is the number
the preceding endings mark and `x` the last case ending. The plural -i is added with the case
ending, which is selected by the stem before it. -/
def continuations (w : List Segment) (num : SgPl) (x : List Segment) :
    List (Σ σ, Exponent σ) → List (List Segment)
  | [] => [w]
  | ⟨_, .infinitive i⟩ :: es => continuations (i.base w) num x es
  | ⟨_, .nominativePlural⟩ :: es =>
    continuations (w ++ if BeforePossessive es then [] else [t]) .plural x es
  | ⟨_, .plural⟩ :: es => continuations w .plural x es
  | ⟨_, .case c⟩ :: es =>
    (Declension.endings w num c).flatMap fun x ↦
      continuations (beforeEnding w num x ++ if BeforePossessive es then beforePossessive x else x)
        num x es
  | ⟨_, .possessive p⟩ :: es =>
    (possessiveForms p x w).flatMap fun y ↦ continuations (w ++ y) num x es
  | ⟨_, .clitic k⟩ :: es => continuations (w ++ k.form) num x es

/-- The surface forms of the stem `w` with the endings `es`. -/
def realize (w : List Segment) (es : List (Σ σ, Exponent σ)) : List (List Segment) :=
  (continuations w .singular [] es).map surface

/-- The endings of the number `num` and the case `c`: the case ending, after the plural -i in the
plural, and in the nominative plural the -t that realizes both. -/
def endings : SgPl → Case → List (Σ σ, Exponent σ)
  | .singular, c => [⟨_, .case c⟩]
  | .plural, .nom => [⟨_, .nominativePlural⟩]
  | .plural, c => [⟨_, .plural⟩, ⟨_, .case c⟩]

/-- The forms of a stem in a number and a case, as a realization: the index is the stem and the
contexts are the numbers with the cases. -/
def realization : Morphology.Realization (List Segment) (SgPl × Case) (List Segment) :=
  ⟨fun w (num, c) ↦ (realize w (endings num c)).toFinset⟩

/-- The plural illatives of *pöytä* 'table', *talo* 'house', *maa* 'country' and *vapaa* 'free'. The
long vowel of the last two shortens, and selects -siin in the longer one. -/
theorem realize_plural_ill :
    realize [p, ö, y, t] (endings .plural .ill) = [[p, ö, y, t, i, i, n]] ∧
      realize [t, Finnish.a, l, o] (endings .plural .ill) =
        [[t, Finnish.a, l, o, i, h, i, n]] ∧
      realize [m, Finnish.a, Finnish.a] (endings .plural .ill) = [[m, Finnish.a, i, h, i, n]] ∧
      realize [v, Finnish.a, p, Finnish.a, Finnish.a] (endings .plural .ill) =
        [[v, Finnish.a, p, Finnish.a, i, h, i, n],
          [v, Finnish.a, p, Finnish.a, i, s, i, i, n]] := by
  decide +kernel

/-- The third person is -Vn or -nsA after the inessive, as in *talo-ssa-an* 'in his house', and
-nsA alone after the illative, whose endings end in a consonant, as in *talo-o-nsa* 'into his
house'. -/
theorem continuations_third :
    continuations [t, Finnish.a, l, o] .singular [] [⟨_, .case .ine⟩,
        ⟨_, .possessive (.personNumber .third .singular)⟩] =
        [[t, Finnish.a, l, o, s, s, A, V, n], [t, Finnish.a, l, o, s, s, A, n, s, A]] ∧
      continuations [t, Finnish.a, l, o] .singular [] [⟨_, .case .ill⟩,
        ⟨_, .possessive (.personNumber .third .singular)⟩] =
        [[t, Finnish.a, l, o, V, n, s, A]] := by
  decide

/-- With a possessive ending the genitive is the nominative, as in *ove-mme* 'our door, of our
door'. -/
theorem realize_gen_possessive (w : List Segment) (p : Features) :
    realize w [⟨_, .case .gen⟩, ⟨_, .possessive p⟩] =
      realize w [⟨_, .case .nom⟩, ⟨_, .possessive p⟩] := by
  have hn : ¬ n.IsVowel := by decide
  simp [realize, continuations, Declension.endings, beforeEnding, beforePossessive,
    BeforePossessive, possessiveForms, hn]

end Nominal

/-- The endings of the infinitive `i` in the case `c` are its function ending and the case
ending. -/
def Infinitive.endings (i : Infinitive) (c : Case) : List (Σ σ, Nominal.Exponent σ) :=
  [⟨_, .infinitive i⟩, ⟨_, .case c⟩]

end Finnish
