module

public import Linglib.Languages.Finnish.Case
public import Linglib.Languages.Finnish.Phonology
public import Linglib.Syntax.Number.Basic

/-!
# Finnish case endings

The endings of the Finnish cases in the singular and the plural, in Karlsson's archiphonemic
spelling: the suffix vowel `A` alternates by palatal harmony and the copy vowel `V` repeats the
nearest vowel before it. Most cases have one ending, as the inessive has -ssA in *auto-ssa* 'in a
car' and *pullo-i-ssa* 'in bottles'. The partitive, the genitive plural and the illative have
several, and the end of the stem selects among them.

In the singular the partitive is -A after a short vowel, as in *maito-a* 'milk', and -tA after a
consonant, a long vowel or a diphthong, as in *vet-tä* 'water' and *maa-ta* 'country'. The
illative is -Vn after a short vowel, as in *auto-on* 'into a car'. It is -hVn after a stem of one
syllable or a diphthong, as in *maa-han* 'into the country', and -seen after another long vowel,
as in *Porvoo-seen* 'to Porvoo'.

In the plural the endings follow the -i, and the stem before it selects them. The partitive is -A
after a consonant or one vowel, as in *laps-i-a* 'children' and *talo-j-a* 'houses', and -tA after
several vowels or a stem of one syllable, as in *ma-i-ta* 'countries'. The genitive goes with it,
-en where the partitive is -A and -den or -tten where it is -tA. The illative is -Vn after a
consonant, as in *pöyt-i-in* 'onto tables', and otherwise -hVn, as in *talo-i-hin* 'into houses',
beside -siin where the singular has -seen.

The same endings follow the infinitives (`Finnish.Infinitive`).

## Main definitions

* `Finnish.Declension.TakesA`, `Finnish.Declension.TakesTA`: the stems with the partitive -A and
  those with the partitive -tA, in each number.
* `Finnish.Declension.endings`: the endings of a stem in a number and a case.

## Main results

* `Finnish.Declension.takesA_or_takesTA`: every stem takes one of the two.
* `Finnish.Declension.mem_endings_part_A`, `Finnish.Declension.mem_endings_part_tA`: in the plural
  the partitive and the genitive choose together.
* `Finnish.Declension.mem_endings_ill_siin`: the plural illative -siin goes with the singular
  -seen.
* `Finnish.Declension.injective_endings`: the endings of the two numbers separate the cases, though
  those of the singular do not.

## Implementation notes

A stem is given in the grade and with the final vowel that its ending selects, as *käte-* in
*käte-en* 'into the hand' and *kirjo-* in *kirjo-j-a* 'books', but with the length it has in the
singular, as *renkaa-* in *renka-i-ta* 'rings' (`Finnish.Nominal.beforeEnding`).

Where the stem does not settle the choice, every ending it may take is listed:

* two vowels in hiatus take either partitive, as *tärkeä-ä* and *tärkeä-tä* 'important', though
  most words have one, as *lapio-ta* 'shovel' does;
* a final -e takes -A in *toime-a* 'function' and -ttA in *perhe-ttä* 'family';
* before the plural -i a final -e takes the endings of a short vowel in *lase-j-a* 'glasses', from
  *lasi*, and those of a long one in *tärke-i-tä*, from *tärkeä*;
* in the plural a stem of three or more syllables in one vowel often has both, as *numero-j-a* and
  *numero-i-ta* 'numbers'.

The loanwords that take -hVn after a long vowel, as *menyy-hyn* 'into the menu', are not
represented. The conditions are those of the *Iso suomen kielioppi* (§§87, 89, 90 and 93).

## References

* [karlsson-2017]
* [hakulinen-etal-2004]
-/

@[expose] public section

namespace Finnish.Declension

open Phonology
open Number (SgPl)

/-- The stem `w` takes the partitive -A. In the singular it has more than one syllable and ends in
a short vowel, which may be in hiatus with another. In the plural it ends in a consonant, or has
more than one syllable and ends in one vowel. -/
def TakesA : SgPl → List Segment → Prop
  | .singular, w =>
    1 < syllables w ∧ 1 ≤ finalVowels w ∧ ¬ EndsInLongVowel w ∧ ¬ EndsInDiphthong w
  | .plural, w => finalVowels w = 0 ∨ 1 < syllables w ∧ finalVowels w = 1

/-- The stem `w` takes the partitive -tA. In the singular it has one syllable, as in *tä-tä* 'this',
or ends in a consonant or in several vowels. In the plural it ends in several vowels, or in one if
it has one syllable or more than two or the vowel is -e. -/
def TakesTA : SgPl → List Segment → Prop
  | .singular, w => syllables w ≤ 1 ∨ finalVowels w ≠ 1
  | .plural, w => 2 ≤ finalVowels w ∨
      finalVowels w = 1 ∧ (syllables w ≤ 1 ∨ 3 ≤ syllables w ∨ w.getLast? = some e)

instance : ∀ num, DecidablePred (TakesA num)
  | .singular => fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
  | .plural => fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

instance : ∀ num, DecidablePred (TakesTA num)
  | .singular => fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))
  | .plural => fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The endings of the stem `w` in a number and a case. The nominative plural -t and the plural -i
are number endings, and the endings of the other plural cases follow the -i. -/
def endings (w : List Segment) : SgPl → Case → List (List Segment)
  | _, .nom => [[]]
  | .singular, .gen => [[n]]
  | .plural, .gen =>
    (if TakesA .plural w then [[e, n]] else []) ++
      if TakesTA .plural w then [[d, e, n], [t, t, e, n]] else []
  | .singular, .acc => [[t]]
  | .plural, .acc => [[d, ä, t]]
  | .singular, .part =>
    (if TakesA .singular w then [A] :: if w.getLast? = some e then [[t, t, A]] else [] else []) ++
      if TakesTA .singular w then [[t, A]] else []
  | .plural, .part =>
    (if TakesA .plural w then [[A]] else []) ++ if TakesTA .plural w then [[t, A]] else []
  | _, .ine => [[s, s, A]]
  | _, .ela => [[s, t, A]]
  | .singular, .ill =>
    if syllables w ≤ 1 ∨ EndsInDiphthong w then [[h, V, n]]
    else if EndsInLongVowel w then [[s, e, e, n]]
    else [[V, n]]
  | .plural, .ill =>
    if finalVowels w = 0 then [[V, n]]
    else if 1 < syllables w ∧
        (EndsInLongVowel w ∨ finalVowels w = 1 ∧ w.getLast? = some e) then
      [[h, V, n], [s, i, i, n]]
    else [[h, V, n]]
  | _, .ade => [[l, l, A]]
  | _, .abl => [[l, t, A]]
  | _, .all => [[l, l, e]]
  | _, .ess => [[n, A]]
  | _, .transl => [[k, s, i]]
  | _, .com => [[i, n, e]]
  | _, .abess => [[t, t, A]]
  | _, .instr => [[n]]

variable (w : List Segment)

/-- Every stem takes -A or -tA. -/
theorem takesA_or_takesTA : ∀ num, TakesA num w ∨ TakesTA num w
  | .singular => by
    by_contra! h
    have h₂ := h.2
    simp only [TakesTA, not_or, not_not] at h₂
    exact h.1 ⟨by omega, by omega, fun h' ↦ by have := h'.two_le_finalVowels; omega,
      fun h' ↦ by have := h'.two_le_finalVowels; omega⟩
  | .plural => by
    unfold TakesA TakesTA
    omega

/-- In the plural the partitive is -A where the genitive is -en. -/
theorem mem_endings_part_A : [A] ∈ endings w .plural .part ↔ [e, n] ∈ endings w .plural .gen := by
  have h₁ : [A] ≠ [t, A] := by decide
  have h₂ : [e, n] ≠ [d, e, n] := by decide
  have h₃ : [e, n] ≠ [t, t, e, n] := by decide
  simp only [endings, List.mem_append]
  split_ifs <;> simp_all

/-- In the plural the partitive is -tA where the genitive is -den. -/
theorem mem_endings_part_tA :
    [t, A] ∈ endings w .plural .part ↔ [d, e, n] ∈ endings w .plural .gen := by
  have h₁ : [t, A] ≠ [A] := by decide
  have h₂ : [d, e, n] ≠ [e, n] := by decide
  simp only [endings, List.mem_append]
  split_ifs <;> simp_all

/-- Unless the stem ends in -e, its plural illative may be -siin exactly when the singular is
-seen. -/
theorem mem_endings_ill_siin (hw : w.getLast? ≠ some e) :
    [s, i, i, n] ∈ endings w .plural .ill ↔ [s, e, e, n] ∈ endings w .singular .ill := by
  have h₁ : [s, i, i, n] ≠ [V, n] := by decide
  have h₂ : [s, i, i, n] ≠ [h, V, n] := by decide
  have h₃ : [s, e, e, n] ≠ [h, V, n] := by decide
  have h₄ : [s, e, e, n] ≠ [V, n] := by decide
  by_cases hl : EndsInLongVowel w
  · have := hl.two_le_finalVowels
    have := hl.not_endsInDiphthong
    simp only [endings]
    split_ifs <;> simp_all
    omega
  · simp only [endings]
    split_ifs <;> simp_all

/-- In the singular the genitive and the instructive have the same ending after every stem. -/
theorem not_injective_endings_singular :
    ¬ Function.Injective fun (c : Case) w ↦ endings w .singular c := fun h ↦
  absurd (h (a₁ := .gen) (a₂ := .instr) rfl) (by decide)

/-- The endings of the two numbers separate the cases, the plural parting the genitive and the
instructive. -/
theorem injective_endings :
    Function.Injective fun (c : Case) w ↦ (endings w .singular c, endings w .plural c) :=
  .of_comp (f := fun g ↦ g [t, a, l, o]) (by decide +kernel)

end Finnish.Declension
