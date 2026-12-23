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

In the plural the endings follow the -i, and the stem before it selects them. After a consonant
the partitive is -A, the genitive -en and the illative -Vn, as in *ves-i-ä*, *ves-i-en* and
*ves-i-in* from *vesi* 'water'. After a stem of one syllable or two vowels they are -tA, -den or
-tten, and -hVn, as in *ma-i-ta*, *ma-i-den* and *ma-i-hin* from *maa*.

The same endings follow the infinitives (`Finnish.Infinitive`).

## Main definitions

* `Finnish.Declension.TakesA`, `Finnish.Declension.TakesTA`: the stems with the partitive -A and
  those with the partitive -tA, in each number.
* `Finnish.Declension.endings`: the endings of a stem in a number and a case.

## Main results

* `Finnish.Declension.takesA_or_takesTA`: every stem takes one of the two.
* `Finnish.Declension.mem_endings_part_A`, `Finnish.Declension.mem_endings_part_tA`: in the plural
  the partitive and the genitive choose together.
* `Finnish.Declension.injective_endings`: the endings of the two numbers separate the cases, though
  those of the singular do not.

## Implementation notes

A stem is given as it stands before its ending, as *käte-* in *käte-en* 'into the hand' and
*kirjo-* in *kirjo-j-a* 'books'. Where that does not settle the choice, every ending is listed:

* two vowels in hiatus take the partitive -A in *asia-a* 'thing' and -tA in *neliö-tä* 'square';
* a final -e takes -A in *tamme-a* 'oak' and -ttA in *perhe-ttä* 'family';
* in the plural a longer stem in one vowel takes -A, -en and -hVn in *talo-j-a*, *talo-j-en* and
  *talo-i-hin* 'houses', and -tA, -den and -siin in *vene-i-tä*, *vene-i-den* and *vene-i-siin*
  'boats', whose stem in the singular is *venee-*.

Some loanwords take -hVn after a long vowel, which is not represented.

## References

* [karlsson-2017]
* [makinen-2008]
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

/-- The stem `w` takes the partitive -tA. In the singular it has one syllable, or ends in a
consonant or in several vowels. In the plural it ends in a vowel. -/
def TakesTA : SgPl → List Segment → Prop
  | .singular, w => syllables w ≤ 1 ∨ finalVowels w ≠ 1
  | .plural, w => finalVowels w ≠ 0

instance : ∀ num, DecidablePred (TakesA num)
  | .singular => fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
  | .plural => fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

instance : ∀ num, DecidablePred (TakesTA num)
  | .singular => fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))
  | .plural => fun _ ↦ inferInstanceAs (Decidable (_ ≠ _))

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
    else if TakesA .plural w then [[h, V, n], [s, i, i, n]]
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
