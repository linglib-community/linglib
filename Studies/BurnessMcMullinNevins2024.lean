/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Harmony.Feature
public import Linglib.Phonology.SearchCopy.Local
public import Linglib.Languages.Finnish.Phonology
public import Linglib.Languages.Turkish.Phonology
public import Linglib.Morphology.Morph.Basic
public import Linglib.Data.Examples.BurnessMcMullinNevins2024
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Languages

/-!
# Burness, McMullin, and Nevins (2024): Revisiting locality in vowel harmony

Two frameworks state vowel harmony from the side of the vowel that alternates. In search and copy a
vowel without a value searches for the closest visible segment that bears one and copies it. An
input tier-based strictly local function reads a word once, remembers the last input segment that
belongs to a tier, and chooses the output of each segment by what it remembers.

The harmonies of Turkish and Finnish have both descriptions. Their alternating vowels have no
underlying value, so what a vowel copies from the previous output is what it would read off the
previous fully specified input. The output is harmonic whenever the stem is, and a disharmonic stem
stays as it is and gives its suffixes the value of its last vowel.

In Karajá a [+ATR] vowel makes the [−ATR] vowels before it [+ATR]. The high vowels /ɪ ɨ ʊ/ are icy
targets: they undergo the harmony and stop it, while underlying /i u/ trigger it. The function that
remembers input segments derives this with a tier that holds the high vowels and leaves out the mid
vowels /ɛ ɔ/. No search-and-copy rule derives it, since a search meets the raised high vowel in its
output form, which is that of an underlying [+ATR] vowel.

## Implementation notes

The impossibility result is about the rules of type `SearchCopy`: one feature, one direction, one
pass, and any choice of visible segments, targets, sources, relation, default, and write, where a
search reads the output form of the closest visible segment. It does not cover rules whose searches
are ordered otherwise than by the pass, or that read underlying forms. The chapter considers an
ordering of the searches and a disjunctive search, and sets both aside on other grounds.

Karajá words are taken as strings of vowels, since every consonant is off the tier. The vowels have
the values of the chapter's two charts for [high], [low], [ATR], [back], [round], and [nasal]. The
vowel of the suffix -dĩ is printed without nasality in surface forms, so underlying and surface
forms are compared on the other features. The vowel /õ/ is on the tier, being [+ATR], and triggers
nothing, as the chapter says of the opaque vowels.

Turkish and Finnish words run through the harmonies of the language files. The Turkish backness
tier has the vowels and the palatal lateral, the one consonant with a value for [back] there, and
the underlying form of an alternating suffix has the archiphonemes in place of its vowels.

## TODO

* The defective intervention of Yakut rounding harmony and the persistent search of Uyghur.

## References

* [burness-mcmullin-nevins-2024]
* [andersson-dolatian-hao-2020]
* [nevins-2010]
* [clements-sezer-1982]
-/

@[expose] public section

namespace BurnessMcMullinNevins2024

open Phonology Phonology.Harmony

/-- The morphs of a row's form. -/
def morphs (d : Datum) : List (List Char) := (Morphology.Morph.wordsOf d.primaryText).flatten

/-! ### Turkish -/

namespace Turkish

open _root_.Turkish.Phonology

/-- The segments that the chapter's transcription of a morph writes. -/
def segments : List Char → List Segment
  | 't' :: 'ʃ' :: cs => ç :: segments cs
  | 'l' :: 'ʲ' :: cs => l' :: segments cs
  | 'ɯ' :: cs => ı :: segments cs
  | 'y' :: cs => ü :: segments cs
  | 'j' :: cs => y :: segments cs
  | c :: cs => (ofChar c).toList ++ segments cs
  | [] => []

/-- The underlying form of a suffix. The nominalizer -gen is invariant, and the other suffixes have
the archiphonemes for their vowels. -/
def suffix : List Char → List Segment
  | ['g', 'e', 'n'] => [g, e, n]
  | cs => cs.flatMap fun c ↦
      if c ∈ ['a', 'e'] then [A] else if c ∈ ['i', 'ɯ', 'u', 'y'] then [I] else segments [c]

/-- The underlying form of a row, its stem followed by its suffixes. -/
def ur (d : Datum) : List Segment :=
  ((morphs d).head?.elim [] segments) ++ (morphs d).tail.flatMap suffix

/-- The surface form of a row. -/
def sr (d : Datum) : List Segment := (morphs d).flatMap segments

-- (1), (3), (4), (7), (8)
theorem rows : ∀ x : Examples.Example, x.datum.language = Glottocode.turkish →
    (harmonize (ur x.datum) = sr x.datum ↔ x.datum.judgment = .acceptable) := by
  decide +kernel

/-- Turkish fronting harmony is input strictly 2-local on the tier of the segments with a value for
[back]. -/
theorem fronting_eq_applyOnTier :
    fronting.searchCopy.apply = fronting.searchCopy.toISLRule.applyOnTier fun s ↦
      fronting.searchCopy.tier s ∧ ¬ fronting.searchCopy.IsTarget s := by
  rw [SearchCopy.toISLRule_applyOnTier_not_isTarget fronting.searchCopy rfl
    (fun _ _ _ ↦ Iff.rfl) (fun _ h _ ↦ h.1.2)
    fun v s h _ ↦ ⟨fronting.value_write v s h.1, not_false⟩]
  exact SearchCopy.apply_eq_scan _ rfl

-- A harmonic stem whose vowels all have a value for [back] surfaces harmonic with any suffixes
-- whose segments have none
theorem harmonic_fronting (u v : List Segment) (hu : fronting.pattern.Harmonic u)
    (hub : ∀ s ∈ u, s .syllabic = true → s .back ≠ none) (hv : ∀ s ∈ v, s .back = none) :
    fronting.pattern.Harmonic (fronting.searchCopy.apply (u ++ v)) := by
  have hon : ∀ s, fronting.pattern.OnTier s ↔ (s .back = none → s .syllabic = some true) :=
    fun s ↦ by simp [fronting, System.mk', System.ofFeature]
  refine System.harmonic_apply_append rfl u v hu (fun s hs h ↦ hub s hs h.1 h.2)
    (fun s hs ho _ ↦ ?_) (fun s hs ho ↦ ⟨⟨(hon s).1 ho (hv s hs), hv s hs⟩, hv s hs, fun b ↦ ?_⟩)
    fun s _ h ↦ (hon s).2 fun _ ↦ h.1
  · exact Option.isSome_iff_ne_none.2 fun h ↦ hub s hs ((hon s).1 ho h) h
  · exact (hon _).2 fun h ↦ by simp [fronting, System.mk', System.ofFeature] at h

-- (3e): a disharmonic stem stays disharmonic
theorem not_harmonic_takvim :
    ¬ fronting.pattern.Harmonic (fronting.searchCopy.apply (ur Examples.ex_3e)) := by
  decide +kernel

end Turkish

/-! ### Finnish -/

namespace Finnish

open _root_.Finnish

/-- The segments that the chapter's transcription writes. -/
def segments (cs : List Char) : List Segment :=
  cs.filterMap fun c ↦ if c = 'æ' then some ä else if c = 'ø' then some ö else ofChar c

/-- The underlying form of a row, its stem followed by the essive -nA. -/
def ur (d : Datum) : List Segment := segments ((morphs d).headD []) ++ [n, A]

-- (10)
theorem rows : ∀ x : Examples.Example, x.datum.language = Glottocode.finnish →
    palatalHarmony.searchCopy.apply (ur x.datum) = segments x.datum.primaryText.toList := by
  decide +kernel

/-- Finnish palatal harmony is input strictly 2-local on the tier of the vowels that contrast for
[back], the neutral vowels being left out with the consonants. -/
theorem palatalHarmony_eq_applyOnTier :
    palatalHarmony.searchCopy.apply = palatalHarmony.searchCopy.toISLRule.applyOnTier fun s ↦
      palatalHarmony.searchCopy.tier s ∧ ¬ palatalHarmony.searchCopy.IsTarget s := by
  rw [SearchCopy.toISLRule_applyOnTier_not_isTarget palatalHarmony.searchCopy rfl
    (fun _ _ _ ↦ Iff.rfl) (fun _ h _ ↦ h.1.2)
    fun v s h _ ↦ ⟨palatalHarmony.value_write v s h.1, not_false⟩]
  exact SearchCopy.apply_eq_scan _ rfl

-- A harmonic stem whose vowels all have a value for [back] surfaces harmonic with any suffixes
-- whose vowels are the archiphonemes, front by default after a stem of neutral vowels
theorem harmonic_palatalHarmony (u v : List Segment) (hu : palatalHarmony.pattern.Harmonic u)
    (hub : ∀ s ∈ u, s.IsVowel → s .back ≠ none) (hv : ∀ s ∈ v, s.IsVowel → s = A ∨ s = O) :
    palatalHarmony.pattern.Harmonic (palatalHarmony.searchCopy.apply (u ++ v)) := by
  have hon : ∀ s, palatalHarmony.pattern.OnTier s ↔ s.IsVowel ∧ ¬ IsNeutral s :=
    fun s ↦ by simp [palatalHarmony, System.mk', System.ofFeature]
  refine System.harmonic_apply_append rfl u v hu (fun s hs h ↦ hub s hs h.1 h.2)
    (fun s hs ho _ ↦ Option.isSome_iff_ne_none.2 (hub s hs ((hon s).1 ho).1)) (fun s hs ho ↦ ?_)
    fun s hs h ↦ ?_
  · obtain rfl | rfl := hv s hs ((hon s).1 ho).1 <;> decide
  · obtain rfl | rfl := hv s hs h.1 <;> decide

end Finnish

/-! ### Karajá -/

namespace Karaja

/-! #### The vowels -/

/-- The vowel /i/. -/
def i : Segment := [+high, −low, +atr, −back, −round, −nasal]

/-- The vowel /ɨ̘/. -/
def «ɨ̘» : Segment := [+high, −low, +atr, +back, −round, −nasal]

/-- The vowel /u/. -/
def u : Segment := [+high, −low, +atr, +back, +round, −nasal]

/-- The vowel /ɪ/. -/
def «ɪ» : Segment := [+high, −low, −atr, −back, −round, −nasal]

/-- The vowel /ɨ/. -/
def «ɨ» : Segment := [+high, −low, −atr, +back, −round, −nasal]

/-- The vowel /ʊ/. -/
def «ʊ» : Segment := [+high, −low, −atr, +back, +round, −nasal]

/-- The vowel /e/. -/
def e : Segment := [−high, −low, +atr, −back, −round, −nasal]

/-- The vowel /ə/. -/
def «ə» : Segment := [−high, −low, +atr, +back, −round, −nasal]

/-- The vowel /o/. -/
def o : Segment := [−high, −low, +atr, +back, +round, −nasal]

/-- The vowel /ɛ/. -/
def «ɛ» : Segment := [−high, −low, −atr, −back, −round, −nasal]

/-- The vowel /ɔ/. -/
def «ɔ» : Segment := [−high, −low, −atr, +back, +round, −nasal]

/-- The vowel /a/. -/
def a : Segment := [−high, +low, −atr, +back, −round, −nasal]

/-- The vowel /ĩ/. -/
def «ĩ» : Segment := [+high, −low, +atr, −back, −round, +nasal]

/-- The vowel /õ/. -/
def «õ» : Segment := [−high, −low, +atr, +back, +round, +nasal]

/-- The vowel /ə̃/. -/
def «ə̃» : Segment := [−high, −low, −atr, +back, −round, +nasal]

/-- The vowel /ã/. -/
def «ã» : Segment := [−high, +low, −atr, +back, −round, +nasal]

/-- (20), (21): the oral and the nasal vowels, pairwise distinct. -/
def vowels : Finset Segment :=
  ⟨↑[i, «ɨ̘», u, «ɪ», «ɨ», «ʊ», e, «ə», o, «ɛ», «ɔ», a, «ĩ», «õ», «ə̃», «ã»], by decide⟩

/-! #### The harmony -/

/-- The opaque vowels /a ã ə̃ õ/ neither undergo nor trigger the harmony. -/
def IsOpaque (s : Segment) : Prop := s = a ∨ s = «ã» ∨ s = «ə̃» ∨ s = «õ»

/-- The triggers are the other [+ATR] vowels. -/
def IsTrigger (s : Segment) : Prop := s .atr = true ∧ ¬ IsOpaque s

/-- The undergoers are the other [−ATR] vowels. -/
def IsUndergoer (s : Segment) : Prop := s .atr = false ∧ ¬ IsOpaque s

/-- The tier has every vowel but /ɛ/ and /ɔ/. -/
def OnTier (s : Segment) : Prop := s ≠ «ɛ» ∧ s ≠ «ɔ»

instance : DecidablePred IsOpaque := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))
instance : DecidablePred IsTrigger := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred IsUndergoer := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
instance : DecidablePred OnTier := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- An undergoer becomes [+ATR] when the input segment remembered is a trigger. -/
def rule : Subregular.ISLRule 2 Segment Segment where
  windowOutput w s :=
    [if IsUndergoer s ∧ ∃ t ∈ w.getLast?, IsTrigger t then s.setFeature .atr true else s]

/-- Karajá harmony is the rule run on the tier from the right end of the word. -/
def harmony : List Segment → List Segment := List.revConj (rule.applyOnTier OnTier)

/-! #### The examples -/

/-- The vowels of a root's underlying form. -/
def rootVowels : Examples.Root → List Segment
  | .deer => [«ɔ», «ɛ»]
  | .filhote => [«ɛ», «ɔ»]
  | .monkey => [«ɔ», «ɪ»]
  | .turtle => [«ɔ», «ʊ»]
  | .caja => [«ɔ», «ʊ», «ɔ»]

/-- The vowel that a letter of a surface form writes, if it writes one. -/
def ofChar : Char → Option Segment
  | 'i' => some i | 'u' => some u | 'e' => some e | 'o' => some o | 'ɔ' => some «ɔ» | _ => none

/-- The vowels of a form, without their values for [nasal]. -/
def oral (w : List Segment) : List Segment := w.map (Segment.restrict {.nasal}ᶜ)

-- (19), (23): each root before the suffix -dĩ
theorem rows : ∀ x : Examples.Example, ∀ r ∈ x.root,
    (oral (harmony (rootVowels r ++ [«ĩ»])) = oral (x.datum.primaryText.toList.filterMap ofChar) ↔
      x.datum.judgment = .acceptable) := by
  decide +kernel

/-! #### Icy targets -/

/-- Icy targets are beyond search and copy. Let `m` surface as `m'` before each of `t` and `h'`,
and unchanged alone. If a search-and-copy rule turns `h` into `h'` before `t`, then `m` does not
surface unchanged before the two of them. -/
theorem apply_ne_of_icy {α : Type*} (r : SearchCopy α) {m m' h h' t : α} (hne : m ≠ m')
    (hm : r.apply [m] = [m]) (ht : r.apply [m, t] = [m', t]) (hh : r.apply [m, h'] = [m', h']) :
    r.apply [m, h, t] ≠ [m, h', t] := fun hi ↦ by
  rcases hd : r.direction with _ | _ <;>
    simp only [SearchCopy.apply, hd, Edge.orient, SearchCopy.scan_eq_runFrom, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, Mealy.runFrom_cons, Mealy.runFrom_nil,
      SearchCopy.toMealy_output, SearchCopy.toMealy_step, List.cons.injEq, and_true] at hm ht hh hi
  · exact hne (hm.symm.trans ht.1)
  · obtain ⟨hi₁, hi₂, -⟩ := hi
    rw [hi₂] at hi₁
    by_cases hth : r.tier h
    · rw [ite_eq_left hth] at hi₁
      rw [hh.2] at hh
      by_cases hth' : r.tier h'
      · rw [ite_eq_left hth'] at hh
        exact hne (hi₁.symm.trans hh.1)
      · rw [ite_eq_right hth'] at hh
        exact hne (hm.symm.trans hh.1)
    · rw [ite_eq_right hth] at hi₁
      exact hne (hi₁.symm.trans ht.1)

/-- No search-and-copy rule computes Karajá harmony on the words over its vowels, whatever its
visible segments, targets, sources, relation, default, write, and direction. -/
theorem not_exists_searchCopy :
    ¬ ∃ r : SearchCopy Segment, ∀ w : List Segment, (∀ s ∈ w, s ∈ vowels) →
      r.apply w = harmony w := fun ⟨r, hr⟩ ↦ by
  refine apply_ne_of_icy r (m := «ɔ») (m' := o) (h := «ʊ») (h' := u) (t := «ĩ») (by decide)
    ?_ ?_ ?_ ?_ <;> rw [hr _ (by decide)] <;> decide +kernel

end Karaja

end BurnessMcMullinNevins2024
