module

public import Linglib.Phonology.OptimalityTheory.Constraint.ForbiddenFactors
public import Linglib.Phonology.Prosody.Syllabification
public import Linglib.Phonology.Segmental.Defs
public import Mathlib.Data.List.Chain

/-!
# Vowel hiatus

Hiatus is the adjacency of two vowels in separate syllables, which many languages repair where a
vowel-final morph meets a vowel-initial one by elision, glide formation, merger, diphthongization
or epenthesis. A form has a hiatus at a position when that position and the next both hold vowels.

Where a form records its syllables, two adjacent vowels are either in hiatus, as in [.ku.a.], or a
diphthong, as in [.kua.]. The constraint NOHIATUS counts the first kind and NODIPH the second. The
second vowel of a hiatus begins a syllable that has no onset, so a hiatus also violates ONSET, as
does a vowel at the start of a word, which NOHIATUS allows.

## Main definitions

* `Phonology.Hiatus.Free`: no two adjacent segments of a form are both vowels.
* `Phonology.Hiatus.count`: the number of adjacent vowel pairs of a form.
* `Phonology.Hiatus.At`: a form has a hiatus at a position.
* `Phonology.Hiatus.noHiatus`, `Phonology.Hiatus.noDiph`: the constraints against hiatus and
  against diphthongs, on syllabified forms.

## Main results

* `Phonology.Hiatus.not_free_iff_exists_at`: a form is not free of hiatus exactly when it has a
  hiatus at some position.
* `Phonology.Hiatus.noHiatus_add_noDiph`: the adjacent vowel pairs of a form are its violations of
  NOHIATUS and of NODIPH.
* `Phonology.Hiatus.noHiatus_le_onset`: ONSET is violated at least as often as NOHIATUS.

## Implementation notes

`Hiatus.Free`, `Hiatus.count` and `Hiatus.At` read a string of segments without syllable
boundaries, so they also take a diphthong for a hiatus.

## References

* [casali-1997]
* [casali-2011]
-/

@[expose] public section

namespace Phonology.Hiatus

open OptimalityTheory Prosody

/-- A form is free of hiatus when no two adjacent segments are both vowels. -/
abbrev Free (fm : List Segment) : Prop :=
  fm.IsChain fun a b ↦ ¬(a.IsVowel ∧ b.IsVowel)

/-- `count fm` is the number of adjacent vowel pairs in the form, the violations of the markedness
constraint against hiatus. Since a string has no syllable boundaries, it counts diphthongs too. -/
abbrev count : Constraint (List Segment) :=
  Constraint.ofForbiddenPairs fun a b ↦ a.IsVowel ∧ b.IsVowel

/-- The categorical ban and the violation count agree. -/
theorem free_iff_count_eq_zero (fm : List Segment) : Free fm ↔ count fm = 0 :=
  Constraint.ofForbiddenPairs_eq_zero_iff.symm

/-! ### Hiatus at a position -/

/-- `At fm k` holds when the form `fm` has a hiatus at position `k`: the segments at `k` and at
`k + 1` are both vowels. -/
def At (fm : List Segment) (k : ℕ) : Prop :=
  ∃ a ∈ fm[k]?, ∃ b ∈ fm[k + 1]?, a.IsVowel ∧ b.IsVowel

instance (fm : List Segment) (k : ℕ) : Decidable (At fm k) :=
  inferInstanceAs (Decidable (∃ a ∈ fm[k]?, ∃ b ∈ fm[k + 1]?, a.IsVowel ∧ b.IsVowel))

variable {fm l r : List Segment} {a b : Segment} {k : ℕ}

@[simp] theorem at_append_cons_cons :
    At (l ++ a :: b :: r) l.length ↔ a.IsVowel ∧ b.IsVowel := by
  simp [At]

/-- A form has a hiatus at `k` exactly when it is `l ++ a :: b :: r` with `l` of length `k` and
`a` and `b` vowels. -/
theorem at_iff_exists_append :
    At fm k ↔ ∃ l a b r, fm = l ++ a :: b :: r ∧ l.length = k ∧ a.IsVowel ∧ b.IsVowel := by
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    refine ⟨fm.take k, a, fm[k + 1], fm.drop (k + 2), ?_, by simp; omega, hab⟩
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 ha
    rw [← List.drop_eq_getElem_cons hk, ← List.drop_eq_getElem_cons hk', List.take_append_drop]
  · rintro ⟨l, a, b, r, rfl, rfl, hab⟩
    exact at_append_cons_cons.2 hab

theorem At.lt_length (h : At fm k) : k + 1 < fm.length := by
  obtain ⟨_, _, b, hb, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hb).1

/-- A form is not free of hiatus exactly when it has a hiatus at some position. -/
theorem not_free_iff_exists_at : ¬ Free fm ↔ ∃ k, At fm k := by
  rw [Free, List.isChain_iff_forall_rel_of_append_cons_cons]
  constructor
  · intro h
    push Not at h
    obtain ⟨a, b, l₁, l₂, rfl, ha, hb⟩ := h
    exact ⟨l₁.length, at_append_cons_cons.2 ⟨ha, hb⟩⟩
  · rintro ⟨k, hk⟩ h
    obtain ⟨l, a, b, r, rfl, -, hab⟩ := at_iff_exists_append.1 hk
    exact h rfl hab

/-! ### Syllabified forms -/

/-- NOHIATUS counts the adjacent vowels that a syllable boundary separates. -/
def noHiatus : Constraint (List SyllabifiedSegment) :=
  Constraint.ofForbiddenPairs fun x y ↦
    x.segment.IsVowel ∧ y.segment.IsVowel ∧ y.isInitial = true

/-- NODIPH counts the adjacent vowels of one syllable. -/
def noDiph : Constraint (List SyllabifiedSegment) :=
  Constraint.ofForbiddenPairs fun x y ↦
    x.segment.IsVowel ∧ y.segment.IsVowel ∧ y.isInitial = false

/-- Each pair of adjacent vowels violates one of NOHIATUS and NODIPH. -/
theorem noHiatus_add_noDiph (w : List SyllabifiedSegment) :
    noHiatus w + noDiph w = count (w.map (·.segment)) := by
  induction w using List.twoStepInduction with
  | nil | singleton => simp [noHiatus, noDiph]
  | cons_cons x y w _ ih =>
    simp only [noHiatus, noDiph, count, List.map_cons, Constraint.ofForbiddenPairs_cons_cons]
      at ih ⊢
    rw [← ih]
    by_cases hx : x.segment.IsVowel <;> by_cases hy : y.segment.IsVowel <;>
      cases y.isInitial <;> simp [hx, hy] <;> omega

/-- The second vowel of a hiatus begins a syllable without an onset, so ONSET is violated at least
as often as NOHIATUS. -/
theorem noHiatus_le_onset (w : List SyllabifiedSegment) : noHiatus w ≤ onset w := by
  suffices h : ∀ x, noHiatus (x :: w) ≤ onset w from
    (h ⟨⊥, true⟩).trans' (by cases w <;> simp [noHiatus])
  induction w with
  | nil => simp [noHiatus]
  | cons y w ih =>
    intro x
    have := ih y
    simp only [noHiatus, Constraint.ofForbiddenPairs_cons_cons, onset_cons] at this ⊢
    have : (x.segment.IsVowel ∧ y.segment.IsVowel ∧ y.isInitial = true) →
        y.isInitial = true ∧ y.segment.IsSyllabic := fun h ↦ ⟨h.2.2, h.2.1.1⟩
    split_ifs <;> first | omega | tauto

end Phonology.Hiatus
