module

public import Linglib.Phonology.OptimalityTheory.Constraint.ForbiddenFactors
public import Linglib.Phonology.Prosody.Syllabification
public import Linglib.Phonology.Segmental.Defs
public import Mathlib.Data.List.Chain

/-!
# Vowel hiatus

Hiatus is the adjacency of two vowels in separate syllables, which many languages repair where a
vowel-final morph meets a vowel-initial one by elision, glide formation, merger, diphthongization,
or epenthesis. A form has a hiatus at a position when that position and the next both hold vowels.

Where a form records its syllables, two adjacent vowels are either in hiatus, as in [.ku.a.], or a
diphthong, as in [.kua.]. The constraint NOHIATUS counts the first kind and NODIPH the second. A
string without syllables is read with every vowel beginning one, so that all its adjacent vowels
are in hiatus.

## Main definitions

* `Phonology.Hiatus.Free`: no two adjacent segments of a form are both vowels.
* `Phonology.Hiatus.At`: a form has a hiatus at a position.
* `Phonology.Hiatus.noHiatus`, `Phonology.Hiatus.noDiph`: the constraints against hiatus and
  against diphthongs, on syllabified forms.
* `Phonology.Hiatus.count`: NOHIATUS on a string in which every vowel begins a syllable.

## Main results

* `Phonology.Hiatus.not_free_iff_exists_at`: a form is not free of hiatus exactly when it has a
  hiatus at some position.
* `Phonology.Hiatus.free_iff_count_eq_zero`: a form is free of hiatus exactly when it satisfies
  NOHIATUS with every vowel beginning a syllable.

## Implementation notes

`Hiatus.Free`, `Hiatus.count`, and `Hiatus.At` are for strings without syllable boundaries, so they
also take a diphthong for a hiatus.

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

/-- `count fm` is the violations of NOHIATUS by a string in which every vowel begins a syllable, the
number of its adjacent vowel pairs. -/
def count : Constraint (List Segment) :=
  noHiatus.comap (List.map fun x ↦ ⟨x, x.IsVowel⟩)

theorem free_iff_count_eq_zero (fm : List Segment) : Free fm ↔ count fm = 0 := by
  rw [count, Constraint.comap_apply, noHiatus, Constraint.ofForbiddenPairs_map,
    Constraint.ofForbiddenPairs_eq_zero_iff]
  simp [Free]

end Phonology.Hiatus
