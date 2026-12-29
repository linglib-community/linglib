/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Reference.Gender
public import Linglib.Syntax.Agreement.ResolutionRule
public import Mathlib.Data.Finset.Insert

/-!
# Gender resolution

A coordination of nouns of different genders agrees in a gender of its own, which a language's
resolution rules give. For nouns denoting people the rules follow from the way the language assigns
gender to such nouns. A language has a gender for nouns denoting males, one for nouns denoting
females, and one for nouns denoting people of both, the mixed gender, which is the masculine in
French, *les Américains* 'the Americans', and the neuter in Icelandic, *hjón* 'man and wife'. The
referents of a coordination are those of its conjuncts together, so a coordination is of the gender
that a noun denoting them all would have.

The rules are then the same in every language but for the mixed gender: conjuncts all of the gender
for males take that gender, conjuncts all of the gender for females take that one, and any others
take the mixed gender. The rules read the genders of the conjuncts and not their meanings, and so
apply to nouns that do not denote people too.

Not every assignment allows such rules. In a language with one gender for nouns denoting males and
nouns denoting females and another for mixed groups, the genders of two conjuncts do not determine
the gender of their referents together.

## Main definitions

* `Gender.ofReferents`: the gender of a noun by the genders of its referents.
* `Gender.resolutionRules`: the resolution rules of a language with a given mixed gender.

## Main results

* `Gender.resolve_resolutionRules`: a coordination of nouns denoting people resolves to the gender
  of its referents together.
* `Gender.exists_resolution_iff`: the assignments for which the genders of the conjuncts determine
  the gender of their referents together.

## References

* [corbett-1991]
-/

@[expose] public section

namespace Gender

open Agreement Agreement.ResolutionRule

variable {N G : Type*} (r : ReferentGender → G) (mixed : G)

/-- The gender of a noun whose referents have the genders `s`, in a language with the gender `r g`
for nouns denoting people of gender `g` alone and the gender `mixed` for those denoting people of
both. -/
def ofReferents (s : Finset ReferentGender) : Option G :=
  if .male ∈ s then if .female ∈ s then some mixed else some (r .male)
  else if .female ∈ s then some (r .female) else none

/-- Conjuncts all of the gender for males or all of the gender for females keep it, and any others
take the mixed gender. -/
def resolutionRules [DecidableEq G] : List (ResolutionRule G G) :=
  [.all (· = r .male) (r .male), .all (· = r .female) (r .female), otherwise mixed]

variable {r mixed}

theorem resolve_resolutionRules_eq_ite [DecidableEq G] (gs : List G) :
    resolve (resolutionRules r mixed) gs =
      if ∀ g ∈ gs, g = r .male then some (r .male)
      else if ∀ g ∈ gs, g = r .female then some (r .female) else some mixed := by
  simp [resolutionRules, resolve_cons]

private theorem mem_foldr_union {l : List (Finset ReferentGender)} {g : ReferentGender} :
    g ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, g ∈ s := by
  induction l <;> simp_all

/-- A coordination of nouns that each have the gender of their referents resolves to the gender of
their referents together. -/
theorem resolve_resolutionRules [DecidableEq G] (h : r .male = r .female → mixed = r .male)
    {cs : List N} (hcs : cs ≠ []) {den : N → Finset ReferentGender} {gender : N → G}
    (hc : ∀ c ∈ cs, ofReferents r mixed (den c) = some (gender c)) :
    resolve (resolutionRules r mixed) (cs.map gender) =
      ofReferents r mixed ((cs.map den).foldr (· ∪ ·) ∅) := by
  obtain ⟨c₀, h₀⟩ := List.exists_mem_of_ne_nil cs hcs
  have key : ∀ c ∈ cs, (.male ∈ den c ∧ .female ∈ den c ∧ gender c = mixed) ∨
      (.male ∈ den c ∧ .female ∉ den c ∧ gender c = r .male) ∨
      (.male ∉ den c ∧ .female ∈ den c ∧ gender c = r .female) := fun c hc' ↦ by
    have := hc c hc'
    unfold ofReferents at this
    grind
  have hU (g) : g ∈ (cs.map den).foldr (· ∪ ·) ∅ ↔ ∃ c ∈ cs, g ∈ den c := by
    simp [mem_foldr_union]
  simp only [resolve_resolutionRules_eq_ite, List.forall_mem_map, ofReferents, hU]
  by_cases hm : ∃ c ∈ cs, .male ∈ den c <;> by_cases hf : ∃ c ∈ cs, .female ∈ den c
  · obtain ⟨a, ha, ha'⟩ := id hm
    obtain ⟨b, hb, hb'⟩ := id hf
    have := key a ha
    have := key b hb
    simp only [hm, hf, ite_true]
    split_ifs <;> grind
  · simp only [hm, hf, ite_true, ite_false]
    rw [ite_eq_left]
    grind
  · simp only [hm, hf, ite_true, ite_false]
    split_ifs <;> grind
  · grind

/-- The genders of nouns denoting people determine the gender of their referents together exactly
when the gender for mixed groups is that for males whenever males and females have one gender. -/
theorem exists_resolution_iff :
    (∃ R : List G → Option G, ∀ ss : List (Finset ReferentGender), ss ≠ [] → ∅ ∉ ss →
      R (ss.filterMap (ofReferents r mixed)) = ofReferents r mixed (ss.foldr (· ∪ ·) ∅)) ↔
      (r .male = r .female → mixed = r .male) := by
  classical
  refine ⟨fun ⟨R, hR⟩ h ↦ ?_, fun h ↦ ⟨resolve (resolutionRules r mixed), fun ss hss h₀ ↦ ?_⟩⟩
  · have h₁ := hR [{.male}, {.male}] (by simp) (by decide)
    have h₂ := hR [{.male}, {.female}] (by simp) (by decide)
    simp [ofReferents, h] at h₁ h₂
    simp_all
  · have hsome : ∀ s ∈ ss, (ofReferents r mixed s).isSome := fun s hs ↦ by
      obtain ⟨_ | _, hg⟩ := Finset.ne_empty_iff_nonempty.1 (ne_of_mem_of_not_mem hs h₀) <;>
        simp only [ofReferents, hg, ite_true] <;> split_ifs <;> rfl
    have hmap : ∀ l : List (Finset ReferentGender), (∀ s ∈ l, (ofReferents r mixed s).isSome) →
        l.filterMap (ofReferents r mixed) = l.map fun s ↦ (ofReferents r mixed s).getD mixed := by
      intro l hl
      induction l with
      | nil => rfl
      | cons s l ih =>
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (hl s (by simp))
        simp [hg, ih fun s hs ↦ hl s (by simp [hs])]
    rw [hmap ss hsome, resolve_resolutionRules h hss (den := id), List.map_id]
    exact fun s hs ↦ by simpa using (Option.some_get (hsome s hs)).symm ▸ rfl

end Gender
