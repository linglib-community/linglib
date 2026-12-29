/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Inflection.Paradigm.Basic
public import Linglib.Syntax.Category.Pronoun.Interrogative

/-!
# Indefinite pronouns

An indefinite pronoun is a proform whose function is indefinite reference. Indefinite
pronouns come in series whose members are formed alike across the categories, as the English
*some*-series *somebody*, *something*, *somewhere*, and a series is read as a paradigm whose cells
are the categories. The functions a series covers on Haspelmath's implicational map are an
analysis of its distribution, which studies pair with the series.

## Main definitions

* `IndefinitePronoun`: a proform of the indefinite kind.
* `IndefinitePronoun.ofProForm`, `IndefinitePronoun.ofInterrogative`: the indefinite a marker
  builds on a proform.
* `ProForm.IsQuexistential`: the proform is an interrogative and an indefinite of the language
  under one form.
* `IndefinitePronoun.Series`: the members of a series, with the name it is cited by.
* `IndefinitePronoun.Series.forms`: the series as a paradigm over the ontological categories.
* `IndefinitePronoun.Series.ofMarker`: the series a marker builds on a set of bases.

## Main results

* `ProForm.isQuexistential_of_mem`: proforms used bare as interrogatives and as indefinites are
  quexistentials.
* `IndefinitePronoun.Series.forms_ofMarker_eq_empty_iff`: the series of a marker has no form in
  a category exactly when no base gives one.

## References

* [haspelmath-1997]
* [hengeveld-iatridou-roelofsen-2023]
-/

@[expose] public section

/-- An indefinite pronoun is a `ProForm` of the indefinite kind. -/
@[ext]
structure IndefinitePronoun extends ProForm

instance : DecidableEq IndefinitePronoun :=
  fun _ _ ↦ decidable_of_iff _ IndefinitePronoun.ext_iff.symm

namespace IndefinitePronoun

/-- The indefinite a series marker builds on a proform. It has the base's features, categories, and
word classes and the marked exponent. The marker acts on the romanized morphs, so the native
script of the marked form is left unrecorded. -/
@[simps ontology cats]
def ofProForm (mark : List Morphology.Morph → List Morphology.Morph) (q : ProForm) :
    IndefinitePronoun :=
  { q with morphs := mark q.morphs, script := none }

/-- The indefinite a series marker builds on an interrogative pronoun, as Russian *-nibud'* builds
*kto-nibud'* on *kto*. -/
abbrev ofInterrogative (mark : List Morphology.Morph → List Morphology.Morph)
    (q : InterrogativePronoun) : IndefinitePronoun :=
  ofProForm mark q.toProForm

/-- A proform is a quexistential of a language when it is among its interrogatives and among its
indefinites with no difference in spell-out, as Dutch *wat* is 'what' and 'something'
([hengeveld-iatridou-roelofsen-2023]). -/
def _root_.ProForm.IsQuexistential (p : ProForm) (interrogatives : Finset InterrogativePronoun)
    (indefinites : Finset IndefinitePronoun) : Prop :=
  ⟨p⟩ ∈ interrogatives ∧ ⟨p⟩ ∈ indefinites

instance (p : ProForm) (I : Finset InterrogativePronoun) (J : Finset IndefinitePronoun) :
    Decidable (p.IsQuexistential I J) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The proforms of a set used bare as the interrogatives and as the indefinites of a language
are its quexistentials. -/
theorem _root_.ProForm.isQuexistential_of_mem {S : Finset ProForm} {p : ProForm} (hp : p ∈ S) :
    p.IsQuexistential (S.image (⟨·⟩)) (S.image (⟨·⟩)) :=
  ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩

/-- An indefinite series is the indefinite pronouns formed alike across the ontological
categories, as the English *some*-series *somebody*, *something*, *somewhere*. -/
structure Series where
  /-- The name the series is cited by, its marker where it has one, as *some-*, *-nibud'*, or
  *ugodno*. -/
  name : String
  /-- The members, each with its ontological categories. -/
  members : Finset IndefinitePronoun
  deriving DecidableEq

namespace Series

variable {s : Series} {c : ProForm.OntologicalCategory} {f : String}

/-- The forms a series has in an ontological category, read as a paradigm whose cells are the
categories: none where the series is defective, several where a category has more than one
member. -/
def forms (s : Series) (c : ProForm.OntologicalCategory) : Finset String :=
  Morphology.formsAt (·.ontology) (·.form) s.members c

theorem mem_forms : f ∈ s.forms c ↔ ∃ p ∈ s.members, c ∈ p.ontology ∧ p.form = f :=
  Morphology.mem_formsAt

/-- A series has no form in a category exactly when no member stands for the category. -/
theorem forms_eq_empty_iff : s.forms c = ∅ ↔ ∀ p ∈ s.members, c ∉ p.ontology := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_forms, not_exists, not_and]
  exact ⟨fun h p hp hc ↦ h _ p hp hc rfl, fun h _ p hp hc _ ↦ h p hp hc⟩

/-- The series a marker builds on a set of bases, as Russian *-nibud'* builds a series on the
interrogatives. -/
@[simps]
def ofMarker {α : Type*} (name : String) (mark : α → IndefinitePronoun) (bases : Finset α) :
    Series :=
  ⟨name, bases.image mark⟩

variable {α : Type*} {n : String} {mark : α → IndefinitePronoun} {S : Finset α}

theorem mem_forms_ofMarker :
    f ∈ (ofMarker n mark S).forms c ↔ ∃ a ∈ S, c ∈ (mark a).ontology ∧ (mark a).form = f := by
  simp [mem_forms]

/-- The series of a marker has no form in a category exactly when no base gives one: the series
is defective where its bases are. -/
theorem forms_ofMarker_eq_empty_iff :
    (ofMarker n mark S).forms c = ∅ ↔ ∀ a ∈ S, c ∉ (mark a).ontology := by
  simp [forms_eq_empty_iff]

end Series

end IndefinitePronoun
