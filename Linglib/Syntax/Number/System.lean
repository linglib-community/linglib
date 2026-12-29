/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Number.Reference
public import Mathlib.Order.Preorder.Finite

/-!
# Number systems

A number system is the set of number values a language distinguishes. Not every set of values is
a system: a value may require another, as the dual requires the singular and the paucal the
plural. `Number.universals` lists these implications, and a set of values
`Number.SatisfiesUniversals` when it has, with the antecedent of each, one of its consequents.

The labels of a system narrow each other. The plural covers any group, and in a system with a dual
it is left with the groups of three or more. A system whose numbers are obligatory gives a referent
the narrowest of its labels that cover the referent, and it has unique values when each referent
has one such label. Where no number is approximative, unique values imply three of the
implications: the dual requires the singular, the plural the singular or the minimal, and the
minimal the augmented or the plural. The others are independent of it, as a singular, a trial and
a plural give each referent one value. That the dual requires the singular rests on the inclusive,
whose minimal is its dual.

## Main definitions

* `Number.universals`: the implicational universals of number.
* `Number.IsValue s S x v`: the system `s` gives the referent `x` the value `v`.
* `Number.HasUniqueValues s S`: `s` gives every referent of the region of `S` exactly one value.

## Main results

* `Number.forall_hasUniqueValues_iff`: the systems of nonapproximative numbers with unique values
  whatever the participants of a referent.
* `Number.holds_of_hasUniqueValues`, `Number.exists_hasUniqueValues_not_holds`: the implications
  that unique values account for, and those that they do not.
* `Number.satisfiesUniversals_and_hasUniqueValues_iff`: six systems satisfy the universals and have
  unique values.
* `Number.isValue_plural_iff_isValue_augmented`: beside a minimal, the plural and the augmented are
  the value of the same referents, so that two of the six systems differ only in a label.

## Implementation notes

That a wider label is left with what a narrower one does not cover is the Lexical Complementarity
of [harbour-2016], stated there of feature specifications and here of labels. The
condition of unique values is not drawn from these sources, and [harbour-2014] derives the
implications from number features instead.

A facultative number, such as the dual of Slovene, leaves the plural in use for what it covers.
The values of `Number.IsValue` are those of a system without facultative numbers.

What a label covers is an upper bound, which for an approximative number is that of the plural, so
the two tie. The results are about systems without an approximative number.

## References

* [harbour-2014]
* [harbour-2016]
* [corbett-2000]
-/

@[expose] public section

namespace Number

/-! ### Implicational universals -/

/-- An implication says that a system with its antecedent has one of its consequents. -/
structure Implication where
  /-- The number that requires another. -/
  antecedent : Number
  /-- The numbers one of which it requires. -/
  consequents : Finset Number
  deriving DecidableEq

/-- A system satisfies an implication when, with its antecedent, it has one of its
consequents. -/
def Implication.Holds (u : Implication) (s : Finset Number) : Prop :=
  u.antecedent ∈ s → ∃ v ∈ u.consequents, v ∈ s

instance (u : Implication) (s : Finset Number) : Decidable (u.Holds s) :=
  inferInstanceAs (Decidable (u.antecedent ∈ s → ∃ v ∈ u.consequents, v ∈ s))

/-- The implicational universals of number, as [harbour-2014] tabulates them; the greater and the
global plural have an implication each. -/
def universals : List Implication :=
  [⟨.trial, {.dual}⟩, ⟨.dual, {.singular}⟩, ⟨.singular, {.plural}⟩,
    ⟨.plural, {.singular, .minimal}⟩, ⟨.unitAugmented, {.augmented}⟩,
    ⟨.minimal, {.augmented, .plural}⟩, ⟨.augmented, {.minimal}⟩, ⟨.greaterPaucal, {.paucal}⟩,
    ⟨.paucal, {.plural}⟩, ⟨.greaterPlural, {.plural, .augmented}⟩,
    ⟨.globalPlural, {.plural, .augmented}⟩]

/-- A system satisfies the universals when it satisfies each implication. -/
def SatisfiesUniversals (s : Finset Number) : Prop := ∀ u ∈ universals, u.Holds s

instance (s : Finset Number) : Decidable (SatisfiesUniversals s) :=
  inferInstanceAs (Decidable (∀ u ∈ universals, u.Holds s))

/-! ### The value a system gives a referent -/

open Person SpeechAct Person.Configuration

variable {s : Finset Number} {S : Finset (Finset Role)} {x : Configuration} {v : Number}

/-- The number `v` is a value the system `s` gives the referent `x` of the region of `S` when it is
a narrowest of the labels of `s` that cover `x`, none of them covering strictly less. The value of
two individuals is the plural where a system has a singular and a plural, and the dual where it
has an obligatory dual too. -/
def IsValue (s : Finset Number) (S : Finset (Finset Role)) (x : Configuration) (v : Number) :
    Prop :=
  MinimalFor (fun n ↦ n ∈ s ∧ x ∈ covered S n) (covered S) v

instance : Decidable (IsValue s S x v) :=
  inferInstanceAs (Decidable ((v ∈ s ∧ x ∈ covered S v) ∧
    ∀ n, n ∈ s ∧ x ∈ covered S n → covered S n ⊆ covered S v → covered S v ⊆ covered S n))

@[simp] theorem isValue_truncate : IsValue s S x.truncate v ↔ IsValue s S x v := by
  simp [IsValue]

/-- A referent that some label of a system covers has a value. -/
theorem exists_isValue (hv : v ∈ s) (hx : x ∈ covered S v) : ∃ n, IsValue s S x n :=
  Set.Finite.exists_minimalFor (covered S) {n | n ∈ s ∧ x ∈ covered S n} (Set.toFinite _)
    ⟨v, hv, hx⟩

/-- A system has unique values in the region of `S` when it gives every referent of the region
exactly one value. -/
def HasUniqueValues (s : Finset Number) (S : Finset (Finset Role)) : Prop :=
  ∀ x ∈ region S, ∃! v, IsValue s S x v

theorem hasUniqueValues_iff_forall_le : HasUniqueValues s S ↔
    ∀ x ∈ Finset.Iic (⟨.univ, 4⟩ : Configuration), x ∈ region S → ∃! v, IsValue s S x v :=
  ⟨fun h _ _ hx ↦ h _ hx, fun h x hx ↦ by
    simpa using h _ (Finset.mem_Iic.2 x.truncate_le_univ_four)
      ((truncate_mem_covered (n := .general)).2 hx)⟩

instance (x : Configuration) : Decidable (∃! v, IsValue s S x v) :=
  inferInstanceAs (Decidable (∃ v, IsValue s S x v ∧ ∀ w, IsValue s S x w → w = v))

instance : Decidable (HasUniqueValues s S) := decidable_of_iff' _ hasUniqueValues_iff_forall_le

/-- The labels of a number system whose referents are fixed by a person's region. The approximative
numbers have no fixed boundary, and the general lies outside the number system. -/
def nonapproximative : Finset Number :=
  {.singular, .dual, .trial, .plural, .minimal, .augmented, .unitAugmented}

theorem isValue_of_forall_subset (hs : s ⊆ nonapproximative) (hv : v ∈ s) (hx : x ∈ covered S v)
    (h : ∀ n ∈ nonapproximative, x ∈ covered S n → covered S v ⊆ covered S n) :
    IsValue s S x v :=
  ⟨⟨hv, hx⟩, fun n hn _ ↦ h n (hs hn.1) hn.2⟩

/-- Two labels are nested or disjoint in the region of each set of participants, but for five pairs
that have a referent in common and tie on it. -/
private theorem comparable : ∀ t : Finset Role, ∀ m ∈ nonapproximative, ∀ n ∈ nonapproximative,
    m = n ∨ (covered {t} m ⊆ covered {t} n ∧ ¬ covered {t} n ⊆ covered {t} m) ∨
      (covered {t} n ⊆ covered {t} m ∧ ¬ covered {t} m ⊆ covered {t} n) ∨
      (∀ x ∈ Finset.Iic (⟨.univ, 4⟩ : Configuration), x ∈ covered {t} m → x ∉ covered {t} n) ∨
      ({m, n} : Finset Number) ∈ ({{.singular, .minimal}, {.plural, .augmented}, {.dual, .minimal},
        {.dual, .unitAugmented}, {.trial, .unitAugmented}} : Finset (Finset Number)) := by
  decide +kernel

/-- A system without approximative numbers gives every referent exactly one value, whatever its
participants, under two conditions. It has one of the singular and the minimal, one of the plural
and the augmented, and a dual beside a singular and an augmented. It has no dual with a minimal or a
unit augmented and no trial with a unit augmented. -/
theorem forall_hasUniqueValues_iff (hs : s ⊆ nonapproximative) :
    (∀ t, HasUniqueValues s {t}) ↔
      Xor (.singular ∈ s) (.minimal ∈ s) ∧ Xor (.plural ∈ s) (.augmented ∈ s) ∧
      (.dual ∈ s → .minimal ∉ s ∧ .unitAugmented ∉ s) ∧ (.trial ∈ s → .unitAugmented ∉ s) ∧
      (.singular ∈ s → .augmented ∈ s → .dual ∈ s) := by
  constructor
  · intro h
    have excl (t : Finset Role) (x : Configuration) (hx : x ∈ region {t}) (m n : Number)
        (hmn : m ≠ n) (hm : x ∈ covered {t} m) (hn : x ∈ covered {t} n)
        (hm' : ∀ n ∈ nonapproximative, x ∈ covered {t} n → covered {t} m ⊆ covered {t} n)
        (hn' : ∀ m ∈ nonapproximative, x ∈ covered {t} m → covered {t} n ⊆ covered {t} m) :
        m ∈ s → n ∉ s := fun h₁ h₂ ↦ hmn <| (h t x hx).unique
      (isValue_of_forall_subset hs h₁ hm hm') (isValue_of_forall_subset hs h₂ hn hn')
    have ex (t : Finset Role) (x : Configuration) (hx : x ∈ region {t}) (u : Finset Number)
        (hu : ∀ n ∈ nonapproximative, x ∈ covered {t} n → n ∈ u) : ∃ n ∈ u, n ∈ s :=
      let ⟨n, hn, _⟩ := (h t x hx).exists
      ⟨n, hu n (hs hn.1) hn.2, hn.1⟩
    have h₁ := ex {.speaker} ⟨{.speaker}, 0⟩ (by decide) {.singular, .minimal} (by decide)
    have h₂ := ex {.speaker} ⟨{.speaker}, 4⟩ (by decide) {.plural, .augmented} (by decide)
    have h₃ := ex .univ ⟨.univ, 0⟩ (by decide) {.dual, .plural, .minimal} (by decide)
    have e₁ := excl {.speaker} ⟨{.speaker}, 0⟩ (by decide) .singular .minimal (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have e₂ := excl {.speaker} ⟨{.speaker}, 4⟩ (by decide) .plural .augmented (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have e₃ := excl .univ ⟨.univ, 0⟩ (by decide) .dual .minimal (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have e₄ := excl {.speaker} ⟨{.speaker}, 1⟩ (by decide) .dual .unitAugmented (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have e₅ := excl .univ ⟨.univ, 1⟩ (by decide) .trial .unitAugmented (by decide)
      (by decide) (by decide) (by decide) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      at h₁ h₂ h₃
    unfold Xor; tauto
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩ t x hx
    have cov : ∀ t : Finset Role, ∀ y ∈ Finset.Iic (⟨.univ, 4⟩ : Configuration), y ∈ region {t} →
        (y ∈ covered {t} .singular ∨ y ∈ covered {t} .plural) ∧
        (y ∈ covered {t} .minimal ∨ y ∈ covered {t} .augmented) ∧
        (y ∈ covered {t} .minimal → y ∈ covered {t} .singular ∨ y ∈ covered {t} .dual) ∧
        (y ∈ covered {t} .singular → y ∈ covered {t} .minimal) := by decide +kernel
    have c := cov t _ (Finset.mem_Iic.2 x.truncate_le_univ_four)
      ((truncate_mem_covered (n := .general)).2 hx)
    simp only [truncate_mem_covered] at c
    obtain ⟨c₁, c₂, c₃, c₄⟩ := c
    obtain ⟨v, hv, hxv⟩ : ∃ v ∈ s, x ∈ covered {t} v := by
      rcases h₁ with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases h₂ with ⟨h', -⟩ | ⟨h', -⟩
      · exact c₁.elim (⟨_, h, ·⟩) (⟨_, h', ·⟩)
      · exact c₂.elim (fun hm ↦ (c₃ hm).elim (⟨_, h, ·⟩) (⟨_, h₅ h h', ·⟩)) (⟨_, h', ·⟩)
      · exact c₁.elim (fun hm ↦ ⟨_, h, c₄ hm⟩) (⟨_, h', ·⟩)
      · exact c₂.elim (⟨_, h, ·⟩) (⟨_, h', ·⟩)
    obtain ⟨v, hv⟩ := exists_isValue hv hxv
    refine ⟨v, hv, fun w hw ↦ ?_⟩
    rcases comparable t w (hs hw.1.1) v (hs hv.1.1) with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h | h
    · exact h
    · exact absurd (hv.2 hw.1 h) h'
    · exact absurd (hw.2 hv.1 h) h'
    · exact absurd (truncate_mem_covered.2 hv.1.2) (h _ (Finset.mem_Iic.2 x.truncate_le_univ_four)
        (truncate_mem_covered.2 hw.1.2))
    · have key : ({w, v} : Finset Number) ⊆ s := by simp [Finset.insert_subset_iff, hw.1.1, hv.1.1]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h | h <;>
        rw [h, Finset.insert_subset_iff, Finset.singleton_subset_iff] at key
      · exact (h₁.elim (fun h ↦ h.2 key.2) fun h ↦ h.2 key.1).elim
      · exact (h₂.elim (fun h ↦ h.2 key.2) fun h ↦ h.2 key.1).elim
      · exact absurd key.2 (h₃ key.1).1
      · exact absurd key.2 (h₃ key.1).2
      · exact absurd key.2 (h₄ key.1)

/-- Among the systems of nonapproximative numbers, unique values require of the dual a singular, of
the plural a singular or a minimal, and of the minimal an augmented or a plural. -/
theorem holds_of_hasUniqueValues (hs : s ⊆ nonapproximative) (h : ∀ t, HasUniqueValues s {t}) :
    ∀ u ∈ universals, u.antecedent ∈ ({.dual, .plural, .minimal} : Finset Number) → u.Holds s := by
  have := (forall_hasUniqueValues_iff hs).1 h
  simp only [Xor] at this
  simp only [universals, List.forall_mem_cons, Implication.Holds, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, reduceCtorEq, or_false, false_implies,
    true_implies, true_and, or_true, List.not_mem_nil, implies_true, and_true]
  tauto

/-- Unique values do not require the consequents of the other implications between nonapproximative
numbers: some system with unique values has the antecedent and no consequent. -/
theorem exists_hasUniqueValues_not_holds : ∀ u ∈ universals,
    u.antecedent ∈ ({.singular, .trial, .augmented, .unitAugmented} : Finset Number) →
      ∃ s ⊆ nonapproximative, (∀ t, HasUniqueValues s {t}) ∧ ¬ u.Holds s := by
  have key (u : Implication) (s : Finset Number) (hs : s ⊆ nonapproximative)
      (h : ¬ u.Holds s) (h' : ∀ t, HasUniqueValues s {t}) :
      ∃ s ⊆ nonapproximative, (∀ t, HasUniqueValues s {t}) ∧ ¬ u.Holds s := ⟨s, hs, h', h⟩
  have h₁ : ∀ t, HasUniqueValues {.singular, .trial, .plural} {t} :=
    (forall_hasUniqueValues_iff (by decide)).2 (by simp [Xor])
  have h₂ : ∀ t, HasUniqueValues {.singular, .dual, .augmented} {t} :=
    (forall_hasUniqueValues_iff (by decide)).2 (by simp [Xor])
  have h₃ : ∀ t, HasUniqueValues {.singular, .plural, .unitAugmented} {t} :=
    (forall_hasUniqueValues_iff (by decide)).2 (by simp [Xor])
  simp only [universals, List.forall_mem_cons]
  refine ⟨fun _ ↦ key _ _ (by decide) (by decide) h₁, ?_,
    fun _ ↦ key _ _ (by decide) (by decide) h₂, ?_, fun _ ↦ key _ _ (by decide) (by decide) h₃, ?_,
    fun _ ↦ key _ _ (by decide) (by decide) h₂, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Six systems of nonapproximative numbers satisfy the universals and have unique values. -/
theorem satisfiesUniversals_and_hasUniqueValues_iff (hs : s ⊆ nonapproximative) :
    (SatisfiesUniversals s ∧ ∀ t, HasUniqueValues s {t}) ↔
      s ∈ ({{.singular, .plural}, {.singular, .dual, .plural}, {.singular, .dual, .trial, .plural},
        {.minimal, .plural}, {.minimal, .augmented}, {.minimal, .unitAugmented, .augmented}} :
        Finset (Finset Number)) := by
  rw [forall_hasUniqueValues_iff hs]
  simp only [xor_iff_iff_not]
  rw [← Finset.mem_powerset] at hs
  revert s
  decide +kernel

/-- Beside a minimal, the plural is the value of the referents whose value the augmented is. -/
theorem isValue_plural_iff_isValue_augmented {t : Finset Role} :
    IsValue {.minimal, .plural} {t} x .plural ↔
      IsValue {.minimal, .augmented} {t} x .augmented := by
  have key : ∀ t : Finset Role, ∀ y ∈ Finset.Iic (⟨.univ, 4⟩ : Configuration),
      (IsValue {.minimal, .plural} {t} y .plural ↔
        IsValue {.minimal, .augmented} {t} y .augmented) := by
    decide +kernel
  simpa only [isValue_truncate] using key t _ (Finset.mem_Iic.2 x.truncate_le_univ_four)

/-- Outside the inclusive, a minimal, a dual and a plural have unique values, the minimal covering
what the singular does. That the dual requires the singular rests on the inclusive. -/
theorem hasUniqueValues_minimal_dual_plural_iff : ∀ t : Finset Role,
    HasUniqueValues {.minimal, .dual, .plural} {t} ↔ t ≠ .univ := by
  decide +kernel

end Number
