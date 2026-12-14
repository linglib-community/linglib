/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Subregular.Stringset.Multitier
public import Linglib.Core.Computability.Variety.Definite
public import Mathlib.Tactic.DeriveFintype

/-!
# Lambert (2026): Multitier phonotactics with logic and algebra

A stress pattern is a set of words over the two syllable types `σ` (unstressed) and `σ'`
(stressed). Its complexity is the weakest class of stringsets that contains it, and the classes
here are those of propositional formulas over affixes: definite (suffixes), reverse definite
(prefixes), generalized definite (both), and their multitier extensions, where each affix may be
read on its own tier.

The bounded stress patterns are placed as follows. Stress-final is
[1-definite](##Lambert2026.stressFinal_isDefinite). Stress-penult is
[2-definite](##Lambert2026.stressPenult_isDefinite) and
[not 1-definite](##Lambert2026.stressPenult_not_isDefinite_one). Stress-initial is
[reverse 1-definite](##Lambert2026.stressInitial_isReverseDefinite) and
[not definite](##Lambert2026.stressInitial_not_isDefinite). Culminativity, which allows at most
one stressed syllable, is [tier-based co/finite](##Lambert2026.culminativity_mem_tierBased) on the
tier of stressed syllables and is
[not generalized definite](##Lambert2026.culminativity_not_isGeneralizedDefinite). With
culminativity added, stress-final and stress-penult are multitier definite and stress-initial is
multitier reverse definite, while stress-final and stress-penult are
[no longer generalized
definite](##Lambert2026.culminativeStressPenult_not_isGeneralizedDefinite), and stress-penult is
[not multitier reverse
definite](##Lambert2026.culminativeStressPenult_notMem_multitierReverseDefinite).

Every refutation but the last goes through the syntactic semigroup. A language is
[`k`-definite exactly when](##Language.isDefinite_iff_syntacticSemigroup) the products `x` of `k`
elements of its syntactic semigroup satisfy `s * x = x`, and in a definite language
[the idempotents satisfy this equation](##Language.IsDefinite.mul_eq_of_isIdempotentElem); the
reverse and the generalized definite languages have the equations `x * s = x` and
`x * s * x = x`. A pattern is refuted by an
element that violates the equation, together with a context separating the two sides. Stress-penult
fails `s * x = x` at `s = x = [σ]`, in the context of a preceding `σ'`. Stress-initial fails
`s * e = e` at the idempotent `e = [σ]` and `s = [σ']`. Culminativity fails `e * s * e = e` at the
same pair, and stress-penult with culminativity fails it at `e = [σ σ]`. The last refutation
compares prefixes of the tier projections directly.

## Implementation notes

The equations in the limit are usually written with the idempotent power `x ^ ω`. Here they are
stated for idempotent elements, which are the values of that power. The multitier classes carry a
window: stress with culminativity needs window 2, since one syllable of the stress tier does not
tell one stress from two.

## TODO

The unbounded stress, harmony and tone patterns are not formalized. Neither are the equations for
the multitier classes; refuting membership needs only that they are necessary.

## References

* [lambert-2026]
-/

@[expose] public section

namespace Lambert2026

open Language FreeSemigroup BooleanSubalgebra

/-- The two syllable types of the bounded stress patterns: unstressed `σ` and stressed `σ'`. -/
inductive Syl
  | σ | σ'
  deriving DecidableEq, Fintype

open Syl

variable {w : List Syl}

/-! ## Bounded stress -/

/-- Stress-final: the last syllable is stressed. -/
def stressFinal : Language Syl := {w | [σ'] <:+ w}

/-- Stress-penult: the word is a stressed monosyllable, or its penultimate syllable is
stressed. -/
def stressPenult : Language Syl := {[σ']} ⊔ {w | [σ', σ] <:+ w} ⊔ {w | [σ', σ'] <:+ w}

/-- Stress-initial: the first syllable is stressed. -/
def stressInitial : Language Syl := List.cylinder [σ']

theorem mem_stressFinal : w ∈ stressFinal ↔ [σ'] <:+ w := Iff.rfl

theorem mem_stressPenult :
    w ∈ stressPenult ↔ w = [σ'] ∨ [σ', σ] <:+ w ∨ [σ', σ'] <:+ w := or_assoc

theorem mem_stressInitial : w ∈ stressInitial ↔ [σ'] <+: w := Iff.rfl

theorem stressFinal_isDefinite : stressFinal.IsDefinite 1 := isDefinite_setOf_suffix [σ']

theorem stressPenult_isDefinite : stressPenult.IsDefinite 2 :=
  isDefinite_iff_mem_languages.2 <| sup_mem (sup_mem
    (isDefinite_of_forall_length_lt (L := {[σ']}) fun _ hw ↦ by
      rw [Set.mem_singleton_iff.1 hw]; decide).mem_languages
    (isDefinite_setOf_suffix [σ', σ]).mem_languages)
    (isDefinite_setOf_suffix [σ', σ']).mem_languages

theorem stressInitial_isReverseDefinite : stressInitial.IsReverseDefinite 1 :=
  isReverseDefinite_cylinder [σ']

theorem mem_stressPenult_append (z : List Syl) {l : List Syl} (hl : 2 ≤ l.length) :
    z ++ l ∈ stressPenult ↔ l ∈ stressPenult :=
  stressPenult_isDefinite (List.rtake_append_of_le_length hl)

theorem mem_stressFinal_append (z : List Syl) {l : List Syl} (hl : 1 ≤ l.length) :
    z ++ l ∈ stressFinal ↔ l ∈ stressFinal :=
  stressFinal_isDefinite (List.rtake_append_of_le_length hl)

/-! ## Culminativity and tiers -/

/-- Culminativity: at most one syllable is stressed. On the tier of stressed syllables the word
is empty or a single syllable. -/
def culminativity : Language Syl := onTier (· = σ') ({[]} ⊔ {[σ']})

/-- Exactly one syllable is stressed: on the tier of stressed syllables the word is a single
syllable. -/
def oneStress : Language Syl := onTier (· = σ') {[σ']}

theorem mem_culminativity :
    w ∈ culminativity ↔ w.filter (· = σ') = [] ∨ w.filter (· = σ') = [σ'] := Iff.rfl

theorem mem_oneStress : w ∈ oneStress ↔ w.filter (· = σ') = [σ'] := Iff.rfl

/-- Culminativity is tier-based co/finite. -/
theorem culminativity_mem_tierBased :
    culminativity ∈ tierBased {L : Language Syl | L.IsFiniteOrCofinite} :=
  onTier_mem_tierBased _ (Or.inl ((Set.finite_singleton _).union (Set.finite_singleton _)))

/-- Stress-final with culminativity. -/
def culminativeStressFinal : Language Syl := stressFinal ⊓ oneStress

/-- Stress-penult with culminativity. -/
def culminativeStressPenult : Language Syl := stressPenult ⊓ oneStress

/-- Stress-initial with culminativity. -/
def culminativeStressInitial : Language Syl := stressInitial ⊓ oneStress

theorem culminativeStressFinal_mem_multitierDefinite :
    culminativeStressFinal ∈ multitierDefinite 2 :=
  inf_mem (subset_multitier (stressFinal_isDefinite.mono one_le_two))
    (onTier_singleton_mem_multitierDefinite one_lt_two)

theorem culminativeStressPenult_mem_multitierDefinite :
    culminativeStressPenult ∈ multitierDefinite 2 :=
  inf_mem (subset_multitier stressPenult_isDefinite)
    (onTier_singleton_mem_multitierDefinite one_lt_two)

theorem culminativeStressInitial_mem_multitierReverseDefinite :
    culminativeStressInitial ∈ multitierReverseDefinite 2 :=
  inf_mem (subset_multitier (stressInitial_isReverseDefinite.mono one_le_two))
    (onTier_singleton_mem_multitierReverseDefinite one_lt_two)

/-! ## Refutation through the syntactic semigroup -/

/-- Stress-penult is not 1-definite: the class of `σ` is not a right zero, since `σ' σ` is
accepted and `σ' σ σ` is not. -/
theorem stressPenult_not_isDefinite_one : ¬ stressPenult.IsDefinite 1 := fun h ↦ by
  have key := (isDefinite_iff_syntacticSemigroup one_ne_zero).1 h _
    (Semigroup.map_mem_longProducts stressPenult.toSyntacticSemigroup (w := of σ) le_rfl)
    (stressPenult.toSyntacticSemigroup (of σ))
  rw [← map_mul] at key
  exact toSyntacticSemigroup_ne_of_mem_of_notMem [σ'] [] (mem_stressPenult.2 (by decide))
    (fun hm ↦ absurd (mem_stressPenult.1 hm) (by decide)) key.symm

/-- In the syntactic semigroup of stress-penult every product `x` of two elements satisfies
`s * x = x`. -/
theorem isDefinite_syntacticSemigroup_stressPenult :
    Semigroup.IsDefinite stressPenult.SyntacticSemigroup 2 :=
  (isDefinite_iff_syntacticSemigroup two_ne_zero).1 stressPenult_isDefinite

/-- Stress-initial is not definite at any window: the class of `σ` is idempotent and is not a
right zero, since `σ' σ` is accepted and `σ` is not. -/
theorem stressInitial_not_isDefinite (k : ℕ) : ¬ stressInitial.IsDefinite k := fun h ↦ by
  have he : IsIdempotentElem (stressInitial.toSyntacticSemigroup (of σ)) := by
    rw [IsIdempotentElem, ← map_mul, toSyntacticSemigroup_eq_iff_forall]
    intro x y
    cases x <;> simp [mem_stressInitial]
  have key := h.mul_eq_of_isIdempotentElem he (stressInitial.toSyntacticSemigroup (of σ'))
  rw [← map_mul] at key
  exact toSyntacticSemigroup_ne_of_mem_of_notMem [] [] (mem_stressInitial.2 (by decide))
    (fun hm ↦ absurd (mem_stressInitial.1 hm) (by decide)) key

/-- Culminativity is not generalized definite at any window: the class of `σ` is idempotent, and
placing `σ'` between two copies of it changes it, since `σ' σ` is accepted and `σ' σ σ' σ` is
not. -/
theorem culminativity_not_isGeneralizedDefinite (k : ℕ) :
    ¬ culminativity.IsGeneralizedDefinite k := fun h ↦ by
  have he : IsIdempotentElem (culminativity.toSyntacticSemigroup (of σ)) := by
    rw [IsIdempotentElem, ← map_mul, toSyntacticSemigroup_eq_iff_forall]
    intro x y
    simp [mem_culminativity]
  have key := h.mul_mul_eq_of_isIdempotentElem he (culminativity.toSyntacticSemigroup (of σ'))
  rw [← map_mul, ← map_mul] at key
  exact toSyntacticSemigroup_ne_of_mem_of_notMem [σ'] [] (mem_culminativity.2 (by decide))
    (fun hm ↦ absurd (mem_culminativity.1 hm) (by decide)) key.symm

/-- Stress-final with culminativity is not generalized definite at any window. -/
theorem culminativeStressFinal_not_isGeneralizedDefinite (k : ℕ) :
    ¬ culminativeStressFinal.IsGeneralizedDefinite k := fun h ↦ by
  have he : IsIdempotentElem (culminativeStressFinal.toSyntacticSemigroup (of σ)) := by
    rw [IsIdempotentElem, ← map_mul, toSyntacticSemigroup_eq_iff_forall]
    intro x y
    have hx : x ++ [σ, σ] ++ y = (x ++ [σ]) ++ ([σ] ++ y) := by simp
    have hy : x ++ [σ] ++ y = x ++ ([σ] ++ y) := by simp
    refine and_congr ?_ (show (x ++ [σ, σ] ++ y).filter (· = σ') = [σ'] ↔
      (x ++ [σ] ++ y).filter (· = σ') = [σ'] by simp)
    change x ++ [σ, σ] ++ y ∈ stressFinal ↔ x ++ [σ] ++ y ∈ stressFinal
    rw [hx, hy]
    exact (mem_stressFinal_append (x ++ [σ]) (l := [σ] ++ y) (by simp)).trans
      (mem_stressFinal_append x (l := [σ] ++ y) (by simp)).symm
  have key := h.mul_mul_eq_of_isIdempotentElem he
    (culminativeStressFinal.toSyntacticSemigroup (of σ'))
  rw [← map_mul, ← map_mul] at key
  refine toSyntacticSemigroup_ne_of_mem_of_notMem (u := of σ) (v := of σ * of σ' * of σ) []
    [σ'] ?_ ?_ key.symm
  · exact show [σ, σ'] ∈ culminativeStressFinal from
      ⟨mem_stressFinal.2 (by decide), mem_oneStress.2 (by decide)⟩
  · exact fun hm : [σ, σ', σ, σ'] ∈ culminativeStressFinal ↦
      absurd (mem_oneStress.1 hm.2) (by decide)

/-- Stress-penult with culminativity is not generalized definite at any window: the class of
`σ σ` is idempotent, and placing `σ'` between two copies of it changes it. -/
theorem culminativeStressPenult_not_isGeneralizedDefinite (k : ℕ) :
    ¬ culminativeStressPenult.IsGeneralizedDefinite k := fun h ↦ by
  have he : IsIdempotentElem (culminativeStressPenult.toSyntacticSemigroup (of σ * of σ)) := by
    rw [IsIdempotentElem, ← map_mul, toSyntacticSemigroup_eq_iff_forall]
    intro x y
    have hx : x ++ [σ, σ, σ, σ] ++ y = (x ++ [σ, σ]) ++ ([σ, σ] ++ y) := by simp
    have hy : x ++ [σ, σ] ++ y = x ++ ([σ, σ] ++ y) := by simp
    refine and_congr ?_ (show (x ++ [σ, σ, σ, σ] ++ y).filter (· = σ') = [σ'] ↔
      (x ++ [σ, σ] ++ y).filter (· = σ') = [σ'] by simp)
    change x ++ [σ, σ, σ, σ] ++ y ∈ stressPenult ↔ x ++ [σ, σ] ++ y ∈ stressPenult
    rw [hx, hy]
    exact (mem_stressPenult_append (x ++ [σ, σ]) (l := [σ, σ] ++ y) (by simp)).trans
      (mem_stressPenult_append x (l := [σ, σ] ++ y) (by simp)).symm
  have key := h.mul_mul_eq_of_isIdempotentElem he
    (culminativeStressPenult.toSyntacticSemigroup (of σ'))
  rw [← map_mul, ← map_mul] at key
  refine toSyntacticSemigroup_ne_of_mem_of_notMem (u := of σ * of σ)
    (v := of σ * of σ * of σ' * (of σ * of σ)) [] [σ', σ] ?_ ?_ key.symm
  · exact show [σ, σ, σ', σ] ∈ culminativeStressPenult from
      ⟨mem_stressPenult.2 (by decide), mem_oneStress.2 (by decide)⟩
  · exact fun hm : [σ, σ, σ', σ, σ, σ', σ] ∈ culminativeStressPenult ↦
      absurd (mem_oneStress.1 hm.2) (by decide)

/-! ## Tier prefixes -/

/-- Stress-penult with culminativity is not multitier reverse definite at any window: the
accepted word `σ²ᵏ σ' σ` and the rejected word `σ²ᵏ σ' σ σ` have the same prefix of length `k` on
every tier. -/
theorem culminativeStressPenult_notMem_multitierReverseDefinite (k : ℕ) :
    culminativeStressPenult ∉ multitierReverseDefinite k := fun h ↦ by
  have key := (mem_multitierReverseDefinite_iff.1 h) (List.replicate (2 * k) σ ++ [σ', σ])
    (List.replicate (2 * k) σ ++ [σ', σ, σ]) fun T _ ↦ by
      by_cases hT : T σ
      · have hr : (List.replicate (2 * k) σ).filter T = List.replicate (2 * k) σ := by simp [hT]
        rw [List.filter_append, List.filter_append, hr,
          List.take_append_of_le_length (by simp; omega),
          List.take_append_of_le_length (by simp; omega)]
      · have hr : (List.replicate (2 * k) σ).filter T = [] := by simp [hT]
        rw [List.filter_append, List.filter_append, hr]
        simp [List.filter_cons, hT]
  have hmem : List.replicate (2 * k) σ ++ [σ', σ] ∈ culminativeStressPenult :=
    ⟨(mem_stressPenult_append _ (by simp)).2 (mem_stressPenult.2 (by decide)),
      mem_oneStress.2 (by simp [List.filter_append])⟩
  exact absurd (mem_stressPenult.1 ((mem_stressPenult_append _ (by simp)).1 (key.1 hmem).1))
    (by decide)

end Lambert2026
