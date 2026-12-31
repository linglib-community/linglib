/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Computability.Variety.Definite`.
-/
module

public import Linglib.Core.Algebra.Group.LocallyTrivial
public import Linglib.Core.Computability.Definite
public import Linglib.Core.Computability.Variety.Semigroup

/-!
# The varieties of definite languages

The definite languages are matched with the definite semigroups level by level. For `k ≠ 0` a
language is `k`-definite exactly when its syntactic semigroup is `k`-definite, that is, when
every product `x` of at least `k` elements satisfies `s * x = x`: a word of length `k` or more
hides everything to its left from the window. The reverse definite case follows by reversal,
since the syntactic semigroup of the reversal of a language is the opposite semigroup. In the
same way a language is generalized `k`-definite exactly when its syntactic semigroup is locally
`k`-trivial: there a word of length `k` or more is equivalent to its prefix of length `k` followed
by its suffix of length `k`.

Over a finite alphabet the definite, reverse definite and generalized definite languages are
therefore the languages of the pseudovarieties of definite, reverse definite, and locally trivial
semigroups. The languages of the semigroups that are both definite and reverse definite, the
nilpotent ones, are the finite and the cofinite languages.

## Main definitions

* `Semigroup.definiteVariety`, `Semigroup.reverseDefiniteVariety`,
  `Semigroup.locallyTrivialVariety`: the pseudovarieties **D**, **K**, and **LI**.

## Main results

* `Language.isDefinite_iff_syntacticSemigroup`,
  `Language.isReverseDefinite_iff_syntacticSemigroup`: for `k ≠ 0`, a language is `k`-definite, or
  reverse `k`-definite, exactly when its syntactic semigroup is.
* `Language.isGeneralizedDefinite_iff_syntacticSemigroup`: for `k ≠ 0`, a language is generalized
  `k`-definite exactly when its syntactic semigroup is locally `k`-trivial.
* `Semigroup.mem_languages_definiteVariety`, `Semigroup.mem_languages_reverseDefiniteVariety`,
  `Semigroup.mem_languages_locallyTrivialVariety`: over a finite alphabet, the languages of the
  definite, reverse definite, and locally trivial pseudovarieties are the definite, reverse
  definite, and generalized definite languages.
* `Semigroup.mem_languages_definiteVariety_inf_reverseDefiniteVariety`: over a finite alphabet, the
  languages of the nilpotent semigroups are the finite and the cofinite languages.
* `Language.exists_isDefinite_iff_forall_isIdempotentElem` and its two siblings: over a finite
  alphabet, a language is definite, reverse definite, or generalized definite exactly when its
  syntactic semigroup is finite and its idempotents `e` satisfy `s * e = e`, `e * s = e`, or
  `e * s * e = e`.

## Implementation notes

The pseudovarieties **D**, **K**, and **LI** have no monoid counterpart, since a monoid satisfying
one of their equations is trivial. The pseudovariety **N** of nilpotent semigroups is
`definiteVariety ⊓ reverseDefiniteVariety`.

## References

* [eilenberg-1976]
* [pin-mfa]
-/

@[expose] public section

universe u

namespace Semigroup

/-! ### The pseudovarieties -/

/-- The pseudovariety **D** of definite semigroups: the finite semigroups that are `k`-definite for
some `k`. -/
def definiteVariety : Pseudovariety.{u} :=
  .ofPred (fun S _ ↦ ∃ k, IsDefinite S k) (fun hf ⟨k, h⟩ ↦ ⟨k, h.of_injective hf⟩)
    (fun hf ⟨k, h⟩ ↦ ⟨k, h.of_surjective hf⟩)
    (fun ⟨k, hS⟩ ⟨l, hT⟩ ↦ ⟨max k l, (hS.mono (le_max_left k l)).prod (hT.mono (le_max_right k l))⟩)
    ⟨0, fun _ _ _ ↦ rfl⟩

/-- The pseudovariety **K** of reverse definite semigroups consists of the finite semigroups that
are reverse `k`-definite for some `k`. -/
def reverseDefiniteVariety : Pseudovariety.{u} :=
  .ofPred (fun S _ ↦ ∃ k, IsReverseDefinite S k) (fun hf ⟨k, h⟩ ↦ ⟨k, h.of_injective hf⟩)
    (fun hf ⟨k, h⟩ ↦ ⟨k, h.of_surjective hf⟩)
    (fun ⟨k, hS⟩ ⟨l, hT⟩ ↦ ⟨max k l, (hS.mono (le_max_left k l)).prod (hT.mono (le_max_right k l))⟩)
    ⟨0, fun _ _ _ ↦ rfl⟩

/-- The pseudovariety **LI** of locally trivial semigroups consists of the finite semigroups that
are locally `k`-trivial for some `k`. -/
def locallyTrivialVariety : Pseudovariety.{u} :=
  .ofPred (fun S _ ↦ ∃ k, IsLocallyTrivial S k) (fun hf ⟨k, h⟩ ↦ ⟨k, h.of_injective hf⟩)
    (fun hf ⟨k, h⟩ ↦ ⟨k, h.of_surjective hf⟩)
    (fun ⟨k, hS⟩ ⟨l, hT⟩ ↦ ⟨max k l, (hS.mono (le_max_left k l)).prod (hT.mono (le_max_right k l))⟩)
    ⟨0, fun _ _ _ ↦ rfl⟩

@[simp] theorem mem_definiteVariety {S : Type u} [Semigroup S] :
    definiteVariety.mem S ↔ Finite S ∧ ∃ k, IsDefinite S k := Iff.rfl

@[simp] theorem mem_reverseDefiniteVariety {S : Type u} [Semigroup S] :
    reverseDefiniteVariety.mem S ↔ Finite S ∧ ∃ k, IsReverseDefinite S k := Iff.rfl

@[simp] theorem mem_locallyTrivialVariety {S : Type u} [Semigroup S] :
    locallyTrivialVariety.mem S ↔ Finite S ∧ ∃ k, IsLocallyTrivial S k := Iff.rfl

end Semigroup

namespace Language

open FreeSemigroup

variable {α : Type*} {L : Language α} {k : ℕ}

private theorem length_toList_toFreeMonoid (u : FreeSemigroup α) :
    u.toFreeMonoid.toList.length = u.length := by
  cases u; rw [toFreeMonoid_mk_eq_cons]; rfl

private theorem exists_toList_toFreeMonoid_eq {w : List α} (hw : 0 < w.length) :
    ∃ u : FreeSemigroup α, u.toFreeMonoid.toList = w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hw)
  exact ⟨⟨a, l⟩, congrArg FreeMonoid.toList (toFreeMonoid_mk_eq_cons a l)⟩

/-! ### Definite languages -/

/-- For `k ≠ 0`, a language is `k`-definite exactly when its syntactic semigroup is: a word of
length `k` or more hides everything to its left from the window. -/
theorem isDefinite_iff_syntacticSemigroup (hk : k ≠ 0) :
    L.IsDefinite k ↔ Semigroup.IsDefinite L.SyntacticSemigroup k := by
  refine Iff.trans ?_
    (Semigroup.forall_mem_longProducts_iff L.toSyntacticSemigroup_surjective).symm
  refine ⟨fun h w hw s ↦ ?_, fun h ↦ isDefinite_iff_mem_rtake.2 fun w ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := L.toSyntacticSemigroup_surjective s
    rw [← map_mul, toSyntacticSemigroup_eq_iff, syntacticSemigroupCon_iff, syntacticCon_iff]
    refine fun x y ↦ h ?_
    have hl : k ≤ (w.toFreeMonoid.toList ++ y).length := by
      rw [List.length_append, length_toList_toFreeMonoid]; omega
    simp only [map_mul, FreeMonoid.toList_mul, List.append_assoc]
    rw [List.rtake_append_of_le_length hl, ← List.append_assoc,
      List.rtake_append_of_le_length hl]
  · rcases le_or_gt w.length k with hw | hw
    · rw [List.rtake_of_length_le hw]
    · obtain ⟨s, hs⟩ := exists_toList_toFreeMonoid_eq (w := w.rtake k) (by simp; omega)
      obtain ⟨p, hp⟩ := exists_toList_toFreeMonoid_eq (w := w.rdrop k) (by simp; omega)
      have hz := h s (by rw [← length_toList_toFreeMonoid, hs]; simp; omega)
        (L.toSyntacticSemigroup p)
      rw [← map_mul, toSyntacticSemigroup_eq_iff] at hz
      simpa [mem_nonemptyWords, map_mul, FreeMonoid.toList_mul, hs, hp] using
        Con.mem_iff_of_syntactic hz

/-! ### Reverse definite languages -/

/-- For `k ≠ 0`, a language is reverse `k`-definite exactly when its syntactic semigroup is. -/
theorem isReverseDefinite_iff_syntacticSemigroup (hk : k ≠ 0) :
    L.IsReverseDefinite k ↔ Semigroup.IsReverseDefinite L.SyntacticSemigroup k := by
  have e := L.syntacticSemigroupReverseEquiv
  rw [isReverseDefinite_iff_isDefinite_reverse, isDefinite_iff_syntacticSemigroup hk,
    ← Semigroup.isDefinite_mulOpposite]
  exact ⟨fun h ↦ h.of_injective (f := e.symm.toMulHom) e.symm.injective,
    fun h ↦ h.of_injective (f := e.toMulHom) e.injective⟩

/-! ### Generalized definite languages -/

/-- The syntactic semigroup of a generalized `k`-definite language is locally `k`-trivial. -/
theorem IsGeneralizedDefinite.syntacticSemigroup (h : L.IsGeneralizedDefinite k) :
    Semigroup.IsLocallyTrivial L.SyntacticSemigroup k := by
  refine (Semigroup.forall_mem_longProducts_iff L.toSyntacticSemigroup_surjective).2
    fun w hw s ↦ ?_
  obtain ⟨u, rfl⟩ := L.toSyntacticSemigroup_surjective s
  rw [← map_mul, ← map_mul, toSyntacticSemigroup_eq_iff, syntacticSemigroupCon_iff,
    syntacticCon_iff]
  refine fun x y ↦ h ?_ ?_
  · have hl : k ≤ (x ++ w.toFreeMonoid.toList).length := by
      rw [List.length_append, length_toList_toFreeMonoid]; omega
    simp only [map_mul, FreeMonoid.toList_mul, List.append_assoc]
    rw [← List.append_assoc x, List.take_append_of_le_length hl, ← List.append_assoc x,
      List.take_append_of_le_length hl]
  · have hl : k ≤ (w.toFreeMonoid.toList ++ y).length := by
      rw [List.length_append, length_toList_toFreeMonoid]; omega
    simp only [map_mul, FreeMonoid.toList_mul, List.append_assoc]
    rw [List.rtake_append_of_le_length hl, ← List.append_assoc, ← List.append_assoc,
      List.rtake_append_of_le_length hl]

private theorem mem_iff_take_append_rtake (hk : k ≠ 0)
    (h : Semigroup.IsLocallyTrivial L.SyntacticSemigroup k) {w : List α} (hw : k ≤ w.length) :
    w ∈ L ↔ w.take k ++ w.rtake k ∈ L := by
  obtain ⟨p, hp⟩ := exists_toList_toFreeMonoid_eq (w := w.take k) (by simp; omega)
  obtain ⟨s, hs⟩ := exists_toList_toFreeMonoid_eq (w := w.rtake k) (by simp; omega)
  obtain ⟨u, hu⟩ := exists_toList_toFreeMonoid_eq (w := w) (by omega)
  obtain ⟨v, hv⟩ := exists_toList_toFreeMonoid_eq (w := w.drop k ++ w ++ w.rdrop k)
    (by simp; omega)
  have hpm := Semigroup.map_mem_longProducts L.toSyntacticSemigroup (w := p) (k := k) <| by
    rw [← length_toList_toFreeMonoid, hp]; simp; omega
  have hsm := Semigroup.map_mem_longProducts L.toSyntacticSemigroup (w := s) (k := k) <| by
    rw [← length_toList_toFreeMonoid, hs]; simp; omega
  have hum := Semigroup.map_mem_longProducts L.toSyntacticSemigroup (w := u) (k := k) <| by
    rw [← length_toList_toFreeMonoid, hu]; exact hw
  -- `w` is equivalent to `w w w`, whose middle may be dropped down to the two windows.
  have h₁ : L.toSyntacticSemigroup u = L.toSyntacticSemigroup (u * u * u) := by
    rw [map_mul, map_mul]; exact (h _ hum _).symm
  have h₂ : L.toSyntacticSemigroup (p * v * s) = L.toSyntacticSemigroup (p * s) := by
    simp only [map_mul]; exact h.mul_mul_eq_mul hpm hsm _
  replace h₁ := Con.mem_iff_of_syntactic (toSyntacticSemigroup_eq_iff.1 h₁)
  replace h₂ := Con.mem_iff_of_syntactic (toSyntacticSemigroup_eq_iff.1 h₂)
  simp only [mem_nonemptyWords, map_mul, FreeMonoid.toList_mul, hp, hv, hs, hu] at h₁ h₂
  have hw' : w.take k ++ (w.drop k ++ w ++ w.rdrop k) ++ w.rtake k = w ++ w ++ w := by
    simp only [List.append_assoc]
    rw [List.rdrop_append_rtake, ← List.append_assoc (w.take k), List.take_append_drop]
  rw [h₁, ← h₂, hw']

/-- For `k ≠ 0`, a language is generalized `k`-definite exactly when its syntactic semigroup is
locally `k`-trivial: a word of length `k` or more is equivalent to its prefix of length `k`
followed by its suffix of length `k`. -/
theorem isGeneralizedDefinite_iff_syntacticSemigroup (hk : k ≠ 0) :
    L.IsGeneralizedDefinite k ↔ Semigroup.IsLocallyTrivial L.SyntacticSemigroup k := by
  refine ⟨IsGeneralizedDefinite.syntacticSemigroup, fun h a b hl hr ↦ ?_⟩
  by_cases hab : k ≤ a.length ∧ k ≤ b.length
  · rw [mem_iff_take_append_rtake hk h hab.1, mem_iff_take_append_rtake hk h hab.2, hl, hr]
  · rcases not_and_or.1 hab with h' | h'
    · rw [List.eq_of_take_eq_of_length_lt hl (not_le.1 h')]
    · rw [List.eq_of_take_eq_of_length_lt hl.symm (not_le.1 h')]

/-! ### Idempotents

An idempotent of the syntactic semigroup is a product of arbitrarily many elements, so it
satisfies the equation of the class at every window. -/

/-- In the syntactic semigroup of a definite language every idempotent is a right zero. -/
theorem IsDefinite.mul_eq_of_isIdempotentElem (h : L.IsDefinite k) {e : L.SyntacticSemigroup}
    (he : IsIdempotentElem e) (s : L.SyntacticSemigroup) : s * e = e :=
  (isDefinite_iff_syntacticSemigroup k.succ_ne_zero).1 (h.mono k.le_succ) e
    (he.mem_longProducts _) s

/-- In the syntactic semigroup of a reverse definite language every idempotent is a left zero. -/
theorem IsReverseDefinite.mul_eq_of_isIdempotentElem (h : L.IsReverseDefinite k)
    {e : L.SyntacticSemigroup} (he : IsIdempotentElem e) (s : L.SyntacticSemigroup) : e * s = e :=
  (isReverseDefinite_iff_syntacticSemigroup k.succ_ne_zero).1 (h.mono k.le_succ) e
    (he.mem_longProducts _) s

/-- In the syntactic semigroup of a generalized definite language every idempotent `e` satisfies
`e * s * e = e`. -/
theorem IsGeneralizedDefinite.mul_mul_eq_of_isIdempotentElem (h : L.IsGeneralizedDefinite k)
    {e : L.SyntacticSemigroup} (he : IsIdempotentElem e) (s : L.SyntacticSemigroup) :
    e * s * e = e :=
  h.syntacticSemigroup e (he.mem_longProducts _) s

end Language

/-! ### The varieties -/

namespace Semigroup

open Language

variable {α : Type u} [Finite α] {L : Language α}

/-- Over a finite alphabet the languages of the pseudovariety of definite semigroups are the
definite languages. -/
theorem mem_languages_definiteVariety :
    L ∈ definiteVariety.languages α ↔ ∃ k, L.IsDefinite k :=
  ⟨fun ⟨_, k, h⟩ ↦ ⟨k + 1, (isDefinite_iff_syntacticSemigroup k.succ_ne_zero).2 (h.mono k.le_succ)⟩,
    fun ⟨k, h⟩ ↦ ⟨h.isRegular.finite_syntacticSemigroup, k + 1,
      (isDefinite_iff_syntacticSemigroup k.succ_ne_zero).1 (h.mono k.le_succ)⟩⟩

/-- Over a finite alphabet the languages of the pseudovariety of reverse definite semigroups are
the reverse definite languages. -/
theorem mem_languages_reverseDefiniteVariety :
    L ∈ reverseDefiniteVariety.languages α ↔ ∃ k, L.IsReverseDefinite k :=
  ⟨fun ⟨_, k, h⟩ ↦
      ⟨k + 1, (isReverseDefinite_iff_syntacticSemigroup k.succ_ne_zero).2 (h.mono k.le_succ)⟩,
    fun ⟨k, h⟩ ↦ ⟨h.isRegular.finite_syntacticSemigroup, k + 1,
      (isReverseDefinite_iff_syntacticSemigroup k.succ_ne_zero).1 (h.mono k.le_succ)⟩⟩

/-- Over a finite alphabet the languages of the pseudovariety of locally trivial semigroups are
the generalized definite languages. -/
theorem mem_languages_locallyTrivialVariety :
    L ∈ locallyTrivialVariety.languages α ↔ ∃ k, L.IsGeneralizedDefinite k :=
  ⟨fun ⟨_, k, h⟩ ↦
      ⟨k + 1, (isGeneralizedDefinite_iff_syntacticSemigroup k.succ_ne_zero).2 (h.mono k.le_succ)⟩,
    fun ⟨k, h⟩ ↦ ⟨h.isRegular.finite_syntacticSemigroup, k, h.syntacticSemigroup⟩⟩

/-- Over a finite alphabet the languages of the pseudovariety of nilpotent semigroups, the meet of
the definite and the reverse definite ones, are the finite and the cofinite languages. -/
theorem mem_languages_definiteVariety_inf_reverseDefiniteVariety :
    L ∈ (definiteVariety ⊓ reverseDefiniteVariety).languages α ↔ L.IsFiniteOrCofinite := by
  rw [Pseudovariety.mem_languages, Pseudovariety.mem_inf, ← Pseudovariety.mem_languages,
    ← Pseudovariety.mem_languages, mem_languages_definiteVariety,
    mem_languages_reverseDefiniteVariety,
    isFiniteOrCofinite_iff_exists_isDefinite_and_isReverseDefinite]
  exact ⟨fun ⟨⟨k, hD⟩, k', hR⟩ ↦ ⟨max k k', hD.mono (le_max_left _ _), hR.mono (le_max_right _ _)⟩,
    fun ⟨k, hD, hR⟩ ↦ ⟨⟨k, hD⟩, k, hR⟩⟩

end Semigroup

namespace Language

variable {α : Type u} [Finite α] {L : Language α}

/-- Over a finite alphabet a language is definite exactly when its syntactic semigroup is finite
and its idempotents are right zeros. -/
theorem exists_isDefinite_iff_forall_isIdempotentElem :
    (∃ k, L.IsDefinite k) ↔ Finite L.SyntacticSemigroup ∧
      ∀ e : L.SyntacticSemigroup, IsIdempotentElem e → ∀ s, s * e = e :=
  Semigroup.mem_languages_definiteVariety.symm.trans <|
    and_congr_right fun _ ↦ Semigroup.exists_isDefinite_iff

/-- Over a finite alphabet a language is reverse definite exactly when its syntactic semigroup is
finite and its idempotents are left zeros. -/
theorem exists_isReverseDefinite_iff_forall_isIdempotentElem :
    (∃ k, L.IsReverseDefinite k) ↔ Finite L.SyntacticSemigroup ∧
      ∀ e : L.SyntacticSemigroup, IsIdempotentElem e → ∀ s, e * s = e :=
  Semigroup.mem_languages_reverseDefiniteVariety.symm.trans <|
    and_congr_right fun _ ↦ Semigroup.exists_isReverseDefinite_iff

/-- Over a finite alphabet a language is generalized definite exactly when its syntactic semigroup
is finite and its idempotents `e` satisfy `e * s * e = e`. -/
theorem exists_isGeneralizedDefinite_iff_forall_isIdempotentElem :
    (∃ k, L.IsGeneralizedDefinite k) ↔ Finite L.SyntacticSemigroup ∧
      ∀ e : L.SyntacticSemigroup, IsIdempotentElem e → ∀ s, e * s * e = e :=
  Semigroup.mem_languages_locallyTrivialVariety.symm.trans <|
    and_congr_right fun _ ↦ Semigroup.exists_isLocallyTrivial_iff

end Language
