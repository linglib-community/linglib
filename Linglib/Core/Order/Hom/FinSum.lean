/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Sum.Order
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Fin.Basic

/-!
# The lexicographic sum of two finite ordinals

The elements of `Fin m` followed by those of `Fin n` are the elements of `Fin (m + n)`, in order.
This is the order isomorphism that `finSumFinEquiv` underlies.

## Main definitions

* `Fin.sumLexOrderIso`: the order isomorphism from `Fin m ⊕ₗ Fin n` to `Fin (m + n)`.
-/

@[expose] public section

open Sum

/-- The elements of `Fin m` followed by those of `Fin n` are the elements of `Fin (m + n)`. -/
def Fin.sumLexOrderIso (m n : ℕ) : Fin m ⊕ₗ Fin n ≃o Fin (m + n) where
  toEquiv := ofLex.trans finSumFinEquiv
  map_rel_iff' {a b} := by
    obtain ⟨a, rfl⟩ := toLex.surjective a
    obtain ⟨b, rfl⟩ := toLex.surjective b
    rcases a with a | a <;> rcases b with b | b
    · exact (Fin.castAddOrderEmb n).le_iff_le.trans Lex.inl_le_inl_iff.symm
    · exact iff_of_true (Fin.le_def.2 (by simp; omega)) (Lex.inl_le_inr a b)
    · exact iff_of_false (fun h ↦ by have := Fin.le_def.1 h; simp at this; omega) Lex.not_inr_le_inl
    · exact (Fin.natAdd_le_natAdd_iff m).trans Lex.inr_le_inr_iff.symm
