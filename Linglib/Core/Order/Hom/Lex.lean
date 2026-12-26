/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Sum.Order
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Maps out of a lexicographic sum

This file supplements `Mathlib.Order.Hom.Lex`. In the lexicographic sum `α ⊕ₗ β` the elements of
`α` all come before those of `β`, and each summand is an unbroken stretch of the sum. A map out of
the sum is strictly monotone exactly when it is so on each summand and sends the first below the
second. When both summands are finite ordinals the sum is again one, `Fin m ⊕ₗ Fin n ≃o Fin (m +
n)`.

## Main definitions

* `Fin.sumLexOrderIso`: the order isomorphism from `Fin m ⊕ₗ Fin n` to `Fin (m + n)`.

## Main results

* `Sum.Lex.strictMono_iff`: strict monotonicity, summand by summand.
-/

@[expose] public section

open Sum Set

namespace Sum.Lex

variable {α β γ : Type*}

theorem strictMono_iff [Preorder α] [Preorder β] [Preorder γ] {f : α ⊕ₗ β → γ} :
    StrictMono f ↔ StrictMono (fun a ↦ f (inlₗ a)) ∧ StrictMono (fun b ↦ f (inrₗ b)) ∧
      ∀ a b, f (inlₗ a) < f (inrₗ b) := by
  refine ⟨fun h ↦ ⟨h.comp inl_strictMono, h.comp inr_strictMono, fun a b ↦ h (inl_lt_inr a b)⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  rintro (a | a) (b | b) hab
  exacts [h₁ (inl_lt_inl_iff.1 hab), h₃ a b, (not_inr_lt_inl hab).elim, h₂ (inr_lt_inr_iff.1 hab)]

theorem range_eq (f : α ⊕ₗ β → γ) :
    range f = range (fun a ↦ f (inlₗ a)) ∪ range fun b ↦ f (inrₗ b) := by
  ext x
  constructor
  · rintro ⟨a | a, rfl⟩
    exacts [.inl ⟨a, rfl⟩, .inr ⟨a, rfl⟩]
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩) <;> exact ⟨_, rfl⟩

theorem ordConnected_range_inl [Preorder α] [Preorder β] :
    (range fun a : α ↦ (inlₗ a : α ⊕ₗ β)).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ (z | z) hz
  exacts [⟨z, rfl⟩, (not_inr_le_inl hz.2).elim]

theorem ordConnected_range_inr [Preorder α] [Preorder β] :
    (range fun b : β ↦ (inrₗ b : α ⊕ₗ β)).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ (z | z) hz
  exacts [(not_inr_le_inl hz.1).elim, ⟨z, rfl⟩]

end Sum.Lex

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
