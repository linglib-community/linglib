/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.SetTheory.Cardinal.NatCard
public import Mathlib.Data.Sym.Card

/-!
# The multiset of values of a function on a finite type

A function `f : α → γ` on a finite type takes `Fintype.card α` values counted with multiplicity, so
its values form an element `Sym.ofFun f` of `Sym γ (Fintype.card α)`. Every multiset of that size
arises in this way, and two functions have the same multiset of values if and only if they differ by
a permutation of `α`.

## Main definitions

* `Sym.ofFun`: the multiset of values of a function on a finite type.

## Main results

* `Sym.ofFun_surjective`: every multiset of the right size is the multiset of values of a function.
* `Sym.ofFun_eq_ofFun_iff`: two functions have the same multiset of values if and only if they
  differ by a permutation of their domain.

[UPSTREAM]
-/

@[expose] public section

namespace Sym

variable {α γ : Type*} [Fintype α]

/-- The multiset of values of a function on a finite type. -/
def ofFun (f : α → γ) : Sym γ (Fintype.card α) := .mk (Finset.univ.val.map f) (by simp)

@[simp] theorem coe_ofFun (f : α → γ) : (ofFun f : Multiset γ) = Finset.univ.val.map f := rfl

theorem ofFun_surjective : Function.Surjective (ofFun : (α → γ) → Sym γ (Fintype.card α)) := by
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with | h l
  have e : α ≃ Fin l.length := Fintype.equivFinOfCardEq hs.symm
  refine ⟨l.get ∘ e, Sym.coe_injective ?_⟩
  rw [coe_ofFun, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  simp [Fin.univ_val_map]

theorem ofFun_eq_ofFun_iff {f g : α → γ} :
    ofFun f = ofFun g ↔ ∃ e : Equiv.Perm α, g ∘ e = f := by
  classical
  rw [Equiv.exists_comp_eq_iff, ← Sym.coe_inj]
  simp [Multiset.ext, Multiset.count_map, Set.ncard_eq_toFinset_card', Finset.card_def, eq_comm]

end Sym
