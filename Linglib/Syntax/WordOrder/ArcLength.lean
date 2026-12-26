/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.DependencyGrammar.Basic
public import Linglib.Syntax.WordOrder.Arrangement
public import Linglib.Syntax.WordOrder.Domain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Set.Card

/-!
# Dependency length

The length of a dependency is the distance in words between its head and its dependent. For an
arrangement `σ` of the words of a dependency tree, the total dependency length `σ.totalLength` is
the sum of `Nat.dist (σ v) (σ w)` over the arcs from `v` to `w`. A dependency is at least one word
long, so the total dependency length is at least the number of arcs, with equality exactly when
every dependent stands next to its head.

## Main definitions

* `WordOrder.Arrangement.totalLength`: the sum of the lengths of the arcs.

## Main results

* `WordOrder.Arrangement.totalLength_trans`: an isometry of the positions preserves total
  dependency length. In particular the mirror image of a sentence has the same length
  (`WordOrder.Arrangement.totalLength_mirror`).
* `WordOrder.Arrangement.card_arcs_le_totalLength` and
  `WordOrder.Arrangement.totalLength_eq_card_arcs_iff`: the total dependency length is at least the
  number of arcs, with equality exactly when every dependent stands next to its head.
* `WordOrder.Arrangement.card_arcs_lt_totalLength`: the bound is not attained when a head has two
  dependents on one side.
* `WordOrder.card_domain_pair`: an arc is one shorter than the domain of its two ends.

## References

* [futrell-levy-gibson-2020]
* [gildea-temperley-2007]
* [fedzechkina-chu-jaeger-2018]
-/

@[expose] public section

open DependencyGrammar Finset

variable {n : ℕ}

theorem Fin.dist_rev_rev (v w : Fin n) : Nat.dist v.rev w.rev = Nat.dist v w := by
  have hv := v.isLt
  have hw := w.isLt
  simp only [Nat.dist, Fin.val_rev]
  omega

namespace WordOrder

namespace Arrangement

variable {α : Type*} [Preorder α] [Fintype α] [DecidableRel (α := α) (· ⋖ ·)]
  (σ : Arrangement α n)

/-- The total dependency length of an arrangement is the sum over the arcs of the tree of the
distance between the positions of their ends. -/
def totalLength : ℕ := ∑ p ∈ arcs α, Nat.dist (σ p.1) (σ p.2)

/-! ### Transport -/

theorem totalLength_trans {e : Equiv.Perm (Fin n)}
    (he : ∀ v w : Fin n, Nat.dist (e v) (e w) = Nat.dist v w) :
    Arrangement.totalLength (σ.trans e) = σ.totalLength :=
  sum_congr rfl fun _ _ ↦ he _ _

@[simp] theorem totalLength_mirror : σ.mirror.totalLength = σ.totalLength :=
  σ.totalLength_trans Fin.dist_rev_rev

/-! ### The lower bound -/

variable {σ}

private theorem one_le_dist {p : α × α} (hp : p ∈ arcs α) : 1 ≤ Nat.dist (σ p.1) (σ p.2) :=
  Nat.dist_pos_of_ne (Fin.val_ne_of_ne (σ.injective.ne (mem_arcs.1 hp).ne))

/-- The total dependency length is at least the number of arcs. -/
theorem card_arcs_le_totalLength : #(arcs α) ≤ σ.totalLength :=
  card_eq_sum_ones (arcs α) ▸ sum_le_sum fun _ ↦ one_le_dist

/-- The total dependency length equals the number of arcs exactly when every dependent stands next
to its head. -/
theorem totalLength_eq_card_arcs_iff :
    σ.totalLength = #(arcs α) ↔ ∀ ⦃v w⦄, v ⋖ w → Nat.dist (σ v) (σ w) = 1 := by
  rw [eq_comm, totalLength, card_eq_sum_ones, sum_eq_sum_iff_of_le fun _ ↦ one_le_dist]
  simp [eq_comm]

theorem totalLength_le_totalLength (h : ∀ ⦃v w⦄, v ⋖ w → Nat.dist (σ v) (σ w) = 1)
    (τ : Arrangement α n) : σ.totalLength ≤ τ.totalLength :=
  (totalLength_eq_card_arcs_iff.2 h).trans_le card_arcs_le_totalLength

theorem card_arcs_lt_totalLength {v w₁ w₂ : α} (h₁ : v ⋖ w₁) (h₂ : v ⋖ w₂) (hne : w₁ ≠ w₂)
    (o : σ v < σ w₁ ∧ σ v < σ w₂ ∨ σ w₁ < σ v ∧ σ w₂ < σ v) : #(arcs α) < σ.totalLength := by
  refine card_arcs_le_totalLength.lt_of_ne fun e ↦ hne ?_
  have hd := totalLength_eq_card_arcs_iff.1 e.symm
  have e₁ := hd h₁
  have e₂ := hd h₂
  simp only [Fin.lt_def, Nat.dist] at o e₁ e₂
  exact σ.injective (Fin.ext (by omega))

end Arrangement

/-! ### Arc length and the dependent's phrase -/

/-- The domain of two positions has one position more than the length of an arc between them. -/
theorem card_domain_pair (v w : Fin n) : #(domain {v, w}) = Nat.dist v w + 1 := by
  rw [domain_pair, Fin.card_uIcc]
  simp only [Nat.dist]
  omega

/-- A set of positions inside the domain of two positions, one of them outside the set, has no more
members than the length of an arc between them. -/
theorem ncard_le_dist {s : Set (Fin n)} {v w : Fin n} (hv : v ∉ s) (h : s ⊆ domain {v, w}) :
    s.ncard ≤ Nat.dist v w := by
  have hsub : s ⊆ ↑((domain {v, w}).erase v) := fun x hx ↦
    mem_coe.2 (mem_erase.2 ⟨fun e ↦ hv (e ▸ hx), h hx⟩)
  refine (Set.ncard_le_ncard hsub).trans ?_
  rw [Set.ncard_coe_finset, card_erase_of_mem (subset_domain _ (by simp)), card_domain_pair,
    Nat.add_sub_cancel]

end WordOrder
