/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Cover

/-!
# Dependency trees

In dependency grammar the structure of a sentence is a set of *dependencies* between its words.
A dependency links a *head* to one of its *dependents*: in *dogs bark loudly*, the verb *bark* is
the head of *dogs* and of *loudly*. Every word but one, the *root*, has exactly one head, and the
dependencies form a tree.

We represent such a tree by the order of *dominance* on its words, in which `v ≤ w` when `w` is
`v` or stands below it in the tree. The root is the least word `⊥`, the head of a word is its
predecessor `Order.pred`, and `v ⋖ w` says that `v` is the head of `w`. The words that `v`
dominates, its *yield*, are the set `Set.Ici v`. The order in which the words are spoken is a
second structure on them, a `WordOrder.Arrangement`.

This file defines the finite set of dependencies, or *arcs*, of a tree, each a pair of a head and
a dependent, and the pairs of consecutive arcs, in which the dependent of the first is the head of
the second.

## Main definitions

* `DependencyGrammar.arcs`: the pairs of a head and one of its dependents.
* `DependencyGrammar.consecutiveArcs`: the pairs of arcs of which the second starts where the first
  ends.

## Main results

* `DependencyGrammar.prod_consecutiveArcs_fst`, `DependencyGrammar.prod_consecutiveArcs_snd`: a
  product over consecutive arcs of a function of one of the two arcs is a product over arcs of its
  powers by degree, and likewise for sums.

## Implementation notes

A tree is a type with the instances `PartialOrder`, `PredOrder` and `OrderBot`, as in
`Mathlib/Order/SuccPred/Tree.lean`. The positions in a `RoseTree` carry these instances, and
`ParentMap` builds such a type from the head of each word. The arcs are defined for any preorder.
Since a word has at most one head, a labelling of the dependencies by relations is a function on
the words.

## References

* [melcuk-1988]
* [kuhlmann-nivre-2006]
* [de-marneffe-nivre-2019]
-/

@[expose] public section

open Finset

namespace DependencyGrammar

variable (α : Type*) [Preorder α] [Fintype α] [DecidableRel (α := α) (· ⋖ ·)]

/-- The arcs of a dependency tree: the pairs of a head and one of its dependents. -/
def arcs : Finset (α × α) := {p | p.1 ⋖ p.2}

variable {α}

@[simp] theorem mem_arcs {p : α × α} : p ∈ arcs α ↔ p.1 ⋖ p.2 := by simp [arcs]

variable [DecidableEq α]

variable (α) in
/-- The pairs of arcs of which the second starts where the first ends. -/
def consecutiveArcs : Finset ((α × α) × (α × α)) := {x ∈ arcs α ×ˢ arcs α | x.1.2 = x.2.1}

theorem consecutiveArcs_subset : consecutiveArcs α ⊆ arcs α ×ˢ arcs α := filter_subset _ _

variable {M : Type*} [CommMonoid M] (f : α × α → M)

@[to_additive]
theorem prod_consecutiveArcs_fst :
    ∏ x ∈ consecutiveArcs α, f x.1 = ∏ p ∈ arcs α, f p ^ #{w | p.2 ⋖ w} := by
  rw [consecutiveArcs, prod_filter, prod_product]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [← prod_filter]
  dsimp only
  rw [prod_const]
  congr 1
  refine card_bij' (fun q _ ↦ q.2) (fun w _ ↦ (p.2, w)) ?_ ?_ ?_ ?_ <;> aesop

@[to_additive]
theorem prod_consecutiveArcs_snd :
    ∏ x ∈ consecutiveArcs α, f x.2 = ∏ p ∈ arcs α, f p ^ #{v | v ⋖ p.1} := by
  rw [consecutiveArcs, prod_filter, prod_product_right]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [← prod_filter]
  dsimp only
  rw [prod_const]
  congr 1
  refine card_bij' (fun q _ ↦ q.1) (fun v _ ↦ (v, p.1)) ?_ ?_ ?_ ?_ <;> aesop

end DependencyGrammar
