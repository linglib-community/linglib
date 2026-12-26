/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite neighbourhoods and arcs of a digraph

For a digraph with decidable adjacency on a finite vertex type, this file defines the finite sets
of out-neighbours and of in-neighbours of a vertex and the finite set of arcs, as
`SimpleGraph.neighborFinset` and `SimpleGraph.edgeFinset` do for a simple graph.

## Main definitions

* `Digraph.outNeighborFinset`, `Digraph.inNeighborFinset`: the vertices a vertex has an arc to,
  and those that have an arc to it.
* `Digraph.rootFinset`: the vertices without an in-neighbour.
* `Digraph.arcs`: the arcs, each a pair of a vertex and one of its out-neighbours.
* `Digraph.ofArcs`: the digraph with the listed arcs.
* `Digraph.treelet`: a vertex with its out-neighbours.
* `Digraph.consecutiveArcs`: the pairs of arcs of which the second starts where the first ends.

## Main results

* `Digraph.prod_consecutiveArcs_fst`, `Digraph.prod_consecutiveArcs_snd`: a product over
  consecutive arcs of a function of one of the two arcs is a product over arcs of its powers by
  degree, and likewise for sums.
-/

@[expose] public section

namespace Digraph

variable {V : Type*} {G : Digraph V} {v w : V}

/-- The digraph whose arcs are the listed pairs. -/
def ofArcs [DecidableEq V] (arcs : List (V × V)) : Digraph V where
  Adj v w := (v, w) ∈ arcs

@[simp] theorem ofArcs_adj [DecidableEq V] {arcs : List (V × V)} {v w : V} :
    (ofArcs arcs).Adj v w ↔ (v, w) ∈ arcs := Iff.rfl

instance [DecidableEq V] (arcs : List (V × V)) : DecidableRel (ofArcs arcs).Adj :=
  fun v w ↦ inferInstanceAs (Decidable ((v, w) ∈ arcs))

section Finite

variable [Fintype V] (G) [DecidableRel G.Adj]

/-- The out-neighbours of `v`. -/
def outNeighborFinset (v : V) : Finset V := {w | G.Adj v w}

/-- The in-neighbours of `w`. -/
def inNeighborFinset (w : V) : Finset V := {v | G.Adj v w}

/-- The roots of a digraph, the vertices without an in-neighbour. -/
def rootFinset : Finset V := {w | ∀ v, ¬ G.Adj v w}

/-- The arcs of a digraph, each a pair of a vertex and one of its out-neighbours. -/
def arcs : Finset (V × V) := {p | G.Adj p.1 p.2}

variable {G}

@[simp] theorem mem_outNeighborFinset : w ∈ G.outNeighborFinset v ↔ G.Adj v w := by
  simp [outNeighborFinset]

@[simp] theorem mem_inNeighborFinset : v ∈ G.inNeighborFinset w ↔ G.Adj v w := by
  simp [inNeighborFinset]

@[simp] theorem mem_rootFinset : w ∈ G.rootFinset ↔ ∀ v, ¬ G.Adj v w := by simp [rootFinset]

@[simp] theorem mem_arcs {p : V × V} : p ∈ G.arcs ↔ G.Adj p.1 p.2 := by simp [arcs]

theorem card_arcs : G.arcs.card = ∑ v, (G.outNeighborFinset v).card := by
  simp only [arcs, outNeighborFinset, Finset.card_filter, Fintype.sum_prod_type]

variable (G) [DecidableEq V]

/-- The treelet of a vertex: the vertex with its out-neighbours. -/
def treelet (v : V) : Finset V := insert v (G.outNeighborFinset v)

variable {G} in
@[simp] theorem mem_treelet : w ∈ G.treelet v ↔ w = v ∨ G.Adj v w := by simp [treelet]

variable {G} in
theorem card_treelet (h : ¬ G.Adj v v) : (G.treelet v).card = (G.outNeighborFinset v).card + 1 :=
  Finset.card_insert_of_notMem (by simpa using h)

/-- The pairs of arcs of which the second starts where the first ends. -/
def consecutiveArcs : Finset ((V × V) × (V × V)) := {x ∈ G.arcs ×ˢ G.arcs | x.1.2 = x.2.1}

theorem consecutiveArcs_subset : G.consecutiveArcs ⊆ G.arcs ×ˢ G.arcs := Finset.filter_subset _ _

variable {M : Type*} [CommMonoid M] (f : V × V → M)

@[to_additive]
theorem prod_consecutiveArcs_fst :
    ∏ x ∈ G.consecutiveArcs, f x.1 = ∏ p ∈ G.arcs, f p ^ (G.outNeighborFinset p.2).card := by
  rw [consecutiveArcs, Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← Finset.prod_filter]
  dsimp only
  rw [Finset.prod_const]
  congr 1
  refine Finset.card_bij' (fun q _ ↦ q.2) (fun w _ ↦ (p.2, w)) ?_ ?_ ?_ ?_ <;> aesop

@[to_additive]
theorem prod_consecutiveArcs_snd :
    ∏ x ∈ G.consecutiveArcs, f x.2 = ∏ p ∈ G.arcs, f p ^ (G.inNeighborFinset p.1).card := by
  rw [consecutiveArcs, Finset.prod_filter, Finset.prod_product_right]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← Finset.prod_filter]
  dsimp only
  rw [Finset.prod_const]
  congr 1
  refine Finset.card_bij' (fun q _ ↦ q.1) (fun v _ ↦ (v, p.1)) ?_ ?_ ?_ ?_ <;> aesop

end Finite

end Digraph
