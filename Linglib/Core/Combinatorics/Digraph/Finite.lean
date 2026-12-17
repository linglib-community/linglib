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
* `Digraph.arcs`: the arcs, each a pair of a vertex and one of its out-neighbours.
* `Digraph.consecutiveArcs`: the pairs of arcs of which the second starts where the first ends.

## Main results

* `Digraph.sum_consecutiveArcs_fst`, `Digraph.sum_consecutiveArcs_snd`: a sum over consecutive
  arcs of a function of one of the two arcs is a sum over arcs weighted by degree.
-/

@[expose] public section

namespace Digraph

variable {V : Type*} {G : Digraph V} {v w : V}

section Finite

variable [Fintype V] (G) [DecidableRel G.Adj]

/-- The out-neighbours of `v`. -/
def outNeighborFinset (v : V) : Finset V := {w | G.Adj v w}

/-- The in-neighbours of `w`. -/
def inNeighborFinset (w : V) : Finset V := {v | G.Adj v w}

/-- The arcs of a digraph, each a pair of a vertex and one of its out-neighbours. -/
def arcs : Finset (V × V) := {p | G.Adj p.1 p.2}

variable {G}

@[simp] theorem mem_outNeighborFinset : w ∈ G.outNeighborFinset v ↔ G.Adj v w := by
  simp [outNeighborFinset]

@[simp] theorem mem_inNeighborFinset : v ∈ G.inNeighborFinset w ↔ G.Adj v w := by
  simp [inNeighborFinset]

@[simp] theorem mem_arcs {p : V × V} : p ∈ G.arcs ↔ G.Adj p.1 p.2 := by simp [arcs]

theorem card_arcs : G.arcs.card = ∑ v, (G.outNeighborFinset v).card := by
  simp only [arcs, outNeighborFinset, Finset.card_filter, Fintype.sum_prod_type]

variable (G) [DecidableEq V]

/-- The pairs of arcs of which the second starts where the first ends. -/
def consecutiveArcs : Finset ((V × V) × (V × V)) := {x ∈ G.arcs ×ˢ G.arcs | x.1.2 = x.2.1}

theorem consecutiveArcs_subset : G.consecutiveArcs ⊆ G.arcs ×ˢ G.arcs := Finset.filter_subset _ _

variable {M : Type*} [AddCommMonoid M] (f : V × V → M)

theorem sum_consecutiveArcs_fst :
    ∑ x ∈ G.consecutiveArcs, f x.1 = ∑ p ∈ G.arcs, (G.outNeighborFinset p.2).card • f p := by
  rw [consecutiveArcs, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_filter]
  dsimp only
  rw [Finset.sum_const]
  congr 1
  refine Finset.card_bij' (fun q _ ↦ q.2) (fun w _ ↦ (p.2, w)) ?_ ?_ ?_ ?_ <;> aesop

theorem sum_consecutiveArcs_snd :
    ∑ x ∈ G.consecutiveArcs, f x.2 = ∑ p ∈ G.arcs, (G.inNeighborFinset p.1).card • f p := by
  rw [consecutiveArcs, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_filter]
  dsimp only
  rw [Finset.sum_const]
  congr 1
  refine Finset.card_bij' (fun q _ ↦ q.1) (fun v _ ↦ (v, p.1)) ?_ ?_ ?_ ?_ <;> aesop

end Finite

end Digraph
