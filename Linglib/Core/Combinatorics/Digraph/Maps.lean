/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Fin.Basic

/-!
# Maps between digraphs

This file defines the pullback of a digraph along a function between vertex types. For a digraph
`G` on `W` and a function `f : V → W`, the digraph `G.comap f` on `V` has an arc from `a` to `b`
when `G` has an arc from `f a` to `f b`. It is the analogue of `SimpleGraph.comap`. The mirror
image of a digraph on `Fin n` is its pullback along the reversal of `Fin n`.

## Main definitions

* `Digraph.comap`: the pullback of a digraph along a function.
* `Digraph.mirror`: the mirror image of a digraph on `Fin n`.

## Implementation notes

Transport of a digraph along an equivalence `e` is written as the pullback along `e.symm`, so that
the adjacency of the transported digraph unfolds to the adjacency of the original and is decidable
by evaluation.
-/

@[expose] public section

namespace Digraph

variable {V W X : Type*}

/-- `G.comap f` is the digraph on `V` in which `a` is adjacent to `b` when `f a` is adjacent to
`f b` in `G`. -/
protected def comap (f : V → W) (G : Digraph W) : Digraph V where
  Adj a b := G.Adj (f a) (f b)

@[simp] theorem comap_adj {f : V → W} {G : Digraph W} {a b : V} :
    (G.comap f).Adj a b ↔ G.Adj (f a) (f b) := Iff.rfl

@[simp] theorem comap_id (G : Digraph V) : G.comap id = G := rfl

theorem comap_comap (f : V → W) (g : W → X) (G : Digraph X) :
    (G.comap g).comap f = G.comap (g ∘ f) := rfl

instance (f : V → W) (G : Digraph W) [DecidableRel G.Adj] : DecidableRel (G.comap f).Adj :=
  fun a b ↦ ‹DecidableRel G.Adj› (f a) (f b)

theorem comap_monotone (f : V → W) : Monotone (Digraph.comap f) := fun _ _ h _ _ hab ↦ h hab

instance [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] :
    DecidableRel G.toSimpleGraphInclusive.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ (G.Adj a b ∨ G.Adj b a)))

theorem toSimpleGraphInclusive_comap {f : V → W} (hf : Function.Injective f) (G : Digraph W) :
    (G.comap f).toSimpleGraphInclusive = G.toSimpleGraphInclusive.comap f := by
  ext a b
  simp [toSimpleGraphInclusive, hf.ne_iff]

/-! ### The mirror image -/

section Mirror

variable {n : ℕ}

/-- The mirror image of a digraph on `Fin n`, read from the last vertex to the first. -/
def mirror (G : Digraph (Fin n)) : Digraph (Fin n) := G.comap Fin.rev

@[simp] theorem mirror_adj (G : Digraph (Fin n)) (v w : Fin n) :
    G.mirror.Adj v w ↔ G.Adj v.rev w.rev := Iff.rfl

instance (G : Digraph (Fin n)) [DecidableRel G.Adj] : DecidableRel G.mirror.Adj :=
  inferInstanceAs (DecidableRel (G.comap _).Adj)

@[simp] theorem mirror_mirror (G : Digraph (Fin n)) : G.mirror.mirror = G :=
  Digraph.ext (by ext; simp)

theorem mirror_involutive : Function.Involutive (mirror (n := n)) := mirror_mirror

end Mirror

end Digraph
