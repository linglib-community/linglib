/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.Digraph.Finite
public import Linglib.Syntax.WordOrder.Arrangement
public import Linglib.Syntax.WordOrder.HeadDirection

/-!
# Direction patterns

A direction pattern assigns a head direction to each pair of a head and a dependent. Every linear
arrangement of the words has one, and arrangements that differ only in the order of the
dependents on one side of a head share it.

For a set `C` of pairs of dependencies, the disharmonic pairs are those with two directions, and
the final-over-initial ones are those whose first dependency is head-final and whose second is
head-initial. Let `G` be a digraph of dependencies and `C` its consecutive arcs, in which a
dependent of the first arc heads the second. Then twice the number of final-over-initial pairs is
the number of disharmonic pairs plus, for each head-final dependency from `v` to `w`, the number
of dependents of `w` less the number of heads of `v`. A penalty on final over initial is thus a
penalty on disharmony together with a bias on single dependencies. The bias is towards
head-initial order above a branching dependent, and towards head-final order at a dependency whose
head is a dependent and whose dependent has none.

## Main definitions

* `WordOrder.DirectionPattern`: a direction for each pair of a head and a dependent.
* `WordOrder.Arrangement.headDirection`, `WordOrder.Arrangement.pattern`: the direction that an
  arrangement gives to a pair of a head and a dependent, and to all pairs.
* `WordOrder.DirectionPattern.disharmonic`, `WordOrder.DirectionPattern.finalOverInitial`: the
  pairs of dependencies with two directions, and with the first final and the second initial.

## Main results

* `WordOrder.DirectionPattern.two_mul_card_finalOverInitial_add_sum`: the number of
  final-over-initial pairs as disharmony and a degree-weighted count of head-final dependencies.
* `WordOrder.DirectionPattern.card_finalOverInitial_lt_iff`: a pattern has fewer final-over-initial
  than initial-over-final pairs exactly when its head-final dependencies have fewer dependents
  below them than heads above them.

## Implementation notes

The identities hold for every finite digraph. In a tree the number of heads of `v` is zero at the
root and one elsewhere.

## References

* [biberauer-holmberg-roberts-2014]
* [jing-blasi-bickel-2022]
-/

@[expose] public section

open Finset

namespace WordOrder

/-- An assignment of a head direction to each pair of a head and a dependent. -/
abbrev DirectionPattern (V : Type*) := V × V → HeadDirection

variable {V : Type*}

namespace Arrangement

variable {α : Type*} {n : ℕ} {a : Arrangement α n} {x y : α}

/-- The direction of the head `x` with respect to its dependent `y`. -/
def headDirection (a : Arrangement α n) (x y : α) : HeadDirection := .ofLT (a x) (a y)

@[simp] theorem headDirection_eq_headInitial :
    a.headDirection x y = .headInitial ↔ a.Precedes x y :=
  HeadDirection.ofLT_eq_headInitial

@[simp] theorem headDirection_eq_headFinal :
    a.headDirection x y = .headFinal ↔ ¬ a.Precedes x y :=
  HeadDirection.ofLT_eq_headFinal

theorem headDirection_mirror (h : x ≠ y) :
    a.mirror.headDirection x y = (a.headDirection x y).swap := by
  unfold headDirection
  rw [← HeadDirection.ofLT_swap (a.injective.ne h)]
  simp [mirror, HeadDirection.ofLT]

/-- The direction in `a` of each pair of a head and a dependent. -/
def pattern (a : Arrangement α n) : DirectionPattern α := fun p ↦ a.headDirection p.1 p.2

@[simp] theorem pattern_apply (a : Arrangement α n) (p : α × α) :
    a.pattern p = a.headDirection p.1 p.2 := rfl

end Arrangement

namespace DirectionPattern

variable (d : DirectionPattern V) (C : Finset ((V × V) × (V × V)))

/-- The pattern with every direction reversed. -/
def swap : DirectionPattern V := fun p ↦ (d p).swap

@[simp] theorem swap_apply (p : V × V) : d.swap p = (d p).swap := rfl

@[simp] theorem swap_swap : d.swap.swap = d := funext fun p ↦ (d p).swap_swap

/-- The pairs of dependencies in `C` with two directions. -/
def disharmonic : Finset ((V × V) × (V × V)) := {x ∈ C | d x.1 ≠ d x.2}

/-- The pairs of dependencies in `C` with the first head-final and the second head-initial. -/
def finalOverInitial : Finset ((V × V) × (V × V)) :=
  {x ∈ C | d x.1 = .headFinal ∧ d x.2 = .headInitial}

variable {d C}

@[simp] theorem mem_disharmonic {x : (V × V) × (V × V)} :
    x ∈ d.disharmonic C ↔ x ∈ C ∧ d x.1 ≠ d x.2 := mem_filter

@[simp] theorem mem_finalOverInitial {x : (V × V) × (V × V)} :
    x ∈ d.finalOverInitial C ↔ x ∈ C ∧ d x.1 = .headFinal ∧ d x.2 = .headInitial := mem_filter

@[simp] theorem disharmonic_swap : d.swap.disharmonic C = d.disharmonic C :=
  filter_congr fun _ _ ↦ HeadDirection.swap_injective.ne_iff

variable (d C)

theorem card_finalOverInitial_add_card_finalOverInitial_swap :
    #(d.finalOverInitial C) + #(d.swap.finalOverInitial C) = #(d.disharmonic C) := by
  simp only [finalOverInitial, disharmonic, card_filter, ← sum_add_distrib, swap_apply]
  refine sum_congr rfl fun x _ ↦ ?_
  cases d x.1 <;> cases d x.2 <;> rfl

theorem card_finalOverInitial_add_card_filter :
    #(d.finalOverInitial C) + #{x ∈ C | d x.2 = .headFinal} =
      #(d.swap.finalOverInitial C) + #{x ∈ C | d x.1 = .headFinal} := by
  simp only [finalOverInitial, card_filter, ← sum_add_distrib, swap_apply]
  refine sum_congr rfl fun x _ ↦ ?_
  cases d x.1 <;> cases d x.2 <;> rfl

variable [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

theorem card_filter_consecutiveArcs_fst :
    #{x ∈ G.consecutiveArcs | d x.1 = .headFinal} =
      ∑ p ∈ G.arcs with d p = .headFinal, #(G.outNeighborFinset p.2) := by
  rw [card_filter, G.sum_consecutiveArcs_fst fun p ↦ if d p = .headFinal then 1 else 0,
    sum_filter]
  simp

theorem card_filter_consecutiveArcs_snd :
    #{x ∈ G.consecutiveArcs | d x.2 = .headFinal} =
      ∑ p ∈ G.arcs with d p = .headFinal, #(G.inNeighborFinset p.1) := by
  rw [card_filter, G.sum_consecutiveArcs_snd fun p ↦ if d p = .headFinal then 1 else 0,
    sum_filter]
  simp

/-- Twice the number of final-over-initial pairs is the number of disharmonic pairs, plus for each
head-final dependency the number of dependents of its dependent less the number of heads of its
head. -/
theorem two_mul_card_finalOverInitial_add_sum :
    2 * #(d.finalOverInitial G.consecutiveArcs) +
        ∑ p ∈ G.arcs with d p = .headFinal, #(G.inNeighborFinset p.1) =
      #(d.disharmonic G.consecutiveArcs) +
        ∑ p ∈ G.arcs with d p = .headFinal, #(G.outNeighborFinset p.2) := by
  have h₁ := d.card_finalOverInitial_add_card_finalOverInitial_swap G.consecutiveArcs
  have h₂ := d.card_finalOverInitial_add_card_filter G.consecutiveArcs
  rw [card_filter_consecutiveArcs_fst, card_filter_consecutiveArcs_snd] at h₂
  omega

/-- A pattern has fewer final-over-initial than initial-over-final pairs exactly when its
head-final dependencies have fewer dependents below them than heads above them. -/
theorem card_finalOverInitial_lt_iff :
    #(d.finalOverInitial G.consecutiveArcs) < #(d.swap.finalOverInitial G.consecutiveArcs) ↔
      ∑ p ∈ G.arcs with d p = .headFinal, #(G.outNeighborFinset p.2) <
        ∑ p ∈ G.arcs with d p = .headFinal, #(G.inNeighborFinset p.1) := by
  have h := d.card_finalOverInitial_add_card_filter G.consecutiveArcs
  rw [card_filter_consecutiveArcs_fst, card_filter_consecutiveArcs_snd] at h
  omega

end DirectionPattern

end WordOrder
