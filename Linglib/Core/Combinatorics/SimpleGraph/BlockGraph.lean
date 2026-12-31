/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.SimpleGraph.Induce
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.MeasureTheory.PiSystem

/-!
# Block graphs

A block graph is a graph in which the vertices of every cycle are pairwise adjacent. Equivalently,
each of its blocks, the maximal subgraphs that no single vertex disconnects, is complete. Forests
and complete graphs are block graphs. A cycle of four vertices is not one, with or without a chord.

We show that a graph is a block graph exactly when any two sets of vertices that meet, and that each
induce a connected graph, meet in a set that induces a connected graph. The sets that induce a
connected graph are then a π-system. Any family of sets generates a π-system, its nonempty finite
intersections, so the block graphs are also the graphs whose connected sets arise in this way from
some family of sets.

`[UPSTREAM]` candidate for `Mathlib/Combinatorics/SimpleGraph/`.

## Main definitions

* `SimpleGraph.IsBlockGraph`: the vertices of every cycle are pairwise adjacent.

## Main results

* `SimpleGraph.isPiSystem_induce_connected_iff`: the sets that induce a connected graph are closed
  under nonempty intersection exactly in a block graph.
* `SimpleGraph.exists_generatePiSystem_eq_iff`: they are the nonempty finite intersections of some
  family of sets exactly in a block graph.

## Implementation notes

[harary-1963] calls a graph a block graph if it is the intersection graph of the blocks of some
graph, and shows that these are the graphs whose blocks are complete. Mathlib does not define the
blocks of a graph, so the condition is stated on cycles. [edelman-jamison-1985] state the closure
under intersection for connected graphs, where the empty set is counted as connected and the sets
form a convex geometry.

## References

* [harary-1963]
* [edelman-jamison-1985]
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s t : Set V} {u v : V}

/-- A graph is a block graph if the vertices of every cycle are pairwise adjacent. -/
@[expose] def IsBlockGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → G.IsClique {x | x ∈ c.support}

theorem IsAcyclic.isBlockGraph (hG : G.IsAcyclic) : G.IsBlockGraph :=
  fun _ c hc ↦ (hG c hc).elim

theorem isBlockGraph_top : (⊤ : SimpleGraph V).IsBlockGraph := fun _ _ _ _ _ _ _ h ↦ h

/-- In a block graph two walks with the same ends, one in `s` and one in `t`, have their ends joined
by a walk in `s ∩ t`. -/
private theorem IsBlockGraph.reachable_inter (hG : G.IsBlockGraph) (n : ℕ) :
    ∀ {u v : V} (p q : G.Walk u v), p.length + q.length ≤ n → (∀ x ∈ p.support, x ∈ s) →
      (∀ x ∈ q.support, x ∈ t) →
      ∃ r : G.Walk u v, ∀ x ∈ r.support, x ∈ s ∩ t := by
  classical
  induction n using Nat.strongRec with | ind n ih =>
  intro u v p q hn hp hq
  by_cases! hw : ∃ w, w ∈ p.support ∧ w ∈ q.support ∧ w ≠ u ∧ w ≠ v
  · obtain ⟨w, hwp, hwq, hwu, hwv⟩ := hw
    have h₁ := Walk.length_takeUntil_lt_length hwp hwv
    have h₂ := Walk.length_takeUntil_lt_length hwq hwv
    have h₃ := Walk.length_dropUntil_lt_length hwp hwu
    have h₄ := Walk.length_dropUntil_lt_length hwq hwu
    obtain ⟨r, hr⟩ := ih _ (by omega) (p.takeUntil w hwp) (q.takeUntil w hwq) le_rfl
      (fun x hx ↦ hp x (p.support_takeUntil_subset_support hwp hx))
      (fun x hx ↦ hq x (q.support_takeUntil_subset_support hwq hx))
    obtain ⟨r', hr'⟩ := ih _ (by omega) (p.dropUntil w hwp) (q.dropUntil w hwq) le_rfl
      (fun x hx ↦ hp x (p.support_dropUntil_subset_support hwp hx))
      (fun x hx ↦ hq x (q.support_dropUntil_subset_support hwq hx))
    exact ⟨r.append r', fun x hx ↦ ((Walk.mem_support_append_iff _ _).1 hx).elim (hr x) (hr' x)⟩
  · have hu : u ∈ s ∩ t := ⟨hp u p.start_mem_support, hq u q.start_mem_support⟩
    have hv : v ∈ s ∩ t := ⟨hp v p.end_mem_support, hq v q.end_mem_support⟩
    by_cases huv : u = v
    · subst huv
      exact ⟨.nil, by simpa using hu⟩
    suffices h : G.Adj u v from ⟨h.toWalk, by simp [hu.1, hu.2, hv.1, hv.2]⟩
    by_contra hadj
    have hp' := p.support_bypass_subset_support
    have hq' := q.support_bypass_subset_support
    have h1 : 1 < p.bypass.length := by
      by_contra! h
      obtain hl | hl := Nat.le_one_iff_eq_zero_or_eq_one.1 h
      · exact huv (Walk.eq_of_length_eq_zero hl)
      · exact hadj (Walk.adj_of_length_eq_one hl)
    have hc := p.bypass_isPath.isCycle_append (q.bypass_isPath.reverse) (fun x hx hx' ↦ by
      have h₁ := hw x (hp' (List.mem_of_mem_tail hx))
        (hq' (by simpa using List.mem_of_mem_tail hx'))
      have hxu : x ≠ u := by
        rintro rfl
        have := p.bypass_isPath.support_nodup
        rw [← Walk.cons_tail_support] at this
        exact (List.nodup_cons.1 this).1 hx
      have hxv : x ≠ v := by
        rintro rfl
        have := q.bypass_isPath.reverse.support_nodup
        rw [← Walk.cons_tail_support] at this
        exact (List.nodup_cons.1 this).1 hx'
      exact hxv (h₁ hxu)) (.inl h1)
    exact hadj (hG _ hc (by simp) (by simp [Walk.mem_support_append_iff]) huv)

/-- The sets of vertices that induce a connected graph are closed under nonempty intersection
exactly when the graph is a block graph. -/
theorem isPiSystem_induce_connected_iff :
    IsPiSystem {s : Set V | (G.induce s).Connected} ↔ G.IsBlockGraph := by
  classical
  refine ⟨fun h v c hc x hx y hy hxy ↦ ?_, fun hG s hs t ht hst ↦ ?_⟩
  · have hc' := hc.rotate hx
    set d := c.rotate x hx
    have hy' : y ∈ d.support := by simpa [d] using hy
    have hsupp : {z | z ∈ (d.takeUntil y hy').support} ∩ {z | z ∈ (d.dropUntil y hy').support} =
        {x, y} := by
      have hnd := hc'.support_nodup
      rw [← d.take_spec hy', Walk.tail_support_append, List.nodup_append'] at hnd
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
      · rw [Walk.mem_support_iff] at h1 h2
        rcases h1 with h1 | h1
        · exact .inl h1
        rcases h2 with h2 | h2
        · exact .inr h2
        exact (hnd.2.2 h1 h2).elim
      · rintro (rfl | rfl) <;> simp
    have := h _ (d.takeUntil y hy').connected_induce_support _
      (d.dropUntil y hy').connected_induce_support (hsupp ▸ ⟨x, by simp⟩)
    rw [hsupp] at this
    exact (induce_pair_connected_iff hxy).1 this
  · have := hst.to_subtype
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨p⟩ := hs.preconnected ⟨u, hu.1⟩ ⟨v, hv.1⟩
    obtain ⟨q⟩ := ht.preconnected ⟨u, hu.2⟩ ⟨v, hv.2⟩
    obtain ⟨r, hr⟩ := hG.reachable_inter (s := s) (t := t) _
      (p.map (Embedding.induce s).toHom) (q.map (Embedding.induce t).toHom) le_rfl
      (by simp +contextual) (by simp +contextual)
    exact ⟨r.induce _ hr⟩

/-- Some family of sets has the sets that induce a connected graph as its nonempty finite
intersections exactly when the graph is a block graph. -/
theorem exists_generatePiSystem_eq_iff :
    (∃ Φ : Set (Set V), generatePiSystem Φ = {s | (G.induce s).Connected}) ↔ G.IsBlockGraph := by
  rw [← isPiSystem_induce_connected_iff]
  exact ⟨fun ⟨Φ, hΦ⟩ ↦ hΦ ▸ isPiSystem_generatePiSystem Φ, fun h ↦ ⟨_, generatePiSystem_eq h⟩⟩

end SimpleGraph
