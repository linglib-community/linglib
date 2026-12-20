/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Tactic.Ring

/-!
# Pairs of edges sharing no vertex

Two edges of a graph are adjacent in its line graph when they share a vertex, so the pairs of
edges sharing no vertex are the edges of the complement of the line graph. A vertex of degree `k`
hosts `k.choose 2` pairs of edges, and two distinct edges meet in at most one vertex, so the
pairs sharing no vertex are counted from the number of edges and the degrees.

In a tree on `n` vertices the count is fixed by `n` and the sum of the squared degrees. That sum
ranges between `4 n - 6`, its value on a path, and `n (n - 1)`, its value on a star.

## Main definitions

* `SimpleGraph.disjointEdgePairs`: the number of pairs of edges sharing no vertex.

## Main statements

* `SimpleGraph.disjointEdgePairs_add_sum_choose_degree`: the pairs of edges sharing no vertex
  and the pairs meeting at a vertex are all the pairs of edges.
* `SimpleGraph.Iso.disjointEdgePairs_eq`: isomorphic graphs have equally many.
* `SimpleGraph.IsTree.le_sum_degree_sq`, `SimpleGraph.IsTree.sum_degree_sq_le`: the range of the
  sum of the squared degrees of a tree.

## Implementation notes

The count is `Set.ncard` of the edge set of `G.lineGraphᶜ`, which needs no finiteness or
decidability to state. For a finite graph, `SimpleGraph.two_mul_disjointEdgePairs` restates it
as a count in `G.edgeFinset ×ˢ G.edgeFinset`, where each pair occurs in both orders.

## References

* [ferrer-i-cancho-2013]
-/

@[expose] public section

open Finset Equiv

namespace SimpleGraph

/-! ### Pairs of edges sharing no vertex -/

section DisjointEdgePairs

variable {V V' : Type*} (G : SimpleGraph V) {G' : SimpleGraph V'}

/-- The number of unordered pairs of edges sharing no vertex: the edges of the complement of the
line graph. -/
noncomputable def disjointEdgePairs : ℕ := G.lineGraphᶜ.edgeSet.ncard

variable {G}

theorem lineGraph_compl_adj {e f : G.edgeSet} :
    G.lineGraphᶜ.Adj e f ↔ ∀ v ∈ (e : Sym2 V), v ∉ (f : Sym2 V) := by
  rw [compl_adj, lineGraph_adj_iff_exists]
  refine ⟨fun h v hv hv' ↦ h.2 ⟨h.1, v, hv, hv'⟩, fun h ↦ ⟨?_, fun h' ↦ ?_⟩⟩
  · rintro rfl
    exact h _ (Sym2.out_fst_mem _) (Sym2.out_fst_mem _)
  · obtain ⟨-, v, hv, hv'⟩ := h'
    exact h v hv hv'

/-- Isomorphic graphs have the same number of pairs of edges sharing no vertex. -/
theorem Iso.disjointEdgePairs_eq (f : G ≃g G') : G.disjointEdgePairs = G'.disjointEdgePairs := by
  let g : G.lineGraphᶜ ≃g G'.lineGraphᶜ :=
    ⟨f.lineGraph.toEquiv, fun {a b} ↦ by
      rw [compl_adj, compl_adj]
      exact and_congr f.lineGraph.injective.ne_iff (not_congr f.lineGraph.map_rel_iff)⟩
  rw [disjointEdgePairs, disjointEdgePairs, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr g.mapEdgeSet

theorem disjointEdgePairs_comap (σ : Perm V) :
    (G.comap σ).disjointEdgePairs = G.disjointEdgePairs :=
  (Iso.comap σ G).disjointEdgePairs_eq

theorem disjointEdgePairs_eq_zero_of_forall_adj {h : V}
    (hh : ∀ ⦃a b⦄, G.Adj a b → a = h ∨ b = h) : G.disjointEdgePairs = 0 := by
  have hbot : G.lineGraphᶜ = ⊥ := by
    ext ⟨e, he⟩ ⟨f, hf⟩
    simp only [lineGraph_compl_adj, bot_adj, iff_false]
    induction e with | mk a b
    induction f with | mk c d
    intro H
    rcases hh he with rfl | rfl <;> rcases hh hf with rfl | rfl <;> simp at H
  rw [disjointEdgePairs, hbot, edgeSet_bot, Set.ncard_empty]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- A pair of edges sharing no vertex occurs twice among the ordered pairs of edges. -/
theorem two_mul_disjointEdgePairs :
    2 * G.disjointEdgePairs = #{p ∈ G.edgeFinset ×ˢ G.edgeFinset | ∀ v ∈ p.1, v ∉ p.2} := by
  classical
  rw [disjointEdgePairs, Set.ncard_eq_toFinset_card']
  refine (two_mul_card_edgeFinset _).trans (card_bij (fun p _ ↦ (↑p.1, ↑p.2)) ?_ ?_ ?_)
  · rintro ⟨e, f⟩ h
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_edgeFinset.2 e.2, mem_edgeFinset.2 f.2⟩,
      lineGraph_compl_adj.1 (mem_filter.1 h).2⟩
  · rintro ⟨e, f⟩ - ⟨e', f'⟩ - h
    simpa [Prod.ext_iff, Subtype.ext_iff] using h
  · rintro ⟨e, f⟩ h
    simp only [mem_filter, mem_product, mem_edgeFinset] at h
    exact ⟨(⟨e, h.1.1⟩, ⟨f, h.1.2⟩), mem_filter.2 ⟨mem_univ _, lineGraph_compl_adj.2 h.2⟩, rfl⟩

private theorem card_inter_add {p : Sym2 V × Sym2 V} (hp : p ∈ G.edgeFinset ×ˢ G.edgeFinset) :
    #{v | v ∈ p.1 ∧ v ∈ p.2} + (if ∀ v ∈ p.1, v ∉ p.2 then 1 else 0) =
      1 + if p.1 = p.2 then 1 else 0 := by
  obtain ⟨e, f⟩ := p
  induction e with | mk a b
  induction f with | mk c d
  simp only [mem_product, mem_edgeFinset, mem_edgeSet] at hp
  have hab := hp.1.ne
  have hcd := hp.2.ne
  rw [show ({v | v ∈ s(a, b) ∧ v ∈ s(c, d)} : Finset V) = {v ∈ ({a, b} : Finset V) | v ∈ s(c, d)}
    by ext; simp, card_filter, sum_pair hab]
  simp only [Sym2.mem_iff, Sym2.eq_iff]
  grind

/-- Twice the pairs of edges sharing no vertex and the sum of the squared degrees make
`m (m + 1)` for `m` edges: a pair of distinct edges meets in at most one vertex, and an edge meets
itself in two. -/
theorem two_mul_disjointEdgePairs_add_sum_degree_sq :
    2 * G.disjointEdgePairs + ∑ v, G.degree v ^ 2 = #G.edgeFinset * (#G.edgeFinset + 1) := by
  have h := sum_congr rfl fun p hp ↦ card_inter_add (G := G) hp
  have hdeg : ∑ p ∈ G.edgeFinset ×ˢ G.edgeFinset, #{v | v ∈ p.1 ∧ v ∈ p.2} =
      ∑ v, G.degree v ^ 2 := by
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← card_filter, filter_product (v ∈ ·) (v ∈ ·), card_product, ← incidenceFinset_eq_filter,
      card_incidenceFinset_eq_degree, sq]
  have hdiag : #{p ∈ G.edgeFinset ×ˢ G.edgeFinset | p.1 = p.2} = #G.edgeFinset := by
    refine (congrArg card (ext fun p ↦ ?_)).trans (diag_card G.edgeFinset)
    simp only [mem_filter, mem_product, mem_diag]
    grind
  rw [sum_add_distrib, sum_add_distrib, hdeg, ← card_filter, ← two_mul_disjointEdgePairs,
    ← card_filter, hdiag, sum_const, smul_eq_mul, mul_one, card_product] at h
  rw [mul_add, mul_one]
  omega

private theorem sq_eq_two_mul_choose_add (k : ℕ) : k ^ 2 = 2 * k.choose 2 + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]; grind

/-- The pairs of edges sharing no vertex are all the pairs of edges but those meeting at a
vertex, of which a vertex of degree `k` hosts `k.choose 2`. -/
theorem disjointEdgePairs_add_sum_choose_degree :
    G.disjointEdgePairs + ∑ v, (G.degree v).choose 2 = (#G.edgeFinset).choose 2 := by
  have h := two_mul_disjointEdgePairs_add_sum_degree_sq (G := G)
  have hd := G.sum_degrees_eq_twice_card_edges
  simp only [sq_eq_two_mul_choose_add, sum_add_distrib, ← mul_sum] at h
  rw [mul_add, mul_one, ← sq, sq_eq_two_mul_choose_add] at h
  omega

end DisjointEdgePairs

/-! ### The sum of the squared degrees -/

section DegreeSq

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem three_mul_le_sq_add_two (k : ℕ) : 3 * k ≤ k ^ 2 + 2 := by
  rcases k with _ | _ | k
  · simp
  · simp
  · have : (k + 1 + 1) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
    omega

/-- Six times the number of edges is at most the sum of the squared degrees plus twice the number
of vertices, since `3 k ≤ k ^ 2 + 2` for every degree `k`. -/
theorem six_mul_card_edgeFinset_le :
    6 * #G.edgeFinset ≤ ∑ v, G.degree v ^ 2 + 2 * Fintype.card V := by
  have h : ∑ v, 3 * G.degree v ≤ ∑ v, (G.degree v ^ 2 + 2) :=
    sum_le_sum fun v _ ↦ three_mul_le_sq_add_two _
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_const, Finset.card_univ,
    smul_eq_mul] at h
  omega

/-- Equality in `six_mul_card_edgeFinset_le` when every degree is one or two. -/
theorem six_mul_card_edgeFinset_eq (h1 : ∀ v, 1 ≤ G.degree v) (h2 : ∀ v, G.degree v ≤ 2) :
    6 * #G.edgeFinset = ∑ v, G.degree v ^ 2 + 2 * Fintype.card V := by
  have h : ∑ v, 3 * G.degree v = ∑ v, (G.degree v ^ 2 + 2) := sum_congr rfl fun v _ ↦ by
    obtain h | h : G.degree v = 1 ∨ G.degree v = 2 := by have := h1 v; have := h2 v; omega
    all_goals rw [h]; norm_num
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_const, Finset.card_univ,
    smul_eq_mul] at h
  omega

/-- Relabelling the vertices permutes the degrees. -/
theorem sum_degree_sq_comap (σ : Perm V) :
    ∑ v, (G.comap σ).degree v ^ 2 = ∑ v, G.degree v ^ 2 :=
  Fintype.sum_equiv σ _ _ fun v ↦ congrArg (· ^ 2) ((Iso.comap σ G).degree_eq v).symm

namespace IsTree

variable {G} [DecidableEq V] (hG : G.IsTree)
include hG

/-- In a tree, twice the pairs of edges sharing no vertex and the sum of the squared degrees make
`n (n - 1)` for `n` vertices. -/
theorem two_mul_disjointEdgePairs_add_sum_degree_sq :
    2 * G.disjointEdgePairs + ∑ v, G.degree v ^ 2 =
      Fintype.card V * (Fintype.card V - 1) := by
  have hm := hG.card_edgeFinset
  rw [SimpleGraph.two_mul_disjointEdgePairs_add_sum_degree_sq]
  conv_rhs => rw [← hm]
  rw [Nat.add_sub_cancel, mul_comm]

/-- The sum of the squared degrees of a tree is at most its value `n (n - 1)` on a star. -/
theorem sum_degree_sq_le : ∑ v, G.degree v ^ 2 ≤ Fintype.card V * (Fintype.card V - 1) :=
  (Nat.le_add_left _ _).trans_eq hG.two_mul_disjointEdgePairs_add_sum_degree_sq

omit [DecidableEq V] in
/-- The sum of the squared degrees of a tree is at least its value `4 n - 6` on a path. -/
theorem le_sum_degree_sq : 4 * Fintype.card V - 6 ≤ ∑ v, G.degree v ^ 2 := by
  have h := six_mul_card_edgeFinset_le G
  have hm := hG.card_edgeFinset
  omega

/-- A tree whose degrees are at most two, a path, has squared degrees summing to `4 n - 6`. -/
theorem sum_degree_sq_of_degree_le_two (h2 : ∀ v, G.degree v ≤ 2) :
    ∑ v, G.degree v ^ 2 = 4 * Fintype.card V - 6 := by
  have hm := hG.card_edgeFinset
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hn | hn
  · have h := hG.sum_degree_sq_le
    have h0 : Fintype.card V * (Fintype.card V - 1) = 0 := by
      rw [show Fintype.card V - 1 = 0 by omega, mul_zero]
    omega
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 hn
    have h := six_mul_card_edgeFinset_eq G
      (fun v ↦ hG.1.preconnected.degree_pos_of_nontrivial v) h2
    omega

end IsTree

end DegreeSq

end SimpleGraph
