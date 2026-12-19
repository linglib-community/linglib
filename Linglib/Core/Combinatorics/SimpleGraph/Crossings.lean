/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.Enumerative.PermutationPattern
public import Linglib.Core.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Sym2
public import Mathlib.Tactic.Order

/-!
# Crossings of a graph on a linear order

Draw the vertices of a finite graph on a line in the order of a linear order on them, and the edges
as arcs above the line. Two edges cross when their ends alternate, which requires that they share
no vertex. The number of pairs of edges sharing no vertex therefore bounds the crossings under
every order of the vertices.

Averaged over all orders of the vertices, the crossings are a third of the pairs of edges sharing
no vertex: four distinct vertices fall in each of their relative orders equally often, and a third
of the orders alternate the two edges. In a tree the average is fixed by the number of vertices
and the sum of the squared degrees, and it is greatest on a path.

## Main definitions

* `Alternate`: four elements of an order in the order `a < c < b < d`.
* `SimpleGraph.crossings`: the number of pairs of edges whose ends alternate.

## Main statements

* `SimpleGraph.crossings_le_disjointEdgePairs`: crossing edges share no vertex.
* `SimpleGraph.three_mul_sum_crossings_comap`: summed over all relabellings, three times the
  crossings are `n !` times the pairs of edges sharing no vertex.
* `SimpleGraph.IsTree.six_mul_sum_crossings_comap_le`: the average on a tree is at most
  `(n - 2) (n - 3) / 6`.

## Implementation notes

* A relabelling is `G.comap σ` for a permutation `σ`, whose adjacency is decidable by unfolding.
* Crossings are counted in `G.edgeFinset ×ˢ G.edgeFinset`, each crossing pair once, with the
  edge whose least end is earlier first.
* Averages over relabellings are stated as sums with the divisions cleared.

## References

* [ferrer-i-cancho-2017]
-/

@[expose] public section

open Finset Equiv Nat

/-- Four elements of an order alternate when `a < c < b < d`, so that the pairs `{a, b}` and
`{c, d}` strictly interleave. -/
abbrev Alternate {α : Type*} [LT α] (a b c d : α) : Prop := a < c ∧ c < b ∧ b < d

/-- The least and greatest of two pairs alternate when the pairs alternate in one of their four
orientations. -/
theorem alternate_inf_sup_iff {α : Type*} [LinearOrder α] {a b c d : α} :
    Alternate (a ⊓ b) (a ⊔ b) (c ⊓ d) (c ⊔ d) ↔
      Alternate a b c d ∨ Alternate b a c d ∨ Alternate a b d c ∨ Alternate b a d c := by
  rcases le_total a b with h | h <;> rcases le_total c d with h' | h' <;>
    simp only [Alternate, inf_of_le_left, inf_of_le_right, sup_of_le_left, sup_of_le_right, h,
      h'] <;>
    grind

namespace SimpleGraph

private theorem mul_pred_eq (m : ℕ) : m * (m - 1) = (4 * m - 6) + (m - 2) * (m - 3) := by
  rcases m with _ | _ | _ | m
  iterate 3 rfl
  simp only [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl,
    show m + 3 - 3 = m from rfl, show 4 * (m + 3) - 6 = 4 * m + 6 by omega]
  ring

/-! ### Crossings -/

section Order

variable {α : Type*} [Fintype α] [LinearOrder α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The number of crossing pairs of edges: the pairs of edges whose least and greatest ends
alternate. Of the two ways to order a crossing pair of edges, one alternates. -/
def crossings : ℕ :=
  #{p ∈ G.edgeFinset ×ˢ G.edgeFinset | Alternate p.1.inf p.1.sup p.2.inf p.2.sup}

variable {G}

omit [Fintype α] in
private theorem notMem_of_alternate {e f : Sym2 α} (h : Alternate e.inf e.sup f.inf f.sup) :
    ∀ v ∈ e, v ∉ f := by
  induction e with | h a b
  induction f with | h c d
  simp only [Sym2.inf_mk, Sym2.sup_mk, alternate_inf_sup_iff, Alternate] at h
  simp only [Sym2.mem_iff]
  grind

/-- Crossing edges share no vertex. -/
theorem crossings_le_disjointEdgePairs : G.crossings ≤ G.disjointEdgePairs := by
  refine Nat.le_of_mul_le_mul_left (?_ : 2 * _ ≤ 2 * _) two_pos
  rw [two_mul_disjointEdgePairs, two_mul, crossings]
  nth_rw 2 [← card_map (Equiv.prodComm _ _).toEmbedding]
  rw [← card_union_of_disjoint]
  · refine card_le_card fun p hp ↦ ?_
    simp only [mem_union, mem_map_equiv, mem_filter, mem_product, prodComm_symm,
      prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    rcases hp with ⟨h, ha⟩ | ⟨h, ha⟩
    · exact ⟨h, notMem_of_alternate ha⟩
    · exact ⟨h.symm, fun v hv hv' ↦ notMem_of_alternate ha v hv' hv⟩
  · rw [Finset.disjoint_left]
    rintro p hp hp'
    simp only [mem_map_equiv, mem_filter, prodComm_symm, prodComm_apply, Prod.fst_swap,
      Prod.snd_swap] at hp hp'
    exact lt_asymm hp.2.1 hp'.2.1

/-- No relabelling has more crossings than there are pairs of edges sharing no vertex. -/
theorem crossings_comap_le_disjointEdgePairs (σ : Perm α) :
    (G.comap σ).crossings ≤ G.disjointEdgePairs :=
  crossings_le_disjointEdgePairs.trans_eq (disjointEdgePairs_comap σ)

/-! ### The average number of crossings -/

private theorem crossings_comap_symm (σ : Perm α) :
    (G.comap σ.symm).crossings = #{p ∈ G.edgeFinset ×ˢ G.edgeFinset |
      Alternate (p.1.map σ).inf (p.1.map σ).sup (p.2.map σ).inf (p.2.map σ).sup} := by
  refine card_nbij' (Prod.map (Sym2.map σ.symm) (Sym2.map σ.symm))
    (Prod.map (Sym2.map σ) (Sym2.map σ)) ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨e, f⟩
    induction e with | h a b
    induction f with | h c d
    simp

omit [Fintype α] in
private theorem alternate_comp_iff {a b c d : α} (σ : Perm α)
    (hq : Function.Injective ![a, c, b, d]) :
    Alternate (σ a) (σ b) (σ c) (σ d) ↔ Monotone (σ ∘ ![a, c, b, d]) :=
  .trans (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ])
    ⟨StrictMono.monotone, (·.strictMono_of_injective (σ.injective.comp hq))⟩

private theorem card_alternate {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    24 * #{σ : Perm α | Alternate (σ a) (σ b) (σ c) (σ d)} = (Fintype.card α)! := by
  have hq : Function.Injective ![a, c, b, d] := List.nodup_ofFn.mp (by simp [*, hbc.symm])
  simpa only [Function.Embedding.coeFn_mk, ← alternate_comp_iff _ hq,
    show (4 : ℕ)! = 24 from rfl] using
    Perm.factorial_mul_card_monotone_comp (⟨_, hq⟩ : Fin 4 ↪ α)

private theorem card_filter_or {β : Type*} [Fintype β] [DecidableEq β] {p q : β → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x, p x → ¬ q x) :
    #{x | p x ∨ q x} = #{x | p x} + #{x | q x} := by
  rw [filter_or, card_union_of_disjoint (disjoint_filter.2 fun x _ ↦ h x)]

private theorem six_mul_card_alternate_map {e f : Sym2 α} (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag) :
    6 * #{σ : Perm α | Alternate (e.map σ).inf (e.map σ).sup (f.map σ).inf (f.map σ).sup} =
      if ∀ v ∈ e, v ∉ f then (Fintype.card α)! else 0 := by
  split_ifs with h
  · induction e with | h a b
    induction f with | h c d
    simp only [Sym2.mk_isDiag_iff] at he hf
    rw [Sym2.ball] at h
    simp only [Sym2.mem_iff, not_or] at h
    obtain ⟨⟨hac, had⟩, hbc, hbd⟩ := h
    simp only [Sym2.map_mk, Sym2.inf_mk, Sym2.sup_mk, alternate_inf_sup_iff]
    rw [card_filter_or (by rintro σ ⟨h1, h2, h3⟩ (⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩) <;>
        order),
      card_filter_or (by rintro σ ⟨h1, h2, h3⟩ (⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩) <;> order),
      card_filter_or (by rintro σ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; order)]
    have h1 := card_alternate he hac had hbc hbd hf
    have h2 := card_alternate (Ne.symm he) hbc hbd hac had hf
    have h3 := card_alternate he had hac hbd hbc (Ne.symm hf)
    have h4 := card_alternate (Ne.symm he) hbd hbc had hac (Ne.symm hf)
    omega
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun σ _ ha ↦ h fun v hv hv' ↦
      notMem_of_alternate ha (σ v) (Sym2.mem_map.2 ⟨v, hv, rfl⟩) (Sym2.mem_map.2 ⟨v, hv', rfl⟩))]

/-- Summed over all relabellings of the vertices, three times the number of crossings is the
number of relabellings times the number of pairs of edges sharing no vertex: a uniformly random
relabelling expects a third of those pairs to cross. -/
theorem three_mul_sum_crossings_comap :
    3 * ∑ σ : Perm α, (G.comap σ).crossings = (Fintype.card α)! * G.disjointEdgePairs := by
  have key : 6 * ∑ σ : Perm α, (G.comap σ.symm).crossings =
      (Fintype.card α)! * (2 * G.disjointEdgePairs) := by
    simp_rw [crossings_comap_symm, card_filter _ (G.edgeFinset ×ˢ G.edgeFinset)]
    rw [sum_comm, mul_sum, two_mul_disjointEdgePairs, card_filter, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [mem_product] at hp
    rw [← card_filter, six_mul_card_alternate_map (G.not_isDiag_of_mem_edgeFinset hp.1)
      (G.not_isDiag_of_mem_edgeFinset hp.2), mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv (Equiv.inv (Perm α)) (fun σ ↦ (G.comap σ.symm).crossings)
    (fun σ ↦ (G.comap σ).crossings) fun _ ↦ rfl, mul_left_comm] at key
  omega

/-! ### Trees -/

namespace IsTree

variable (hG : G.IsTree)
include hG

/-- Summed over all relabellings of a tree on `n` vertices, six times the number of crossings and
`n !` times the sum of the squared degrees make `n ! * (n * (n - 1))`. -/
theorem six_mul_sum_crossings_comap_add :
    6 * ∑ σ : Perm α, (G.comap σ).crossings + (Fintype.card α)! * ∑ v, G.degree v ^ 2 =
      (Fintype.card α)! * (Fintype.card α * (Fintype.card α - 1)) := by
  have h3 := three_mul_sum_crossings_comap (G := G)
  rw [← hG.two_mul_disjointEdgePairs_add_sum_degree_sq, mul_add, mul_left_comm]
  omega

/-- A uniformly random relabelling of a tree on `n` vertices expects at most
`(n - 2) (n - 3) / 6` crossings. -/
theorem six_mul_sum_crossings_comap_le :
    6 * ∑ σ : Perm α, (G.comap σ).crossings ≤
      (Fintype.card α)! * ((Fintype.card α - 2) * (Fintype.card α - 3)) := by
  have h := six_mul_sum_crossings_comap_add hG
  have hk := Nat.mul_le_mul_left (Fintype.card α)! hG.le_sum_degree_sq
  rw [mul_pred_eq, mul_add] at h
  omega

/-- A uniformly random relabelling of a path on `n` vertices expects `(n - 2) (n - 3) / 6`
crossings. -/
theorem six_mul_sum_crossings_comap_of_degree_le_two (h2 : ∀ v, G.degree v ≤ 2) :
    6 * ∑ σ : Perm α, (G.comap σ).crossings =
      (Fintype.card α)! * ((Fintype.card α - 2) * (Fintype.card α - 3)) := by
  have h := six_mul_sum_crossings_comap_add hG
  rw [hG.sum_degree_sq_of_degree_le_two h2, mul_pred_eq, mul_add] at h
  omega

end IsTree

end Order

end SimpleGraph
