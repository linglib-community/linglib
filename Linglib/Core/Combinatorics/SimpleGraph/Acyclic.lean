/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.SuccPred.Tree
public import Linglib.Core.Relation.ReflTransGen
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Relations over a forest

Let each point of a type lie over a vertex of a forest, and let a relation step only within a
fibre or between the fibres of adjacent vertices. Every edge of a forest is a bridge, so a path
that leaves a fibre along an edge returns to it along the same edge. A property of pairs of points
in one fibre that is transitive, and that holds of the two ends of an excursion to an adjacent
fibre whenever it holds within that fibre, therefore holds of the two ends of every path from a
fibre to itself.

The tree of a parent map, with an edge between each element and its parent, is a forest.

`[UPSTREAM]` candidate for `Mathlib/Combinatorics/SimpleGraph/Acyclic.lean`.

## Main definitions

* `ParentTree.graph`: the graph with an edge between each element of a rooted tree and its parent.

## Main results

* `SimpleGraph.IsAcyclic.rel_of_transGen`: induction along paths over a forest that return to the
  fibre they start from.
* `ParentTree.isAcyclic_graph`: the graph of a rooted tree is a forest.
-/

@[expose] public section

namespace SimpleGraph

open Relation

variable {V α : Type*} {G : SimpleGraph V}

/-- Over a forest, a transitive property `s` of pairs of points in one fibre holds of the ends of
every path along `r` from a fibre to itself, if it holds of each step of `r` within a fibre and
of the ends of each excursion `a, b, …, c, d` to an adjacent fibre whose middle part satisfies
it. -/
theorem IsAcyclic.rel_of_transGen 
    (hG : G.IsAcyclic) {f : α → V} {r s : α → α → Prop}
    (hr : ∀ ⦃a b⦄, r a b → f a = f b ∧ s a b ∨ G.Adj (f a) (f b))
    (trans : ∀ ⦃a b c⦄, f a = f b → f b = f c → s a b → s b c → s a c)
    (back : ∀ ⦃a b c d⦄, G.Adj (f a) (f b) → f b = f c → f a = f d → r a b → ReflGen s b c →
      r c d → s a d) {a b : α} (h : TransGen r a b) (hab : f a = f b) : s a b := by
  obtain ⟨n, u, hn, rfl, rfl, hu⟩ := h.exists_seq
  suffices H : ∀ d k, k + d ≤ n → f (u k) = f (u (k + d)) → 0 < d → s (u k) (u (k + d)) by
    simpa using H n 0 (by omega) (by simpa using hab) hn
  intro d
  induction d using Nat.strong_induction_on with | _ d ih
  intro k hkn hk hd
  have IH {b c : ℕ} (hbc : b ≤ c) (hb : k ≤ b) (hc : c ≤ k + d) (hne : c - b < d)
      (ht : f (u b) = f (u c)) : ReflGen s (u b) (u c) := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hbc
    rcases e.eq_zero_or_pos with rfl | he
    exacts [.refl, .single (ih e (by omega) b (by omega) ht he)]
  have snoc {a b c : α} (hab : f a = f b) (hbc : f b = f c) (h₁ : s a b) (h₂ : ReflGen s b c) :
      s a c := by
    cases h₂ with
    | refl => exact h₁
    | single h₂ => exact trans hab hbc h₁ h₂
  obtain ⟨he, h₁⟩ | hadj := hr (hu k (by omega))
  · exact snoc he (he.symm.trans hk) h₁
      (IH (by omega) (by omega) le_rfl (by omega) (he.symm.trans hk))
  have hbr := isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hG hadj)
  -- the sequence returns across the edge it left by
  obtain ⟨m, hkm, hmd, hm, hm'⟩ : ∃ m, k + 1 ≤ m ∧ m < k + d ∧
      (G.deleteEdges {s(f (u k), f (u (k + 1)))}).Reachable (f (u (k + 1))) (f (u m)) ∧
      ¬ (G.deleteEdges {s(f (u k), f (u (k + 1)))}).Reachable (f (u (k + 1))) (f (u (m + 1))) := by
    by_contra! hc
    suffices ∀ m, k + 1 ≤ m → m ≤ k + d →
        (G.deleteEdges {s(f (u k), f (u (k + 1)))}).Reachable (f (u (k + 1))) (f (u m)) by
      have := this (k + d) (by omega) le_rfl
      rw [← hk] at this
      exact hbr this.symm
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ ↦ .rfl
    | succ m hm ih => exact fun hmd ↦ hc m hm (by omega) (ih (by omega))
  obtain ⟨he, -⟩ | hadj' := hr (hu m (by omega))
  · exact absurd (he ▸ hm) hm'
  have he : s(f (u m), f (u (m + 1))) = s(f (u k), f (u (k + 1))) := by
    by_contra hne
    exact hm' (hm.trans (Adj.reachable (by simpa [hadj'] using hne)))
  rcases Sym2.eq_iff.1 he with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
  · exact absurd (h₁ ▸ hm).symm hbr
  exact snoc h₂.symm (h₂.trans hk)
    (back hadj h₁.symm h₂.symm (hu k (by omega))
      (IH hkm (by omega) (by omega) (by omega) h₁.symm) (hu m (by omega)))
    (IH (by omega) (by omega) le_rfl (by omega) (h₂.trans hk))

end SimpleGraph

namespace ParentTree

variable {α : Type*} (t : ParentTree α) {a b : α}

/-- The graph of a rooted tree, with an edge between each element and its parent. -/
def graph : SimpleGraph α := .fromRel fun a b ↦ t.parent a = b

@[simp] theorem graph_adj : t.graph.Adj a b ↔ a ≠ b ∧ (t.parent a = b ∨ t.parent b = a) := .rfl

/-- The graph of a rooted tree is a forest: without the edge from `a` to its parent, the elements
below `a` are cut off from the rest. -/
theorem isAcyclic_graph : t.graph.IsAcyclic := by
  refine SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 fun a b h ↦ ?_
  wlog hab : t.parent a = b generalizing a b
  · exact Sym2.eq_swap ▸ this b a h.symm ((t.graph_adj.1 h).2.resolve_left hab)
  subst hab
  have ha : a ≠ t.root := fun ha ↦ h.ne (by rw [ha, t.parent_root])
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  suffices ∀ {b c} (_ : (t.graph.deleteEdges {s(a, t.parent a)}).Walk b c),
      t.toPartialOrder.le a b → t.toPartialOrder.le a c from
    t.not_le_parent ha (this p ⟨0, rfl⟩)
  intro b c p hb
  induction p with
  | nil => exact hb
  | @cons b c _ hbc _ ih =>
    obtain ⟨⟨-, rfl | rfl⟩, he⟩ := SimpleGraph.deleteEdges_adj.1 hbc
    · exact ih ((t.le_iff_eq_or_le_parent.1 hb).resolve_left fun h ↦ he (by simp [h]))
    · exact ih (t.le_iff_eq_or_le_parent.2 (.inr hb))

end ParentTree
