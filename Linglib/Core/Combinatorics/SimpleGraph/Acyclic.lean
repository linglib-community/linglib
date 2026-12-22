/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Relations over a forest

Let each point of a type lie over a vertex of a forest, and let a relation step only within a
fibre or between the fibres of adjacent vertices. Every edge of a forest is a bridge, so a path
that leaves a fibre along an edge returns to it along the same edge. A property of pairs of points
in one fibre that is transitive, and that holds of the two ends of an excursion to an adjacent
fibre whenever it holds within that fibre, therefore holds of the two ends of every path from a
fibre to itself.

The Hasse diagram of an order in which every element has a predecessor is a forest.

`[UPSTREAM]` candidate for `Mathlib/Combinatorics/SimpleGraph/Acyclic.lean`.

## Main results

* `SimpleGraph.IsAcyclic.rel_of_transGen`: induction along paths over a forest that return to the
  fibre they start from.
* `SimpleGraph.isAcyclic_hasse_of_predOrder`: the Hasse diagram of an order with predecessors is a
  forest.
-/

@[expose] public section

namespace SimpleGraph

open Relation

variable {V α : Type*} {G : SimpleGraph V}

/-- A path in one or more steps is a finite sequence of points, each related to the next. -/
private theorem exists_seq_of_transGen {r : α → α → Prop} {a b : α} (h : TransGen r a b) :
    ∃ (n : ℕ) (u : ℕ → α), 0 < n ∧ u 0 = a ∧ u n = b ∧ ∀ k < n, r (u k) (u (k + 1)) := by
  induction h using TransGen.head_induction_on with
  | @single a h => exact ⟨1, fun k ↦ k.casesOn a fun _ ↦ b, by simp, rfl, rfl, by simpa using h⟩
  | @head a c h _ ih =>
    obtain ⟨n, u, -, rfl, hb, hu⟩ := ih
    refine ⟨n + 1, fun k ↦ k.casesOn a u, by simp, rfl, hb, ?_⟩
    rintro (_ | k) hk
    exacts [h, hu k (by omega)]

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
  obtain ⟨n, u, hn, rfl, rfl, hu⟩ := exists_seq_of_transGen h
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

/-- The Hasse diagram of an order in which every element has a predecessor is a forest: without the
edge from `a` up to `b`, the elements above `b` are cut off from the rest. -/
theorem isAcyclic_hasse_of_predOrder (α : Type*) [PartialOrder α] [PredOrder α] :
    (hasse α).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.2 fun a b hab ↦ ?_
  wlog h : a ⋖ b generalizing a b
  · exact Sym2.eq_swap ▸ this b a hab.symm (hab.resolve_left h)
  refine isBridge_iff.2 fun ⟨w⟩ ↦ ?_
  obtain ⟨⟨⟨u, v⟩, huv⟩, -, hu, hv⟩ := w.exists_boundary_dart (Set.Ici b)ᶜ h.lt.not_ge (by simp)
  simp only [Set.mem_compl_iff, Set.mem_Ici, not_not] at hu hv
  obtain ⟨huv, he⟩ := deleteEdges_adj.1 huv
  obtain huv | huv := hasse_adj.1 huv
  · obtain rfl | hlt := hv.eq_or_lt
    · exact he (by rw [← h.pred_eq, ← huv.pred_eq]; rfl)
    · exact hu ((Order.le_pred_of_lt hlt).trans_eq huv.pred_eq)
  · exact hu (hv.trans huv.le)

end SimpleGraph
