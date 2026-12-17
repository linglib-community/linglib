/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Atoms

/-!
# Order-connected sets with a least element in a forest

In a forest, given as in `Mathlib/Order/SuccPred/Tree.lean` by an order whose predecessor is
archimedean, a set that is order-connected and has a least element `r` is a connected piece of the
forest with root `r`. It is a set that contains `r`, lies above `r`, and contains the predecessor of
each of its elements other than `r`. The upper sets among these are the intervals `Set.Ici r`, which
mathlib calls the subtrees of a rooted tree.

Two such sets that meet do so in a third. In a finite forest they are counted by recursion: the
number `f r` of those with least element `r` is the product of `f w + 1` over the elements `w` that
cover `r`, since such a set either omits `w` or contains, above `w`, one of those with least element
`w`.

## Main statements

* `Order.ordConnected_and_isLeast_iff`: the description in terms of predecessors.
* `Set.OrdConnected.exists_isLeast_inter`: the intersection of two such sets has a least element.
* `Order.card_ordConnected_exists_isLeast`: the number of such sets in a finite forest.

`[UPSTREAM]` candidate for `Mathlib/Order/SuccPred/Tree.lean`.
-/

public section

open Finset

/-- In a forest, two order-connected sets with least elements that meet have an intersection with a
least element. -/
theorem Set.OrdConnected.exists_isLeast_inter {α : Type*} [Preorder α] [PredOrder α]
    [IsPredArchimedean α] {s t : Set α} (hs : s.OrdConnected) (ht : t.OrdConnected)
    (hs' : ∃ r, IsLeast s r) (ht' : ∃ r, IsLeast t r) (h : (s ∩ t).Nonempty) :
    ∃ r, IsLeast (s ∩ t) r := by
  obtain ⟨r, hr, hrs⟩ := hs'
  obtain ⟨q, hq, hqt⟩ := ht'
  obtain ⟨x, hxs, hxt⟩ := h
  obtain h | h := (le_total_of_directed (hrs hxs) (hqt hxt)).symm
  · exact ⟨q, ⟨hs.out hr hxs ⟨h, hqt hxt⟩, hq⟩, fun _ hv ↦ hqt hv.2⟩
  · exact ⟨r, ⟨hr, ht.out hq hxt ⟨h, hrs hxs⟩⟩, fun _ hv ↦ hrs hv.1⟩

namespace Order

variable {α : Type*} [PartialOrder α] [PredOrder α] [IsPredArchimedean α]

/-- In a forest, a set is order-connected with least element `r` exactly when it contains `r`, lies
above `r`, and contains the predecessor of each of its other elements. -/
theorem ordConnected_and_isLeast_iff {s : Set α} {r : α} :
    s.OrdConnected ∧ IsLeast s r ↔ r ∈ s ∧ ∀ x ∈ s, r ≤ x ∧ (x ≠ r → pred x ∈ s) := by
  refine ⟨fun ⟨hs, hr, hrs⟩ ↦ ⟨hr, fun x hx ↦ ⟨hrs hx, fun hne ↦
    hs.out hr hx ⟨le_pred_of_lt ((hrs hx).lt_of_ne' hne), pred_le x⟩⟩⟩, fun ⟨hr, h⟩ ↦
    ⟨⟨fun a ha c hc b hb ↦ ?_⟩, hr, fun x hx ↦ (h x hx).1⟩⟩
  obtain ⟨n, rfl⟩ := hb.2.exists_pred_iterate
  have hrb := (h a ha).1.trans hb.1
  clear hb
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hrb ⊢
    have hn := ih (hrb.trans (pred_le _))
    obtain he | hne := eq_or_ne (pred^[n] c) r
    · rw [he] at hrb ⊢
      rwa [(pred_le r).antisymm hrb]
    · exact (h _ hn).2 hne

section Fintype

variable [Fintype α]

open Classical in
/-- The order-connected sets with least element `r`. -/
private noncomputable def piecesFrom (r : α) : Finset (Finset α) :=
  {s | (s : Set α).OrdConnected ∧ IsLeast (s : Set α) r}

private theorem mem_piecesFrom {s : Finset α} {r : α} :
    s ∈ piecesFrom r ↔ r ∈ s ∧ ∀ x ∈ s, r ≤ x ∧ (x ≠ r → pred x ∈ s) := by
  simp [piecesFrom, ordConnected_and_isLeast_iff]

variable [DecidableRel (α := α) (· ⋖ ·)]

private theorem card_piecesFrom (r : α) :
    #(piecesFrom r) = ∏ w with r ⋖ w, (#(piecesFrom w) + 1) := by
  classical
  have h0 (w : α) : ∅ ∉ piecesFrom w := by simp [mem_piecesFrom]
  have hc {w : α} (hw : w ∈ ({w | r ⋖ w} : Finset α)) : r ⋖ w := (mem_filter.1 hw).2
  rw [← prod_congr rfl fun w _ ↦ card_insert_of_notMem (h0 w), ← card_pi]
  have hl {w x : α} {f : ∀ w ∈ ({w | r ⋖ w} : Finset α), Finset α}
      (hf : f ∈ ({w | r ⋖ w} : Finset α).pi fun w ↦ insert ∅ (piecesFrom w)) (hw)
      (hx : x ∈ f w hw) : w ≤ x ∧ (x ≠ w → pred x ∈ f w hw) :=
    (mem_piecesFrom.1 ((mem_insert.1 (mem_pi.1 hf w hw)).resolve_left (ne_empty_of_mem hx))).2 x hx
  refine card_nbij' (fun s w _ ↦ {x ∈ s | w ≤ x})
    (fun f ↦ insert r (({w | r ⋖ w} : Finset α).attach.biUnion fun w ↦ f w w.2)) (fun s hs ↦ ?_)
    (fun f hf ↦ ?_) (fun s hs ↦ ?_) fun f hf ↦ ?_
  · have ⟨hr, h⟩ := mem_piecesFrom.1 hs
    refine mem_coe.2 (mem_pi.2 fun w hw ↦ mem_insert.2 <| (eq_empty_or_nonempty _).imp id ?_)
    rintro ⟨x, hx⟩
    obtain ⟨hx, hwx⟩ := mem_filter.1 hx
    have hws : w ∈ s :=
      (ordConnected_and_isLeast_iff.2 (mem_piecesFrom.1 hs)).1.out hr hx ⟨(hc hw).le, hwx⟩
    simp only [mem_piecesFrom, mem_filter]
    exact ⟨⟨hws, le_rfl⟩, fun x ⟨hx, hwx⟩ ↦ ⟨hwx, fun hne ↦
      ⟨(h x hx).2 ((hc hw).lt.trans_le hwx).ne', le_pred_of_lt (hwx.lt_of_ne' hne)⟩⟩⟩
  · refine mem_coe.2 (mem_piecesFrom.2 ⟨mem_insert_self _ _, fun x hx ↦ ?_⟩)
    obtain rfl | hx := mem_insert.1 hx
    · exact ⟨le_rfl, fun h ↦ (h rfl).elim⟩
    obtain ⟨⟨w, hw⟩, -, hx⟩ := mem_biUnion.1 hx
    refine ⟨(hc hw).le.trans (hl hf hw hx).1, fun _ ↦ ?_⟩
    obtain he | hne := eq_or_ne x w
    · rw [he, (hc hw).pred_eq]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_biUnion.2 ⟨⟨w, hw⟩, mem_attach _ _, (hl hf hw hx).2 hne⟩)
  · have ⟨hr, hs⟩ := mem_piecesFrom.1 hs
    ext x
    simp only [mem_insert, mem_biUnion, mem_attach, true_and, Subtype.exists, mem_filter]
    refine ⟨?_, fun hx ↦ (hs x hx).1.eq_or_lt.imp Eq.symm fun h ↦ ?_⟩
    · rintro (rfl | ⟨_, _, hx, _⟩) <;> assumption
    · obtain ⟨w, hrw, hwx⟩ := exists_covBy_le_of_lt h
      exact ⟨w, ⟨mem_univ w, hrw⟩, hx, hwx⟩
  · ext w hw x
    simp only [mem_filter, mem_insert, mem_biUnion, mem_attach, true_and, Subtype.exists]
    refine ⟨?_, fun hx ↦ ⟨.inr ⟨w, mem_filter.1 hw, hx⟩, (hl hf hw hx).1⟩⟩
    rintro ⟨rfl | ⟨u, hu, hx⟩, hwx⟩
    · exact ((hc hw).lt.not_ge hwx).elim
    · have huw : u = w := by
        obtain h | h := le_total_of_directed (hl hf _ hx).1 hwx
        · exact (hu.2.eq_or_eq (hc hw).le h).resolve_left (hc hw).ne' |>.symm
        · exact ((hc hw).eq_or_eq hu.2.le h).resolve_left hu.2.ne'
      exact huw ▸ hx

/-- A finite forest has `∑ r, f r` order-connected sets with a least element, where `f r`, the
number of those with least element `r`, is the product of `f w + 1` over the `w` covering `r`. -/
theorem card_ordConnected_exists_isLeast
    [DecidablePred fun s : Finset α ↦ (s : Set α).OrdConnected ∧ ∃ r, IsLeast (s : Set α) r]
    {f : α → ℕ} (hf : ∀ r, f r = ∏ w with r ⋖ w, (f w + 1)) :
    #{s : Finset α | (s : Set α).OrdConnected ∧ ∃ r, IsLeast (s : Set α) r} = ∑ r, f r := by
  classical
  have key (r : α) : f r = #(piecesFrom r) := by
    induction r using WellFoundedGT.induction with
    | _ r ih =>
      rw [hf, card_piecesFrom]
      exact prod_congr rfl fun w hw ↦ by rw [ih w (mem_filter.1 hw).2.lt]
  rw [sum_congr rfl fun r _ ↦ key r, ← card_biUnion fun r _ q _ hne ↦ disjoint_left.2
    fun s hr hq ↦ hne ((mem_filter.1 hr).2.2.unique (mem_filter.1 hq).2.2)]
  congr 1
  ext s
  simp [piecesFrom]

end Fintype

end Order
