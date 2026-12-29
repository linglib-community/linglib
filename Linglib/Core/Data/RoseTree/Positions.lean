/-
Copyright (c) 2026 The Linglib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linglib contributors
-/
module

public import Linglib.Core.Data.RoseTree.Vertices

/-!
# Positions of a rose tree

The *positions* of a rose tree are the addresses of its nodes, each a list of the daughters chosen
on the way from the root. Under the prefix order they form a rooted tree, in which the root is the
least position, the daughters of a position cover it, and the maximal positions are the leaves.

## Main definitions

* `RoseTree.Positions`: the positions of a tree, a rooted tree under the prefix order.
* `RoseTree.Positions.subtree`: the subtree at a position.

## Main results

* `RoseTree.Positions.covBy_iff`: covering is covering of addresses.
* `RoseTree.Positions.mem_children_subtree`, `RoseTree.Positions.isSubtree_subtree`: the daughters
  and the subtrees of the subtree at a position.
* `RoseTree.Positions.isMax_iff`: the maximal positions are the leaves.
* `RoseTree.Positions.val_apply_of_precedes_iff`: an order isomorphism of positions that respects
  precedence fixes every address.
-/

@[expose] public section

namespace RoseTree

variable {α : Type*}

/-- The valid positions of `t`, as a subtype of `GornAddress`, form a rooted tree under the prefix
order. -/
abbrev Positions (t : RoseTree α) : Type := {p : GornAddress // p ∈ t.validPaths}

/-- A tree has finitely many positions, those listed by `vertices`. -/
instance (t : RoseTree α) : Fintype t.Positions :=
  Fintype.subtype t.vertices.toFinset fun p ↦ by
    rw [List.mem_toFinset, mem_vertices]
    rfl

namespace Positions

variable {t : RoseTree α}

/-- The root is the least position. -/
instance : OrderBot (Positions t) where
  bot := ⟨⊥, bot_mem_validPaths t⟩
  bot_le p := bot_le (a := p.val)

@[simp] theorem bot_val : ((⊥ : Positions t) : GornAddress) = ⊥ := rfl

/-- The meet of two positions, their longest common prefix, is a position, since it dominates
either. -/
instance : SemilatticeInf (Positions t) :=
  Subtype.semilatticeInf fun _ _ hp _ ↦ validPaths_prefix_closed hp inf_le_left

@[simp] theorem inf_val (p q : Positions t) :
    ((p ⊓ q : Positions t) : GornAddress) = p.val ⊓ q.val := rfl

/-- The parent of a position is a position. -/
instance : PredOrder (Positions t) where
  pred p := ⟨p.val.parent, validPaths_prefix_closed p.2 (GornAddress.parent_le _)⟩
  pred_le p := GornAddress.parent_le p.val
  min_of_le_pred {p} h := fun b hb ↦
    show p ≤ b from
      PredOrder.min_of_le_pred (α := GornAddress)
        (show p.val ≤ Order.pred p.val from h)
        (show b.val ≤ p.val from hb)
  le_pred_of_lt {_ _} h :=
    GornAddress.le_parent_of_lt (Subtype.coe_lt_coe.mpr h)

@[simp] theorem pred_val (p : Positions t) :
    ((Order.pred p : Positions t) : GornAddress) = p.val.parent := rfl

theorem covBy_iff {p q : Positions t} : p ⋖ q ↔ p.val ⋖ q.val := by
  constructor
  · intro h
    have hpred : q.val.parent = p.val := congrArg Subtype.val (Order.pred_eq_of_covBy h)
    have hc : Order.pred q.val ⋖ q.val :=
      Order.pred_covBy_of_not_isMin (not_isMin_of_lt (Subtype.coe_lt_coe.mpr h.lt))
    rwa [GornAddress.pred_eq_parent, hpred] at hc
  · intro h
    have hpred : Order.pred q = p := Subtype.ext (by rw [pred_val]; exact Order.pred_eq_of_covBy h)
    have hpq : p < q := Subtype.coe_lt_coe.mp h.lt
    have hc : Order.pred q ⋖ q := Order.pred_covBy_of_not_isMin (not_isMin_of_lt hpq)
    rwa [hpred] at hc

variable {p : Positions t} {c s : RoseTree α}

/-- The subtree of `t` at a position. -/
def subtree (p : Positions t) : RoseTree α := t[p.val]'p.2

theorem getElem?_eq (p : Positions t) : t[p.val]? = some p.subtree :=
  (Option.some_get p.2).symm

/-- The subtrees at the positions are the subtrees, one per position. -/
theorem map_subtree_univ (t : RoseTree α) :
    (Finset.univ : Finset t.Positions).val.map subtree = (t.subtrees : Multiset (RoseTree α)) := by
  have hs : ∀ l : List GornAddress, (∀ p ∈ l, t[p]?.isSome) →
      (l.filterMap (t[·]?)).map some = l.map (t[·]?) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨s, hp⟩ := Option.isSome_iff_exists.1 (hl p List.mem_cons_self)
      rw [List.filterMap_cons_some hp, List.map_cons, List.map_cons, hp,
        ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)]
  have hv : (Finset.univ : Finset t.Positions).val.map Subtype.val = ↑t.vertices := by
    refine (Multiset.Nodup.ext (Multiset.Nodup.map Subtype.val_injective Finset.univ.nodup)
      (Multiset.coe_nodup.2 (nodup_vertices t))).2 fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hx
      exact Multiset.mem_coe.2 (mem_vertices.2 q.2)
    · exact Multiset.mem_map.2 ⟨⟨x, mem_vertices.1 (Multiset.mem_coe.1 hx)⟩, by simp, rfl⟩
  apply Multiset.map_injective (Option.some_injective _)
  rw [Multiset.map_map, show (some ∘ subtree : t.Positions → _) =
      (t[·]?) ∘ Subtype.val from funext fun q ↦ (getElem?_eq q).symm,
    ← Multiset.map_map, hv, ← filterMap_getElem?_vertices, Multiset.map_coe, Multiset.map_coe,
    hs _ fun p hp ↦ mem_vertices.1 hp]

@[simp] theorem subtree_bot : (⊥ : Positions t).subtree = t := rfl

theorem subtree_eq_iff : p.subtree = s ↔ t[p.val]? = some s := by
  rw [getElem?_eq, Option.some_inj]

theorem isSubtree_subtree : IsSubtree s p.subtree ↔ ∃ q, p ≤ q ∧ q.subtree = s := by
  rw [isSubtree_iff_exists_le_getElem? p.getElem?_eq]
  exact ⟨fun ⟨q, hpq, hq⟩ ↦ ⟨⟨q, (getElem?_eq_some_iff.mp hq).1⟩, hpq, subtree_eq_iff.2 hq⟩,
    fun ⟨q, hpq, hq⟩ ↦ ⟨q.val, hpq, subtree_eq_iff.1 hq⟩⟩

theorem isSubtree_subtree_self (p : Positions t) : IsSubtree p.subtree t :=
  isSubtree_iff_exists_getElem?.2 ⟨_, p.getElem?_eq⟩

theorem exists_subtree_eq (h : IsSubtree s t) : ∃ p : Positions t, p.subtree = s := by
  obtain ⟨l, hl⟩ := isSubtree_iff_exists_getElem?.1 h
  exact ⟨⟨l, (getElem?_eq_some_iff.mp hl).1⟩, subtree_eq_iff.2 hl⟩

theorem mem_children_subtree : c ∈ p.subtree.children ↔ ∃ q, p ⋖ q ∧ q.subtree = c := by
  simp only [covBy_iff, GornAddress.covBy_iff]
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    have hq : t[p.val * .of i]? = some c := by
      rw [getElem?_mul, getElem?_eq, Option.bind_some, getElem?_of, hi]
    exact ⟨⟨p.val * .of i, (getElem?_eq_some_iff.mp hq).1⟩, ⟨i, rfl⟩,
      subtree_eq_iff.2 hq⟩
  · rintro ⟨q, ⟨i, hi⟩, rfl⟩
    have := q.getElem?_eq
    rw [hi, getElem?_mul, getElem?_eq, Option.bind_some, getElem?_of] at this
    exact List.mem_of_getElem? this

/-- The positions covering a position are its numbered daughters. -/
theorem covBy_iff_exists_lt {q : Positions t} :
    p ⋖ q ↔ ∃ i < p.subtree.children.length, q.val = p.val * .of i := by
  rw [covBy_iff, GornAddress.covBy_iff]
  refine exists_congr fun i ↦ ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  obtain ⟨s, hs, hi⟩ := mul_of_mem_validPaths.1 (h ▸ q.2)
  rw [p.getElem?_eq, Option.some.injEq] at hs
  exact hs ▸ hi

theorem isMax_iff : IsMax p ↔ p.subtree.children = [] := by
  refine ⟨fun h ↦ List.eq_nil_iff_forall_not_mem.2 fun c hc ↦ ?_, fun h q hpq ↦ ?_⟩
  · obtain ⟨q, hq, -⟩ := mem_children_subtree.1 hc
    exact hq.lt.not_ge (h hq.le)
  · obtain ⟨s, hs⟩ := GornAddress.le_iff_exists_mul.1 (show p.val ≤ q.val from hpq)
    obtain rfl | ⟨i, s, rfl⟩ := s.eq_one_or_exists_of_mul
    · exact (Subtype.ext (by simpa using hs) : q = p).le
    · obtain ⟨u, hu, hi⟩ := mul_of_mem_validPaths.1
        (validPaths_prefix_closed q.2
          (by rw [hs, ← mul_assoc]; exact GornAddress.le_mul_right _ _) :
          p.val * .of i ∈ t.validPaths)
      obtain rfl := Option.some.inj (p.getElem?_eq.symm.trans hu)
      simp [h] at hi

section OrderIso

variable {t t' : RoseTree α} (f : t.Positions ≃o t'.Positions)
  (hf : ∀ p q, (f p).val.Precedes (f q).val ↔ p.val.Precedes q.val)
include hf

/-- An order isomorphism of positions respecting precedence that fixes a position fixes its
daughters, by strong induction on the index of the daughter. -/
private theorem val_apply_mul_of {q : t.Positions} (hq : (f q).val = q.val) (i : ℕ)
    (hi : q.val * .of i ∈ t.validPaths) :
    (f ⟨q.val * .of i, hi⟩).val = q.val * .of i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  set p : t.Positions := ⟨q.val * .of i, hi⟩
  obtain ⟨j, hj⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 ((apply_covBy_apply_iff f).2
    ((Positions.covBy_iff (p := q) (q := p)).2 (GornAddress.covBy_mul_of q.val i))))
  rw [hq] at hj
  rw [hj]
  rcases lt_trichotomy j i with hji | rfl | hij
  · -- an earlier sister of `p` is already fixed, so `f` would identify it with `p`
    have hj' : q.val * .of j ∈ t.validPaths := mul_of_mem_validPaths_of_le hi hji.le
    have he : (⟨q.val * .of j, hj'⟩ : t.Positions) = p :=
      f.injective (Subtype.ext ((ih j hji hj').trans hj.symm))
    exact absurd (GornAddress.of_injective (mul_left_cancel (congrArg Subtype.val he))) hji.ne
  · rfl
  · -- the preimage of the `i`th daughter is an earlier sister of `p`, already fixed
    have hi' : q.val * .of i ∈ t'.validPaths :=
      mul_of_mem_validPaths_of_le (by rw [← hj]; exact (f p).2) hij.le
    set r := f.symm ⟨q.val * .of i, hi'⟩
    have hr : q ⋖ r := by
      have h : f q ⋖ ⟨q.val * .of i, hi'⟩ :=
        Positions.covBy_iff.2 (by rw [hq]; exact GornAddress.covBy_mul_of q.val i)
      simpa [r] using (apply_covBy_apply_iff f.symm).2 h
    obtain ⟨k, hk⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 hr)
    have hki : k < i := by
      have h := (hf r p).1 (by
        rw [show f r = ⟨q.val * .of i, hi'⟩ from f.apply_symm_apply _, hj]
        exact GornAddress.precedes_mul_of_iff.2 hij)
      rwa [hk, GornAddress.precedes_mul_of_iff] at h
    have hk' : q.val * .of k ∈ t.validPaths := hk ▸ r.2
    have h := ih k hki hk'
    rw [show (⟨q.val * .of k, hk'⟩ : t.Positions) = r from Subtype.ext hk.symm,
      f.apply_symm_apply] at h
    exact absurd (GornAddress.of_injective (mul_left_cancel h)) hki.ne'

/-- An order isomorphism of the positions of two trees that preserves and reflects precedence
fixes every address. -/
theorem val_apply_of_precedes_iff (p : t.Positions) :
    (f p).val = p.val := by
  obtain ⟨p, hp⟩ := p
  induction p using GornAddress.mul_of_induction_on with
  | one => exact congrArg Subtype.val f.map_bot
  | mul_of l i ih =>
    exact val_apply_mul_of f hf (q := ⟨l, validPaths_prefix_closed hp
      (GornAddress.le_mul_right _ _)⟩) (ih _) i hp

end OrderIso

end Positions

end RoseTree
