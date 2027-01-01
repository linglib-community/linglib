/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.RoseTree.Positions
public import Linglib.Core.Data.RoseTree.PositionsWhere
public import Linglib.Syntax.Command.RoseTree
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Basic

/-!
# Positions of planar syntactic objects

The positions of a planar syntactic object, the paths to the vertices of its constituency tree,
form a rooted tree (`RoseTree.Positions`). Each carries a term, the object at that address. Which
daughter heads a position is not part of the object but of a head function (`Head.lean`).

The positions of a Merge are a root with the positions of the two objects above it, in no order. Two
planar forms of one syntactic object therefore have isomorphic positions with the same terms, and
what is defined from dominance and the terms does not depend on the order of daughters. The
isomorphism is not unique, since exchanging two identical daughters gives another.

## Main definitions

* `Minimalist.PlanarSyntacticObject.planarTermAt`, `Minimalist.PlanarSyntacticObject.termAt`: the
  planar object and the term at a position.
* `Minimalist.PlanarSyntacticObject.positionsMulIso`: the positions of a Merge.

## Main results

* `Minimalist.PlanarSyntacticObject.map_termAt_univ`: the objects at the positions are the terms,
  one per position.
* `Minimalist.PlanarSyntacticObject.exists_orderIso`: the planar forms of a syntactic object have
  isomorphic positions, with the same terms.
* `Minimalist.PlanarSyntacticObject.isBranching_of_not_isMax`: a position that is not a leaf
  branches.
* `Minimalist.PlanarSyntacticObject.cCommands_of_covBy`: a daughter c-commands what its mother
  dominates outside it.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

open RoseTree SyntacticObject PhraseStructure

variable {α : Type*}

namespace PlanarSyntacticObject

/-! ### Terms at positions -/

variable {t : PlanarSyntacticObject α} {p : t.toTree.Positions}
    {y : SyntacticObject α}

theorem isSome_subAt? (p : t.toTree.Positions) : (t.subAt? p.val).isSome := by
  have h := p.getElem?_eq
  rw [getElem?_toTree] at h
  cases hs : t.subAt? p.val with
  | none => rw [hs] at h; cases h
  | some x => rfl

variable (t) in
/-- The planar object at a position, with the order of daughters it has in `t`. -/
def planarTermAt (p : t.toTree.Positions) : PlanarSyntacticObject α :=
  (t.subAt? p.val).get (isSome_subAt? p)

/-- The subtree at a position is the tree of the planar object there. -/
@[simp] theorem toTree_planarTermAt : (t.planarTermAt p).toTree = p.subtree := by
  have h := p.getElem?_eq
  rw [getElem?_toTree, ← Option.some_get (isSome_subAt? p), Option.map_some] at h
  exact Option.some.inj h

variable (t) in
/-- The term of `t` at a position. -/
def termAt (p : t.toTree.Positions) : SyntacticObject α :=
  (t.planarTermAt p).toSyntacticObject

@[simp] theorem toSyntacticObject_planarTermAt :
    (t.planarTermAt p).toSyntacticObject = t.termAt p := rfl

/-- The objects at the positions are the terms, one per position. -/
theorem map_termAt_univ (t : PlanarSyntacticObject α) :
    (Finset.univ : Finset t.toTree.Positions).val.map t.termAt =
      t.toSyntacticObject.terms := by
  obtain ⟨M, hM, hterms⟩ : ∃ M : Multiset (PlanarSyntacticObject α),
      M.map toTree = t.toTree.subtrees ∧
        M.map toSyntacticObject = t.toSyntacticObject.terms := by
    induction t using FreeMagma.recOnMul with
    | ih1 a => exact ⟨{FreeMagma.of a}, by simp, by simp⟩
    | ih2 l r hl hr =>
      obtain ⟨L, hL, hL'⟩ := hl
      obtain ⟨N, hN, hN'⟩ := hr
      exact ⟨(l * r) ::ₘ (L + N), by simp [hL, hN], by simp [hL', hN']⟩
  have h : (Finset.univ : Finset t.toTree.Positions).val.map t.planarTermAt = M := by
    apply Multiset.map_injective toTree_injective
    rw [hM, ← Positions.map_subtree_univ, Multiset.map_map]
    exact Multiset.map_congr rfl fun _ _ ↦ toTree_planarTermAt
  rw [← hterms, ← h, Multiset.map_map]
  rfl

/-- A term of an object is the object at some position. -/
theorem exists_termAt_eq_iff : (∃ p, t.termAt p = y) ↔ y ≤ t.toSyntacticObject := by
  rw [← mem_terms, ← map_termAt_univ]
  simp

theorem length_children_subtree (hp : ¬ IsMax p) : p.subtree.children.length = 2 := by
  rw [Positions.isMax_iff] at hp
  have h := length_children_toTree (t.planarTermAt p)
  rw [toTree_planarTermAt] at h
  exact h.resolve_left (by simpa using hp)

/-- A position that is not a leaf branches. -/
theorem isBranching_of_not_isMax (hp : ¬ IsMax p) : IsBranching p :=
  (isBranching_iff_mem_branching p).2 ⟨_, p.getElem?_eq, (length_children_subtree hp).ge⟩

variable {a : t.toTree.Positions} {x : SyntacticObject α}

theorem parent_mem_branching (ha : a ≠ ⊥) : a.val.parent ∈ t.toTree.branching := by
  have hc : a.subtree ∈ (Order.pred a).subtree.children :=
    Positions.mem_children_subtree.2
      ⟨a, Order.pred_covBy_of_not_isMin (by simpa [isMin_iff_eq_bot] using ha), rfl⟩
  have hso := length_children_toTree (t.planarTermAt (Order.pred a))
  rw [toTree_planarTermAt] at hso
  refine mem_positionsWhere.2 ⟨_, (Order.pred a).getElem?_eq, ?_⟩
  generalize (Order.pred a).subtree = s at hc hso
  obtain ⟨v, cs⟩ := s
  rcases hso with h0 | h2 <;>
    grind [List.length_eq_zero_iff, children_node]

/-! ### The positions of a Merge -/

section Mul

variable {l r s : PlanarSyntacticObject α}

theorem mem_validPaths_iff {q : GornAddress} :
    q ∈ t.toTree.validPaths ↔ (t.subAt? q).isSome := by
  rw [mem_validPaths_iff_isSome, getElem?_toTree, Option.isSome_map]

/-- The position of a Merge that is the root, a position of the left daughter, or one of the
right. -/
private def positionsMul :
    WithBot (l.toTree.Positions ⊕ r.toTree.Positions) → (l * r).toTree.Positions
  | ⊥ => ⊥
  | some (.inl p) => ⟨.of 0 * p.val, mem_validPaths_iff.2 (mem_validPaths_iff.1 p.2)⟩
  | some (.inr p) => ⟨.of 1 * p.val, mem_validPaths_iff.2 (mem_validPaths_iff.1 p.2)⟩

private theorem positionsMul_surjective : Function.Surjective (positionsMul (l := l) (r := r)) := by
  rintro ⟨p, hp⟩
  obtain rfl | ⟨i, q, rfl⟩ := p.eq_one_or_exists_of_mul
  · exact ⟨⊥, rfl⟩
  have h := mem_validPaths_iff.1 hp
  match i, h with
  | 0, h => exact ⟨some (.inl ⟨q, mem_validPaths_iff.2 h⟩), rfl⟩
  | 1, h => exact ⟨some (.inr ⟨q, mem_validPaths_iff.2 h⟩), rfl⟩
  | _ + 2, h => exact absurd h (by obtain ⟨q⟩ := q; exact Bool.false_ne_true)

private theorem positionsMul_le_iff (x y : WithBot (l.toTree.Positions ⊕ r.toTree.Positions)) :
    positionsMul x ≤ positionsMul y ↔ x ≤ y := by
  have hne (i : ℕ) (q : GornAddress) : ¬ GornAddress.of i * q ≤ ⊥ := fun h ↦
    List.cons_ne_nil _ _ (congrArg GornAddress.toList (le_bot_iff.1 h))
  match x, y with
  | ⊥, y => exact iff_of_true (bot_le (a := positionsMul y)) bot_le
  | some (.inl p), ⊥ => exact iff_of_false (hne 0 p.val) (WithBot.not_coe_le_bot _)
  | some (.inr p), ⊥ => exact iff_of_false (hne 1 p.val) (WithBot.not_coe_le_bot _)
  | some (.inl p), some (.inl q) =>
    exact (GornAddress.of_mul_le_of_mul.trans (and_iff_right rfl)).trans
      ((Sum.inl_le_inl_iff (a := p) (b := q)).symm.trans
        (WithBot.coe_le_coe (a := Sum.inl p) (b := Sum.inl q)).symm)
  | some (.inr p), some (.inr q) =>
    exact (GornAddress.of_mul_le_of_mul.trans (and_iff_right rfl)).trans
      ((Sum.inr_le_inr_iff (a := p) (b := q)).symm.trans
        (WithBot.coe_le_coe (a := Sum.inr p) (b := Sum.inr q)).symm)
  | some (.inl p), some (.inr q) =>
    exact iff_of_false (fun h ↦ absurd (GornAddress.of_mul_le_of_mul.1 h).1 (by decide))
      fun h ↦ Sum.not_inl_le_inr (WithBot.coe_le_coe.1 h)
  | some (.inr p), some (.inl q) =>
    exact iff_of_false (fun h ↦ absurd (GornAddress.of_mul_le_of_mul.1 h).1 (by decide))
      fun h ↦ Sum.not_inr_le_inl (WithBot.coe_le_coe.1 h)

/-- The positions of a Merge are a root below the positions of its two daughters, which are not
ordered with respect to each other. -/
@[no_expose] noncomputable def positionsMulIso :
    WithBot (l.toTree.Positions ⊕ r.toTree.Positions) ≃o (l * r).toTree.Positions :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff positionsMul positionsMul_le_iff)
    positionsMul_surjective

@[simp] theorem termAt_positionsMulIso_bot :
    (l * r).termAt (positionsMulIso ⊥) = l.toSyntacticObject * r.toSyntacticObject := by
  exact congrArg (l * r).termAt (show positionsMulIso ⊥ = positionsMul ⊥ from rfl)

@[simp] theorem termAt_positionsMulIso_inl (p : l.toTree.Positions) :
    (l * r).termAt (positionsMulIso (WithBot.some (.inl p))) = l.termAt p := by
  exact (rfl : (l * r).termAt (positionsMul (some (.inl p))) = l.termAt p)

@[simp] theorem termAt_positionsMulIso_inr (p : r.toTree.Positions) :
    (l * r).termAt (positionsMulIso (WithBot.some (.inr p))) = r.termAt p := by
  exact (rfl : (l * r).termAt (positionsMul (some (.inr p))) = r.termAt p)

/-- Two planar forms of one syntactic object have isomorphic positions with the same terms, so that
dominance and the terms do not depend on the order of daughters. -/
theorem exists_orderIso (h : s.toSyntacticObject = t.toSyntacticObject) :
    ∃ e : s.toTree.Positions ≃o t.toTree.Positions, ∀ p, t.termAt (e p) = s.termAt p := by
  induction s using FreeMagma.recOnMul generalizing t with
  | ih1 a =>
    induction t using FreeMagma.recOnMul with
    | ih1 b =>
      obtain rfl := FreeCommMagma.of_injective h
      exact ⟨.refl _, fun _ ↦ rfl⟩
    | ih2 l r => exact absurd h (by simpa using FreeCommMagma.of_ne_mul _ _ _)
  | ih2 l r hl hr =>
    induction t using FreeMagma.recOnMul with
    | ih1 b => exact absurd h.symm (by simpa using FreeCommMagma.of_ne_mul _ _ _)
    | ih2 l' r' =>
      have hlr := h
      rw [toSyntacticObject_mul, toSyntacticObject_mul, FreeCommMagma.mul_eq_mul_iff] at hlr
      obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hlr <;> obtain ⟨e₁, he₁⟩ := hl h₁ <;>
        obtain ⟨e₂, he₂⟩ := hr h₂
      · refine ⟨positionsMulIso.symm.trans ((e₁.sumCongr e₂).withBotCongr.trans positionsMulIso),
          fun p ↦ ?_⟩
        obtain ⟨x, rfl⟩ := positionsMulIso.surjective p
        rw [OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]
        match x with
        | ⊥ => exact h.symm
        | some (.inl p) => exact he₁ p
        | some (.inr p) => exact he₂ p
      · refine ⟨positionsMulIso.symm.trans (((e₁.sumCongr e₂).trans
          (OrderIso.sumComm _ _)).withBotCongr.trans positionsMulIso), fun p ↦ ?_⟩
        obtain ⟨x, rfl⟩ := positionsMulIso.surjective p
        rw [OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]
        match x with
        | ⊥ => exact h.symm
        | some (.inl p) => exact he₁ p
        | some (.inr p) => exact he₂ p

end Mul

/-! ### Daughters -/

variable {c q : t.toTree.Positions}

theorem cCommands_of_covBy (hc : a ⋖ c) (hq : a < q) (hcq : ¬ c ≤ q) : t.toTree.CCommands c q :=
    by
  have hpar : c.val.parent = a.val := by rw [← Positions.pred_val, Order.pred_eq_of_covBy hc]
  exact (commands_iff_lt_of_covBy (Positions.covBy_iff.1 hc)
    (hpar ▸ parent_mem_branching (ne_bot_of_gt hc.lt))).2 ⟨hq, hcq⟩

end PlanarSyntacticObject

end Minimalist
