/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.RoseTree.Positions
public import Linglib.Syntax.Command.RoseTree
public import Linglib.Syntax.Minimalist.SyntacticObject.Planar

/-!
# Positions of planar syntactic objects

The positions of a planar syntactic object, the paths to the vertices of its constituency tree,
form a rooted tree (`RoseTree.Positions`). Each carries a term, the object at that address. Which
daughter heads a position is not part of the object but of a head function (`Label/Head.lean`).

## Main definitions

* `Minimalist.PlanarSyntacticObject.planarTermAt`, `Minimalist.PlanarSyntacticObject.termAt`: the
  planar object and the term at a position.

## Main results

* `Minimalist.PlanarSyntacticObject.map_termAt_univ`: the objects at the positions are the terms,
  one per position.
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
    grind [arity, List.length_eq_zero_iff, children_node]

/-! ### Daughters -/

variable {c d e q q' : t.toTree.Positions}

theorem eq_or_eq_of_covBy (hc : a ⋖ c) (hd : a ⋖ d) (hcd : c ≠ d) (he : a ⋖ e) : e = c ∨ e = d := by
  have hlen := length_children_subtree (not_isMax_of_lt hc.lt)
  have hlt : ∀ (r : t.toTree.Positions) (m : ℕ), r.val = a.val * .of m → m < 2 := by
    intro r m hm
    have hr := r.2
    rw [hm] at hr
    obtain ⟨s, hs, hms⟩ := mul_of_mem_validPaths.1 hr
    rw [a.getElem?_eq, Option.some.injEq] at hs
    exact hlen ▸ hs ▸ hms
  obtain ⟨i, hi⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 hc)
  obtain ⟨j, hj⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 hd)
  obtain ⟨k, hk⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 he)
  have := hlt c i hi
  have := hlt d j hj
  have := hlt e k hk
  have hij : i ≠ j := fun h ↦ hcd (Subtype.ext (by rw [hi, hj, h]))
  rcases (by omega : k = i ∨ k = j) with rfl | rfl
  · exact .inl (Subtype.ext (hk.trans hi.symm))
  · exact .inr (Subtype.ext (hk.trans hj.symm))

theorem cCommands_of_covBy (hc : a ⋖ c) (hq : a < q) (hcq : ¬ c ≤ q) : t.toTree.CCommands c q :=
    by
  have hpar : c.val.parent = a.val := by rw [← Positions.pred_val, Order.pred_eq_of_covBy hc]
  exact (commands_iff_lt_of_covBy (Positions.covBy_iff.1 hc)
    (hpar ▸ parent_mem_branching (ne_bot_of_gt hc.lt))).2 ⟨hq, hcq⟩

theorem not_cCommands_of_covBy (hc : a ⋖ c) (hd : a ⋖ d) (hcd : c ≠ d) (hcq : c < q)
    (hdq' : d ≤ q') : ¬ t.toTree.CCommands q q' :=
  not_commands_of_covBy_of_lt (Positions.covBy_iff.1 hd)
    ((isBranching_iff_mem_branching c).1 (isBranching_of_not_isMax (not_isMax_of_lt hcq)))
    (Subtype.coe_lt_coe.2 hc.lt)
    (fun h ↦ hcd (IsForestOrder.eq_of_covBy_of_le hc hd le_rfl (Subtype.coe_le_coe.1 h)))
    (Subtype.coe_lt_coe.2 hcq) (Subtype.coe_le_coe.2 hdq')

end PlanarSyntacticObject

end Minimalist
