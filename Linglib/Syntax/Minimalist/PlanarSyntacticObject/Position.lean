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
daughter heads a position is not part of the object but of a head function.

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
* `Minimalist.PlanarSyntacticObject.injective_termAt_iff`: no term is at two positions exactly when
  the leaves are distinct.
* `Minimalist.PlanarSyntacticObject.exists_orderIso`: the planar forms of a syntactic object have
  isomorphic positions, with the same terms.
* `Minimalist.PlanarSyntacticObject.exists_orderIso_map`: relabelling the leaves keeps the
  positions.
* `Minimalist.PlanarSyntacticObject.exists_daughters`: a position that is not a leaf has two
  daughters, and its term is their Merge.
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

/-- No term is at two positions exactly when the leaves are distinct. -/
theorem injective_termAt_iff :
    Function.Injective t.termAt ↔ t.toSyntacticObject.leaves.Nodup := by
  rw [← nodup_terms_iff, ← map_termAt_univ]
  exact ⟨fun h ↦ Finset.univ.nodup.map h, fun h a b hab ↦
    Multiset.inj_on_of_nodup_map h a (Finset.mem_univ a) b (Finset.mem_univ b) hab⟩

/-- A term of an object is the object at some position. -/
theorem exists_termAt_eq_iff : (∃ p, t.termAt p = y) ↔ y ≤ t.toSyntacticObject := by
  rw [← mem_terms, ← map_termAt_univ]
  simp

theorem length_children_subtree (hp : ¬ IsMax p) : p.subtree.children.length = 2 := by
  rw [Positions.isMax_iff] at hp
  have h := length_children_toTree (t.planarTermAt p)
  rw [toTree_planarTermAt] at h
  exact h.resolve_left (by simpa using hp)

/-- A position that is not a leaf has exactly two daughters, and its term is their Merge. -/
theorem exists_daughters (hp : ¬ IsMax p) :
    ∃ d e, p ⋖ d ∧ p ⋖ e ∧ d ≠ e ∧ (∀ x, p ⋖ x → x = d ∨ x = e) ∧
      t.termAt p = t.termAt d * t.termAt e := by
  have h2 := length_children_subtree hp
  have hv (i : ℕ) (hi : i < 2) : p.val * .of i ∈ t.toTree.validPaths :=
    mul_of_mem_validPaths.2 ⟨_, p.getElem?_eq, by omega⟩
  refine ⟨⟨_, hv 0 (by omega)⟩, ⟨_, hv 1 (by omega)⟩,
    Positions.covBy_iff_exists_lt.2 ⟨0, by omega, rfl⟩,
    Positions.covBy_iff_exists_lt.2 ⟨1, by omega, rfl⟩, fun h ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · simpa using congrArg (fun q : t.toTree.Positions ↦ q.val.toList) h
  · obtain ⟨i, hi, hx⟩ := Positions.covBy_iff_exists_lt.1 hx
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [.inl (Subtype.ext hx), .inr (Subtype.ext hx)]
  · have key (i : ℕ) (hi : i < 2) : (t.planarTermAt ⟨_, hv i hi⟩).toTree ∈
        (t.planarTermAt p).toTree.children[i]? := by
      rw [toTree_planarTermAt, toTree_planarTermAt, ← getElem?_of]
      have h := Positions.getElem?_eq (⟨_, hv i hi⟩ : t.toTree.Positions)
      rwa [getElem?_mul, p.getElem?_eq] at h
    have h0 := key 0 (by omega)
    have h1 := key 1 (by omega)
    unfold termAt
    generalize t.planarTermAt p = q at h0 h1
    match q with
    | .of a => exact absurd h0 (by rintro ⟨⟩)
    | .mul l r =>
      rw [← toTree_injective (Option.some.inj h0), ← toTree_injective (Option.some.inj h1)]
      rfl

/-- The term at a leaf is an item. -/
theorem exists_termAt_eq_leaf (hp : IsMax p) : ∃ a, t.termAt p = .leaf a := by
  have h := Positions.isMax_iff.1 hp
  rw [← toTree_planarTermAt] at h
  unfold termAt
  match t.planarTermAt p, h with
  | .of a, _ => exact ⟨a, rfl⟩
  | .mul _ _, h => exact absurd h (by simp [toTree, RoseTree.children])

/-- A position that is not a leaf branches. -/
theorem isBranching_of_not_isMax (hp : ¬ IsMax p) : IsBranching p :=
  (isBranching_iff_mem_branching p).2 ⟨_, p.getElem?_eq, (length_children_subtree hp).ge⟩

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

theorem val_positionsMulIso_inl (p : l.toTree.Positions) :
    (positionsMulIso (r := r) (WithBot.some (.inl p))).val = .of 0 * p.val := by
  exact rfl

theorem val_positionsMulIso_inr (p : r.toTree.Positions) :
    (positionsMulIso (l := l) (WithBot.some (.inr p))).val = .of 1 * p.val := by
  exact rfl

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

variable {a c q : t.toTree.Positions}

theorem cCommands_of_covBy (hc : a ⋖ c) (hq : a < q) (hcq : ¬ c ≤ q) : CCommands c q :=
  (commands_iff_lt_of_covBy hc (isBranching_of_not_isMax hc.lt.not_isMax)).2 ⟨hq, hcq⟩

/-! ### Relabelling -/

variable {β : Type*}

private theorem eq_bot_of (b : β)
    (p : (toTree (FreeMagma.of b : PlanarSyntacticObject β)).Positions) : p = ⊥ := by
  have hbot : IsMax (⊥ : (toTree (FreeMagma.of b : PlanarSyntacticObject β)).Positions) :=
    RoseTree.Positions.isMax_iff.2 rfl
  exact (hbot bot_le).antisymm bot_le

private theorem exists_orderIso_of_eq_map (f : α → β) (t : PlanarSyntacticObject α) :
    ∀ t' : PlanarSyntacticObject β, t' = FreeMagma.map f t →
    ∃ e : t.toTree.Positions ≃o t'.toTree.Positions,
      ∀ p, t'.termAt (e p) = FreeCommMagma.map f (t.termAt p) := by
  induction t using FreeMagma.recOnMul with
  | ih1 a =>
    rintro _ rfl
    have h₁ := eq_bot_of a
    have h₂ := eq_bot_of (f a)
    refine ⟨⟨⟨fun _ ↦ ⊥, fun _ ↦ ⊥, fun p ↦ (h₁ p).symm, fun p ↦ (h₂ p).symm⟩, fun {p q} ↦ ?_⟩,
      fun p ↦ ?_⟩
    · rw [h₁ p, h₁ q]; exact iff_of_true le_rfl le_rfl
    · rw [h₁ p]; rfl
  | ih2 l r hl hr =>
    intro t' ht
    rw [map_mul] at ht
    subst ht
    obtain ⟨e₁, h₁⟩ := hl _ rfl
    obtain ⟨e₂, h₂⟩ := hr _ rfl
    refine ⟨positionsMulIso.symm.trans ((e₁.sumCongr e₂).withBotCongr.trans positionsMulIso),
      fun p ↦ ?_⟩
    obtain ⟨x, rfl⟩ := positionsMulIso.surjective p
    rw [OrderIso.trans_apply, OrderIso.trans_apply, OrderIso.symm_apply_apply]
    match x with
    | ⊥ =>
      exact (congrArg₂ (· * ·) (FreeCommMagma.map_toFreeCommMagma f l).symm
        (FreeCommMagma.map_toFreeCommMagma f r).symm).trans
        (map_mul (FreeCommMagma.map f) _ _).symm
    | some (.inl p) => exact h₁ p
    | some (.inr p) => exact h₂ p

/-- Relabelling the leaves keeps the positions, and relabels the term at each. -/
theorem exists_orderIso_map (f : α → β) (t : PlanarSyntacticObject α) :
    ∃ e : t.toTree.Positions ≃o (toTree (FreeMagma.map f t)).Positions,
      ∀ p, termAt (FreeMagma.map f t) (e p) = FreeCommMagma.map f (t.termAt p) :=
  exists_orderIso_of_eq_map f t _ rfl

end PlanarSyntacticObject

end Minimalist
