/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.Finset.Sort
public import Linglib.Core.Order.ForestOrder
public import Linglib.Core.Order.OrdConnected
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Atoms.Finite
public import Mathlib.Order.SuccPred.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Numberings of a rooted tree that keep its subtrees together

A rooted tree is given, as in `Mathlib/Order/SuccPred/Tree.lean`, by its ancestorship order, and the
subtree of an element `v` is `Set.Ici v`. We count the bijections `σ : α ≃ Fin n` along which every
subtree is order-connected, so that its elements have consecutive values.

Such a numbering is determined by the order it gives each element together with the elements that
cover it, and these orders can be chosen freely. If `k v` elements cover `v`, the tree has
`∏ v, (k v + 1)!` such numberings. In a linear order of `n` elements each element but the last is
covered by one, and the number is `2 ^ (n - 1)`.

A numbering is built from the local orders by giving each element a list of numbers, its *place*:
the ranks, in the local orders, of the elements on the path from the root to it, and then its own
rank among the elements that cover it. Elements are numbered as their places are ordered
lexicographically.

## Main definitions

* `Order.coverFinset`: an element together with the elements that cover it.
* `Order.LocalNumbering`: a numbering of each `Order.coverFinset`.
* `Order.LocalNumbering.ofEquiv`: the local numberings that a numbering gives.
* `Order.glueNumbering`: the numbering with the given local numberings.
* `Order.localNumberingEquiv`: numberings that keep subtrees together are local numberings.
* `Order.numberingEquivSet`: in a linear order, they are sets of elements other than `⊤`.

## Main results

* `Order.ordConnectedAlong_glueNumbering`: every subtree is order-connected along the numbering
  built from local numberings.
* `Order.card_ordConnectedAlong_Ici`: the number of such numberings of a rooted tree.
* `Order.card_ordConnectedAlong_Ici_of_linearOrder`: a linear order of `n` elements has
  `2 ^ (n - 1)`.

`[UPSTREAM]` candidate for `Mathlib/Combinatorics/Enumerative`.
-/

@[expose] public section

open Finset

namespace Order

variable {α : Type*} [PartialOrder α] {n : ℕ}

variable [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)] {a b v x y : α}

/-- An element together with the elements that cover it. -/
def coverFinset (v : α) : Finset α := insert v ({w | v ⋖ w} : Finset α)

@[simp] theorem mem_coverFinset : x ∈ coverFinset v ↔ x = v ∨ v ⋖ x := by simp [coverFinset]

theorem card_coverFinset : #(coverFinset v) = #{w | v ⋖ w} + 1 := card_insert_of_notMem (by simp)

/-- The elements that `a` stands for in `coverFinset v`: all of `Set.Ici a`, or `v` alone if `a` is
`v`. -/
private def block (v a : α) : Set α := {x | (v = a → x = a) ∧ a ≤ x}

omit [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)] in
private theorem self_mem_block : a ∈ block v a := ⟨fun _ ↦ rfl, le_rfl⟩

private theorem exists_mem_block (h : v ≤ x) : ∃ a ∈ coverFinset v, x ∈ block v a := by
  obtain rfl | h := h.eq_or_lt
  · exact ⟨v, by simp, self_mem_block⟩
  · obtain ⟨c, hc, hcx⟩ := exists_covBy_le_of_lt h
    exact ⟨c, by simp [hc], fun e ↦ absurd e hc.ne, hcx⟩

variable [OrderBot α]

/-- Two elements lie in the blocks of different members of some `coverFinset v`. -/
private theorem exists_separating (hxy : x ≠ y) :
    ∃ v, ∃ a ∈ coverFinset v, ∃ b ∈ coverFinset v, a ≠ b ∧ x ∈ block v a ∧ y ∈ block v b := by
  suffices ∀ v, v ≤ x → v ≤ y →
      ∃ v, ∃ a ∈ coverFinset v, ∃ b ∈ coverFinset v, a ≠ b ∧ x ∈ block v a ∧
    y ∈ block v b from this ⊥ bot_le bot_le
  intro v
  induction v using WellFoundedGT.induction with
  | _ v ih =>
  intro hx hy
  obtain ⟨a, ha, hxa⟩ := exists_mem_block hx
  obtain ⟨b, hb, hyb⟩ := exists_mem_block hy
  by_cases hab : a = b
  · subst hab
    have hva : v ≠ a := fun h ↦ hxy ((hxa.1 h).trans (hyb.1 h).symm)
    exact ih a ((mem_coverFinset.1 ha).resolve_left hva.symm).lt hxa.2 hyb.2
  · exact ⟨v, a, ha, b, hb, hab, hxa, hyb⟩

variable [PredOrder α]

omit [OrderBot α] in
private theorem not_mem_block_of_ne (ha : a ∈ coverFinset v) (hb : b ∈ coverFinset v) (hab : a ≠ b)
    (hx : x ∈ block v a) : x ∉ block v b := fun hy ↦ by
  have hc := IsForestOrder.le_total_of_le_of_le hx.2 hy.2
  rw [mem_coverFinset] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact hab rfl
  · exact hb.lt.not_ge (hx.1 rfl ▸ hy.2)
  · exact ha.lt.not_ge (hy.1 rfl ▸ hx.2)
  · exact hc.elim (fun h ↦ hb.2 ha.lt (h.lt_of_ne hab)) fun h ↦ ha.2 hb.lt (h.lt_of_ne hab.symm)

omit [OrderBot α] in
private theorem lt_of_mem_block {σ : α ≃ Fin n} (hσ : ∀ v, (Set.Ici v).OrdConnectedAlong σ)
    (ha : a ∈ coverFinset v) (hb : b ∈ coverFinset v) (hab : σ a < σ b) (hx : x ∈ block v a)
    (hy : y ∈ block v b) : σ x < σ y := by
  have hne : a ≠ b := fun h ↦ hab.ne (congrArg σ h)
  have hc : ∀ {c p q z}, p ∈ block v c → q ∈ block v c → σ p ≤ σ z → σ z ≤ σ q → z ∈ block v c :=
    fun {c p q z} hp hq hpz hzq ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · rw [hp.1 h] at hpz
      rw [hq.1 h] at hzq
      exact σ.injective (le_antisymm hzq hpz)
    · exact Set.ordConnectedAlong_iff.1 (hσ c) p hp.2 q hq.2 z hpz hzq
  by_contra h
  rcases lt_or_ge (σ y) (σ a) with h' | h'
  · exact not_mem_block_of_ne ha hb hne self_mem_block (hc hy self_mem_block h'.le hab.le)
  · exact not_mem_block_of_ne ha hb hne (hc self_mem_block hx h' (not_lt.1 h)) hy

/-- A numbering of each element together with the elements that cover it. -/
abbrev LocalNumbering (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableRel (α := α) (· ⋖ ·)] := ∀ v : α, coverFinset v ≃ Fin #(coverFinset v)

/-- The local numberings that a numbering gives. -/
noncomputable def LocalNumbering.ofEquiv (σ : α ≃ Fin n) : LocalNumbering α := fun v ↦
  Fintype.equivFinOfInjective (fun x : coverFinset v ↦ σ x)
    (σ.injective.comp Subtype.val_injective) (Fintype.card_coe _)

omit [OrderBot α] [PredOrder α] in
theorem LocalNumbering.ofEquiv_lt_iff {σ : α ≃ Fin n} {x y : coverFinset v} :
    ofEquiv σ v x < ofEquiv σ v y ↔ σ x < σ y :=
  Fintype.equivFinOfInjective_lt_iff _ _

private def rank (o : LocalNumbering α) (v a : α) : ℕ :=
  if h : a ∈ coverFinset v then o v ⟨a, h⟩ else 0

omit [OrderBot α] [PredOrder α] in
private theorem rank_lt_rank (o : LocalNumbering α) (ha : a ∈ coverFinset v)
    (hb : b ∈ coverFinset v) :
    rank o v a < rank o v b ↔ o v ⟨a, ha⟩ < o v ⟨b, hb⟩ := by
  simp only [rank, ha, hb, ↓reduceDIte, Fin.lt_def]

omit [OrderBot α] [PredOrder α] in
private theorem rank_lt_or_gt (o : LocalNumbering α) (ha : a ∈ coverFinset v)
    (hb : b ∈ coverFinset v)
    (hab : a ≠ b) : rank o v a < rank o v b ∨ rank o v b < rank o v a := by
  rw [rank_lt_rank o ha hb, rank_lt_rank o hb ha]
  exact lt_or_gt_of_ne fun h ↦ hab (congrArg Subtype.val ((o v).injective h))

private noncomputable def path (o : LocalNumbering α) (v : α) : List ℕ :=
  open Classical in
  if IsMin v then [] else path o (Order.pred v) ++ [rank o (Order.pred v) v]
termination_by wellFounded_lt.wrap v
decreasing_by exact Order.pred_lt_of_not_isMin ‹_›

omit [OrderBot α] in
private theorem path_of_covBy (o : LocalNumbering α) (h : v ⋖ x) :
    path o x = path o v ++ [rank o v x] := by
  rw [path, ite_eq_right h.lt.not_isMin, h.pred_eq]

private noncomputable def place (o : LocalNumbering α) (v : α) : List ℕ := path o v ++ [rank o v v]

omit [OrderBot α] in
private theorem prefix_path (o : LocalNumbering α) (h : a ≤ x) : path o a <+: path o x := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
  obtain rfl | h := h.eq_or_lt
  · exact List.prefix_rfl
  · have hx := Order.pred_covBy_of_not_isMin h.not_isMin
    exact (ih _ hx.lt (Order.le_pred_of_lt h)).trans (path_of_covBy o hx ▸ List.prefix_append _ _)

omit [OrderBot α] in
private theorem prefix_place (o : LocalNumbering α) (ha : a ∈ coverFinset v) (hx : x ∈ block v a) :
    path o v ++ [rank o v a] <+: place o x := by
  obtain rfl | h := mem_coverFinset.1 ha
  · rw [hx.1 rfl]; exact List.prefix_rfl
  · exact path_of_covBy o h ▸ (prefix_path o hx.2).trans (List.prefix_append _ _)

omit [OrderBot α] in
private theorem place_lt_place (o : LocalNumbering α) (ha : a ∈ coverFinset v)
    (hb : b ∈ coverFinset v)
    (hab : rank o v a < rank o v b) (hx : x ∈ block v a) (hy : y ∈ block v b) :
    place o x < place o y := by
  obtain ⟨s, hs⟩ := prefix_place o ha hx
  obtain ⟨t, ht⟩ := prefix_place o hb hy
  rw [← hs, ← ht, List.append_assoc, List.append_assoc, List.append_left_lt_iff]
  exact List.cons_lt_cons_of_lt hab

private theorem place_injective (o : LocalNumbering α) : Function.Injective (place o) :=
  fun x y h ↦ by
  by_contra hxy
  obtain ⟨v, a, ha, b, hb, hab, hx, hy⟩ := exists_separating hxy
  rcases rank_lt_or_gt o ha hb hab with h' | h'
  exacts [(place_lt_place o ha hb h' hx hy).ne h, (place_lt_place o hb ha h' hy hx).ne' h]

variable (hn : Fintype.card α = n) (o : LocalNumbering α)

/-- The numbering of a rooted tree with the given local numberings, in which the subtree of an
element lies where the element does in the local numbering of its parent. -/
@[no_expose] noncomputable def glueNumbering : α ≃ Fin n :=
  Fintype.equivFinOfInjective (place o) (place_injective o) hn

theorem ordConnectedAlong_glueNumbering :
    ∀ v, (Set.Ici v).OrdConnectedAlong (glueNumbering hn o) := by
  refine fun v ↦ Set.ordConnectedAlong_iff.2 fun x hx y hy z hxz hzy ↦ ?_
  by_contra hz
  obtain ⟨u, a, ha, b, hb, hab, hva, hzb⟩ := exists_separating fun h : v = z ↦ hz h.le
  have hu : u ≠ a := fun h ↦ by
    subst h
    exact hz (hva.1 rfl ▸ ((mem_coverFinset.1 hb).resolve_left hab.symm).le.trans hzb.2)
  have hmem : ∀ {w}, v ≤ w → w ∈ block u a := fun h ↦ ⟨fun h ↦ absurd h hu, hva.2.trans h⟩
  rcases rank_lt_or_gt o ha hb hab with h | h
  · exact hzy.not_gt ((Fintype.equivFinOfInjective_lt_iff (place_injective o) hn).2
      (place_lt_place o ha hb h (hmem hy) hzb))
  · exact hxz.not_gt ((Fintype.equivFinOfInjective_lt_iff (place_injective o) hn).2
      (place_lt_place o hb ha h hzb (hmem hx)))

theorem glueNumbering_lt_iff {x y : coverFinset v} :
    glueNumbering hn o x < glueNumbering hn o y ↔ o v x < o v y := by
  have key : ∀ {x y : coverFinset v}, o v x < o v y → glueNumbering hn o x < glueNumbering hn o y :=
    fun {x y} h ↦ (Fintype.equivFinOfInjective_lt_iff (place_injective o) hn).2 <|
      place_lt_place o x.2 y.2 ((rank_lt_rank o x.2 y.2).2 h) self_mem_block self_mem_block
  refine ⟨fun h ↦ ?_, key⟩
  by_contra h'
  rcases (not_lt.1 h').eq_or_lt with e | h'
  exacts [h.ne (congrArg _ (congrArg Subtype.val ((o v).injective e.symm))), h.not_gt (key h')]

/-- The numberings of a rooted tree along which every subtree is order-connected are the choices of
a local numbering at each element. -/
noncomputable def localNumberingEquiv :
    {σ : α ≃ Fin n // ∀ v, (Set.Ici v).OrdConnectedAlong σ} ≃ LocalNumbering α where
  toFun σ := .ofEquiv σ.1
  invFun o := ⟨glueNumbering hn o, ordConnectedAlong_glueNumbering hn o⟩
  left_inv σ := Subtype.ext <| Eq.symm <| Equiv.eq_of_forall_lt_imp_lt fun x y h ↦ by
    obtain ⟨v, a, ha, b, hb, hab, hx, hy⟩ := exists_separating fun e ↦ h.ne (congrArg σ.1 e)
    have h' : σ.1 a < σ.1 b := (lt_or_gt_of_ne (σ.1.injective.ne hab)).resolve_right
      fun h' ↦ h.not_gt (lt_of_mem_block σ.2 hb ha h' hy hx)
    let o : LocalNumbering α := .ofEquiv σ.1
    exact (Fintype.equivFinOfInjective_lt_iff (place_injective o) hn).2 (place_lt_place o ha hb
      ((rank_lt_rank o ha hb).2 (LocalNumbering.ofEquiv_lt_iff.2 h')) hx hy)
  right_inv o := funext fun v ↦ Equiv.eq_of_forall_lt_imp_lt fun x y h ↦
    (glueNumbering_lt_iff hn o).1 (LocalNumbering.ofEquiv_lt_iff.1 h)

include hn in
/-- A rooted tree in which `k v` elements cover `v` has `∏ v, (k v + 1)!` numberings along which
every subtree is order-connected. -/
theorem card_ordConnectedAlong_Ici :
    Nat.card {σ : α ≃ Fin n // ∀ v, (Set.Ici v).OrdConnectedAlong σ} =
    ∏ v : α, (#{w | v ⋖ w} + 1).factorial := by
  rw [Nat.card_congr (localNumberingEquiv hn), Nat.card_pi]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (coverFinset v).equivFin, Fintype.card_coe,
    card_coverFinset]

/-! ### Linear orders -/

section LinearOrder

variable {α : Type*} [LinearOrder α] [OrderTop α] [Fintype α] {n : ℕ}

/-- A linear order of `n` elements has `2 ^ (n - 1)` numberings along which every `Set.Ici v` is
order-connected. -/
theorem card_ordConnectedAlong_Ici_of_linearOrder (hn : Fintype.card α = n) :
    Nat.card {σ : α ≃ Fin n // ∀ v, (Set.Ici v).OrdConnectedAlong σ} = 2 ^ (n - 1) := by
  classical
  let _ : OrderBot α := Fintype.toOrderBot α
  let _ : PredOrder α := PredOrder.ofLinearWellFoundedGT α
  have h : ∀ v : α, (#{w | v ⋖ w} + 1).factorial = if v = ⊤ then 1 else 2 := fun v ↦ by
    split_ifs with hv
    · simp [hv, CovBy]
    · obtain ⟨w, hw, -⟩ := exists_covBy_le_of_lt (lt_top_iff_ne_top.2 hv)
      rw [card_eq_one.2 ⟨w, by ext x; simpa using ⟨fun h ↦ h.unique_right hw, (· ▸ hw)⟩⟩,
        Nat.factorial_two]
  rw [card_ordConnectedAlong_Ici hn, prod_congr rfl fun v _ ↦ h v, prod_ite, prod_const_one,
    one_mul, prod_const, filter_ne', card_erase_of_mem (mem_univ _), card_univ, hn]

/-- The numberings of a linear order along which every `Set.Ici v` is order-connected are the
choices of the elements that come after `⊤`. -/
noncomputable def numberingEquivSet (hn : Fintype.card α = n) :
    {σ : α ≃ Fin n // ∀ v, (Set.Ici v).OrdConnectedAlong σ} ≃ Set {a : α // a ≠ ⊤} :=
  .ofBijective (fun σ ↦ {a | σ.1 ⊤ < σ.1 a}) <| by
    classical
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun σ τ h ↦ Subtype.ext <|
      Equiv.eq_of_forall_lt_imp_lt fun _ _ ↦
        Set.lt_of_forall_ordConnectedAlong_Ici σ.1.injective τ.1.injective σ.2 τ.2 fun a ↦ ?_, ?_⟩
    · obtain rfl | ha := eq_or_ne a ⊤
      · simp
      · exact Set.ext_iff.1 h ⟨a, ha⟩
    · rw [card_ordConnectedAlong_Ici_of_linearOrder hn, Nat.card_eq_fintype_card, Fintype.card_set,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]

@[simp] theorem mem_numberingEquivSet (hn : Fintype.card α = n)
    {σ : {σ : α ≃ Fin n // ∀ v, (Set.Ici v).OrdConnectedAlong σ}} {a : {a : α // a ≠ ⊤}} :
    a ∈ numberingEquivSet hn σ ↔ σ.1 ⊤ < σ.1 a := Iff.rfl

end LinearOrder

end Order
