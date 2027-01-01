/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.ForestOrder
public import Linglib.Syntax.WordOrder.Arrangement
public import Linglib.Syntax.WordOrder.Projectivity
public import Mathlib.Order.Atoms.Finite
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.List.Lex
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Projective arrangements of a tree

A projective arrangement of a tree is determined by the order it gives each word together with the
dependents of that word, and these orders can be chosen freely. A tree in which the word `v` has
`k v` dependents therefore has `∏ v, (k v + 1)!` projective arrangements.

An arrangement is built from the orders by giving each word a list of numbers, its *place*: the
ranks, in the local orders, of the words on the path from the root to it, and then its own rank
among its dependents. Words are arranged as their places are ordered lexicographically.

## Main definitions

* `WordOrder.nbhd`: a word together with its dependents.
* `WordOrder.LocalOrders`: a choice of an order for each word together with its dependents.
* `WordOrder.arrange`: the arrangement with the given local orders.
* `WordOrder.projectiveEquiv`: projective arrangements are choices of local orders.
* `WordOrder.projectiveEquivSet`: projective arrangements of a chain are choices of sides.

## Main results

* `WordOrder.isProjective_arrange`: the arrangement built from local orders is projective.
* `WordOrder.card_isProjective`: the number of projective arrangements of a tree.
* `WordOrder.card_isProjective_of_linearOrder`: a chain of `n` words has `2 ^ (n - 1)`.

## References

* [kuhlmann-nivre-2006]
-/

@[expose] public section

open Finset

namespace WordOrder

variable {α : Type*} [PartialOrder α] {n : ℕ}

variable [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)] {a b v x y : α}

/-- A word together with its dependents. -/
def nbhd (v : α) : Finset α := insert v ({w | v ⋖ w} : Finset α)

@[simp] theorem mem_nbhd : x ∈ nbhd v ↔ x = v ∨ v ⋖ x := by simp [nbhd]

theorem card_nbhd : #(nbhd v) = #{w | v ⋖ w} + 1 := card_insert_of_notMem (by simp)

/-- The words that `a` stands for among the neighbours of `v`: all that `a` dominates, or `v` alone
if `a` is `v`. -/
private def block (v a : α) : Set α := {x | (v = a → x = a) ∧ a ≤ x}

omit [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)] in
private theorem self_mem_block : a ∈ block v a := ⟨fun _ ↦ rfl, le_rfl⟩

private theorem exists_mem_block (h : v ≤ x) : ∃ a ∈ nbhd v, x ∈ block v a := by
  obtain rfl | h := h.eq_or_lt
  · exact ⟨v, by simp, self_mem_block⟩
  · obtain ⟨c, hc, hcx⟩ := exists_covBy_le_of_lt h
    exact ⟨c, by simp [hc], fun e ↦ absurd e hc.ne, hcx⟩

variable [OrderBot α]

/-- Two words are dominated by different members of some neighbourhood. -/
private theorem exists_separating (hxy : x ≠ y) :
    ∃ v, ∃ a ∈ nbhd v, ∃ b ∈ nbhd v, a ≠ b ∧ x ∈ block v a ∧ y ∈ block v b := by
  suffices ∀ v, v ≤ x → v ≤ y → ∃ v, ∃ a ∈ nbhd v, ∃ b ∈ nbhd v, a ≠ b ∧ x ∈ block v a ∧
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
    exact ih a ((mem_nbhd.1 ha).resolve_left hva.symm).lt hxa.2 hyb.2
  · exact ⟨v, a, ha, b, hb, hab, hxa, hyb⟩

variable [PredOrder α]

omit [OrderBot α] in
private theorem not_mem_block_of_ne (ha : a ∈ nbhd v) (hb : b ∈ nbhd v) (hab : a ≠ b)
    (hx : x ∈ block v a) : x ∉ block v b := fun hy ↦ by
  have hc := IsForestOrder.le_total_of_le_of_le hx.2 hy.2
  rw [mem_nbhd] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact hab rfl
  · exact hb.lt.not_ge (hx.1 rfl ▸ hy.2)
  · exact ha.lt.not_ge (hy.1 rfl ▸ hx.2)
  · exact hc.elim (fun h ↦ hb.2 ha.lt (h.lt_of_ne hab)) fun h ↦ ha.2 hb.lt (h.lt_of_ne hab.symm)

omit [OrderBot α] in
private theorem lt_of_mem_block {σ : Arrangement α n} (hσ : σ.IsProjective)
    (ha : a ∈ nbhd v) (hb : b ∈ nbhd v) (hab : σ a < σ b) (hx : x ∈ block v a)
    (hy : y ∈ block v b) : σ x < σ y := by
  have hne : a ≠ b := fun h ↦ hab.ne (congrArg σ h)
  have hc : ∀ {c p q z}, p ∈ block v c → q ∈ block v c → σ p ≤ σ z → σ z ≤ σ q → z ∈ block v c :=
    fun {c p q z} hp hq hpz hzq ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · rw [hp.1 h] at hpz
      rw [hq.1 h] at hzq
      exact σ.injective (le_antisymm hzq hpz)
    · simpa using (hσ c).out ⟨p, hp.2, rfl⟩ ⟨q, hq.2, rfl⟩ ⟨hpz, hzq⟩
  by_contra h
  rcases lt_or_ge (σ y) (σ a) with h' | h'
  · exact not_mem_block_of_ne ha hb hne self_mem_block (hc hy self_mem_block h'.le hab.le)
  · exact not_mem_block_of_ne ha hb hne (hc self_mem_block hx h' (not_lt.1 h)) hy

/-- An order of each word together with its dependents. -/
abbrev LocalOrders (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α]
    [DecidableRel (α := α) (· ⋖ ·)] := ∀ v : α, Arrangement (nbhd v) #(nbhd v)

private def rank (o : LocalOrders α) (v a : α) : ℕ := if h : a ∈ nbhd v then o v ⟨a, h⟩ else 0

omit [OrderBot α] [PredOrder α] in
private theorem rank_lt_rank (o : LocalOrders α) (ha : a ∈ nbhd v) (hb : b ∈ nbhd v) :
    rank o v a < rank o v b ↔ o v ⟨a, ha⟩ < o v ⟨b, hb⟩ := by
  simp only [rank, ha, hb, ↓reduceDIte, Fin.lt_def]

omit [OrderBot α] [PredOrder α] in
private theorem rank_lt_or_gt (o : LocalOrders α) (ha : a ∈ nbhd v) (hb : b ∈ nbhd v)
    (hab : a ≠ b) : rank o v a < rank o v b ∨ rank o v b < rank o v a := by
  rw [rank_lt_rank o ha hb, rank_lt_rank o hb ha]
  exact lt_or_gt_of_ne fun h ↦ hab (congrArg Subtype.val ((o v).injective h))

private noncomputable def path (o : LocalOrders α) (v : α) : List ℕ :=
  open Classical in
  if IsMin v then [] else path o (Order.pred v) ++ [rank o (Order.pred v) v]
termination_by wellFounded_lt.wrap v
decreasing_by exact Order.pred_lt_of_not_isMin ‹_›

omit [OrderBot α] in
private theorem path_of_covBy (o : LocalOrders α) (h : v ⋖ x) :
    path o x = path o v ++ [rank o v x] := by
  rw [path, ite_eq_right h.lt.not_isMin, h.pred_eq]

private noncomputable def place (o : LocalOrders α) (v : α) : List ℕ := path o v ++ [rank o v v]

omit [OrderBot α] in
private theorem prefix_path (o : LocalOrders α) (h : a ≤ x) : path o a <+: path o x := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
  obtain rfl | h := h.eq_or_lt
  · exact List.prefix_rfl
  · have hx := Order.pred_covBy_of_not_isMin h.not_isMin
    exact (ih _ hx.lt (Order.le_pred_of_lt h)).trans (path_of_covBy o hx ▸ List.prefix_append _ _)

omit [OrderBot α] in
private theorem prefix_place (o : LocalOrders α) (ha : a ∈ nbhd v) (hx : x ∈ block v a) :
    path o v ++ [rank o v a] <+: place o x := by
  obtain rfl | h := mem_nbhd.1 ha
  · rw [hx.1 rfl]; exact List.prefix_rfl
  · exact path_of_covBy o h ▸ (prefix_path o hx.2).trans (List.prefix_append _ _)

omit [OrderBot α] in
private theorem place_lt_place (o : LocalOrders α) (ha : a ∈ nbhd v) (hb : b ∈ nbhd v)
    (hab : rank o v a < rank o v b) (hx : x ∈ block v a) (hy : y ∈ block v b) :
    place o x < place o y := by
  obtain ⟨s, hs⟩ := prefix_place o ha hx
  obtain ⟨t, ht⟩ := prefix_place o hb hy
  rw [← hs, ← ht, List.append_assoc, List.append_assoc, List.append_left_lt_iff]
  exact List.cons_lt_cons_of_lt hab

private theorem place_injective (o : LocalOrders α) : Function.Injective (place o) :=
  fun x y h ↦ by
  by_contra hxy
  obtain ⟨v, a, ha, b, hb, hab, hx, hy⟩ := exists_separating hxy
  rcases rank_lt_or_gt o ha hb hab with h' | h'
  exacts [(place_lt_place o ha hb h' hx hy).ne h, (place_lt_place o hb ha h' hy hx).ne' h]

variable (hn : Fintype.card α = n) (o : LocalOrders α)

/-- The arrangement with the given local orders, in which every phrase lies where its head does in
the local order of the word above. -/
@[no_expose] noncomputable def arrange : Arrangement α n :=
  .ofInjective (place o) (place_injective o) hn

theorem isProjective_arrange : (arrange hn o).IsProjective := by
  refine fun v ↦ ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ k ⟨hxz, hzy⟩
  obtain ⟨z, rfl⟩ := (arrange hn o).surjective k
  refine ⟨z, ?_, rfl⟩
  by_contra hz
  obtain ⟨u, a, ha, b, hb, hab, hva, hzb⟩ := exists_separating fun h : v = z ↦ hz h.le
  have hu : u ≠ a := fun h ↦ by
    subst h
    exact hz (hva.1 rfl ▸ ((mem_nbhd.1 hb).resolve_left hab.symm).le.trans hzb.2)
  have hmem : ∀ {w}, v ≤ w → w ∈ block u a := fun h ↦ ⟨fun h ↦ absurd h hu, hva.2.trans h⟩
  rcases rank_lt_or_gt o ha hb hab with h | h
  · exact hzy.not_gt ((Arrangement.ofInjective_lt_iff (place_injective o) hn).2
      (place_lt_place o ha hb h (hmem hy) hzb))
  · exact hxz.not_gt ((Arrangement.ofInjective_lt_iff (place_injective o) hn).2
      (place_lt_place o hb ha h hzb (hmem hx)))

theorem arrange_lt_iff {x y : nbhd v} : arrange hn o x < arrange hn o y ↔ o v x < o v y := by
  have key : ∀ {x y : nbhd v}, o v x < o v y → arrange hn o x < arrange hn o y :=
    fun {x y} h ↦ (Arrangement.ofInjective_lt_iff (place_injective o) hn).2 <|
      place_lt_place o x.2 y.2 ((rank_lt_rank o x.2 y.2).2 h) self_mem_block self_mem_block
  refine ⟨fun h ↦ ?_, key⟩
  by_contra h'
  rcases (not_lt.1 h').eq_or_lt with e | h'
  exacts [h.ne (congrArg _ (congrArg Subtype.val ((o v).injective e.symm))), h.not_gt (key h')]

/-- The projective arrangements of a tree are the choices of an order for each word together with
its dependents. -/
noncomputable def projectiveEquiv :
    {σ : Arrangement α n // σ.IsProjective} ≃ LocalOrders α where
  toFun σ v := σ.1.restrict (nbhd v)
  invFun o := ⟨arrange hn o, isProjective_arrange hn o⟩
  left_inv σ := Subtype.ext <| Eq.symm <| Arrangement.ext_of_lt fun x y h ↦ by
    obtain ⟨v, a, ha, b, hb, hab, hx, hy⟩ := exists_separating fun e ↦ h.ne (congrArg σ.1 e)
    have h' : σ.1 a < σ.1 b := (lt_or_gt_of_ne (σ.1.injective.ne hab)).resolve_right
      fun h' ↦ h.not_gt (lt_of_mem_block σ.2 hb ha h' hy hx)
    let o : LocalOrders α := fun v ↦ σ.1.restrict (nbhd v)
    exact (Arrangement.ofInjective_lt_iff (place_injective o) hn).2 (place_lt_place o ha hb
      ((rank_lt_rank o ha hb).2 ((Arrangement.restrict_lt_iff _ _).2 h')) hx hy)
  right_inv o := funext fun v ↦ Arrangement.ext_of_lt fun x y h ↦
    (arrange_lt_iff hn o).1 ((Arrangement.restrict_lt_iff _ _).1 h)

include hn in
/-- A tree has `∏ v, (deg v + 1)!` projective arrangements. -/
theorem card_isProjective : Nat.card {σ : Arrangement α n // σ.IsProjective} =
    ∏ v : α, (#{w | v ⋖ w} + 1).factorial := by
  rw [Nat.card_congr (projectiveEquiv hn), Nat.card_pi]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (nbhd v).equivFin, Fintype.card_coe, card_nbhd]

/-! ### Chains -/

section LinearOrder

variable {α : Type*} [LinearOrder α] [OrderTop α] [Fintype α] {n : ℕ}

/-- A chain of `n` words has `2 ^ (n - 1)` projective arrangements. -/
theorem card_isProjective_of_linearOrder (hn : Fintype.card α = n) :
    Nat.card {σ : Arrangement α n // σ.IsProjective} = 2 ^ (n - 1) := by
  classical
  let _ : OrderBot α := Fintype.toOrderBot α
  let _ : PredOrder α := PredOrder.ofLinearWellFoundedGT α
  have h : ∀ v : α, (#{w | v ⋖ w} + 1).factorial = if v = ⊤ then 1 else 2 := fun v ↦ by
    split_ifs with hv
    · simp [hv, CovBy]
    · obtain ⟨w, hw, -⟩ := exists_covBy_le_of_lt (lt_top_iff_ne_top.2 hv)
      rw [card_eq_one.2 ⟨w, by ext x; simpa using ⟨fun h ↦ h.unique_right hw, (· ▸ hw)⟩⟩,
        Nat.factorial_two]
  rw [card_isProjective hn, prod_congr rfl fun v _ ↦ h v, prod_ite, prod_const_one, one_mul,
    prod_const, filter_ne', card_erase_of_mem (mem_univ _), card_univ, hn]

/-- The projective arrangements of a chain are the choices of a side of the lowest word for each
other word. -/
noncomputable def projectiveEquivSet (hn : Fintype.card α = n) :
    {σ : Arrangement α n // σ.IsProjective} ≃ Set {a : α // a ≠ ⊤} :=
  .ofBijective (fun σ ↦ {a | σ.1 ⊤ < σ.1 a}) <| by
    classical
    refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun σ τ h ↦ Subtype.ext <|
      σ.2.eq_of_forall_lt_iff τ.2 fun a ↦ ?_, ?_⟩
    · obtain rfl | ha := eq_or_ne a ⊤
      · simp
      · exact Set.ext_iff.1 h ⟨a, ha⟩
    · rw [card_isProjective_of_linearOrder hn, Nat.card_eq_fintype_card, Fintype.card_set,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, hn]

@[simp] theorem mem_projectiveEquivSet (hn : Fintype.card α = n)
    {σ : {σ : Arrangement α n // σ.IsProjective}} {a : {a : α // a ≠ ⊤}} :
    a ∈ projectiveEquivSet hn σ ↔ σ.1 ⊤ < σ.1 a := Iff.rfl

end LinearOrder

end WordOrder
