/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.ForestOrder
public import Linglib.Syntax.WordOrder.Arrangement
public import Mathlib.Order.Atoms.Finite
public import Mathlib.Data.List.Lex
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Projective arrangements of a tree

An arrangement of a rooted tree is projective when each element and those above it are unbroken.
-/

@[expose] public section

open Finset

namespace WordOrder

variable {α : Type*} [PartialOrder α] {n : ℕ}

/-- An arrangement of a tree is projective when each element and those above it are unbroken. -/
def Arrangement.IsProjective (σ : Arrangement α n) : Prop := ∀ a, (σ '' Set.Ici a).OrdConnected

variable [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)] {a b v x y : α}

/-- An element together with its children. -/
def nbhd (v : α) : Finset α := insert v ({w | v ⋖ w} : Finset α)

@[simp] theorem mem_nbhd : x ∈ nbhd v ↔ x = v ∨ v ⋖ x := by simp [nbhd]

theorem card_nbhd : #(nbhd v) = #{w | v ⋖ w} + 1 := card_insert_of_notMem (by simp)

private def block (v a : α) : Set α := {x | (v = a → x = a) ∧ a ≤ x}

omit [Fintype α] [DecidableEq α] [DecidableRel (α := α) (· ⋖ ·)] in
private theorem self_mem_block : a ∈ block v a := ⟨fun _ ↦ rfl, le_rfl⟩

private theorem exists_mem_block (h : v ≤ x) : ∃ a ∈ nbhd v, x ∈ block v a := by
  obtain rfl | h := h.eq_or_lt
  · exact ⟨v, by simp, self_mem_block⟩
  · obtain ⟨c, hc, hcx⟩ := exists_covBy_le_of_lt h
    exact ⟨c, by simp [hc], fun e ↦ absurd e hc.ne, hcx⟩

variable [OrderBot α]

/-- Two elements lie over different members of some neighbourhood. -/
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

/-- An order of each element with its children. -/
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

/-- The arrangement that places what lies above each element where that element lies. -/
@[no_expose] noncomputable def arrange : Arrangement α n := .ofInjective (place o) (place_injective o) hn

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
    fun {x y} h ↦ (Arrangement.ofInjective_lt_iff (place_injective o) hn).2 (place_lt_place o x.2 y.2
      ((rank_lt_rank o x.2 y.2).2 h) self_mem_block self_mem_block)
  refine ⟨fun h ↦ ?_, key⟩
  by_contra h'
  rcases (not_lt.1 h').eq_or_lt with e | h'
  exacts [h.ne (congrArg _ (congrArg Subtype.val ((o v).injective e.symm))), h.not_gt (key h')]

/-- The projective arrangements of a tree are the choices of an order at each element. -/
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

instance decidableIsProjective {α : Type*} [PartialOrder α] [Fintype α] [DecidableLE α] {n : ℕ}
    (σ : Arrangement α n) : Decidable σ.IsProjective :=
  decidable_of_iff (∀ a x, a ≤ x → ∀ y, a ≤ y → ∀ z, σ x ≤ σ z → σ z ≤ σ y → a ≤ z) <| by
    refine forall_congr' fun a ↦ ?_
    rw [Set.ordConnected_def]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ k ⟨h₁, h₂⟩
      obtain ⟨z, rfl⟩ := σ.surjective k
      exact ⟨z, h x hx y hy z h₁ h₂, rfl⟩
    · intro h x hx y hy z h₁ h₂
      simpa using h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨h₁, h₂⟩

theorem isProjective_mirror {α : Type*} [PartialOrder α] {n : ℕ} {σ : Arrangement α n} :
    σ.mirror.IsProjective ↔ σ.IsProjective := by
  have key : ∀ τ : Arrangement α n, τ.IsProjective → τ.mirror.IsProjective := fun τ h a ↦ by
    refine ⟨?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ k ⟨h₁, h₂⟩
    obtain ⟨z, rfl⟩ := τ.mirror.surjective k
    have h₁ : τ z ≤ τ x := Fin.rev_le_rev.1 h₁
    have h₂ : τ y ≤ τ z := Fin.rev_le_rev.1 h₂
    have := (h a).out ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ ⟨h₂, h₁⟩
    exact ⟨z, by simpa using this, rfl⟩
  exact ⟨fun h ↦ by simpa using key _ h, key σ⟩

end WordOrder
