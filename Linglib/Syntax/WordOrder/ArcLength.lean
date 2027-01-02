/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.WordOrder.Arcs
public import Linglib.Syntax.WordOrder.Projectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Set.Card

/-!
# Dependency length

The length of a dependency is the distance in words between its head and its dependent. For an
arrangement `σ` of the words of a dependency tree, the total dependency length `σ.totalLength` is
the sum of `Nat.dist (σ v) (σ w)` over the arcs from `v` to `w`. A dependency is at least one word
long, so the total dependency length is at least the number of arcs, with equality exactly when
every dependent stands next to its head.

When the dependents of a head all stand on one side of it and every phrase is unbroken, the arc to
a dependent spans the phrases of the dependents nearer the head. Reordering the dependents, with
the order inside each phrase kept, therefore gives the least total length when the phrases increase
in length away from the head, and only then. Where the head of each phrase stands within it does not
matter.

## Main definitions

* `WordOrder.Arrangement.totalLength`: the sum of the lengths of the arcs.

## Main results

* `WordOrder.Arrangement.totalLength_trans`: an isometry of the positions preserves total
  dependency length. In particular the mirror image of a sentence has the same length
  (`WordOrder.Arrangement.totalLength_mirror`).
* `WordOrder.Arrangement.card_arcs_le_totalLength` and
  `WordOrder.Arrangement.totalLength_eq_card_arcs_iff`: the total dependency length is at least the
  number of arcs, with equality exactly when every dependent stands next to its head.
* `WordOrder.Arrangement.card_arcs_lt_totalLength`: the bound is not attained when a head has two
  dependents on one side.
* `WordOrder.Arrangement.IsProjective.dist_eq_card_add_sum`: the length of an arc as a sum over the
  phrases nearer the head.
* `WordOrder.Arrangement.totalLength_le_of_reorder`,
  `WordOrder.Arrangement.totalLength_eq_iff_of_reorder`: among the orders of a head's dependents on
  its right, those with shorter phrases nearer the head have the least total dependency length. The
  versions ending in `_left` are for dependents to its left.
* `WordOrder.card_uIcc_eq_dist_add_one`: an arc is one shorter than the interval between its ends.

## References

* [futrell-levy-gibson-2020]
* [gildea-temperley-2007]
* [temperley-2007]
* [fedzechkina-chu-jaeger-2018]
-/

@[expose] public section

open Finset

variable {n : ℕ}

theorem Fin.dist_rev_rev (v w : Fin n) : Nat.dist v.rev w.rev = Nat.dist v w := by
  have hv := v.isLt
  have hw := w.isLt
  simp only [Nat.dist, Fin.val_rev]
  omega

namespace WordOrder

namespace Arrangement

variable {α : Type*} [Preorder α] [Fintype α] [DecidableRel (α := α) (· ⋖ ·)]
  (σ : Arrangement α n)

/-- The total dependency length of an arrangement is the sum over the arcs of the tree of the
distance between the positions of their ends. -/
def totalLength : ℕ := ∑ p ∈ arcs α, Nat.dist (σ p.1) (σ p.2)

/-! ### Transport -/

theorem totalLength_trans {e : Equiv.Perm (Fin n)}
    (he : ∀ v w : Fin n, Nat.dist (e v) (e w) = Nat.dist v w) :
    Arrangement.totalLength (σ.trans e) = σ.totalLength :=
  sum_congr rfl fun _ _ ↦ he _ _

@[simp] theorem totalLength_mirror : σ.mirror.totalLength = σ.totalLength :=
  σ.totalLength_trans Fin.dist_rev_rev

/-! ### The lower bound -/

variable {σ}

private theorem one_le_dist {p : α × α} (hp : p ∈ arcs α) : 1 ≤ Nat.dist (σ p.1) (σ p.2) :=
  Nat.dist_pos_of_ne (Fin.val_ne_of_ne (σ.injective.ne (mem_arcs.1 hp).ne))

/-- The total dependency length is at least the number of arcs. -/
theorem card_arcs_le_totalLength : #(arcs α) ≤ σ.totalLength :=
  card_eq_sum_ones (arcs α) ▸ sum_le_sum fun _ ↦ one_le_dist

/-- The total dependency length equals the number of arcs exactly when every dependent stands next
to its head. -/
theorem totalLength_eq_card_arcs_iff :
    σ.totalLength = #(arcs α) ↔ ∀ ⦃v w⦄, v ⋖ w → Nat.dist (σ v) (σ w) = 1 := by
  rw [eq_comm, totalLength, card_eq_sum_ones, sum_eq_sum_iff_of_le fun _ ↦ one_le_dist]
  simp [eq_comm]

theorem totalLength_le_totalLength (h : ∀ ⦃v w⦄, v ⋖ w → Nat.dist (σ v) (σ w) = 1)
    (τ : Arrangement α n) : σ.totalLength ≤ τ.totalLength :=
  (totalLength_eq_card_arcs_iff.2 h).trans_le card_arcs_le_totalLength

theorem card_arcs_lt_totalLength {v w₁ w₂ : α} (h₁ : v ⋖ w₁) (h₂ : v ⋖ w₂) (hne : w₁ ≠ w₂)
    (o : σ v < σ w₁ ∧ σ v < σ w₂ ∨ σ w₁ < σ v ∧ σ w₂ < σ v) : #(arcs α) < σ.totalLength := by
  refine card_arcs_le_totalLength.lt_of_ne fun e ↦ hne ?_
  have hd := totalLength_eq_card_arcs_iff.1 e.symm
  have e₁ := hd h₁
  have e₂ := hd h₂
  simp only [Fin.lt_def, Nat.dist] at o e₁ e₂
  exact σ.injective (Fin.ext (by omega))

/-! ### The order of the dependents on one side of a head -/

section Dependents

/-- Order the members of `D` by `f` or by `g` and sum, over the pairs of members, the size of the
first. The sum is least when sizes increase along the order, and only then. -/
private theorem sum_first_le {ι β : Type*} [LinearOrder β] {D : Finset ι} {f g : ι → β}
    (hf : f.Injective) (hg : g.Injective) {s : ι → ℕ}
    (hs : ∀ v ∈ D, ∀ w ∈ D, f v < f w → s v ≤ s w) :
    ∑ p ∈ D ×ˢ D with f p.1 < f p.2, s p.1 ≤ ∑ p ∈ D ×ˢ D with g p.1 < g p.2, s p.1 ∧
    (∑ p ∈ D ×ˢ D with f p.1 < f p.2, s p.1 = ∑ p ∈ D ×ˢ D with g p.1 < g p.2, s p.1 ↔
      ∀ v ∈ D, ∀ w ∈ D, g v < g w → s v ≤ s w) := by
  classical
  -- the pairs in the order of `f`, each sent to the member that `g` puts first
  have e : ∑ p ∈ D ×ˢ D with g p.1 < g p.2, s p.1 =
      ∑ p ∈ D ×ˢ D with f p.1 < f p.2, if g p.1 < g p.2 then s p.1 else s p.2 := by
    refine sum_bij' (fun p _ ↦ if f p.1 < f p.2 then p else p.swap)
      (fun p _ ↦ if g p.1 < g p.2 then p else p.swap) ?_ ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨v, w⟩ h
      simp only [mem_filter, mem_product] at h
      have h₁ : f v ≠ f w := hf.ne (by rintro rfl; exact absurd h.2 (lt_irrefl _))
      have h₂ : g v ≠ g w := hg.ne (by rintro rfl; exact absurd h.2 (lt_irrefl _))
      rcases h₁.lt_or_gt with h₁ | h₁ <;> rcases h₂.lt_or_gt with h₂ | h₂ <;>
        simp_all [not_lt_of_gt]
  have hle : ∀ p ∈ {p ∈ D ×ˢ D | f p.1 < f p.2},
      s p.1 ≤ if g p.1 < g p.2 then s p.1 else s p.2 := by
    rintro ⟨v, w⟩ h
    simp only [mem_filter, mem_product] at h
    split_ifs
    exacts [le_rfl, hs v h.1.1 w h.1.2 h.2]
  rw [e]
  refine ⟨sum_le_sum hle, (sum_eq_sum_iff_of_le hle).trans ⟨fun h v hv w hw hvw ↦ ?_, ?_⟩⟩
  · rcases (hf.ne (by rintro rfl; exact absurd hvw (lt_irrefl _)) : f v ≠ f w).lt_or_gt with h' | h'
    · exact hs v hv w hw h'
    · have := h (w, v) (by simp [hv, hw, h'])
      rw [ite_eq_right hvw.not_gt] at this
      exact this.ge
  · rintro h ⟨v, w⟩ hp
    simp only [mem_filter, mem_product] at hp
    split_ifs with hg'
    · rfl
    · refine (hs v hp.1.1 w hp.1.2 hp.2).antisymm (h w hp.1.2 v hp.1.1 ?_)
      exact (not_lt.1 hg').lt_of_ne (hg.ne fun e ↦ hp.2.ne (congrArg f e.symm))

variable {α : Type*} [PartialOrder α] [Fintype α] {n : ℕ} {σ τ : Arrangement α n} {h w x y : α}

omit [PartialOrder α] in
theorem dist_eq_card_of_lt (hxy : σ x < σ y) :
    Nat.dist (σ x) (σ y) = #{z | σ x < σ z ∧ σ z ≤ σ y} := by
  rw [Nat.dist_eq_sub_of_le (Fin.le_def.1 hxy.le), ← Fin.card_Ioc]
  exact card_bij' (fun i _ ↦ σ.symm i) (fun z _ ↦ σ z) (by simp) (by simp) (by simp) (by simp)

/-- Two projective arrangements that order the words of a phrase alike put them at the same
distances. -/
theorem IsProjective.dist_eq_dist (hσ : σ.IsProjective) (hτ : τ.IsProjective)
    (hin : ∀ x y, w ≤ x → w ≤ y → (σ x < σ y ↔ τ x < τ y)) (hx : w ≤ x) (hy : w ≤ y) :
    Nat.dist (σ x) (σ y) = Nat.dist (τ x) (τ y) := by
  wlog hxy : σ x < σ y generalizing x y
  · rcases (not_lt.1 hxy).eq_or_lt with e | h'
    · rw [σ.injective e]; simp
    · rw [Nat.dist_comm, this hy hx h', Nat.dist_comm]
  rw [dist_eq_card_of_lt hxy, dist_eq_card_of_lt ((hin x y hx hy).1 hxy)]
  have key {ρ : Arrangement α n} (hρ : ρ.IsProjective) {z} (h₁ : ρ x < ρ z) (h₂ : ρ z ≤ ρ y) :
      w ≤ z := isProjective_iff.1 hρ w x hx y hy z h₁.le h₂
  congr 1; ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hz := key hσ h₁ h₂
    exact ⟨(hin x z hx hz).1 h₁, not_lt.1 fun h ↦ h₂.not_gt ((hin y z hy hz).2 h)⟩
  · rintro ⟨h₁, h₂⟩
    have hz := key hτ h₁ h₂
    exact ⟨(hin x z hx hz).2 h₁, not_lt.1 fun h ↦ h₂.not_gt ((hin y z hy hz).1 h)⟩

variable [PredOrder α]

open Classical in
/-- When the dependents of `h` all stand to its right, the arc to `w` spans the words of the phrase
of `w` up to `w` and the phrases of the dependents before `w`. -/
theorem IsProjective.dist_eq_card_add_sum (hσ : σ.IsProjective)
    (hr : ∀ ⦃w⦄, h ⋖ w → σ h < σ w) (hw : h ⋖ w) :
    Nat.dist (σ h) (σ w) = #{x | w ≤ x ∧ σ x ≤ σ w} +
      ∑ v with h ⋖ v ∧ σ v < σ w, (Set.Ici v).ncard := by
  have hun : ∀ {v w x : α}, h ⋖ v → h ⋖ w → v ≤ x → w ≤ x → v = w := fun hv hw h₁ h₂ ↦ by
    rcases IsForestOrder.le_total_of_le_of_le h₁ h₂ with h' | h'
    · exact (hw.eq_or_eq hv.le h').resolve_left hv.lt.ne'
    · exact ((hv.eq_or_eq hw.le h').resolve_left hw.lt.ne').symm
  -- the phrase of a dependent lies to the right of the head, and on one side of another's head
  have hright : ∀ {v x}, h ⋖ v → v ≤ x → σ h < σ x := fun {v x} hv hx ↦ by
    by_contra hc
    exact hv.lt.not_ge (isProjective_iff.1 hσ v x hx v le_rfl h (not_lt.1 hc) (hr hv).le)
  have hside : ∀ {v x}, h ⋖ v → v ≠ w → v ≤ x → (σ x < σ w ↔ σ v < σ w) := fun {v x} hv hne hx ↦ by
    have hvw : ¬ v ≤ w := fun h' ↦ hne (hun hv hw h' le_rfl)
    constructor <;> intro h' <;> by_contra hc
    · exact hvw (isProjective_iff.1 hσ v x hx v le_rfl w h'.le (not_lt.1 hc))
    · exact hvw (isProjective_iff.1 hσ v v le_rfl x hx w h'.le (not_lt.1 hc))
  have hd : ∀ v : α, (Set.Ici v).ncard = #{x : α | v ≤ x} := fun v ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  simp only [hd]
  rw [dist_eq_card_of_lt (hr hw), ← card_biUnion, ← card_union_of_disjoint]
  · congr 1; ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion]
    constructor
    · rintro ⟨h₁, h₂⟩
      have hx : h < x := (isProjective_iff.1 hσ h h le_rfl w hw.le x h₁.le h₂).lt_of_ne
        fun e ↦ h₁.ne (congrArg σ e)
      obtain ⟨v, hv, hvx⟩ := exists_covBy_le_of_lt hx
      by_cases e : v = w
      · exact .inl ⟨e ▸ hvx, h₂⟩
      · exact .inr ⟨v, ⟨hv, (hside hv e hvx).1 (h₂.lt_of_ne fun e' ↦ e
          (hun hv hw (σ.injective e' ▸ hvx) le_rfl))⟩, hvx⟩
    · rintro (⟨h₁, h₂⟩ | ⟨v, ⟨hv, h₁⟩, h₂⟩)
      · exact ⟨hright hw h₁, h₂⟩
      · exact ⟨hright hv h₂, ((hside hv (fun e ↦ h₁.ne (congrArg σ e)) h₂).2 h₁).le⟩
  · refine disjoint_left.2 fun x hx hx' ↦ ?_
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hx hx'
    obtain ⟨v, ⟨hv, h₁⟩, h₂⟩ := hx'
    exact h₁.ne (congrArg σ (hun hv hw h₂ hx.1))
  · intro v hv v' hv' hne
    refine disjoint_left.2 fun x hx hx' ↦ hne ?_
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hv' hx hx'
    exact hun hv.1 hv'.1 hx hx'

section Reorder
variable [DecidableRel (α := α) (· ⋖ ·)]
  (hσ : σ.IsProjective) (hτ : τ.IsProjective)
  (hrσ : ∀ ⦃w⦄, h ⋖ w → σ h < σ w) (hrτ : ∀ ⦃w⦄, h ⋖ w → τ h < τ w)
  (hout : ∀ ⦃x⦄, ¬ h < x → σ x = τ x)
  (hin : ∀ ⦃w⦄, h ⋖ w → ∀ ⦃x y⦄, w ≤ x → w ≤ y → (σ x < σ y ↔ τ x < τ y))

include hσ hτ hrσ hrτ hout hin

private theorem totalLength_add_sum :
    τ.totalLength + ∑ p ∈ ({w | h ⋖ w} : Finset α) ×ˢ ({w | h ⋖ w} : Finset α) with σ p.1 < σ p.2,
        (Set.Ici p.1).ncard =
      σ.totalLength + ∑ p ∈ ({w | h ⋖ w} : Finset α) ×ˢ ({w | h ⋖ w} : Finset α)
        with τ p.1 < τ p.2, (Set.Ici p.1).ncard := by
  classical
  have hsplit (ρ : Arrangement α n) : ρ.totalLength =
      ∑ w with h ⋖ w, Nat.dist (ρ h) (ρ w) +
        ∑ p ∈ arcs α with p.1 ≠ h, Nat.dist (ρ p.1) (ρ p.2) := by
    rw [totalLength, ← sum_filter_add_sum_filter_not (arcs α) (·.1 = h)]
    congr 1
    exact sum_bij' (fun p _ ↦ p.2) (fun w _ ↦ (h, w)) (by aesop) (by aesop) (by aesop)
      (by aesop) (by aesop)
  have hhead {ρ : Arrangement α n} (hρ : ρ.IsProjective) (hr : ∀ ⦃w⦄, h ⋖ w → ρ h < ρ w) :
      ∑ w with h ⋖ w, Nat.dist (ρ h) (ρ w) = ∑ w with h ⋖ w, #{x | w ≤ x ∧ ρ x ≤ ρ w} +
        ∑ p ∈ ({w | h ⋖ w} : Finset α) ×ˢ ({w | h ⋖ w} : Finset α) with ρ p.1 < ρ p.2,
          (Set.Ici p.1).ncard := by
    rw [sum_filter (s := _ ×ˢ _), sum_product_right, ← sum_add_distrib]
    refine sum_congr rfl fun w hw ↦ ?_
    rw [hρ.dist_eq_card_add_sum hr (by simpa using hw), ← sum_filter, filter_filter]
    exact congrArg₂ _ rfl (sum_congr (by ext; simp) fun _ _ ↦ rfl)
  have hrest : ∑ p ∈ arcs α with p.1 ≠ h, Nat.dist (σ p.1) (σ p.2) =
      ∑ p ∈ arcs α with p.1 ≠ h, Nat.dist (τ p.1) (τ p.2) := by
    refine sum_congr rfl fun ⟨v, w⟩ hp ↦ ?_
    simp only [mem_filter, mem_arcs] at hp
    by_cases hv : h < v
    · obtain ⟨u, hu, huv⟩ := exists_covBy_le_of_lt hv
      exact hσ.dist_eq_dist hτ (fun x y ↦ @hin u hu x y) huv (huv.trans hp.1.le)
    · have hw : ¬ h < w := fun hw ↦ by
        rcases IsForestOrder.le_total_of_le_of_le hw.le hp.1.le with h' | h'
        · exact hv (h'.lt_of_ne (Ne.symm hp.2))
        · exact hp.1.2 (h'.lt_of_ne hp.2) hw
      rw [hout hv, hout hw]
  have hpre : ∑ w with h ⋖ w, #{x | w ≤ x ∧ σ x ≤ σ w} =
      ∑ w with h ⋖ w, #{x | w ≤ x ∧ τ x ≤ τ w} := by
    refine sum_congr rfl fun w hw ↦ ?_
    congr 1; ext x
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact and_congr_right fun hx ↦ by
      rw [← not_lt, ← not_lt, hin hw le_rfl hx]
  rw [hsplit, hsplit σ, hhead hσ hrσ, hhead hτ hrτ, hrest, hpre]
  omega

private theorem totalLength_reorder
    (hs : ∀ ⦃v w⦄, h ⋖ v → h ⋖ w → σ v < σ w → (Set.Ici v).ncard ≤ (Set.Ici w).ncard) :
    σ.totalLength ≤ τ.totalLength ∧ (τ.totalLength = σ.totalLength ↔
      ∀ ⦃v w⦄, h ⋖ v → h ⋖ w → τ v < τ w → (Set.Ici v).ncard ≤ (Set.Ici w).ncard) := by
  have e := totalLength_add_sum hσ hτ hrσ hrτ hout hin
  obtain ⟨h₁, h₂⟩ := sum_first_le (D := ({w | h ⋖ w} : Finset α)) σ.injective τ.injective
    (s := fun v ↦ (Set.Ici v).ncard) (by simpa using fun v hv w hw ↦ @hs v w hv hw)
  refine ⟨by omega, ?_⟩
  trans ∀ v ∈ ({w | h ⋖ w} : Finset α), ∀ w ∈ ({w | h ⋖ w} : Finset α), τ v < τ w →
    (Set.Ici v).ncard ≤ (Set.Ici w).ncard
  · rw [← h₂]; omega
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun H v w hv hw ↦ H v hv w hw, fun H v hv w hw ↦ H hv hw⟩

/-- When `τ` reorders the phrases of the dependents to the right of `h`, and `σ` puts shorter
phrases nearer to `h`, the total dependency length of `σ` is at most that of `τ`. -/
theorem totalLength_le_of_reorder
    (hs : ∀ ⦃v w⦄, h ⋖ v → h ⋖ w → σ v < σ w → (Set.Ici v).ncard ≤ (Set.Ici w).ncard) :
    σ.totalLength ≤ τ.totalLength :=
  (totalLength_reorder hσ hτ hrσ hrτ hout hin hs).1

/-- The reordered arrangement is as short only when it too puts shorter phrases nearer to `h`. -/
theorem totalLength_eq_iff_of_reorder
    (hs : ∀ ⦃v w⦄, h ⋖ v → h ⋖ w → σ v < σ w → (Set.Ici v).ncard ≤ (Set.Ici w).ncard) :
    τ.totalLength = σ.totalLength ↔
      ∀ ⦃v w⦄, h ⋖ v → h ⋖ w → τ v < τ w → (Set.Ici v).ncard ≤ (Set.Ici w).ncard :=
  (totalLength_reorder hσ hτ hrσ hrτ hout hin hs).2

end Reorder

section ReorderLeft

variable [DecidableRel (α := α) (· ⋖ ·)]
  (hσ : σ.IsProjective) (hτ : τ.IsProjective)
  (hlσ : ∀ ⦃w⦄, h ⋖ w → σ w < σ h) (hlτ : ∀ ⦃w⦄, h ⋖ w → τ w < τ h)
  (hout : ∀ ⦃x⦄, ¬ h < x → σ x = τ x)
  (hin : ∀ ⦃w⦄, h ⋖ w → ∀ ⦃x y⦄, w ≤ x → w ≤ y → (σ x < σ y ↔ τ x < τ y))

include hσ hτ hlσ hlτ hout hin

/-- When `τ` reorders the phrases of the dependents to the left of `h`, and `σ` puts shorter
phrases nearer to `h`, the total dependency length of `σ` is at most that of `τ`. -/
theorem totalLength_le_of_reorder_left
    (hs : ∀ ⦃v w⦄, h ⋖ v → h ⋖ w → σ v < σ w → (Set.Ici w).ncard ≤ (Set.Ici v).ncard) :
    σ.totalLength ≤ τ.totalLength := by
  rw [← σ.totalLength_mirror, ← τ.totalLength_mirror]
  exact totalLength_le_of_reorder (h := h) (isProjective_mirror.2 hσ) (isProjective_mirror.2 hτ)
    (fun _ hw ↦ Fin.rev_lt_rev.2 (hlσ hw)) (fun _ hw ↦ Fin.rev_lt_rev.2 (hlτ hw))
    (fun _ hx ↦ congrArg Fin.rev (hout hx))
    (fun _ hw x y hx hy ↦ by simpa using hin hw hy hx)
    (fun _ _ hv hw hvw ↦ hs hw hv (Fin.rev_lt_rev.1 hvw))

/-- The reordered arrangement is as short only when it too puts shorter phrases nearer to `h`. -/
theorem totalLength_eq_iff_of_reorder_left
    (hs : ∀ ⦃v w⦄, h ⋖ v → h ⋖ w → σ v < σ w → (Set.Ici w).ncard ≤ (Set.Ici v).ncard) :
    τ.totalLength = σ.totalLength ↔
      ∀ ⦃v w⦄, h ⋖ v → h ⋖ w → τ v < τ w → (Set.Ici w).ncard ≤ (Set.Ici v).ncard := by
  rw [← σ.totalLength_mirror, ← τ.totalLength_mirror, totalLength_eq_iff_of_reorder (h := h)
    (isProjective_mirror.2 hσ) (isProjective_mirror.2 hτ)
    (fun _ hw ↦ Fin.rev_lt_rev.2 (hlσ hw)) (fun _ hw ↦ Fin.rev_lt_rev.2 (hlτ hw))
    (fun _ hx ↦ congrArg Fin.rev (hout hx))
    (fun _ hw x y hx hy ↦ by simpa using hin hw hy hx)
    (fun _ _ hv hw hvw ↦ hs hw hv (Fin.rev_lt_rev.1 hvw))]
  exact ⟨fun H v w hv hw hvw ↦ H hw hv (Fin.rev_lt_rev.2 hvw),
    fun H v w hv hw hvw ↦ H hw hv (Fin.rev_lt_rev.1 hvw)⟩

end ReorderLeft

end Dependents

end Arrangement

/-! ### Arc length and the dependent's phrase -/

/-- The interval between two positions has one position more than the length of an arc between
them. -/
theorem card_uIcc_eq_dist_add_one (v w : Fin n) : #(uIcc v w) = Nat.dist v w + 1 := by
  rw [Fin.card_uIcc]
  simp only [Nat.dist]
  omega

/-- A set of positions in the interval between two positions, one of them outside the set, has no
more members than the length of an arc between them. -/
theorem ncard_le_dist {s : Set (Fin n)} {v w : Fin n} (hv : v ∉ s) (h : s ⊆ Set.uIcc v w) :
    s.ncard ≤ Nat.dist v w := by
  have hsub : s ⊆ ↑((uIcc v w).erase v) := fun x hx ↦
    mem_coe.2 (mem_erase.2 ⟨fun e ↦ hv (e ▸ hx), by simpa [← mem_coe] using h hx⟩)
  refine (Set.ncard_le_ncard hsub).trans ?_
  rw [Set.ncard_coe_finset, card_erase_of_mem left_mem_uIcc, card_uIcc_eq_dist_add_one,
    Nat.add_sub_cancel]

end WordOrder
