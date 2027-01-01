/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Combinatorics.SimpleGraph.Crossings
public import Linglib.Core.Order.ForestOrder
public import Linglib.Syntax.WordOrder.Arrangement
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Cover
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.SuccPred.Basic
public import Mathlib.Tactic.Order

/-!
# Projectivity and its relaxations

The words of a sentence carry two orders. The set `α` of words has the order of dominance, in which
`v ⋖ w` if `v` is the head of `w`, and an arrangement `σ : Arrangement α n` gives each word its
position. The *yield* of a word `v` is the set `Set.Ici v` of the words it dominates: the words of
the phrase that `v` heads.

An arrangement `σ` is *projective* if the positions of every yield form an interval, so that every
phrase is an unbroken stretch of the sentence. Three weaker constraints are in use.

* `σ` is *planar* if no two arcs cross. An arc between `a` and `b` crosses an arc between `c` and
  `d` when their ends alternate, `a < c < b < d`.
* `σ` is *well-nested* if two yields interleave only when one of their two words dominates the
  other. Two yields interleave when two words of one alternate with two words of the other.
* The *gap degree* of `σ` is the greatest number of gaps in a yield. A gap of a yield is a maximal
  run of positions outside it that lie between two of its positions.

An arrangement is projective if and only if its gap degree is zero. Every projective arrangement is
planar and every planar arrangement is well-nested. Crossings do not depend on which end of an arc
is the head.

## Main definitions

* `WordOrder.Arrangement.IsProjective`: the positions of every yield are order-connected.
* `WordOrder.Arrangement.gapDegree`: the greatest number of gaps in a yield.
* `WordOrder.Arrangement.IsPlanar`: no two arcs cross. `WordOrder.Arrangement.crossings` counts the
  pairs that do.
* `WordOrder.Arrangement.Interleave`, `WordOrder.Arrangement.IsWellNested`: interleaving yields, and
  the constraint on them.

## Main statements

* `WordOrder.Arrangement.isProjective_iff_forall_covBy`: projectivity stated arc by arc.
* `WordOrder.Arrangement.isProjective_iff_of_linearOrder`: projective arrangements of a chain are
  those in which lower words stand closer to the lowest one.
* `WordOrder.Arrangement.isProjective_iff_gapDegree_eq_zero`,
  `WordOrder.Arrangement.isPlanar_iff_crossings_eq_zero`: each constraint is the least value of a
  count.
* `WordOrder.Arrangement.IsProjective.isPlanar`, `WordOrder.Arrangement.IsPlanar.isWellNested`:
  projective arrangements are planar and planar arrangements are well-nested.
* `WordOrder.Arrangement.IsPlanar.root_mem_Ioo`: in a planar arrangement, the root lies inside every
  gap.
* `WordOrder.Arrangement.IsPlanar.isProjective_of_isBot`: a planar arrangement whose first word is
  the root is projective.
* `WordOrder.Arrangement.isProjective_mirror`, `WordOrder.Arrangement.isPlanar_mirror`: the mirror
  image of a sentence is projective or planar exactly when the sentence is.

## References

* [kuhlmann-nivre-2006]
* [kuhlmann-2013]
-/

@[expose] public section

open SimpleGraph

namespace WordOrder.Arrangement

variable {α : Type*} [PartialOrder α] {n : ℕ}

/-! ### Projectivity -/

/-- An arrangement of a tree is projective when the positions of each word and the words it
dominates are order-connected. -/
def IsProjective (σ : Arrangement α n) : Prop := ∀ a, (σ '' Set.Ici a).OrdConnected

variable {σ : Arrangement α n} {a b v w x y z : α}

theorem isProjective_iff : σ.IsProjective ↔
    ∀ a x, a ≤ x → ∀ y, a ≤ y → ∀ z, σ x ≤ σ z → σ z ≤ σ y → a ≤ z := by
  refine forall_congr' fun a ↦ ?_
  rw [Set.ordConnected_def]
  constructor
  · intro h x hx y hy z h₁ h₂
    simpa using h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨h₁, h₂⟩
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ k ⟨h₁, h₂⟩
    obtain ⟨z, rfl⟩ := σ.surjective k
    exact ⟨z, h x hx y hy z h₁ h₂, rfl⟩

instance [Fintype α] [DecidableLE α] (σ : Arrangement α n) : Decidable σ.IsProjective :=
  decidable_of_iff _ isProjective_iff.symm

theorem IsProjective.le_of_mem_uIcc (h : σ.IsProjective) (hx : a ≤ x) (hy : a ≤ y)
    (hz : σ z ∈ Set.uIcc (σ x) (σ y)) : a ≤ z := by
  simpa using (h a).uIcc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hz

/-- An arrangement is projective exactly when every word between the ends of an arc is dominated by
the head. -/
theorem isProjective_iff_forall_covBy [Finite α] [PredOrder α] : σ.IsProjective ↔
    ∀ ⦃h d⦄, h ⋖ d → ∀ w, σ w ∈ Set.uIcc (σ h) (σ d) → h ≤ w := by
  refine ⟨fun hP h d hd w ↦ hP.le_of_mem_uIcc le_rfl hd.le, fun hA ↦ isProjective_iff.2 ?_⟩
  have key : ∀ x v, v ≤ x → ∀ w, σ w ∈ Set.uIcc (σ v) (σ x) → v ≤ w := fun x ↦ by
    induction x using WellFoundedLT.induction with
    | _ x ih =>
    intro v hvx w hw
    obtain rfl | hvx := hvx.eq_or_lt
    · rw [Set.uIcc_self, Set.mem_singleton_iff, σ.injective.eq_iff] at hw
      exact hw.ge
    · have hp := Order.pred_covBy_of_not_isMin hvx.not_isMin
      have hv := Order.le_pred_of_lt hvx
      rcases Set.uIcc_subset_uIcc_union_uIcc (b := σ (Order.pred x)) hw with h | h
      · exact ih _ hp.lt v hv w h
      · exact hv.trans (hA hp w h)
  intro v x hx y hy z h₁ h₂
  rcases Set.uIcc_subset_uIcc_union_uIcc (b := σ v) (Set.Icc_subset_uIcc ⟨h₁, h₂⟩) with h | h
  · exact key x v hx z (Set.uIcc_comm (σ x) (σ v) ▸ h)
  · exact key y v hy z h

@[simp] theorem isProjective_mirror : σ.mirror.IsProjective ↔ σ.IsProjective := by
  simp only [isProjective_iff, mirror_apply, Fin.rev_le_rev]
  exact ⟨fun h a x hx y hy z h₁ h₂ ↦ h a y hy x hx z h₂ h₁,
    fun h a x hx y hy z h₁ h₂ ↦ h a y hy x hx z h₂ h₁⟩

/-! ### Chains

In a chain every word has one dependent at most, and the yields are nested around the word at the
bottom of the tree, `⊤`. -/

section LinearOrder

variable {α : Type*} [LinearOrder α] [OrderTop α] {σ τ : Arrangement α n} {a b : α}

/-- An arrangement of a chain is projective exactly when, on each side of the lowest word, the
words stand closer to it the lower they are. -/
theorem isProjective_iff_of_linearOrder : σ.IsProjective ↔ ∀ ⦃a b⦄, a < b →
    (σ a < σ ⊤ → σ b < σ ⊤ → σ a < σ b) ∧ (σ ⊤ < σ a → σ ⊤ < σ b → σ b < σ a) := by
  rw [isProjective_iff]
  refine ⟨fun h a b hab ↦ ⟨fun ha _ ↦ ?_, fun ha _ ↦ ?_⟩, fun h a x hx y hy z h₁ h₂ ↦ ?_⟩
  · by_contra hc
    exact hab.not_ge (h b b le_rfl ⊤ le_top a (not_lt.1 hc) ha.le)
  · by_contra hc
    exact hab.not_ge (h b ⊤ le_top b le_rfl a ha.le (not_lt.1 hc))
  · by_contra hz
    have hzx := (not_le.1 hz).trans_le hx
    have hzy := (not_le.1 hz).trans_le hy
    rcases lt_or_gt_of_ne (σ.injective.ne (ne_top_of_lt hzx)) with hc | hc
    · exact h₁.not_gt ((h hzx).1 hc (h₁.trans_lt hc))
    · exact h₂.not_gt ((h hzy).2 hc (hc.trans_le h₂))

/-- A projective arrangement of a chain is determined by which words follow the lowest one. -/
theorem IsProjective.eq_of_forall_lt_iff (hσ : σ.IsProjective) (hτ : τ.IsProjective)
    (h : ∀ a, σ ⊤ < σ a ↔ τ ⊤ < τ a) : σ = τ := by
  have h' : ∀ a, σ a < σ ⊤ → τ a < τ ⊤ := fun a ha ↦
    (not_lt.1 ((h a).not.1 ha.not_gt)).lt_of_ne (τ.injective.ne fun e ↦ ha.ne (congrArg σ e))
  rw [isProjective_iff_of_linearOrder] at hσ hτ
  refine ext_of_lt fun x y hxy ↦ ?_
  have hne : x ≠ y := fun e ↦ hxy.ne (congrArg σ e)
  rcases lt_trichotomy (σ x) (σ ⊤) with hx | hx | hx
  · rcases lt_trichotomy (σ y) (σ ⊤) with hy | hy | hy
    · exact (hτ ((lt_or_gt_of_ne hne).resolve_right fun e ↦ hxy.not_gt ((hσ e).1 hy hx))).1
        (h' x hx) (h' y hy)
    · exact σ.injective hy ▸ h' x hx
    · exact (h' x hx).trans ((h y).1 hy)
  · rw [σ.injective hx] at hxy ⊢
    exact (h y).1 hxy
  · have hy := hx.trans hxy
    exact (hτ ((lt_or_gt_of_ne hne).resolve_left fun e ↦ hxy.not_gt ((hσ e).2 hx hy))).2
      ((h y).1 hy) ((h x).1 hx)

/-- In the projective arrangement of a chain that ends in the lowest word, higher words come
first. -/
theorem isProjective_and_isFinal_top_iff : σ.IsProjective ∧ σ.IsFinal ⊤ ↔ StrictMono σ := by
  rw [isProjective_iff_of_linearOrder, isFinal_iff]
  refine ⟨fun ⟨h, hf⟩ a b hab ↦ ?_, fun h ↦ ⟨fun a b hab ↦ ⟨fun _ _ ↦ h hab, fun ha ↦ ?_⟩,
    fun y hy ↦ h (lt_top_iff_ne_top.2 hy)⟩⟩
  · obtain rfl | hb := eq_or_ne b ⊤
    exacts [hf a hab.ne, (h hab).1 (hf a (ne_top_of_lt hab)) (hf b hb)]
  · exact absurd ha (h.monotone le_top).not_gt

/-- In the projective arrangement of a chain that begins with the lowest word, higher words come
last. -/
theorem isProjective_and_isInitial_top_iff : σ.IsProjective ∧ σ.IsInitial ⊤ ↔ StrictAnti σ := by
  rw [← isProjective_mirror, ← isFinal_mirror, isProjective_and_isFinal_top_iff]
  exact ⟨fun h a b hab ↦ Fin.rev_lt_rev.1 (h hab), fun h a b hab ↦ Fin.rev_lt_rev.2 (h hab)⟩

end LinearOrder

/-! ### Gap degree -/

section GapDegree

variable [Fintype α] [DecidableLE α]

instance (σ : Arrangement α n) (v : α) (k : Fin n) : Decidable (k ∈ σ '' Set.Ici v) :=
  decidable_of_iff (v ≤ σ.symm k) (by simp)

/-- The gap degree of a word is the number of gaps in its yield: the positions of the yield that
are followed by a position outside it while a later position lies inside. -/
def gapDegreeAt (σ : Arrangement α n) (v : α) : ℕ :=
  (Finset.univ.filter fun x : Fin n ↦ x ∈ σ '' Set.Ici v ∧
    ∃ z : Fin n, (z : ℕ) = x + 1 ∧ z ∉ σ '' Set.Ici v ∧ ∃ y, z < y ∧ y ∈ σ '' Set.Ici v).card

/-- The gap degree of an arrangement is the greatest gap degree of a word. -/
def gapDegree (σ : Arrangement α n) : ℕ := Finset.univ.sup σ.gapDegreeAt

omit [Fintype α] in
theorem gapDegreeAt_eq_zero_iff : σ.gapDegreeAt v = 0 ↔ (σ '' Set.Ici v).OrdConnected := by
  rw [gapDegreeAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Set.ordConnected_def]
  generalize σ '' Set.Ici v = S
  constructor
  · intro h x hx y hy z ⟨hxz, hzy⟩
    -- every position from `x` up to `y` lies in the yield
    have key : ∀ k (hk : k < n), (x : ℕ) ≤ k → k ≤ y → (⟨k, hk⟩ : Fin n) ∈ S := fun k ↦ by
      induction k with
      | zero => exact fun hk h₁ _ ↦ (Fin.ext (by simpa using h₁) : x = ⟨0, hk⟩) ▸ hx
      | succ k ih =>
        intro hk h₁ h₂
        obtain h₁ | h₁ := h₁.eq_or_lt
        · exact (Fin.ext h₁ : x = ⟨k + 1, hk⟩) ▸ hx
        by_contra hS
        have hy' : (⟨k + 1, hk⟩ : Fin n) ≠ y := fun e ↦ hS (e ▸ hy)
        exact h (Finset.mem_univ _) ⟨ih (by omega) (by omega) (by omega), ⟨k + 1, hk⟩, rfl, hS, y,
          lt_of_le_of_ne h₂ hy', hy⟩
    exact key z z.isLt hxz hzy
  · rintro h x - ⟨hx, z, hxz, hz, y, hzy, hy⟩
    exact hz (h hx hy ⟨Fin.le_def.2 (by omega), hzy.le⟩)

/-- Projectivity is gap degree zero. -/
theorem isProjective_iff_gapDegree_eq_zero : σ.IsProjective ↔ σ.gapDegree = 0 := by
  rw [gapDegree, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
  simp [IsProjective, gapDegreeAt_eq_zero_iff]

end GapDegree

/-! ### Planarity and well-nestedness -/

/-- An arrangement of a tree is planar when no two of its arcs have ends at alternating positions,
so that the arcs can be drawn above the sentence without crossing. -/
def IsPlanar (σ : Arrangement α n) : Prop :=
  ∀ ⦃a b c d : α⦄, (hasse α).Adj a b → (hasse α).Adj c d → ¬ Alternate (σ a) (σ b) (σ c) (σ d)

instance [Fintype α] [DecidableRel (hasse α).Adj] (σ : Arrangement α n) : Decidable σ.IsPlanar :=
  inferInstanceAs (Decidable (∀ a b c d, (hasse α).Adj a b → (hasse α).Adj c d →
    ¬ Alternate (σ a) (σ b) (σ c) (σ d)))

/-- The number of crossing pairs of arcs. -/
def crossings [DecidableRel (hasse α).Adj] (σ : Arrangement α n) : ℕ :=
  ((hasse α).comap σ.symm).crossings

theorem isPlanar_iff_crossings_eq_zero [DecidableRel (hasse α).Adj] :
    σ.IsPlanar ↔ σ.crossings = 0 := by
  rw [crossings, SimpleGraph.crossings, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro h ⟨e, f⟩ hp
    induction e with | mk a b
    induction f with | mk c d
    simp only [Finset.mem_product, mem_edgeFinset, mem_edgeSet, comap_adj] at hp
    rw [Sym2.inf_mk, Sym2.sup_mk, Sym2.inf_mk, Sym2.sup_mk, alternate_inf_sup_iff]
    have h₁ := h hp.1 hp.2
    have h₂ := h hp.1.symm hp.2
    have h₃ := h hp.1 hp.2.symm
    have h₄ := h hp.1.symm hp.2.symm
    simp only [Equiv.apply_symm_apply] at h₁ h₂ h₃ h₄
    tauto
  · intro h a b c d h₁ h₂ h₃
    exact h (x := (s(σ a, σ b), s(σ c, σ d))) (by simpa using ⟨h₁, h₂⟩)
      (alternate_inf_sup_iff.2 (.inl h₃))

@[simp] theorem isPlanar_mirror : σ.mirror.IsPlanar ↔ σ.IsPlanar := by
  have key : ∀ {τ : Arrangement α n}, τ.IsPlanar → τ.mirror.IsPlanar :=
    fun h _ _ _ _ h₁ h₂ ⟨h₃, h₄, h₅⟩ ↦ h h₂.symm h₁.symm
      ⟨Fin.rev_lt_rev.1 h₅, Fin.rev_lt_rev.1 h₄, Fin.rev_lt_rev.1 h₃⟩
  exact ⟨fun h ↦ mirror_mirror σ ▸ key h, key⟩

theorem IsPlanar.mem_uIcc_of_adj (hPl : σ.IsPlanar) (h : (hasse α).Adj v w)
    (h' : (hasse α).Adj x y) (hvx : σ v < σ x) (hxw : σ x < σ w) :
    σ y ∈ Set.uIcc (σ v) (σ w) := by
  by_contra hy
  rw [Set.uIcc_of_le (hvx.trans hxw).le, Set.mem_Icc, not_and_or, not_le, not_le] at hy
  rcases hy with hy | hy
  · exact hPl h'.symm h ⟨hy, hvx, hxw⟩
  · exact hPl h h' ⟨hvx, hxw, hy⟩

theorem IsPlanar.mem_uIcc_of_mem_uIcc (hPl : σ.IsPlanar) (h : (hasse α).Adj v w)
    (h' : (hasse α).Adj x y) (hx : σ x ∈ Set.uIcc (σ v) (σ w)) (hxv : x ≠ v) (hxw : x ≠ w) :
    σ y ∈ Set.uIcc (σ v) (σ w) := by
  have hxv := σ.injective.ne hxv
  have hxw := σ.injective.ne hxw
  rcases le_total (σ v) (σ w) with hle | hle
  · rw [Set.uIcc_of_le hle] at hx
    exact hPl.mem_uIcc_of_adj h h' (hx.1.lt_of_ne hxv.symm) (hx.2.lt_of_ne hxw)
  · rw [Set.uIcc_comm] at hx ⊢
    rw [Set.uIcc_of_le hle] at hx
    exact hPl.mem_uIcc_of_adj h.symm h' (hx.1.lt_of_ne hxw.symm) (hx.2.lt_of_ne hxv)

/-- The yields of `v` and `w` interleave when each holds two words and the two pairs alternate. -/
def Interleave (σ : Arrangement α n) (v w : α) : Prop :=
  ∃ a, v ≤ a ∧ ∃ b, v ≤ b ∧ ∃ c, w ≤ c ∧ ∃ d, w ≤ d ∧ Alternate (σ a) (σ b) (σ c) (σ d)

/-- An arrangement is well-nested when, of two words whose yields interleave, one dominates the
other. -/
def IsWellNested (σ : Arrangement α n) : Prop := ∀ v w, σ.Interleave v w → v ≤ w ∨ w ≤ v

instance [Fintype α] [DecidableLE α] (σ : Arrangement α n) (v w : α) :
    Decidable (σ.Interleave v w) :=
  inferInstanceAs (Decidable (∃ a, v ≤ a ∧ ∃ b, v ≤ b ∧ ∃ c, w ≤ c ∧ ∃ d, w ≤ d ∧
    Alternate (σ a) (σ b) (σ c) (σ d)))

instance [Fintype α] [DecidableLE α] (σ : Arrangement α n) : Decidable σ.IsWellNested :=
  inferInstanceAs (Decidable (∀ v w, σ.Interleave v w → v ≤ w ∨ w ≤ v))

variable [PredOrder α]

/-- Every projective arrangement is planar. -/
theorem IsProjective.isPlanar (hP : σ.IsProjective) : σ.IsPlanar := by
  rintro a b c d h₁ h₂ ⟨hac, hcb, hbd⟩
  -- The head of an arc dominates the head of any arc one of whose ends it spans.
  have step : ∀ {p t q u x : α}, p ⋖ t → q ⋖ u → σ x ∈ Set.uIcc (σ p) (σ t) → (x = q ∨ x = u) →
      p ≠ x → p ≤ q := by
    rintro p t q u x h1 h2 hx (rfl | rfl) hne
    exacts [hP.le_of_mem_uIcc le_rfl h1.le hx, h2.pred_eq ▸
      Order.le_pred_of_lt ((hP.le_of_mem_uIcc le_rfl h1.le hx).lt_of_ne hne)]
  have ne : ∀ {x y : α}, σ x < σ y → x ≠ y := fun h e ↦ h.ne (congrArg σ e)
  have hab : σ c ∈ Set.uIcc (σ a) (σ b) := Set.mem_uIcc.2 (.inl ⟨hac.le, hcb.le⟩)
  have hcd : σ b ∈ Set.uIcc (σ c) (σ d) := Set.mem_uIcc.2 (.inl ⟨hcb.le, hbd.le⟩)
  have hba := Set.uIcc_comm (σ a) (σ b) ▸ hab
  have hdc := Set.uIcc_comm (σ c) (σ d) ▸ hcd
  rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2
  · exact ne hac ((step h1 h2 hab (.inl rfl) (ne hac)).antisymm
      (step h2 h1 hcd (.inr rfl) (ne hcb)))
  · exact ne ((hac.trans hcb).trans hbd) ((step h1 h2 hab (.inr rfl) (ne hac)).antisymm
      (step h2 h1 hdc (.inr rfl) (ne hbd).symm))
  · exact (ne hcb).symm ((step h1 h2 hba (.inl rfl) (ne hcb).symm).antisymm
      (step h2 h1 hcd (.inl rfl) (ne hcb)))
  · exact ne hbd ((step h1 h2 hba (.inr rfl) (ne hcb).symm).antisymm
      (step h2 h1 hdc (.inl rfl) (ne hbd).symm))

variable [Finite α]

omit σ in
/-- A chain from inside a set to outside it has a covering pair at the boundary. -/
private theorem exists_covBy_boundary {S : Set α} (h : v ≤ w) (hv : v ∈ S) (hw : w ∉ S) :
    ∃ x y, x ⋖ y ∧ x ∈ S ∧ y ∉ S ∧ v ≤ x ∧ y ≤ w := by
  induction w using WellFoundedLT.induction with
  | _ w ih =>
  have hlt := h.lt_of_ne fun e ↦ hw (e ▸ hv)
  have hp := Order.pred_covBy_of_not_isMin hlt.not_isMin
  have hvp := Order.le_pred_of_lt hlt
  by_cases hS : Order.pred w ∈ S
  · exact ⟨_, w, hp, hS, hw, hvp, le_rfl⟩
  · obtain ⟨x, y, hxy, hx, hy, hvx, hyw⟩ := ih _ hp.lt hvp hS
    exact ⟨x, y, hxy, hx, hy, hvx, hyw.trans hp.le⟩

omit σ in
private theorem exists_adj_boundary {S : Set α} (hx : v ≤ x) (hy : v ≤ y) (hxS : x ∈ S)
    (hyS : y ∉ S) : ∃ p q, (hasse α).Adj p q ∧ v ≤ p ∧ v ≤ q ∧ p ∈ S ∧ q ∉ S := by
  by_cases hv : v ∈ S
  · obtain ⟨p, q, hpq, hpS, hqS, hvp, -⟩ := exists_covBy_boundary hy hv hyS
    exact ⟨p, q, .inl hpq, hvp, hvp.trans hpq.le, hpS, hqS⟩
  · obtain ⟨p, q, hpq, hpS, hqS, hvp, -⟩ :=
      exists_covBy_boundary (S := Sᶜ) hx hv (not_not_intro hxS)
    exact ⟨q, p, .inr hpq, hvp.trans hpq.le, hvp, not_not.1 hqS, hpS⟩

private theorem IsPlanar.false_of_mem_of_notMem (hPl : σ.IsPlanar) {p q : α}
    (hL : (hasse α).Adj p q) (hp : ¬ v ≤ p) (hq : ¬ v ≤ q) (hx : v ≤ x) (hy : v ≤ y)
    (hin : σ x ∈ Set.uIcc (σ p) (σ q)) (hout : σ y ∉ Set.uIcc (σ p) (σ q)) : False := by
  obtain ⟨p', q', hL', hvp', -, hin', hout'⟩ :=
    exists_adj_boundary (S := σ ⁻¹' Set.uIcc (σ p) (σ q)) hx hy hin hout
  exact hout' (hPl.mem_uIcc_of_mem_uIcc hL hL' hin' (fun h ↦ hp (h ▸ hvp')) fun h ↦ hq (h ▸ hvp'))

/-- Every planar arrangement is well-nested. -/
theorem IsPlanar.isWellNested (hPl : σ.IsPlanar) : σ.IsWellNested := by
  rintro v w ⟨a, hva, b, hvb, c, hwc, d, hwd, hac, hcb, hbd⟩
  by_contra hcon
  have hdis : ∀ {x}, v ≤ x → w ≤ x → False :=
    fun h1 h2 ↦ hcon (IsForestOrder.le_total_of_le_of_le h1 h2)
  -- An arc under `w` leaves the span of `a` and `b`.
  have hcS : c ∈ σ ⁻¹' Set.Icc (σ a) (σ b) := ⟨hac.le, hcb.le⟩
  have hdS : d ∉ σ ⁻¹' Set.Icc (σ a) (σ b) := fun h ↦ hbd.not_ge h.2
  obtain ⟨p, q, hLpq, hwp, hwq, hpS, hqS⟩ := exists_adj_boundary hwc hwd hcS hdS
  have ne : ∀ {x y}, v ≤ x → w ≤ y → σ x ≠ σ y := fun h1 h2 e ↦ hdis h1 (σ.injective e ▸ h2)
  have hap : σ a < σ p := lt_of_le_of_ne hpS.1 (ne hva hwp)
  have hpb : σ p < σ b := lt_of_le_of_ne hpS.2 (ne hvb hwp).symm
  have hvp : ¬ v ≤ p := fun h ↦ hdis h hwp
  have hvq : ¬ v ≤ q := fun h ↦ hdis h hwq
  -- `q` falls on one side or the other, putting exactly one of `a`, `b` inside the arc's span.
  rcases lt_or_ge (σ q) (σ a) with hq | hq
  · exact hPl.false_of_mem_of_notMem hLpq hvp hvq hva hvb
      (Set.mem_uIcc.2 (.inr ⟨hq.le, hap.le⟩))
      (by rw [Set.mem_uIcc]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> order)
  · have hbq : σ b < σ q := lt_of_not_ge fun h ↦ hqS ⟨hq, h⟩
    exact hPl.false_of_mem_of_notMem hLpq hvp hvq hvb hva
      (Set.mem_uIcc.2 (.inl ⟨hpb.le, hbq.le⟩))
      (by rw [Set.mem_uIcc]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> order)

theorem IsProjective.isWellNested (hP : σ.IsProjective) : σ.IsWellNested :=
  hP.isPlanar.isWellNested

variable [OrderBot α]

theorem IsPlanar.root_mem_Ioo (hPl : σ.IsPlanar) {i j k : α} (hi : v ≤ i) (hj : v ≤ j)
    (hik : σ i < σ k) (hkj : σ k < σ j) (hk : ¬ v ≤ k) : σ ⊥ ∈ Set.Ioo (σ i) (σ j) := by
  by_contra hcon
  -- `v` is not the root, so it does not dominate the root.
  have hvr : ¬ v ≤ ⊥ := fun h ↦ hk (h.trans bot_le)
  have hri : σ ⊥ ≠ σ i := fun h ↦ hvr (σ.injective h ▸ hi)
  have hrj : σ ⊥ ≠ σ j := fun h ↦ hvr (σ.injective h ▸ hj)
  have hkS : k ∈ σ ⁻¹' Set.Icc (σ i) (σ j) := ⟨hik.le, hkj.le⟩
  have hrS : (⊥ : α) ∉ σ ⁻¹' Set.Icc (σ i) (σ j) := fun h ↦
    hcon ⟨lt_of_le_of_ne h.1 hri.symm, lt_of_le_of_ne h.2 hrj⟩
  -- The chain from the root to `k` enters the span of `i` and `j` by an arc outside the yield
  -- of `v`.
  obtain ⟨p, q, hpq, hpS, hqS', -, hqk⟩ :=
    exists_covBy_boundary (S := (σ ⁻¹' Set.Icc (σ i) (σ j))ᶜ) (bot_le (a := k)) hrS
      (not_not_intro hkS)
  have hqS : q ∈ σ ⁻¹' Set.Icc (σ i) (σ j) := not_not.mp hqS'
  have hqv : ¬ v ≤ q := fun h ↦ hk (h.trans hqk)
  have hpv : ¬ v ≤ p := fun h ↦ hqv (h.trans hpq.le)
  have hiq : σ i < σ q := lt_of_le_of_ne hqS.1 fun h ↦ hqv (σ.injective h ▸ hi)
  have hqj : σ q < σ j := lt_of_le_of_ne hqS.2 fun h ↦ hqv (σ.injective h ▸ hj)
  rcases lt_or_ge (σ p) (σ i) with hp | hp
  · exact hPl.false_of_mem_of_notMem (.inl hpq) hpv hqv hi hj
      (Set.mem_uIcc.2 (.inl ⟨hp.le, hiq.le⟩))
      (by rw [Set.mem_uIcc]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> order)
  · have hjp : σ j < σ p := lt_of_not_ge fun h ↦ hpS ⟨hp, h⟩
    exact hPl.false_of_mem_of_notMem (.inl hpq) hpv hqv hj hi
      (Set.mem_uIcc.2 (.inr ⟨hqj.le, hjp.le⟩))
      (by rw [Set.mem_uIcc]; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> order)

/-- A planar arrangement whose first word is the root is projective. -/
theorem IsPlanar.isProjective_of_isBot (hPl : σ.IsPlanar) (hr : IsBot (σ ⊥)) :
    σ.IsProjective := by
  refine isProjective_iff.2 fun v x hx y hy z hxz hzy ↦ by_contra fun hz ↦ ?_
  have hxz' : σ x < σ z := lt_of_le_of_ne hxz fun h ↦ hz (σ.injective h ▸ hx)
  have hzy' : σ z < σ y := lt_of_le_of_ne hzy fun h ↦ hz (σ.injective h ▸ hy)
  exact absurd (hPl.root_mem_Ioo hx hy hxz' hzy' hz).1 (not_lt.mpr (hr _))

end WordOrder.Arrangement
