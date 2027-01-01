module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.RelClasses
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Linglib.Core.Order.PiLex

/-!
# Constraint rankings

A ranking of the constraints `ι` is an enumeration `r : Fin n ≃ ι` of the constraints in rank
order, position `0` the most dominant, which presents Prince's total domination order. The
constraint `i` dominates the constraint `j` under `r` if `i` has the lower rank position. The
reflexive closure of dominance is a total order on the constraints, and it determines the ranking.

A ranking reads a violation vector `v` in rank order as `toLex (v ∘ r)`. Comparing two vectors
under one ranking is therefore the lexicographic order `Pi.Lex r.Dominates (· < ·)` of the
constraints under dominance, and comparing them under every ranking is the product order, which is
harmonic bounding.

## Main definitions

* `Ranking.Enumeration ι n`: the rankings `Fin n ≃ ι` of the constraints `ι`.
* `Ranking.Enumeration.Dominates r i j`: the rank position of `i` is below that of `j`,
  `r.symm i < r.symm j`.
* `Ranking.Enumeration.toRel r`: the relation `r.symm i ≤ r.symm j` on the constraints.
* `Ranking.Enumeration.take r k`: the top `k` constraints of the ranking `r`.

## Main results

* `Ranking.Enumeration.toRel_injective`: the order of a ranking determines the ranking.
* `Ranking.Enumeration.exists_toRel_eq`: every linear order on the constraints is the order of
  some ranking.

## Implementation notes

A ranking is stored as an enumeration and not as an order relation, so that rankings can be
enumerated and compared decidably. The length `n` is a parameter and not `Fintype.card ι`, so that
a ranking of `Fin n` is literally a permutation; that `n` is the number of constraints is a
theorem.

## References

* [prince-2002]
-/

@[expose] public section

namespace OptimalityTheory

/-- A ranking of the constraints `ι` into `n` rank positions (Prince's total domination order
`≫`). Here `r p` is the constraint at rank position `p`, position `0` is the most dominant, and
`r.symm i` is the rank position of `i`. -/
abbrev Ranking.Enumeration (ι : Type*) (n : ℕ) := Fin n ≃ ι

variable {ι : Type*} {n : ℕ}

/-- A ranking of the constraints `ι` is an enumeration of all of them, most dominant first, indexed
by `Fin (Fintype.card ι)`, so that what is proved of an arbitrary `Ranking.Enumeration ι n` holds of
it. -/
abbrev Ranking (ι : Type*) [Fintype ι] := Ranking.Enumeration ι (Fintype.card ι)

/-- The ranking of all the constraints that a list of them enumerates, most dominant first. -/
def Ranking.ofList [Fintype ι] [DecidableEq ι] (l : List ι) (hl : l.Nodup := by decide)
    (hc : ∀ i, i ∈ l := by decide) : Ranking ι :=
  (finCongr ((Fintype.card_congr (hl.getEquivOfForallMemList l hc)).symm.trans
    (Fintype.card_fin _))).trans (hl.getEquivOfForallMemList l hc)

namespace Ranking.Enumeration

theorem card_eq [Fintype ι] (r : Ranking.Enumeration ι n) : Fintype.card ι = n := by
  simpa using Fintype.card_congr r.symm

/-- The ranking that a list of all the constraints enumerates, most dominant first, with as many
rank positions as the list has entries. -/
def ofList [DecidableEq ι] (l : List ι) (hl : l.Nodup := by decide)
    (hc : ∀ i, i ∈ l := by decide) : Ranking.Enumeration ι l.length :=
  hl.getEquivOfForallMemList l hc

@[simp] theorem ofList_apply [DecidableEq ι] {l : List ι} {hl : l.Nodup} {hc : ∀ i, i ∈ l}
    (p : Fin l.length) : ofList l hl hc p = l[p] :=
  rfl

variable (r : Ranking.Enumeration ι n)

/-- Constraint `i` dominates constraint `j` under `r` if `i` has a lower (more dominant) rank
position than `j`. -/
def Dominates (i j : ι) : Prop := r.symm i < r.symm j

instance (i j : ι) : Decidable (r.Dominates i j) :=
  inferInstanceAs (Decidable (r.symm i < r.symm j))

instance : IsStrictTotalOrder ι r.Dominates := InvImage.isStrictTotalOrder r.symm.injective

instance : WellFounded r.Dominates := InvImage.wf r.symm wellFounded_lt

@[simp] theorem dominates_apply_iff {p q : Fin n} : r.Dominates (r p) (r q) ↔ p < q := by
  simp [Dominates]

/-- A ranking acts on a lexicographically ordered vector by reordering it by rank, so that
coordinate `p` of `r • v` is the value of `v` at the constraint ranked `p`-th. With this convention
the action of `Sₙ` is a right action, `(r * s) • v = s • r • v`. -/
instance {α : Type*} : SMul (Ranking.Enumeration (Fin n) n) (Lex (Fin n → α)) :=
  ⟨fun r v => toLex fun p => ofLex v (r p)⟩

@[simp] theorem smul_apply {α : Type*} (r : Ranking.Enumeration (Fin n) n) (v : Lex (Fin n → α))
    (p : Fin n) :
    ofLex (r • v) p = ofLex v (r p) := rfl

@[simp] theorem one_smul {α : Type*} (v : Lex (Fin n → α)) : (1 : Ranking.Enumeration
    (Fin n) n) • v = v :=
  rfl

/-! ### The top constraints of a ranking -/

/-- The top `k` constraints of a ranking. -/
def take (k : Fin (n + 1)) : Finset ι :=
  ({p : Fin n | (p : ℕ) < k} : Finset (Fin n)).map r.toEmbedding

@[simp] theorem mem_take {k : Fin (n + 1)} {i : ι} : i ∈ r.take k ↔ (r.symm i : ℕ) < k := by
  simp only [take, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem card_take (k : Fin (n + 1)) : (r.take k).card = k := by
  rw [take, Finset.card_map, Fin.card_filter_val_lt, min_eq_right (Nat.lt_succ_iff.mp k.isLt)]

@[simp] theorem take_zero : r.take 0 = ∅ := by
  ext; simp

@[simp] theorem take_last [Fintype ι] : r.take (Fin.last n) = Finset.univ := by
  ext; simp

theorem take_succ [DecidableEq ι] (k : Fin n) :
    r.take k.succ = insert (r k) (r.take k.castSucc) := by
  ext i
  simp only [mem_take, Finset.mem_insert, Fin.val_succ, Fin.val_castSucc]
  refine ⟨fun h ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).symm.imp (fun h' ↦ ?_) id, ?_⟩
  · rw [← Fin.ext h', Equiv.apply_symm_apply]
  · rintro (rfl | h')
    · rw [Equiv.symm_apply_apply]; omega
    · omega

theorem apply_notMem_take (k : Fin n) : r k ∉ r.take k.castSucc := by
  simp

theorem mem_take_of_dominates {k : Fin (n + 1)} {i j : ι} (h : r.Dominates i j)
    (hj : j ∈ r.take k) : i ∈ r.take k := by
  rw [mem_take] at hj ⊢
  exact lt_trans (Fin.lt_def.mp h) hj

/-- A set of constraints that dominate every constraint outside it is a prefix. -/
theorem exists_take_eq (D : Finset ι) (hD : ∀ i ∈ D, ∀ j ∉ D, r.Dominates i j) :
    ∃ k, r.take k = D := by
  have hcard : D.card ≤ n :=
    (D.card_map r.symm.toEmbedding ▸ Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  refine ⟨⟨D.card, Nat.lt_succ_of_le hcard⟩, Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_)
    (by rw [card_take])⟩
  by_contra hjD
  rw [mem_take] at hj
  have hsub : D ⊆ r.take ⟨r.symm j, by omega⟩ := fun i hi ↦
    (mem_take r).mpr (Fin.lt_def.mp (hD i hi j hjD))
  have := Finset.card_le_card hsub
  rw [card_take] at this
  exact absurd hj (not_lt.mpr this)

/-! ### The ranking as a total order -/

/-- The relation "`i` is ranked at least as high as `j`", the reflexive closure of dominance. It
is a total order on the constraints. -/
def toRel : ι → ι → Prop := fun i j => r.symm i ≤ r.symm j

instance (i j : ι) : Decidable (r.toRel i j) :=
  inferInstanceAs (Decidable (r.symm i ≤ r.symm j))

instance : IsPartialOrder ι r.toRel where
  refl _ := le_refl _
  trans _ _ _ := le_trans
  antisymm _ _ h₁ h₂ := r.symm.injective (le_antisymm h₁ h₂)

instance : Std.Total r.toRel := ⟨fun _ _ => le_total _ _⟩

instance : IsLinearOrder ι r.toRel where

theorem toRel_iff {i j : ι} : r.toRel i j ↔ i = j ∨ r.Dominates i j := by
  unfold toRel Dominates
  rw [le_iff_lt_or_eq, or_comm, r.symm.injective.eq_iff]

theorem toRel_iff_dominates {i j : ι} (hij : i ≠ j) :
    r.toRel i j ↔ r.Dominates i j := by
  rw [toRel_iff]
  simp [hij]

variable {r} {σ τ : Ranking.Enumeration ι n}

/-- Two rankings with the same order are equal. -/
theorem toRel_le_toRel_iff : σ.toRel ≤ τ.toRel ↔ σ = τ := by
  refine ⟨fun h => ?_, fun h => h ▸ le_refl _⟩
  have hmono : Monotone (⇑τ.symm ∘ ⇑σ) := fun a b hab =>
    h (σ a) (σ b) (show σ.symm (σ a) ≤ σ.symm (σ b) by simpa using hab)
  have hcomp := (hmono.strictMono_of_injective (τ.symm.injective.comp σ.injective)).eq_id
  exact Equiv.ext fun k => (Equiv.symm_apply_eq τ).mp (congr_fun hcomp k)

theorem toRel_injective : Function.Injective (toRel (ι := ι) (n := n)) :=
  fun _ _ h => toRel_le_toRel_iff.1 h.le

/-- Every linear order on the constraints is the order of some ranking. -/
theorem exists_toRel_eq [Fintype ι] (s : ι → ι → Prop) [IsLinearOrder ι s]
    (h : Fintype.card ι = n := by simp) : ∃ σ : Ranking.Enumeration ι n, σ.toRel = s := by
  classical
  have hlen : (Finset.univ.sort s).length = n := by simp [h]
  let e : Fin (Finset.univ.sort s).length ≃ ι :=
    List.Nodup.getEquivOfForallMemList _ (Finset.sort_nodup _ _)
      fun x => by simp
  have hle (a b : ι) (hab : e.symm a ≤ e.symm b) : s a b := by
    have h := (Finset.pairwise_sort _ _).rel_get_of_le hab
    rwa [show (Finset.univ.sort s).get (e.symm a) = a from e.apply_symm_apply a,
      show (Finset.univ.sort s).get (e.symm b) = b from e.apply_symm_apply b] at h
  refine ⟨(finCongr hlen).symm.trans e, funext₂ fun a b => propext ⟨hle a b, fun hs => ?_⟩⟩
  obtain hab | hba := le_total (e.symm a) (e.symm b)
  · exact hab
  · exact (antisymm hs (hle b a hba)) ▸ le_refl _

/-- If `f` maps the constraints injectively into a linear order, some ranking orders them by their
values under `f`. -/
theorem exists_dominates_iff [Fintype ι] {β : Type*} [LinearOrder β] (f : ι → β)
    (hf : Function.Injective f) (h : Fintype.card ι = n := by simp) :
    ∃ σ : Ranking.Enumeration ι n, ∀ i j, σ.Dominates i j ↔ f i < f j := by
  let _ : LinearOrder ι := LinearOrder.lift' f hf
  obtain ⟨σ, hσ⟩ := exists_toRel_eq (ι := ι) (· ≤ ·) h
  refine ⟨σ, fun i j ↦ ?_⟩
  have := congrFun₂ hσ j i
  simp only [toRel] at this
  rw [Dominates, ← not_le, this, not_le]
  rfl

/-- Some ranking puts a given constraint above every other. -/
theorem exists_forall_dominates [Fintype ι] (i : ι) (hn : Fintype.card ι = n := by simp) :
    ∃ σ : Ranking.Enumeration ι n, ∀ j, j ≠ i → σ.Dominates i j := by
  classical
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let σ : Fin n ≃ ι := (Equiv.swap ⟨0, (e.symm i).pos⟩ (e.symm i)).trans e
  have hi : σ.symm i = ⟨0, (e.symm i).pos⟩ := by simp [σ]
  refine ⟨σ, fun j hj ↦ ?_⟩
  rw [Dominates, hi, Fin.lt_def]
  exact Nat.pos_of_ne_zero fun h0 ↦ hj <| σ.symm.injective <|
    Fin.ext (h0.trans (congrArg Fin.val hi).symm)

/-- Any two distinct constraints are ranked in either order by some ranking. -/
theorem exists_dominates [Fintype ι] {i j : ι} (hij : i ≠ j)
    (hn : Fintype.card ι = n := by simp) : ∃ σ : Ranking.Enumeration ι n, σ.Dominates i j :=
  (exists_forall_dominates i hn).imp fun _ h ↦ h j hij.symm

end Ranking.Enumeration
end OptimalityTheory
