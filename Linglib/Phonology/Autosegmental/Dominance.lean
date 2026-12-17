/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Relation.ReflTransGen
public import Linglib.Phonology.Autosegmental.Map
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.RelClasses

/-!
# Dominance in autosegmental representations

When some tiers of a representation stand below others, a line between two such tiers leads down
from its token on the higher tier to its token on the lower one. One token dominates another when
descending lines lead from the first to the second: a syllable dominates its morae and, through
them, its segments, and a root node dominates the class nodes linked to it and the features linked
to those. Which tiers stand directly below which is a relation on the tiers. It may be a tree, as
in a feature geometry, or not, as when a segment hangs both from a mora and from a syllable.

If no tier stands below itself, however many steps are taken, then no descending lines lead from a
token back to it, and dominance is a partial order on the positions of the representation, with the
dominating position the lesser. In a concatenation, a token dominates the tokens it dominates in
the factor it belongs to.

Tokens of one tier precede one another in the order of the tier, and a token precedes one of a
higher tier when it is earlier than all that the higher token dominates on its tier: a mora precedes
a syllable when it precedes every mora of the syllable. A single condition covers both cases, since
the only token of its own tier that a token dominates is itself.

## Main definitions

* `AR.Down`: a line leads from one token down to another.
* `AR.Dom`: descending lines lead from one token to another.
* `AR.dominance`: dominance as a partial order on positions.
* `AR.Precedes`: one token precedes another.

## Main results

* `AR.dom_mul_left`, `AR.dom_mul_right`: dominance in a concatenation.

## Implementation notes

Tokens are pairs of a tier and a natural number, as the ends of lines are, so that dominance in a
concatenation is dominance in a factor up to a shift. A pair past the end of a word is linked to
nothing and dominates itself alone.

## References

* [sagey-1986]
* [bird-klein-1990]
-/

@[expose] public section

namespace Autosegmental.AR

open Relation

variable {ι : Type*} {τ : ι → Type*}

section Dom

variable (X : AR τ) (below : ι → ι → Prop)

/-- A line leads from the token `v` down to the token `w`, where `below i j` says that tier `j`
stands directly below tier `i`. -/
def Down (v w : ι × ℕ) : Prop := below v.1 w.1 ∧ X.Link v.1 w.1 v.2 w.2

instance [DecidableRel below] : DecidableRel (X.Down below) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Descending lines lead from the token `v` to the token `w`. -/
def Dom : ι × ℕ → ι × ℕ → Prop := ReflTransGen (X.Down below)

variable {X below} {v w : ι × ℕ}

/-- The tokens a token of the representation dominates are tokens of the representation. -/
theorem Dom.lt_length_right (h : X.Dom below v w) (hv : v.2 < (X.word v.1).length) :
    w.2 < (X.word w.1).length := by
  obtain rfl | ⟨_, -, hc⟩ := h.cases_tail
  exacts [hv, hc.2.lt_right]

/-- A token that dominates another token is a token of the representation. -/
theorem Dom.lt_length_left (h : X.Dom below v w) (hne : v ≠ w) :
    v.2 < (X.word v.1).length := by
  obtain rfl | ⟨_, hc, -⟩ := h.cases_head
  exacts [absurd rfl hne, hc.2.lt_left]

/-- What a token dominates lies on its tier or below it. -/
theorem Dom.reflTransGen_fst (hd : X.Dom below v w) : ReflTransGen below v.1 w.1 :=
  ReflTransGen.lift Prod.fst (fun _ _ hc ↦ hc.1) _ _ hd

theorem Dom.eq_of_fst_eq (h : ∀ i, ¬ TransGen below i i) (hd : X.Dom below v w)
    (he : v.1 = w.1) : v = w := by
  obtain hd | hd := reflTransGen_iff_eq_or_transGen.1 hd
  · exact hd.symm
  · have : TransGen below v.1 w.1 := TransGen.lift Prod.fst (fun _ _ hc ↦ hc.1) _ _ hd
    exact (h _ (he ▸ this)).elim

theorem Dom.antisymm (h : ∀ i, ¬ TransGen below i i) (h₁ : X.Dom below v w)
    (h₂ : X.Dom below w v) : v = w := by
  obtain hd | hd := reflTransGen_iff_eq_or_transGen.1 h₁
  · exact hd.symm
  · exact (h _ (TransGen.lift Prod.fst (fun _ _ hc ↦ hc.1) _ _ (hd.trans_left h₂))).elim

/-- Dominance between positions is reachability on the positions, so it is decidable when the
tiers are finite in number. -/
theorem dom_iff_exists_pos : X.Dom below v w ↔ v = w ∨ ∃ (hv : v.2 < (X.word v.1).length)
    (hw : w.2 < (X.word w.1).length), ReflTransGen
      (fun a b : X.Pos ↦ X.Down below (a.1, a.2) (b.1, b.2)) ⟨v.1, v.2, hv⟩ ⟨w.1, w.2, hw⟩ := by
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hne ↦ ?_
    have hv := h.lt_length_left hne
    refine ⟨hv, ?_⟩
    clear hne
    induction h with
    | refl => exact ⟨hv, .refl⟩
    | tail _ hc ih => exact ⟨hc.2.lt_right, ih.2.tail hc⟩
  · rintro (rfl | ⟨_, _, h⟩)
    · exact .refl
    · exact ReflTransGen.lift (fun a : X.Pos ↦ (a.1, (a.2 : ℕ))) (fun _ _ h ↦ h) _ _ h

instance [Fintype ι] [DecidableEq ι] [DecidableRel below] : DecidableRel (X.Dom below) :=
  fun _ _ ↦ decidable_of_iff' _ dom_iff_exists_pos

end Dom

/-! ### The order of positions -/

section Order

variable {X : AR τ} {below : ι → ι → Prop}

/-- Dominance as a partial order on positions, the dominating position the lesser, when no tier
stands below itself. -/
abbrev dominance (X : AR τ) (h : ∀ i, ¬ TransGen below i i) : PartialOrder X.Pos :=
  haveI : IsStrictOrder X.Pos fun v w ↦ TransGen (X.Down below) (v.1, v.2) (w.1, w.2) :=
    { irrefl := fun _ hv ↦ h _ (TransGen.lift Prod.fst (fun _ _ hc ↦ hc.1) _ _ hv)
      trans := fun _ _ _ ↦ .trans }
  partialOrderOfSO fun v w ↦ TransGen (X.Down below) (v.1, v.2) (w.1, w.2)

theorem dominance_le_iff (h : ∀ i, ¬ TransGen below i i) {v w : X.Pos} :
    (X.dominance h).le v w ↔ X.Dom below (v.1, v.2) (w.1, w.2) :=
  (or_congr (Pos.mk_inj.symm.trans eq_comm) .rfl).trans reflTransGen_iff_eq_or_transGen.symm

theorem dominance_lt_iff (h : ∀ i, ¬ TransGen below i i) {v w : X.Pos} :
    (X.dominance h).lt v w ↔ X.Dom below (v.1, v.2) (w.1, w.2) ∧ v ≠ w := by
  let _ := X.dominance h
  exact lt_iff_le_and_ne.trans (and_congr_left' (dominance_le_iff h))

end Order

/-! ### Precedence -/

section Precedes

variable (X : AR τ) (below : ι → ι → Prop)

/-- The token `v` precedes the token `w` when `w` dominates tokens on the tier of `v` and `v` is
earlier than all of them, or `v` dominates tokens on the tier of `w` and all of them are earlier
than `w`. -/
def Precedes (v w : ι × ℕ) : Prop :=
  ((∃ q, X.Dom below w (v.1, q)) ∧ ∀ q, X.Dom below w (v.1, q) → v.2 < q) ∨
    (∃ p, X.Dom below v (w.1, p)) ∧ ∀ p, X.Dom below v (w.1, p) → p < w.2

variable {X below} {v w : ι × ℕ}

/-- Precedence between two tokens of one tier is the order of the tier. -/
theorem precedes_iff_lt (h : ∀ i, ¬ TransGen below i i) {i : ι} {p q : ℕ} :
    X.Precedes below (i, p) (i, q) ↔ p < q := by
  have key {p q : ℕ} : X.Dom below (i, p) (i, q) ↔ p = q :=
    ⟨fun hd ↦ (Prod.mk.inj (hd.eq_of_fst_eq h rfl)).2, fun he ↦ he ▸ .refl⟩
  simp [Precedes, key]

theorem Dom.lt_max {i : ι} {q : ℕ} (hd : X.Dom below v (i, q)) :
    q < max (X.word i).length (v.2 + 1) := by
  obtain rfl | hne := eq_or_ne v (i, q)
  · simp
  · exact lt_max_of_lt_left (hd.lt_length_right (hd.lt_length_left hne))

instance [DecidableRel (X.Dom below)] : DecidableRel (X.Precedes below) := fun v w ↦
  decidable_of_iff
    (((∃ q < max (X.word v.1).length (w.2 + 1), X.Dom below w (v.1, q)) ∧
        ∀ q < max (X.word v.1).length (w.2 + 1), X.Dom below w (v.1, q) → v.2 < q) ∨
      (∃ p < max (X.word w.1).length (v.2 + 1), X.Dom below v (w.1, p)) ∧
        ∀ p < max (X.word w.1).length (v.2 + 1), X.Dom below v (w.1, p) → p < w.2) <|
    or_congr
      (and_congr (exists_congr fun _ ↦ and_iff_right_of_imp Dom.lt_max)
        (forall_congr' fun _ ↦ ⟨fun h hd ↦ h hd.lt_max hd, fun h _ ↦ h⟩))
      (and_congr (exists_congr fun _ ↦ and_iff_right_of_imp Dom.lt_max)
        (forall_congr' fun _ ↦ ⟨fun h hd ↦ h hd.lt_max hd, fun h _ ↦ h⟩))

end Precedes

/-! ### Concatenation -/

section Mul

variable (X Y : AR τ) {below : ι → ι → Prop} {v w : ι × ℕ}

theorem down_mul_left (hv : v.2 < (X.word v.1).length) :
    (X * Y).Down below v w ↔ X.Down below v w := by
  simp only [Down, link_mul]
  exact and_congr_right fun _ ↦ or_iff_left fun h ↦ not_le.2 hv h.1

/-- A token of the left factor dominates in a concatenation what it dominates in that factor. -/
theorem dom_mul_left (hv : v.2 < (X.word v.1).length) :
    (X * Y).Dom below v w ↔ X.Dom below v w := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | tail _ hc ih =>
    first
    | exact ih.tail ((down_mul_left X Y (ih.lt_length_right hv)).1 hc)
    | exact ih.tail ((down_mul_left X Y (Dom.lt_length_right ‹_› hv)).2 hc)

theorem down_mul_right : (X * Y).Down below (v.1, (X.word v.1).length + v.2) w ↔
    ∃ u, Y.Down below v u ∧ (u.1, (X.word u.1).length + u.2) = w := by
  obtain ⟨j, q⟩ := w
  simp only [Down, link_mul, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨hb, h | ⟨-, hq, h⟩⟩
    · exact absurd h.lt_left (by omega)
    · exact ⟨j, q - (X.word j).length, ⟨hb, by simpa using h⟩, rfl, by omega⟩
  · rintro ⟨_, q, ⟨hb, h⟩, rfl, rfl⟩
    exact ⟨hb, .inr ⟨by omega, by omega, by simpa using h⟩⟩

/-- A token of the right factor dominates in a concatenation the tokens it dominates in that
factor, each shifted past the word of the left factor on its tier. -/
theorem dom_mul_right : (X * Y).Dom below (v.1, (X.word v.1).length + v.2) w ↔
    ∃ u, Y.Dom below v u ∧ (u.1, (X.word u.1).length + u.2) = w := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨v, .refl, rfl⟩
    | tail _ hc ih =>
      obtain ⟨u, hu, rfl⟩ := ih
      obtain ⟨u', hu', rfl⟩ := (down_mul_right X Y).1 hc
      exact ⟨u', hu.tail hu', rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ReflTransGen.lift (fun u : ι × ℕ ↦ (u.1, (X.word u.1).length + u.2))
      (fun _ u hc ↦ (down_mul_right X Y).2 ⟨u, hc, rfl⟩) _ _ hu

end Mul

@[simp] theorem dom_mapRange {τ' : ι → Type*} (g : ∀ i, τ i → τ' i) (X : AR τ)
    {below : ι → ι → Prop} {v w : ι × ℕ} : (X.mapRange g).Dom below v w ↔ X.Dom below v w := .rfl

end Autosegmental.AR
