/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.SetRel
public import Linglib.Phonology.Autosegmental.Hierarchy.Basic

/-!
# Dominance as association

In a representation along a tree of tiers, a slot dominates the tokens that descending lines
lead to. The flattening of a representation has the same words, a line from each slot to every
token the slot dominates, and no other line. Its lines pass over the tiers between, so dominance in
the flattening descends along the order of the tiers and not only along covering tiers.

Flattening does not change what a slot dominates, and it commutes with concatenation. When each
token has at most one line to each lower tier, flattening preserves the No-Crossing Constraint,
since the lines of the flattening are composites of the lines it replaces.

Flattening is how an intermediate tier is contracted: after it, `AR.comapDomain` can drop the
tier without losing the lines that ran through it.

## Main definitions

* `AR.flatten`: the flattening of a representation.
* `AR.flattenHom`: flattening as a monoid homomorphism.

## Main results

* `AR.dom_flatten`: flattening preserves what each slot dominates.
* `AR.NoCrossing.flatten`: flattening a functional representation preserves the No-Crossing
  Constraint.
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} [PartialOrder ι] [OrderBot ι] [Fintype ι] [DecidableEq ι]
  [DecidableRel ((· ⋖ ·) : ι → ι → Prop)]
  (X Y : AR τ) {i j : ι} {k p q : ℕ}

/-- The flattening of a representation: each slot has a line to every token it dominates, and
there is no other line. -/
def flatten : AR τ := fromRel X.word fun i j p q ↦ i = ⊥ ∧ X.Dom (· ⋖ ·) (⊥, p) (j, q)

@[simp] theorem word_flatten : X.flatten.word = X.word := rfl

variable {X}

theorem link_flatten_iff : X.flatten.Link i j p q ↔
    i ≠ j ∧ (i = ⊥ ∧ X.Dom (· ⋖ ·) (⊥, p) (j, q) ∨
      j = ⊥ ∧ X.Dom (· ⋖ ·) (⊥, q) (i, p)) := by
  rw [flatten, link_fromRel]
  refine and_congr_right fun hij ↦ ⟨fun h ↦ h.2.2, fun h ↦ ?_⟩
  rcases h with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · have hp := hd.lt_length_left fun h ↦ hij (congrArg Prod.fst h)
    exact ⟨hp, hd.lt_length_right hp, .inl ⟨rfl, hd⟩⟩
  · have hq := hd.lt_length_left fun h ↦ hij (congrArg Prod.fst h).symm
    exact ⟨hd.lt_length_right hq, hq, .inr ⟨rfl, hd⟩⟩

/-- In a flattening, a slot has a line to a token of another tier if and only if it dominates
the token. -/
theorem link_flatten (hj : j ≠ ⊥) :
    X.flatten.Link ⊥ j k q ↔ X.Dom (· ⋖ ·) (⊥, k) (j, q) := by
  rw [link_flatten_iff]
  exact ⟨fun h ↦ h.2.elim (·.2) fun h' ↦ absurd h'.1 hj, fun h ↦ ⟨Ne.symm hj, .inl ⟨rfl, h⟩⟩⟩

/-- A slot dominates in the flattening what it dominates in the representation, although the lines
that lead to a token of the flattening pass over the tiers between. -/
theorem dom_flatten :
    X.flatten.Dom (· < ·) (⊥, k) (j, q) ↔ X.Dom (· ⋖ ·) (⊥, k) (j, q) := by
  constructor
  · intro h
    obtain he | ⟨⟨i, p⟩, hd, hlt, hl⟩ := h.cases_tail
    · exact he ▸ .refl
    obtain ⟨-, ⟨rfl, hl⟩ | ⟨rfl, -⟩⟩ := link_flatten_iff.1 hl
    · exact Dom.eq_of_fst_eq Relation.not_transGen_lt hd rfl ▸ hl
    · exact absurd hlt not_lt_bot
  · intro h
    obtain rfl | hj := eq_or_ne j ⊥
    · exact dom_root_root_iff.1 h ▸ .refl
    · exact .single ⟨bot_lt_iff_ne_bot.2 hj, (link_flatten hj).2 h⟩

omit [Fintype ι] [DecidableRel ((· ⋖ ·) : ι → ι → Prop)] in
/-- What a slot dominates on a tier is the composite of the lines on the way down to it, so in a
functional representation that obeys the No-Crossing Constraint it is a chain. -/
theorem IsFunctional.isChain_dom [PredOrder ι] [IsPredArchimedean ι]
    (hf : X.IsFunctional) (h : X.NoCrossing) (j : ι) :
    IsChain (· ≤ ·) {(k, q) : ℕ × ℕ | X.Dom (· ⋖ ·) (⊥, k) (j, q)} := by
  obtain ⟨n, hn⟩ := (bot_le (a := j)).exists_pred_iterate
  induction n generalizing j with
  | zero =>
    obtain rfl : j = ⊥ := hn
    rintro ⟨k, q⟩ hq ⟨k', q'⟩ hq' -
    obtain rfl := dom_root_root_iff.1 hq
    obtain rfl := dom_root_root_iff.1 hq'
    exact (le_total q q').imp (fun h ↦ ⟨h, h⟩) fun h ↦ ⟨h, h⟩
  | succ n ih =>
    by_cases hj : j = ⊥
    · exact hj ▸ ih _ (Function.iterate_fixed Order.pred_bot n)
    · have hcomp : {(k, q) : ℕ × ℕ | X.Dom (· ⋖ ·) (⊥, k) (j, q)} =
          SetRel.comp {(k, p) : ℕ × ℕ | X.Dom (· ⋖ ·) (⊥, k) (Order.pred j, p)}
            (X.lines (Order.pred j) j) := Set.ext fun ⟨_, _⟩ ↦ dom_root_iff_exists_link hj
      rw [hcomp]
      exact (ih _ hn).relComp (h _ _)
        (.inr fun _ _ _ hl hl' ↦ hf (Order.pred_covBy_of_ne_bot hj) hl hl')

/-- Flattening a functional representation crosses no lines that did not cross. -/
theorem NoCrossing.flatten [PredOrder ι] [IsPredArchimedean ι]
    (h : X.NoCrossing) (hf : X.IsFunctional) :
    X.flatten.NoCrossing := by
  have root (j : ι) : IsChain (· ≤ ·) (X.flatten.lines ⊥ j : Set (ℕ × ℕ)) := by
    by_cases hj : j = ⊥
    · exact hj ▸ isChain_lines_self _ _
    · exact (hf.isChain_dom h j).mono fun ⟨_, _⟩ hl ↦ (link_flatten hj).1 hl
  intro i j
  by_cases hi : i = ⊥
  · exact hi ▸ root j
  by_cases hj : j = ⊥
  · exact hj ▸ isChain_lines_comm.1 (root i)
  · rintro ⟨_, _⟩ hl
    exact absurd (link_flatten_iff.1 hl).2 (by simp [hi, hj])

variable (X)

omit [Fintype ι] [DecidableEq ι] [DecidableRel ((· ⋖ ·) : ι → ι → Prop)] in
theorem dom_root_mul : (X * Y).Dom (· ⋖ ·) (⊥, k) (j, q) ↔
    k < (X.word ⊥).length ∧ X.Dom (· ⋖ ·) (⊥, k) (j, q) ∨
      (X.word ⊥).length ≤ k ∧ (X.word j).length ≤ q ∧
        Y.Dom (· ⋖ ·) (⊥, k - (X.word ⊥).length) (j, q - (X.word j).length) := by
  by_cases hk : k < (X.word ⊥).length
  · simp [hk, dom_mul_left X Y (v := (⊥, k)) hk]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    simp [dom_root_mul_right_iff X Y]

@[simp] theorem flatten_one : (1 : AR τ).flatten = 1 :=
  AR.ext rfl fun i j p q ↦ by simp [flatten, link_fromRel]

/-- Flattening commutes with concatenation. -/
theorem flatten_mul : (X * Y).flatten = X.flatten * Y.flatten := by
  refine AR.ext rfl fun i j p q ↦ ?_
  simp only [link_mul, link_flatten_iff, dom_root_mul, word_flatten]
  constructor
  · rintro ⟨hij, ⟨rfl, ⟨hp, hd⟩ | ⟨hp, hq, hd⟩⟩ | ⟨rfl, ⟨hq, hd⟩ | ⟨hq, hp, hd⟩⟩⟩
    · exact .inl ⟨hij, .inl ⟨rfl, hd⟩⟩
    · exact .inr ⟨hp, hq, hij, .inl ⟨rfl, hd⟩⟩
    · exact .inl ⟨hij, .inr ⟨rfl, hd⟩⟩
    · exact .inr ⟨hp, hq, hij, .inr ⟨rfl, hd⟩⟩
  · rintro (⟨hij, ⟨rfl, hd⟩ | ⟨rfl, hd⟩⟩ | ⟨hp, hq, hij, ⟨rfl, hd⟩ | ⟨rfl, hd⟩⟩)
    · exact ⟨hij, .inl ⟨rfl, .inl ⟨hd.lt_length_left fun h ↦ hij (congrArg Prod.fst h), hd⟩⟩⟩
    · exact ⟨hij, .inr ⟨rfl, .inl ⟨hd.lt_length_left fun h ↦ hij (congrArg Prod.fst h).symm, hd⟩⟩⟩
    · exact ⟨hij, .inl ⟨rfl, .inr ⟨hp, hq, hd⟩⟩⟩
    · exact ⟨hij, .inr ⟨rfl, .inr ⟨hq, hp, hd⟩⟩⟩

/-- `AR.flatten` as a monoid homomorphism. -/
def flattenHom : AR τ →* AR τ where
  toFun X := X.flatten
  map_one' := flatten_one
  map_mul' := flatten_mul

@[simp] theorem flattenHom_apply : flattenHom X = X.flatten := rfl

end Autosegmental.AR
