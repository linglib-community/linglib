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
token the slot dominates, and no other line. Its tiers form a star: every tier hangs from the
slots.

Flattening does not change what a slot dominates, so the melody of a slot is the same before and
after, and flattening twice is flattening once. It commutes with concatenation. When each token
has at most one line to each lower tier, flattening preserves the No-Crossing Constraint, since
the lines of the flattening are composites of the lines it replaces.

Flattening is how an intermediate tier is contracted: after it, `AR.comapDomain` can drop the
tier without losing the lines that ran through it.

## Main definitions

* `AR.flatten`: the flattening of a representation.
* `AR.flattenHom`: flattening as a monoid homomorphism.

## Main results

* `AR.melody_flatten`: flattening preserves the melody of each slot.
* `AR.NoCrossing.flatten`: flattening a functional representation preserves the No-Crossing
  Constraint.
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} [Fintype ι] [DecidableEq ι] (T : ParentTree ι)
  (X Y : AR τ) {i j : ι} {k p q : ℕ}

/-- The flattening of a representation: each slot has a line to every token it dominates, and
there is no other line. -/
def flatten : AR τ := fromRel X.word fun i j p q ↦ i = T.root ∧ X.Dom T.IsParent (T.root, p) (j, q)

@[simp] theorem word_flatten : (X.flatten T).word = X.word := rfl

variable {T X}

theorem link_flatten_iff : (X.flatten T).Link i j p q ↔
    i ≠ j ∧ (i = T.root ∧ X.Dom T.IsParent (T.root, p) (j, q) ∨
      j = T.root ∧ X.Dom T.IsParent (T.root, q) (i, p)) := by
  rw [flatten, link_fromRel]
  refine and_congr_right fun hij ↦ ⟨fun h ↦ h.2.2, fun h ↦ ?_⟩
  rcases h with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
  · have hp := hd.lt_length_left fun h ↦ hij (congrArg Prod.fst h)
    exact ⟨hp, hd.lt_length_right hp, .inl ⟨rfl, hd⟩⟩
  · have hq := hd.lt_length_left fun h ↦ hij (congrArg Prod.fst h).symm
    exact ⟨hd.lt_length_right hq, hq, .inr ⟨rfl, hd⟩⟩

/-- In a flattening, a slot has a line to a token of another tier if and only if it dominates
the token. -/
theorem link_flatten (hj : j ≠ T.root) :
    (X.flatten T).Link T.root j k q ↔ X.Dom T.IsParent (T.root, k) (j, q) := by
  rw [link_flatten_iff]
  exact ⟨fun h ↦ h.2.elim (·.2) fun h' ↦ absurd h'.1 hj, fun h ↦ ⟨Ne.symm hj, .inl ⟨rfl, h⟩⟩⟩

/-- A slot dominates in the flattening what it dominates in the representation. -/
@[simp] theorem dom_flatten :
    (X.flatten T).Dom (ParentTree.star T.root).IsParent (T.root, k) (j, q) ↔
      X.Dom T.IsParent (T.root, k) (j, q) := by
  by_cases hj : j = T.root
  · subst hj
    exact (dom_root_root_iff (T := .star T.root)).trans dom_root_root_iff.symm
  · refine (dom_root_iff_exists_link (T := .star T.root) hj).trans ?_
    simp only [ParentTree.star_parent, link_flatten hj]
    exact ⟨fun ⟨p, hp, h⟩ ↦ (dom_root_root_iff (T := .star T.root)).1 hp ▸ h,
      fun h ↦ ⟨k, .refl, h⟩⟩

/-- The melody of a slot in the flattening is its melody in the representation. -/
@[simp] theorem melody_flatten (k : ℕ) (j : ι) :
    (X.flatten T).melody (.star T.root) k j = X.melody T k j := by
  simp only [melody, word_flatten]
  exact congrArg _ (List.filter_congr fun x _ ↦ decide_eq_decide.2 dom_flatten)

/-- Flattening twice is flattening once. -/
theorem flatten_flatten : (X.flatten T).flatten (.star T.root) = X.flatten T :=
  AR.ext rfl fun i j p q ↦ by
    simp only [link_flatten_iff, ParentTree.star_root, dom_flatten]

omit [Fintype ι] in
/-- What a slot dominates on a tier is the composite of the lines on the way down to it, so in a
functional representation that obeys the No-Crossing Constraint it is a chain. -/
theorem IsFunctional.isChain_dom (hf : X.IsFunctional T) (h : X.NoCrossing) (j : ι) :
    IsChain (· ≤ ·) {(k, q) : ℕ × ℕ | X.Dom T.IsParent (T.root, k) (j, q)} := by
  obtain ⟨n, hn⟩ := T.exists_iterate_eq_root j
  induction n generalizing j with
  | zero =>
    obtain rfl : j = T.root := hn
    rintro ⟨k, q⟩ hq ⟨k', q'⟩ hq' -
    obtain rfl := dom_root_root_iff.1 hq
    obtain rfl := dom_root_root_iff.1 hq'
    exact (le_total q q').imp (fun h ↦ ⟨h, h⟩) fun h ↦ ⟨h, h⟩
  | succ n ih =>
    by_cases hj : j = T.root
    · exact hj ▸ ih _ (T.iterate_root n)
    · have hcomp : {(k, q) : ℕ × ℕ | X.Dom T.IsParent (T.root, k) (j, q)} =
          SetRel.comp {(k, p) : ℕ × ℕ | X.Dom T.IsParent (T.root, k) (T.parent j, p)}
            (X.lines (T.parent j) j) := Set.ext fun ⟨_, _⟩ ↦ dom_root_iff_exists_link hj
      rw [hcomp]
      exact (ih _ hn).relComp (h _ _) (.inr fun _ _ _ hl hl' ↦ hf hj hl hl')

/-- Flattening a functional representation crosses no lines that did not cross. -/
theorem NoCrossing.flatten (h : X.NoCrossing) (hf : X.IsFunctional T) :
    (X.flatten T).NoCrossing := by
  have root (j : ι) : IsChain (· ≤ ·) ((X.flatten T).lines T.root j : Set (ℕ × ℕ)) := by
    by_cases hj : j = T.root
    · exact hj ▸ isChain_lines_self _ _
    · exact (hf.isChain_dom h j).mono fun ⟨_, _⟩ hl ↦ (link_flatten hj).1 hl
  intro i j
  by_cases hi : i = T.root
  · exact hi ▸ root j
  by_cases hj : j = T.root
  · exact hj ▸ isChain_lines_comm.1 (root i)
  · rintro ⟨_, _⟩ hl
    exact absurd (link_flatten_iff.1 hl).2 (by simp [hi, hj])

variable (T X)

omit [Fintype ι] [DecidableEq ι] in
theorem dom_root_mul : (X * Y).Dom T.IsParent (T.root, k) (j, q) ↔
    k < (X.word T.root).length ∧ X.Dom T.IsParent (T.root, k) (j, q) ∨
      (X.word T.root).length ≤ k ∧ (X.word j).length ≤ q ∧
        Y.Dom T.IsParent (T.root, k - (X.word T.root).length) (j, q - (X.word j).length) := by
  by_cases hk : k < (X.word T.root).length
  · simp [hk, dom_mul_left X Y (v := (T.root, k)) hk]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    simp [dom_root_mul_right_iff X Y]

@[simp] theorem flatten_one : (1 : AR τ).flatten T = 1 :=
  AR.ext rfl fun i j p q ↦ by simp [flatten, link_fromRel]

/-- Flattening commutes with concatenation. -/
theorem flatten_mul : (X * Y).flatten T = X.flatten T * Y.flatten T := by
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
  toFun X := X.flatten T
  map_one' := flatten_one T
  map_mul' := flatten_mul T

@[simp] theorem flattenHom_apply : flattenHom T X = X.flatten T := rfl

end Autosegmental.AR
