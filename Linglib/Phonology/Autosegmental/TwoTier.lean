/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Tactic.DeriveFintype
public import Linglib.Phonology.Autosegmental.Basic

/-!
# Representations on two tiers

A representation on two tiers has an upper tier of autosegments over a lower tier of slots. Its
lines all run between the two tiers, so its words and the lines from the upper to the lower tier
determine it, and the No-Crossing Constraint is a constraint on that one pair of tiers. Such a
representation can be written down from its two words and a finite set of lines. Jardine's
autosegmental graph primitive is the case of a melody over one timing slot.

## Main definitions

* `Autosegmental.TwoTier α β`: the alphabet with labels in `α` on the upper tier and in `β` on the
  lower.
* `Autosegmental.AR.ofLines`: the representation with two given words and the given lines.
* `Autosegmental.AR.primitive`: a melody over one slot.
* `Autosegmental.AR.SurfacesWith`: a slot is linked to an autosegment with a given label.

## Main results

* `Autosegmental.AR.ext_of_upper_lower`: equality of representations from the words and the lines
  between them.
* `Autosegmental.AR.noCrossing_iff_two_tier`: the No-Crossing Constraint on the one pair of tiers.
* `Autosegmental.AR.ofLines_eta`: every representation on two tiers is given by its words and lines.

## Implementation notes

`AR.ofLines` drops the pairs out of range, as `SimpleGraph.fromEdgeSet` drops loops.
[jardine-2019]'s Definition 1 requires of a primitive only that each of its lines ends at the
timing slot. `AR.primitive` associates every melody node, as the primitives of the paper's `gT`
are.

## References

* [jardine-2016b]
* [jardine-2019]
-/

@[expose] public section

namespace Autosegmental

universe u

/-- The two tiers of a two-tier representation, the upper tier of autosegments and the lower
tier of slots. -/
inductive Tier
  | upper
  | lower
  deriving DecidableEq, Fintype

@[simp] theorem Tier.card : Fintype.card Tier = 2 := rfl

instance : Nontrivial Tier := ⟨.upper, .lower, nofun⟩

theorem Tier.eq_or_eq_of_ne {i j : Tier} (hij : i ≠ j) (k : Tier) : k = i ∨ k = j := by
  revert i j k; decide

/-- The two-tier alphabet puts labels in `α` on the upper tier and labels in `β` on the lower. -/
abbrev TwoTier (α β : Type u) : Tier → Type u := fun t ↦ Tier.rec α β t

instance {α β : Type u} [DecidableEq α] [DecidableEq β] : ∀ t, DecidableEq (TwoTier α β t)
  | .upper => inferInstanceAs (DecidableEq α)
  | .lower => inferInstanceAs (DecidableEq β)

namespace AR

open Tier

variable {τ : Tier → Type*} {X Y : AR τ}

/-! ### Lines -/

theorem link_iff_of_upper_lower (h : ∀ p q, X.Link upper lower p q ↔ Y.Link upper lower p q)
    (i j : Tier) (p q : ℕ) : X.Link i j p q ↔ Y.Link i j p q := by
  cases i <;> cases j
  · exact iff_of_false (fun h ↦ h.ne rfl) (fun h ↦ h.ne rfl)
  · exact h p q
  · exact link_comm.trans ((h q p).trans link_comm)
  · exact iff_of_false (fun h ↦ h.ne rfl) (fun h ↦ h.ne rfl)

/-- Two representations on two tiers are equal when their words are and they have the same lines
from the upper to the lower tier. -/
theorem ext_of_upper_lower (hu : X.word upper = Y.word upper) (hl : X.word lower = Y.word lower)
    (h : ∀ p q, X.Link upper lower p q ↔ Y.Link upper lower p q) : X = Y :=
  ext (funext fun t ↦ by cases t <;> assumption) (link_iff_of_upper_lower h)

/-- `ext_of_upper_lower` with the two tiers in either order. -/
theorem ext_of_ne {i j : Tier} (hij : i ≠ j) (hw : X.word = Y.word)
    (h : ∀ p q, X.Link i j p q ↔ Y.Link i j p q) : X = Y := by
  cases i <;> cases j
  exacts [absurd rfl hij, ext hw (link_iff_of_upper_lower h),
    ext hw (link_iff_of_upper_lower fun p q ↦ link_comm.trans ((h q p).trans link_comm)),
    absurd rfl hij]

/-- A representation with no line from the upper to the lower tier has no lines. -/
theorem not_link_of_lines_eq_empty (h : X.lines upper lower = ∅) (i j : Tier) (p q : ℕ) :
    ¬ X.Link i j p q := fun hl ↦
  not_link_one i j p q <| (link_iff_of_upper_lower (Y := 1) (fun p q ↦ by simp [Link, h]) ..).1 hl

/-! ### The No-Crossing Constraint -/

theorem noCrossing_iff_two_tier :
    X.NoCrossing ↔ IsChain (· ≤ ·) (X.lines upper lower : Set (ℕ × ℕ)) := by
  refine ⟨fun h ↦ h upper lower, fun h i j ↦ ?_⟩
  cases i <;> cases j
  exacts [isChain_lines_self X _, h, isChain_lines_comm.1 h, isChain_lines_self X _]

/-- `noCrossing_iff_two_tier` with the two tiers in either order. -/
theorem noCrossing_iff_of_ne {i j : Tier} (hij : i ≠ j) : X.NoCrossing ↔
    ∀ ⦃p q p' q'⦄, X.Link i j p q → X.Link i j p' q' → p < p' → q ≤ q' := by
  rw [← isChain_lines_iff, noCrossing_iff_two_tier]
  cases i <;> cases j
  exacts [absurd rfl hij, .rfl, isChain_lines_comm, absurd rfl hij]

/-- A representation with at most one slot obeys the NCC. -/
theorem noCrossing_of_length_lower_le_one (h : (X.word lower).length ≤ 1) : X.NoCrossing :=
  noCrossing_iff_two_tier.2 <| isChain_lines_iff.2 fun _ _ _ _ h₁ h₂ _ ↦ by
    have := h₁.lt_right
    have := h₂.lt_right
    omega

/-! ### Representations from words and lines -/

section OfLines

variable {α β : Type u} (u : List α) (v : List β) (L : Finset (ℕ × ℕ))

/-- `ofLines u v L` has the upper tier `u` over the lower tier `v`, with a line for each pair in
`L` of a position of `u` and a position of `v`. -/
def ofLines : AR (TwoTier α β) where
  word
    | upper => u
    | lower => v
  lines
    | upper, lower => L.filter fun x ↦ x.1 < u.length ∧ x.2 < v.length
    | lower, upper => (L.filter fun x ↦ x.1 < u.length ∧ x.2 < v.length).map
        (Equiv.prodComm ℕ ℕ).toEmbedding
    | _, _ => ∅
  lines_self t := by cases t <;> rfl
  swap_mem_lines i j p q h := by cases i <;> cases j <;> simp_all
  fst_lt_of_mem_lines i j p q h := by cases i <;> cases j <;> simp_all

@[simp] theorem word_ofLines_upper : (ofLines u v L).word upper = u := rfl

@[simp] theorem word_ofLines_lower : (ofLines u v L).word lower = v := rfl

/-- The lines of `ofLines` are the given pairs within range of its tiers. -/
@[simp] theorem lines_ofLines : (ofLines u v L).lines upper lower =
    L.filter fun x ↦ x.1 < u.length ∧ x.2 < v.length := rfl

variable {u v L} in
@[simp] theorem link_ofLines {p q : ℕ} :
    (ofLines u v L).Link upper lower p q ↔ (p, q) ∈ L ∧ p < u.length ∧ q < v.length :=
  Finset.mem_filter

/-- Every representation on two tiers is `ofLines` of its words and its lines. -/
@[simp] theorem ofLines_eta (X : AR (TwoTier α β)) :
    ofLines (X.word upper) (X.word lower) (X.lines upper lower) = X :=
  ext_of_upper_lower rfl rfl fun _ _ ↦
    link_ofLines.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, Link.lt_left h, Link.lt_right h⟩⟩

variable (as : List α) (b : β)

/-- The autosegmental graph primitive of [jardine-2019] Definition 1 has one timing slot `b`,
with every node of the melody `as` associated to it. -/
def primitive : AR (TwoTier α β) := ofLines as [b] (Finset.range as.length ×ˢ {0})

@[simp] theorem word_primitive_upper : (primitive as b).word upper = as := rfl

@[simp] theorem word_primitive_lower : (primitive as b).word lower = [b] := rfl

variable {as b} in
@[simp] theorem link_primitive {p q : ℕ} :
    (primitive as b).Link upper lower p q ↔ p < as.length ∧ q = 0 := by
  simp only [primitive, link_ofLines, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
    List.length_singleton]
  omega

/-- Primitives obey the NCC, having one timing slot. -/
theorem noCrossing_primitive : (primitive as b).NoCrossing :=
  noCrossing_of_length_lower_le_one le_rfl

end OfLines

/-! ### Surfacing -/

variable {α β : Type u} {X : AR (TwoTier α β)} {a : α} {j : ℕ}

variable (X a j) in
/-- Slot `j` surfaces with label `a` when some `a`-labelled autosegment links to it. -/
def SurfacesWith : Prop :=
  ∃ k, X.Link upper lower k j ∧ (X.word upper)[k]? = some a

theorem SurfacesWith.lt (h : X.SurfacesWith a j) : j < (X.word lower).length :=
  h.choose_spec.1.lt_right

end AR

end Autosegmental
