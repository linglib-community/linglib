/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.Factorization
public import Linglib.Phonology.Autosegmental.TwoTier

/-!
# Paddle-wheel representations

In a *paddle-wheel* representation every association line has an end on one tier, the timing tier,
whose nodes are the slots. The other tiers are melodies, each joined to the slots and none joined to
another. Jardine and Heinz give these representations as the extension of the ones on two tiers, and
compare those of Pulleyblank. Every representation on two tiers is a paddle wheel.

A melody node without a line is *floating*. The simplest representation without floating nodes has
one slot and a line to it from every other node.

## Main definitions

* `AR.IsPaddleWheel t X`: every line of `X` has an end on tier `t`.
* `AR.NoFloating t X`: every node off tier `t` is linked to a node of tier `t`.
* `AR.linkAll t as`: the representation with words `as` in which every node of tier `t` is linked to
  every node of the other tiers.

## Main results

* `AR.IsPaddleWheel.noCrossing`: a paddle wheel with at most one slot obeys the No-Crossing
  Constraint.

## References

* [jardine-heinz-2015]
* [pulleyblank-1986]
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} {t : ι} {X Y : AR τ}

/-- Every line has an end on tier `t`. -/
def IsPaddleWheel (t : ι) (X : AR τ) : Prop := ∀ ⦃i j p q⦄, X.Link i j p q → i = t ∨ j = t

/-- Every node off tier `t` is linked to a node of tier `t`. -/
def NoFloating (t : ι) (X : AR τ) : Prop :=
  ∀ i ≠ t, ∀ p < (X.word i).length, ∃ q, X.Link i t p q

theorem IsPaddleWheel.take {c : ι → ℕ} (h : X.IsPaddleWheel t) : (X.take c).IsPaddleWheel t :=
  fun _ _ _ _ hl ↦ h (link_take.1 hl).1

theorem IsPaddleWheel.drop {c : ι → ℕ} (h : X.IsPaddleWheel t) : (X.drop c).IsPaddleWheel t :=
  fun _ _ _ _ hl ↦ h (link_drop.1 hl)

theorem NoFloating.mul (hX : X.NoFloating t) (hY : Y.NoFloating t) : (X * Y).NoFloating t := by
  intro i hi p hp
  by_cases h : p < (X.word i).length
  · exact (hX i hi p h).imp fun q hq ↦ (link_mul i t p q).2 (.inl hq)
  · rw [word_mul, List.length_append] at hp
    obtain ⟨q, hq⟩ := hY i hi (p - (X.word i).length) (by omega)
    exact ⟨(X.word t).length + q,
      (link_mul i t _ _).2 (.inr ⟨by omega, by omega, by rwa [Nat.add_sub_cancel_left]⟩)⟩

/-- A paddle wheel with at most one slot obeys the No-Crossing Constraint. -/
theorem IsPaddleWheel.noCrossing (h : X.IsPaddleWheel t) (ht : (X.word t).length ≤ 1) :
    X.NoCrossing := fun i j ↦ isChain_lines_iff.2 fun p q p' q' h₁ h₂ hlt ↦ by
  rcases h h₁ with rfl | rfl
  · have := h₂.lt_left
    omega
  · have := h₁.lt_right
    omega

/-- Lines have sides: a property of the lines of a paddle wheel can be checked on those that end on
tier `t`. -/
theorem IsPaddleWheel.forall_link {P : ι → ι → ℕ → ℕ → Prop} (h : X.IsPaddleWheel t)
    (hs : ∀ ⦃i j p q⦄, P i j p q → P j i q p) (ht : ∀ ⦃i p q⦄, X.Link i t p q → P i t p q)
    ⦃i j : ι⦄ ⦃p q : ℕ⦄ (hl : X.Link i j p q) : P i j p q := by
  rcases h hl with rfl | rfl
  exacts [hs (ht hl.symm), ht hl]

section LinkAll

variable [DecidableEq ι] (t) (as : ∀ i, List (τ i))

/-- The representation with words `as` in which every node of tier `t` is linked to every node of
the other tiers. -/
def linkAll : AR τ := fromRel as fun i _ _ _ ↦ i = t

@[simp] theorem word_linkAll : (linkAll t as).word = as := rfl

variable {t as}

theorem link_linkAll {i j : ι} {p q : ℕ} : (linkAll t as).Link i j p q ↔
    i ≠ j ∧ p < (as i).length ∧ q < (as j).length ∧ (i = t ∨ j = t) := link_fromRel

variable (t as) in
theorem isPaddleWheel_linkAll : (linkAll t as).IsPaddleWheel t :=
  fun _ _ _ _ h ↦ (link_linkAll.1 h).2.2.2

theorem noFloating_linkAll (h : as t ≠ []) : (linkAll t as).NoFloating t := fun _ hi _ hp ↦
  ⟨0, link_linkAll.2 ⟨hi, hp, List.length_pos_iff.2 h, .inr rfl⟩⟩

end LinkAll

/-! ### Two tiers -/

section TwoTier

open Tier

theorem isPaddleWheel_lower {τ : Tier → Type*} (X : AR τ) : X.IsPaddleWheel lower :=
  fun i j _ _ h ↦ by
    cases i <;> cases j
    exacts [absurd rfl h.ne, .inr rfl, .inl rfl, .inl rfl]

universe u
variable {α β : Type u}

theorem primitive_eq_linkAll (as : List α) (b : β) :
    primitive as b = linkAll lower fun | upper => as | lower => [b] :=
  ext_of_upper_lower rfl rfl fun p q ↦ by
    simp [link_linkAll]

end TwoTier

end Autosegmental.AR
