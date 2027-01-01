/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Star.Basic
public import Linglib.Phonology.Autosegmental.Map

/-!
# Mirror images of autosegmental representations

The mirror image of a representation reads the word of every tier backwards and moves its lines
along. It reverses concatenations, so it is the star operation of the monoid of representations, as
reversal is of the free monoid.

## Main definitions

* `AR.instStarMul`: the mirror image of a representation, as `star`.

## Main results

* `AR.noCrossing_star`: the mirror image obeys the No-Crossing Constraint exactly when the
  representation does.

## References

* [jardine-2017]
-/

@[expose] public section

namespace Autosegmental

variable {ι : Type*} {τ : ι → Type*}

namespace AR

variable {X Y : AR τ}

/-- The mirror image of a representation. -/
instance : Star (AR τ) where
  star X := X.map (fun i ↦ (X.word i).reverse) (fun i p ↦ (X.word i).length - 1 - p)
    fun i p hp ↦ by rw [List.length_reverse]; omega

@[simp] theorem word_star (i : ι) : (star X).word i = (X.word i).reverse := rfl

theorem link_star {i j : ι} {r s : ℕ} : (star X).Link i j r s ↔
    r < (X.word i).length ∧ s < (X.word j).length ∧
      X.Link i j ((X.word i).length - 1 - r) ((X.word j).length - 1 - s) := by
  refine link_map.trans ⟨?_, fun ⟨hr, hs, h⟩ ↦ ⟨_, _, h, by omega, by omega⟩⟩
  rintro ⟨p, q, h, rfl, rfl⟩
  have hp := h.lt_left
  have hq := h.lt_right
  refine ⟨by omega, by omega, ?_⟩
  rwa [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)]

instance instStarMul : StarMul (AR τ) where
  star_involutive X := ext (funext fun i ↦ List.reverse_reverse _) fun i j p q ↦ by
    simp only [link_star, word_star, List.length_reverse]
    constructor
    · rintro ⟨hp, hq, -, -, h⟩
      rwa [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)] at h
    · intro h
      have hp := h.lt_left
      have hq := h.lt_right
      refine ⟨hp, hq, by omega, by omega, ?_⟩
      rwa [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)]
  star_mul X Y := ext (funext fun i ↦ List.reverse_append) fun i j p q ↦ by
    simp only [link_star, link_mul, word_mul, word_star, List.length_append, List.length_reverse]
    constructor
    · rintro ⟨hp, hq, h | ⟨hp', hq', h⟩⟩
      · have := h.lt_left
        have := h.lt_right
        exact .inr ⟨by omega, by omega, by omega, by omega, by convert h using 1 <;> omega⟩
      · have := h.lt_left
        have := h.lt_right
        exact .inl ⟨by omega, by omega, by convert h using 1 <;> omega⟩
    · rintro (⟨hp, hq, h⟩ | ⟨hp', hq', hp, hq, h⟩)
      · exact ⟨by omega, by omega, .inr ⟨by omega, by omega, by convert h using 1 <;> omega⟩⟩
      · exact ⟨by omega, by omega, .inl (by convert h using 1 <;> omega)⟩

theorem NoCrossing.star (h : X.NoCrossing) : (star X).NoCrossing := fun i j ↦
  isChain_lines_iff.2 fun p q p' q' h₁ h₂ hlt ↦ by
    obtain ⟨hp, hq, h₁⟩ := link_star.1 h₁
    obtain ⟨hp', hq', h₂⟩ := link_star.1 h₂
    have := isChain_lines_iff.1 (h i j) h₂ h₁ (by omega)
    omega

@[simp] theorem noCrossing_star : (Star.star X).NoCrossing ↔ X.NoCrossing :=
  ⟨fun h ↦ star_star X ▸ h.star, .star⟩

end AR

end Autosegmental
