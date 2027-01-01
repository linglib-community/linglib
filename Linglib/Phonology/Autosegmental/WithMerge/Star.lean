/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.Star
public import Linglib.Phonology.Autosegmental.WithMerge.Basic

/-!
# Mirror images under merging concatenation

The mirror image of a representation reverses merging concatenations, as it reverses concatenations.

## Main definitions

* `AR.WithMerge.instStarMul`: the mirror image, as the `star` of merging concatenation.

## Main results

* `AR.WithMerge.star_realize`: the mirror image of a realization is the realization of the reversed
  string by the mirror images of the primitives.

## References

* [jardine-heinz-2015]
* [jardine-2017]
-/

@[expose] public section

namespace Autosegmental.AR.WithMerge

variable {ι : Type*} {τ : ι → Type*} {m : ι}

instance : Star (WithMerge m τ) := ⟨fun X ↦ toMerge (star (ofMerge X))⟩

@[simp] theorem ofMerge_star (X : WithMerge m τ) : ofMerge (star X) = star (ofMerge X) := rfl

variable [DecidableEq ι] [DecidableEq (τ m)]

theorem length_word_ofMerge_mul (X Y : WithMerge m τ) (i : ι) :
    ((ofMerge (X * Y)).word i).length = offset X Y i + ((ofMerge Y).word i).length := by
  rcases eq_or_ne i m with rfl | hi
  · simp [offset, List.length_mergeAppend]
  · simp [offset, hi]

theorem word_star_mul (X Y : WithMerge m τ) (i : ι) :
    ((ofMerge (X * Y)).word i).reverse = (ofMerge (star Y * star X)).word i := by
  rcases eq_or_ne i m with rfl | hi
  · simp [List.reverse_mergeAppend]
  · simp [hi]

instance instStarMul : StarMul (WithMerge m τ) where
  star_involutive X := ofMerge_injective (star_star (ofMerge X))
  star_mul X Y := ofMerge_injective <| ext (funext (word_star_mul X Y)) fun i j p q ↦ by
    have hL (k : ι) := length_word_ofMerge_mul X Y k
    have hR (k : ι) : ((ofMerge (X * Y)).word k).length =
        offset (star Y) (star X) k + ((ofMerge X).word k).length := by
      rw [← List.length_reverse, word_star_mul, length_word_ofMerge_mul]
      simp
    have hLi := hL i
    have hLj := hL j
    have hRi := hR i
    have hRj := hR j
    simp only [ofMerge_star, link_star, link_ofMerge_mul]
    constructor
    · rintro ⟨hp, hq, h | ⟨a, b, h, ha, hb⟩⟩
      · have := h.lt_left
        have := h.lt_right
        exact .inr ⟨p - offset (star Y) (star X) i, q - offset (star Y) (star X) j,
          ⟨by omega, by omega, by convert h using 1 <;> omega⟩, by omega, by omega⟩
      · have := h.lt_left
        have := h.lt_right
        exact .inl ⟨by omega, by omega, by convert h using 1 <;> omega⟩
    · rintro (⟨hp, hq, h⟩ | ⟨a, b, ⟨ha, hb, h⟩, rfl, rfl⟩)
      · exact ⟨by omega, by omega, .inr ⟨_, _, h, by omega, by omega⟩⟩
      · exact ⟨by omega, by omega, .inl (by convert h using 1 <;> omega)⟩

theorem star_realize {S : Type*} (g : S → AR τ) (w : List S) :
    star (realize m g w) = realize m (fun s ↦ star (g s)) w.reverse := by
  suffices star (w.map fun s ↦ (toMerge (g s) : WithMerge m τ)).prod =
      (w.reverse.map fun s ↦ toMerge (star (g s))).prod from congrArg ofMerge this
  induction w with
  | nil => simp
  | cons s w ih => simp [star_mul, ih]; rfl

end Autosegmental.AR.WithMerge
