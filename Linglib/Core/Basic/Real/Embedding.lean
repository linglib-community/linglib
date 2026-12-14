/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Basic.Real.Embedding

/-!
# Uniqueness of the embedding of an archimedean group into the reals

For an archimedean group `M` with a positive element `1`, `Archimedean.embedReal M : M →+o ℝ` is
injective and sends `1` to `1`. Every ordered additive homomorphism `f : M →+o ℝ` is a nonnegative
multiple of it, `f x = f 1 * embedReal M x`, since `f x` lies between `q * f 1` and `p * f 1` for
all rationals `q < embedReal M x < p`. Two injective ordered additive homomorphisms of an ordered
group into the reals therefore differ by a positive factor.

`[UPSTREAM]` candidate for `Mathlib/Basic/Real/Embedding.lean`.

## Main results

* `Archimedean.apply_eq_mul_embedReal`: every ordered additive homomorphism of an archimedean group
  into the reals is a multiple of `embedReal`.
* `OrderAddMonoidHom.exists_pos_forall_eq_mul`: two injective ordered additive homomorphisms of an
  ordered group into the reals differ by a positive factor.

## References

* [krantz-1971]
-/

@[expose] public section

open Function

namespace Archimedean

variable {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] [One M]
  [ZeroLEOneClass M] [NeZero (1 : M)] [Archimedean M]

/-- Every ordered additive homomorphism of an archimedean group into the reals is a multiple of
`embedReal`. -/
theorem apply_eq_mul_embedReal (f : M →+o ℝ) (x : M) : f x = f 1 * embedReal M x := by
  have hf1 : 0 ≤ f 1 := map_nonneg f zero_le_one
  have hden (q : ℚ) : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have mem (q : ℚ) (hq : q ∈ ratLt x) : q * f 1 ≤ f x := by
    have := OrderHomClass.mono f hq.le
    simp only [map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul] at this
    rwa [Rat.cast_def, div_mul_eq_mul_div, div_le_iff₀ (hden q), mul_comm (f x)]
  have not_mem (q : ℚ) (hq : q ∉ ratLt x) : f x ≤ q * f 1 := by
    have := OrderHomClass.mono f (not_lt.1 hq)
    simp only [map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul] at this
    rwa [Rat.cast_def, div_mul_eq_mul_div, le_div_iff₀ (hden q), mul_comm (f x)]
  have lo (q : ℚ) (hq : (q : ℝ) < embedReal M x) : q * f 1 ≤ f x := by
    obtain ⟨_, ⟨r, hr, rfl⟩, hqr⟩ := exists_lt_of_lt_csSup (ratLt'_nonempty x) hq
    exact (mul_le_mul_of_nonneg_right hqr.le hf1).trans (mem r hr)
  have hi (q : ℚ) (hq : embedReal M x < q) : f x ≤ q * f 1 :=
    not_mem q fun h ↦ hq.not_ge (le_csSup (ratLt'_bddAbove x) ⟨q, h, rfl⟩)
  rcases hf1.eq_or_lt with h0 | hpos
  · obtain ⟨q, hq⟩ := exists_rat_lt (embedReal M x)
    obtain ⟨p, hp⟩ := exists_rat_gt (embedReal M x)
    have h₁ := lo q hq
    have h₂ := hi p hp
    rw [← h0, mul_zero] at h₁ h₂
    rw [← h0, zero_mul]
    exact le_antisymm h₂ h₁
  · rw [mul_comm, ← div_eq_iff hpos.ne']
    exact le_antisymm (le_of_forall_lt_rat_imp_le fun q hq ↦ (div_le_iff₀ hpos).2 (hi q hq))
      (le_of_forall_rat_lt_imp_le fun q hq ↦ (le_div_iff₀ hpos).2 (lo q hq))

end Archimedean

/-- Two injective ordered additive homomorphisms of an ordered group into the reals differ by a
positive factor. -/
-- [krantz-1971] Theorem 2.5, p. 53
theorem OrderAddMonoidHom.exists_pos_forall_eq_mul {M : Type*} [AddCommGroup M] [LinearOrder M]
    (f g : M →+o ℝ) (hf : Injective f) (hg : Injective g) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, g x = c * f x := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact ⟨1, one_pos, fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero, mul_zero]⟩
  have hfs : StrictMono f := (OrderHomClass.mono f).strictMono_of_injective hf
  have hgs : StrictMono g := (OrderHomClass.mono g).strictMono_of_injective hg
  have : IsOrderedAddMonoid M := hfs.isOrderedAddMonoid f (map_add f)
  have : Archimedean M := .comap f.toAddMonoidHom hfs
  obtain ⟨a, ha⟩ := exists_zero_lt (α := M)
  let _ : One M := ⟨a⟩
  have : ZeroLEOneClass M := ⟨ha.le⟩
  have : NeZero (1 : M) := ⟨ha.ne'⟩
  have hfa : 0 < f 1 := (map_zero f).symm.trans_lt (hfs ha)
  refine ⟨g 1 / f 1, div_pos ((map_zero g).symm.trans_lt (hgs ha)) hfa, fun x ↦ ?_⟩
  rw [Archimedean.apply_eq_mul_embedReal g, Archimedean.apply_eq_mul_embedReal f x]
  field_simp
