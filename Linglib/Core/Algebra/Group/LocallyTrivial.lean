/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.Algebra.Group.LocallyTrivial`.
-/
module

public import Linglib.Core.Algebra.Group.IdempotentPower
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Prod

/-!
# Definite and locally trivial semigroups

A semigroup `S` is *definite* when `s * e = e` for every idempotent `e` and every `s`, *reverse
definite* when `e * s = e`, and *locally trivial* when `e * s * e = e`. Definite and reverse
definite semigroups are also called *righty trivial* and *lefty trivial*, and passing to the
opposite semigroup exchanges them. Each class is closed under subsemigroups, products and
quotients of finite semigroups.

The idempotents of a finite semigroup may be replaced by its long products: a finite semigroup is
definite exactly when `s * x = x` for every product `x` of at least `|S|` elements, and locally
trivial exactly when `x * s * x = x` for these `x`. In this form the classes recognize the
definite and the generalized definite languages.

## Main definitions

* `Semigroup.IsDefinite`: `s * e = e` for every idempotent `e`.
* `Semigroup.IsReverseDefinite`: `e * s = e` for every idempotent `e`.
* `Semigroup.IsLocallyTrivial`: `e * s * e = e` for every idempotent `e`.

## Main results

* `Semigroup.IsDefinite.mul_map_eq`, `Semigroup.IsLocallyTrivial.map_mul_map_eq`: in a finite
  semigroup of the class, a product of at least `|S|` elements satisfies the equation of the
  class.
* `Semigroup.IsDefinite.of_mul_map_eq`, `Semigroup.IsLocallyTrivial.of_map_mul_map_eq`: a
  semigroup whose products beyond some length satisfy the equation belongs to the class.

## References

* [eilenberg-1976]
* [pin-mfa]
-/

@[expose] public section

namespace Semigroup

variable {S T : Type*} [Semigroup S] [Semigroup T]

/-- A semigroup is *definite* when every idempotent is a right zero, `s * e = e`. -/
def IsDefinite (S : Type*) [Semigroup S] : Prop :=
  ∀ e : S, IsIdempotentElem e → ∀ s : S, s * e = e

/-- A semigroup is *reverse definite* when every idempotent is a left zero, `e * s = e`. -/
def IsReverseDefinite (S : Type*) [Semigroup S] : Prop :=
  ∀ e : S, IsIdempotentElem e → ∀ s : S, e * s = e

/-- A semigroup is *locally trivial* when every idempotent `e` absorbs anything placed between two
copies of it, `e * s * e = e`. -/
def IsLocallyTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ e : S, IsIdempotentElem e → ∀ s : S, e * s * e = e

/-- A semigroup is reverse definite exactly when its opposite is definite. -/
theorem isDefinite_mulOpposite : IsDefinite Sᵐᵒᵖ ↔ IsReverseDefinite S :=
  ⟨fun h e he s ↦ congrArg MulOpposite.unop (h (.op e) (congrArg MulOpposite.op he) (.op s)),
    fun h e he s ↦ MulOpposite.unop_injective (h e.unop (congrArg MulOpposite.unop he) s.unop)⟩

/-! ### Closure properties -/

theorem IsDefinite.of_injective {f : S →ₙ* T} (hf : Function.Injective f) (h : IsDefinite T) :
    IsDefinite S := fun e he s ↦ hf <| by rw [map_mul, h (f e) (he.map f) (f s)]

theorem IsReverseDefinite.of_injective {f : S →ₙ* T} (hf : Function.Injective f)
    (h : IsReverseDefinite T) : IsReverseDefinite S := fun e he s ↦ hf <| by
  rw [map_mul, h (f e) (he.map f) (f s)]

theorem IsLocallyTrivial.of_injective {f : S →ₙ* T} (hf : Function.Injective f)
    (h : IsLocallyTrivial T) : IsLocallyTrivial S := fun e he s ↦ hf <| by
  rw [map_mul, map_mul, h (f e) (he.map f) (f s)]

theorem IsDefinite.prod (hS : IsDefinite S) (hT : IsDefinite T) : IsDefinite (S × T) := by
  rintro ⟨e₁, e₂⟩ he ⟨s₁, s₂⟩
  exact Prod.ext (hS e₁ (congrArg Prod.fst he) s₁) (hT e₂ (congrArg Prod.snd he) s₂)

theorem IsReverseDefinite.prod (hS : IsReverseDefinite S) (hT : IsReverseDefinite T) :
    IsReverseDefinite (S × T) := by
  rintro ⟨e₁, e₂⟩ he ⟨s₁, s₂⟩
  exact Prod.ext (hS e₁ (congrArg Prod.fst he) s₁) (hT e₂ (congrArg Prod.snd he) s₂)

theorem IsLocallyTrivial.prod (hS : IsLocallyTrivial S) (hT : IsLocallyTrivial T) :
    IsLocallyTrivial (S × T) := by
  rintro ⟨e₁, e₂⟩ he ⟨s₁, s₂⟩
  exact Prod.ext (hS e₁ (congrArg Prod.fst he) s₁) (hT e₂ (congrArg Prod.snd he) s₂)

section Surjective

variable [Finite S]

theorem IsDefinite.of_surjective {f : S →ₙ* T} (hf : Function.Surjective f) (h : IsDefinite S) :
    IsDefinite T := by
  intro e' he' t
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_map_eq hf he'
  obtain ⟨s, rfl⟩ := hf t
  rw [← map_mul, h e he s]

theorem IsReverseDefinite.of_surjective {f : S →ₙ* T} (hf : Function.Surjective f)
    (h : IsReverseDefinite S) : IsReverseDefinite T := by
  intro e' he' t
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_map_eq hf he'
  obtain ⟨s, rfl⟩ := hf t
  rw [← map_mul, h e he s]

theorem IsLocallyTrivial.of_surjective {f : S →ₙ* T} (hf : Function.Surjective f)
    (h : IsLocallyTrivial S) : IsLocallyTrivial T := by
  intro e' he' t
  obtain ⟨e, he, rfl⟩ := exists_isIdempotentElem_map_eq hf he'
  obtain ⟨s, rfl⟩ := hf t
  rw [← map_mul, ← map_mul, h e he s]

end Surjective

/-! ### Long products

A product is the image of a word under a homomorphism `f` out of a free semigroup. A semigroup in
which all products beyond some length satisfy the equation of a class belongs to the class, once
`f` is surjective, because an idempotent is the image of arbitrarily long words. In a finite
semigroup of the class the equation holds from length `|S|` on, by
`FreeSemigroup.exists_isIdempotentElem_map_eq_mul_mul`. -/

section LongProducts

variable {α : Type*} {f : FreeSemigroup α →ₙ* S} {w : FreeSemigroup α} {k : ℕ}

/-- A semigroup is definite when, for some bound, every product `x` of at least that many elements
satisfies `s * x = x`. -/
theorem IsDefinite.of_mul_map_eq (hf : Function.Surjective f)
    (h : ∀ w, k ≤ w.length → ∀ s, s * f w = f w) : IsDefinite S := by
  intro e he s
  obtain ⟨u, rfl⟩ := hf e
  obtain ⟨v, hv, hfv⟩ := FreeSemigroup.exists_le_length_map_eq f he k
  rw [← hfv, h v hv]

/-- A semigroup is locally trivial when, for some bound, every product `x` of at least that many
elements satisfies `x * s * x = x`. -/
theorem IsLocallyTrivial.of_map_mul_map_eq (hf : Function.Surjective f)
    (h : ∀ w, k ≤ w.length → ∀ s, f w * s * f w = f w) : IsLocallyTrivial S := by
  intro e he s
  obtain ⟨u, rfl⟩ := hf e
  obtain ⟨v, hv, hfv⟩ := FreeSemigroup.exists_le_length_map_eq f he k
  rw [← hfv, h v hv]

variable [Finite S] (f)

/-- In a finite definite semigroup, a product `x` of at least `|S|` elements satisfies
`s * x = x` ([pin-mfa], Proposition XI.4.16). -/
theorem IsDefinite.mul_map_eq (h : IsDefinite S) (hw : Nat.card S ≤ w.length) (s : S) :
    s * f w = f w := by
  obtain ⟨x, e, y, he, hw⟩ := FreeSemigroup.exists_isIdempotentElem_map_eq_mul_mul f hw
  rw [hw, h e he x, ← mul_assoc, h e he s]

/-- In a finite locally trivial semigroup, a product `x` of at least `|S|` elements satisfies
`x * s * x = x` ([pin-mfa], Proposition XI.4.17). -/
theorem IsLocallyTrivial.map_mul_map_eq (h : IsLocallyTrivial S) (hw : Nat.card S ≤ w.length)
    (s : S) : f w * s * f w = f w := by
  obtain ⟨x, e, y, he, hw⟩ := FreeSemigroup.exists_isIdempotentElem_map_eq_mul_mul f hw
  rw [hw, show x * e * y * s * (x * e * y) = x * (e * (y * s * x) * e) * y by
    simp only [mul_assoc], h e he]

end LongProducts

end Semigroup
