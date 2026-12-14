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

A semigroup `S` is *`k`-definite* when every product `x` of at least `k` elements satisfies
`s * x = x` for all `s`, *reverse `k`-definite* when these products satisfy `x * s = x`, and
*locally `k`-trivial* when they satisfy `x * s * x = x`. Each class grows with `k` and is closed
under subsemigroups, quotients and products, and passing to the opposite semigroup exchanges the
first two. The products of at least `k` elements are the values `FreeSemigroup.lift id w` on the
words `w` of length at least `k`, and equally the values `f w` for any surjective homomorphism
`f` out of a free semigroup.

A finite semigroup is `k`-definite for some `k` exactly when `s * e = e` for every idempotent `e`,
and likewise for the other two classes with `e * s = e` and `e * s * e = e`. Finite semigroups
with these properties are called *definite* or *righty trivial*, *reverse definite* or *lefty
trivial*, and *locally trivial*.

## Main definitions

* `Semigroup.IsDefinite`: `s * x = x` for every product `x` of at least `k` elements.
* `Semigroup.IsReverseDefinite`: `x * s = x` for every product `x` of at least `k` elements.
* `Semigroup.IsLocallyTrivial`: `x * s * x = x` for every product `x` of at least `k` elements.

## Main results

* `Semigroup.isDefinite_iff_forall_mul_map_eq`,
  `Semigroup.isReverseDefinite_iff_forall_map_mul_eq`,
  `Semigroup.isLocallyTrivial_iff_forall_map_mul_map_eq`: the equation may be checked on the
  images of long words under one surjective homomorphism out of a free semigroup.
* `Semigroup.isDefinite_mulOpposite`: a semigroup is reverse `k`-definite exactly when its
  opposite is `k`-definite.
* `Semigroup.exists_isDefinite_iff`, `Semigroup.exists_isReverseDefinite_iff`,
  `Semigroup.exists_isLocallyTrivial_iff`: for a finite semigroup, the equation holds from some
  length on exactly when it holds at the idempotents.

## References

* [eilenberg-1976]
* [pin-mfa]
-/

@[expose] public section

open Function

namespace FreeSemigroup

variable {α S : Type*} [Semigroup S]

/-- A homomorphism out of a free semigroup multiplies out the images of the letters. -/
private theorem lift_id_map (f : FreeSemigroup α →ₙ* S) (w : FreeSemigroup α) :
    lift id (map (f ∘ of) w) = f w :=
  DFunLike.congr_fun (hom_ext (f := (lift id).comp (map (f ∘ of))) (g := f) rfl) w

/-- Under a surjective homomorphism out of a free semigroup, a product of `n` elements is the
image of a word of length at least `n`. -/
private theorem exists_le_length_map_eq_lift {f : FreeSemigroup α →ₙ* S} (hf : Surjective f)
    (w : FreeSemigroup S) : ∃ v, w.length ≤ v.length ∧ f v = lift id w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x =>
    obtain ⟨v, hv⟩ := hf x
    exact ⟨v, v.tail.length.succ_pos, hv⟩
  | ih2 x w _ ih =>
    obtain ⟨u, hu⟩ := hf x
    obtain ⟨v, hv, hfv⟩ := ih
    refine ⟨u * v, ?_, by rw [map_mul, hu, hfv, lift_of_mul]; rfl⟩
    rw [length_mul, length_mul, length_of]
    exact Nat.add_le_add u.tail.length.succ_pos hv

/-- Every word has a reversal: a word of the same length whose products are those of the original
in the opposite semigroup. -/
private theorem exists_length_eq_lift_op (w : FreeSemigroup α) :
    ∃ v : FreeSemigroup α, v.length = w.length ∧
      (∀ f : α → S, lift (MulOpposite.op ∘ f) v = .op (lift f w)) ∧
      ∀ f : α → S, lift (MulOpposite.op ∘ f) w = .op (lift f v) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => exact ⟨of x, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | ih2 x w _ ih =>
    obtain ⟨v, hv, h₁, h₂⟩ := ih
    refine ⟨v * of x, by rw [length_mul, length_mul, hv, add_comm], fun f ↦ ?_, fun f ↦ ?_⟩
    · rw [map_mul, h₁, map_mul, MulOpposite.op_mul]; rfl
    · rw [map_mul, h₂, map_mul, MulOpposite.op_mul]; rfl

end FreeSemigroup

namespace Semigroup

open FreeSemigroup

variable {α S T : Type*} [Semigroup S] [Semigroup T] {k l : ℕ}

/-- A semigroup is *`k`-definite* when every product `x` of at least `k` elements is a right zero,
`s * x = x`. -/
def IsDefinite (S : Type*) [Semigroup S] (k : ℕ) : Prop :=
  ∀ w : FreeSemigroup S, k ≤ w.length → ∀ s : S, s * lift id w = lift id w

/-- A semigroup is *reverse `k`-definite* when every product `x` of at least `k` elements is a
left zero, `x * s = x`. -/
def IsReverseDefinite (S : Type*) [Semigroup S] (k : ℕ) : Prop :=
  ∀ w : FreeSemigroup S, k ≤ w.length → ∀ s : S, lift id w * s = lift id w

/-- A semigroup is *locally `k`-trivial* when every product `x` of at least `k` elements absorbs
anything placed between two copies of it, `x * s * x = x`. -/
def IsLocallyTrivial (S : Type*) [Semigroup S] (k : ℕ) : Prop :=
  ∀ w : FreeSemigroup S, k ≤ w.length → ∀ s : S, lift id w * s * lift id w = lift id w

theorem IsDefinite.mono (h : IsDefinite S k) (hkl : k ≤ l) : IsDefinite S l :=
  fun w hw ↦ h w (hkl.trans hw)

theorem IsReverseDefinite.mono (h : IsReverseDefinite S k) (hkl : k ≤ l) :
    IsReverseDefinite S l :=
  fun w hw ↦ h w (hkl.trans hw)

theorem IsLocallyTrivial.mono (h : IsLocallyTrivial S k) (hkl : k ≤ l) : IsLocallyTrivial S l :=
  fun w hw ↦ h w (hkl.trans hw)

/-! ### Products as images of words -/

section Map

variable {f : FreeSemigroup α →ₙ* S} {w : FreeSemigroup α}

theorem IsDefinite.mul_map_eq (h : IsDefinite S k) (f : FreeSemigroup α →ₙ* S)
    (hw : k ≤ w.length) (s : S) : s * f w = f w := by
  rw [← lift_id_map]; exact h _ (by rwa [length_map]) s

theorem IsReverseDefinite.map_mul_eq (h : IsReverseDefinite S k) (f : FreeSemigroup α →ₙ* S)
    (hw : k ≤ w.length) (s : S) : f w * s = f w := by
  rw [← lift_id_map]; exact h _ (by rwa [length_map]) s

theorem IsLocallyTrivial.map_mul_map_eq (h : IsLocallyTrivial S k) (f : FreeSemigroup α →ₙ* S)
    (hw : k ≤ w.length) (s : S) : f w * s * f w = f w := by
  rw [← lift_id_map]; exact h _ (by rwa [length_map]) s

/-- A semigroup is `k`-definite exactly when the images `x` of the words of length at least `k`
under a surjective homomorphism out of a free semigroup satisfy `s * x = x`. -/
theorem isDefinite_iff_forall_mul_map_eq (hf : Surjective f) :
    IsDefinite S k ↔ ∀ w, k ≤ w.length → ∀ s, s * f w = f w :=
  ⟨fun h _ hw s ↦ h.mul_map_eq f hw s, fun h w hw s ↦ by
    obtain ⟨v, hv, hfv⟩ := exists_le_length_map_eq_lift hf w
    rw [← hfv]; exact h v (hw.trans hv) s⟩

/-- A semigroup is reverse `k`-definite exactly when the images `x` of the words of length at
least `k` under a surjective homomorphism out of a free semigroup satisfy `x * s = x`. -/
theorem isReverseDefinite_iff_forall_map_mul_eq (hf : Surjective f) :
    IsReverseDefinite S k ↔ ∀ w, k ≤ w.length → ∀ s, f w * s = f w :=
  ⟨fun h _ hw s ↦ h.map_mul_eq f hw s, fun h w hw s ↦ by
    obtain ⟨v, hv, hfv⟩ := exists_le_length_map_eq_lift hf w
    rw [← hfv]; exact h v (hw.trans hv) s⟩

/-- A semigroup is locally `k`-trivial exactly when the images `x` of the words of length at
least `k` under a surjective homomorphism out of a free semigroup satisfy `x * s * x = x`. -/
theorem isLocallyTrivial_iff_forall_map_mul_map_eq (hf : Surjective f) :
    IsLocallyTrivial S k ↔ ∀ w, k ≤ w.length → ∀ s, f w * s * f w = f w :=
  ⟨fun h _ hw s ↦ h.map_mul_map_eq f hw s, fun h w hw s ↦ by
    obtain ⟨v, hv, hfv⟩ := exists_le_length_map_eq_lift hf w
    rw [← hfv]; exact h v (hw.trans hv) s⟩

end Map

/-- A semigroup is reverse `k`-definite exactly when its opposite is `k`-definite. -/
theorem isDefinite_mulOpposite : IsDefinite Sᵐᵒᵖ k ↔ IsReverseDefinite S k := by
  refine ⟨fun h w hw s ↦ ?_, fun h w hw s ↦ ?_⟩
  · obtain ⟨v, hv, hvw, -⟩ := exists_length_eq_lift_op (S := S) w
    have key := h.mul_map_eq (lift (MulOpposite.op ∘ id)) (hw.trans hv.ge) (.op s)
    rw [hvw] at key
    exact congrArg MulOpposite.unop key
  · obtain ⟨v, hv, -, hwv⟩ := exists_length_eq_lift_op (S := S) w
    rw [show lift id w = .op (lift MulOpposite.unop v) from hwv MulOpposite.unop]
    exact MulOpposite.unop_injective (h.map_mul_eq (lift MulOpposite.unop) (hw.trans hv.ge) s.unop)

/-! ### Closure properties -/

section Closure

variable {f : S →ₙ* T}

private theorem surjective_comp_lift (hf : Surjective f) : Surjective (f.comp (lift id)) :=
  fun t ↦ let ⟨s, hs⟩ := hf t; ⟨of s, hs⟩

theorem IsDefinite.of_injective (hf : Injective f) (h : IsDefinite T k) : IsDefinite S k :=
  fun _ hw s ↦ hf <| (map_mul f _ _).trans (h.mul_map_eq (f.comp (lift id)) hw (f s))

theorem IsReverseDefinite.of_injective (hf : Injective f) (h : IsReverseDefinite T k) :
    IsReverseDefinite S k :=
  fun _ hw s ↦ hf <| (map_mul f _ _).trans (h.map_mul_eq (f.comp (lift id)) hw (f s))

theorem IsLocallyTrivial.of_injective (hf : Injective f) (h : IsLocallyTrivial T k) :
    IsLocallyTrivial S k :=
  fun _ hw s ↦ hf <| by
    rw [map_mul, map_mul]; exact h.map_mul_map_eq (f.comp (lift id)) hw (f s)

theorem IsDefinite.of_surjective (hf : Surjective f) (h : IsDefinite S k) : IsDefinite T k :=
  (isDefinite_iff_forall_mul_map_eq (surjective_comp_lift hf)).2 fun w hw t ↦ by
    obtain ⟨s, rfl⟩ := hf t
    exact (map_mul f _ _).symm.trans (congrArg f (h w hw s))

theorem IsReverseDefinite.of_surjective (hf : Surjective f) (h : IsReverseDefinite S k) :
    IsReverseDefinite T k :=
  (isReverseDefinite_iff_forall_map_mul_eq (surjective_comp_lift hf)).2 fun w hw t ↦ by
    obtain ⟨s, rfl⟩ := hf t
    exact (map_mul f _ _).symm.trans (congrArg f (h w hw s))

theorem IsLocallyTrivial.of_surjective (hf : Surjective f) (h : IsLocallyTrivial S k) :
    IsLocallyTrivial T k :=
  (isLocallyTrivial_iff_forall_map_mul_map_eq (surjective_comp_lift hf)).2 fun w hw t ↦ by
    obtain ⟨s, rfl⟩ := hf t
    exact ((map_mul f _ _).trans (congrArg (· * _) (map_mul f _ _))).symm.trans
      (congrArg f (h w hw s))

theorem IsDefinite.prod (hS : IsDefinite S k) (hT : IsDefinite T k) : IsDefinite (S × T) k :=
  fun _ hw s ↦ Prod.ext (hS.mul_map_eq ((MulHom.fst S T).comp (lift id)) hw s.1)
    (hT.mul_map_eq ((MulHom.snd S T).comp (lift id)) hw s.2)

theorem IsReverseDefinite.prod (hS : IsReverseDefinite S k) (hT : IsReverseDefinite T k) :
    IsReverseDefinite (S × T) k :=
  fun _ hw s ↦ Prod.ext (hS.map_mul_eq ((MulHom.fst S T).comp (lift id)) hw s.1)
    (hT.map_mul_eq ((MulHom.snd S T).comp (lift id)) hw s.2)

theorem IsLocallyTrivial.prod (hS : IsLocallyTrivial S k) (hT : IsLocallyTrivial T k) :
    IsLocallyTrivial (S × T) k :=
  fun _ hw s ↦ Prod.ext (hS.map_mul_map_eq ((MulHom.fst S T).comp (lift id)) hw s.1)
    (hT.map_mul_map_eq ((MulHom.snd S T).comp (lift id)) hw s.2)

end Closure

/-! ### Idempotents

In a finite semigroup the equations hold from some length on exactly when they hold at the
idempotents. An idempotent is a product of arbitrarily many elements, and a product of at least
`|S|` elements has an idempotent factor, by
`FreeSemigroup.exists_isIdempotentElem_map_eq_mul_mul`. -/

section Idempotent

variable [Finite S]

/-- A finite semigroup is `k`-definite for some `k` exactly when its idempotents are right zeros
([pin-mfa], Proposition XI.4.16). -/
theorem exists_isDefinite_iff :
    (∃ k, IsDefinite S k) ↔ ∀ e : S, IsIdempotentElem e → ∀ s, s * e = e := by
  refine ⟨fun ⟨k, h⟩ e he s ↦ ?_, fun h ↦ ⟨Nat.card S, fun w hw s ↦ ?_⟩⟩
  · obtain ⟨v, hv, hfv⟩ := exists_le_length_map_eq (lift id) (u := of e) he k
    rw [← show lift id v = e from hfv]; exact h v hv s
  · obtain ⟨x, e, y, he, hxy⟩ := exists_isIdempotentElem_map_eq_mul_mul (lift id) hw
    rw [hxy, h e he x, ← mul_assoc, h e he s]

/-- A finite semigroup is reverse `k`-definite for some `k` exactly when its idempotents are left
zeros ([pin-mfa], Proposition XI.4.15). -/
theorem exists_isReverseDefinite_iff :
    (∃ k, IsReverseDefinite S k) ↔ ∀ e : S, IsIdempotentElem e → ∀ s, e * s = e := by
  refine ⟨fun ⟨k, h⟩ e he s ↦ ?_, fun h ↦ ⟨Nat.card S, fun w hw s ↦ ?_⟩⟩
  · obtain ⟨v, hv, hfv⟩ := exists_le_length_map_eq (lift id) (u := of e) he k
    rw [← show lift id v = e from hfv]; exact h v hv s
  · obtain ⟨x, e, y, he, hxy⟩ := exists_isIdempotentElem_map_eq_mul_mul (lift id) hw
    rw [hxy, mul_assoc x, mul_assoc x, mul_assoc e, h e he, h e he]

/-- A finite semigroup is locally `k`-trivial for some `k` exactly when `e * s * e = e` for its
idempotents `e` ([pin-mfa], Proposition XI.4.17). -/
theorem exists_isLocallyTrivial_iff :
    (∃ k, IsLocallyTrivial S k) ↔ ∀ e : S, IsIdempotentElem e → ∀ s, e * s * e = e := by
  refine ⟨fun ⟨k, h⟩ e he s ↦ ?_, fun h ↦ ⟨Nat.card S, fun w hw s ↦ ?_⟩⟩
  · obtain ⟨v, hv, hfv⟩ := exists_le_length_map_eq (lift id) (u := of e) he k
    rw [← show lift id v = e from hfv]; exact h v hv s
  · obtain ⟨x, e, y, he, hxy⟩ := exists_isIdempotentElem_map_eq_mul_mul (lift id) hw
    rw [hxy, show x * e * y * s * (x * e * y) = x * (e * (y * s * x) * e) * y by
      simp only [mul_assoc], h e he]

end Idempotent

end Semigroup
