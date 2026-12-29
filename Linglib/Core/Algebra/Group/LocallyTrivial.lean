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

For a semigroup `S`, `Semigroup.longProducts S k` is the set of products of at least `k` elements,
the `k`-th power of `S`. The semigroup is *`k`-definite* when every such product `x` satisfies
`s * x = x` for all `s`, *reverse `k`-definite* when these products satisfy `x * s = x`, and
*locally `k`-trivial* when they satisfy `x * s * x = x`. Each class grows with `k` and is closed
under subsemigroups, quotients, and products, and passing to the opposite semigroup exchanges the
first two.

A finite semigroup is `k`-definite for some `k` exactly when `s * e = e` for every idempotent `e`,
and likewise for the other two classes with `e * s = e` and `e * s * e = e`. Finite semigroups
with these properties are called *definite* or *righty trivial*, *reverse definite* or *lefty
trivial*, and *locally trivial*.

## Main definitions

* `Semigroup.longProducts`: the products of at least `k` elements.
* `Semigroup.IsDefinite`: `s * x = x` for every product `x` of at least `k` elements.
* `Semigroup.IsReverseDefinite`: `x * s = x` for every product `x` of at least `k` elements.
* `Semigroup.IsLocallyTrivial`: `x * s * x = x` for every product `x` of at least `k` elements.

## Main results

* `Semigroup.longProducts_eq_image`: the products of at least `k` elements are the images of the
  words of length at least `k` under any surjective homomorphism out of a free semigroup.
* `Semigroup.image_longProducts`: a surjective homomorphism maps the long products onto the long
  products.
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

/-! ### Long products -/

/-- The products of at least `k` elements of a semigroup. -/
def longProducts (S : Type*) [Semigroup S] (k : ℕ) : Set S :=
  lift id '' {w : FreeSemigroup S | k ≤ w.length}

theorem longProducts_antitone : Antitone (longProducts S) :=
  fun _ _ hkl ↦ Set.image_mono fun _ hw ↦ hkl.trans hw

/-- The image of a word of length at least `k` under a homomorphism out of a free semigroup is a
product of at least `k` elements. -/
theorem map_mem_longProducts (f : FreeSemigroup α →ₙ* S) {w : FreeSemigroup α}
    (hw : k ≤ w.length) : f w ∈ longProducts S k :=
  ⟨map (f ∘ of) w, (length_map _ w).ge.trans' hw, lift_id_map f w⟩

/-- The products of at least `k` elements are the images of the words of length at least `k`
under any surjective homomorphism out of a free semigroup. -/
theorem longProducts_eq_image {f : FreeSemigroup α →ₙ* S} (hf : Surjective f) :
    longProducts S k = f '' {w | k ≤ w.length} := by
  refine Set.Subset.antisymm ?_ (Set.image_subset_iff.2 fun _ hw ↦ map_mem_longProducts f hw)
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨v, hv, hfv⟩ := exists_le_length_map_eq_lift hf w
  exact ⟨v, hw.trans hv, hfv⟩

theorem forall_mem_longProducts_iff {f : FreeSemigroup α →ₙ* S} (hf : Surjective f)
    {P : S → Prop} : (∀ x ∈ longProducts S k, P x) ↔ ∀ w, k ≤ w.length → P (f w) := by
  rw [longProducts_eq_image hf, Set.forall_mem_image]; rfl

theorem mapsTo_longProducts (f : S →ₙ* T) :
    Set.MapsTo f (longProducts S k) (longProducts T k) := by
  rintro _ ⟨w, hw, rfl⟩
  exact map_mem_longProducts (f.comp (lift id)) hw

/-- A surjective homomorphism maps the products of at least `k` elements onto the products of at
least `k` elements. -/
theorem image_longProducts {f : S →ₙ* T} (hf : Surjective f) :
    f '' longProducts S k = longProducts T k := by
  rw [longProducts_eq_image (f := f.comp (lift id)) fun t ↦ let ⟨s, hs⟩ := hf t; ⟨of s, hs⟩,
    longProducts, Set.image_image]
  rfl

theorem mem_longProducts_mulOpposite {x : Sᵐᵒᵖ} :
    x ∈ longProducts Sᵐᵒᵖ k ↔ x.unop ∈ longProducts S k := by
  refine ⟨?_, fun ⟨w, hw, hx⟩ ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, -, hwv⟩ := exists_length_eq_lift_op (S := S) w
    rw [show lift id w = .op (lift MulOpposite.unop v) from hwv MulOpposite.unop]
    exact map_mem_longProducts (lift MulOpposite.unop) (hw.trans hv.ge)
  · obtain ⟨v, hv, hvw, -⟩ := exists_length_eq_lift_op (S := S) w
    rw [← MulOpposite.op_unop x, ← hx, ← hvw id]
    exact map_mem_longProducts (lift (MulOpposite.op ∘ id)) (hw.trans hv.ge)

theorem _root_.IsIdempotentElem.mem_longProducts {e : S} (he : IsIdempotentElem e) (k : ℕ) :
    e ∈ longProducts S k :=
  have ⟨v, hv, hfv⟩ := exists_le_length_map_eq (lift id) (u := of e) he k
  ⟨v, hv, hfv⟩

/-! ### The three classes -/

/-- A semigroup is *`k`-definite* when every product `x` of at least `k` elements is a right zero,
`s * x = x`. -/
def IsDefinite (S : Type*) [Semigroup S] (k : ℕ) : Prop :=
  ∀ x ∈ longProducts S k, ∀ s : S, s * x = x

/-- A semigroup is *reverse `k`-definite* when every product `x` of at least `k` elements is a
left zero, `x * s = x`. -/
def IsReverseDefinite (S : Type*) [Semigroup S] (k : ℕ) : Prop :=
  ∀ x ∈ longProducts S k, ∀ s : S, x * s = x

/-- A semigroup is *locally `k`-trivial* when every product `x` of at least `k` elements absorbs
anything placed between two copies of it, `x * s * x = x`. -/
def IsLocallyTrivial (S : Type*) [Semigroup S] (k : ℕ) : Prop :=
  ∀ x ∈ longProducts S k, ∀ s : S, x * s * x = x

theorem IsDefinite.mono (h : IsDefinite S k) (hkl : k ≤ l) : IsDefinite S l :=
  fun x hx ↦ h x (longProducts_antitone hkl hx)

theorem IsReverseDefinite.mono (h : IsReverseDefinite S k) (hkl : k ≤ l) :
    IsReverseDefinite S l :=
  fun x hx ↦ h x (longProducts_antitone hkl hx)

theorem IsLocallyTrivial.mono (h : IsLocallyTrivial S k) (hkl : k ≤ l) : IsLocallyTrivial S l :=
  fun x hx ↦ h x (longProducts_antitone hkl hx)

/-- In a locally `k`-trivial semigroup, anything placed between two products of at least `k`
elements may be dropped. -/
theorem IsLocallyTrivial.mul_mul_eq_mul (h : IsLocallyTrivial S k) {x y : S}
    (hx : x ∈ longProducts S k) (hy : y ∈ longProducts S k) (s : S) : x * s * y = x * y :=
  calc x * s * y = x * s * (y * x * y) := by rw [h y hy x]
    _ = x * (s * y) * x * y := by simp only [mul_assoc]
    _ = x * y := by rw [h x hx]

/-- A semigroup is reverse `k`-definite exactly when its opposite is `k`-definite. -/
theorem isDefinite_mulOpposite : IsDefinite Sᵐᵒᵖ k ↔ IsReverseDefinite S k :=
  ⟨fun h x hx s ↦ congrArg MulOpposite.unop
      (h (.op x) (mem_longProducts_mulOpposite.2 hx) (.op s)),
    fun h x hx s ↦ MulOpposite.unop_injective
      (h x.unop (mem_longProducts_mulOpposite.1 hx) s.unop)⟩

/-! ### Closure properties -/

section Closure

variable {f : S →ₙ* T}

theorem IsDefinite.of_injective (hf : Injective f) (h : IsDefinite T k) : IsDefinite S k :=
  fun _ hx s ↦ hf <| (map_mul f _ _).trans (h _ (mapsTo_longProducts f hx) (f s))

theorem IsReverseDefinite.of_injective (hf : Injective f) (h : IsReverseDefinite T k) :
    IsReverseDefinite S k :=
  fun _ hx s ↦ hf <| (map_mul f _ _).trans (h _ (mapsTo_longProducts f hx) (f s))

theorem IsLocallyTrivial.of_injective (hf : Injective f) (h : IsLocallyTrivial T k) :
    IsLocallyTrivial S k :=
  fun _ hx s ↦ hf <| by
    rw [map_mul, map_mul]; exact h _ (mapsTo_longProducts f hx) (f s)

theorem IsDefinite.of_surjective (hf : Surjective f) (h : IsDefinite S k) : IsDefinite T k := by
  rw [IsDefinite, ← image_longProducts hf]
  rintro _ ⟨x, hx, rfl⟩ t
  obtain ⟨s, rfl⟩ := hf t
  rw [← map_mul, h x hx s]

theorem IsReverseDefinite.of_surjective (hf : Surjective f) (h : IsReverseDefinite S k) :
    IsReverseDefinite T k := by
  rw [IsReverseDefinite, ← image_longProducts hf]
  rintro _ ⟨x, hx, rfl⟩ t
  obtain ⟨s, rfl⟩ := hf t
  rw [← map_mul, h x hx s]

theorem IsLocallyTrivial.of_surjective (hf : Surjective f) (h : IsLocallyTrivial S k) :
    IsLocallyTrivial T k := by
  rw [IsLocallyTrivial, ← image_longProducts hf]
  rintro _ ⟨x, hx, rfl⟩ t
  obtain ⟨s, rfl⟩ := hf t
  rw [← map_mul, ← map_mul, h x hx s]

theorem IsDefinite.prod (hS : IsDefinite S k) (hT : IsDefinite T k) : IsDefinite (S × T) k :=
  fun _ hx s ↦ Prod.ext (hS _ (mapsTo_longProducts (MulHom.fst S T) hx) s.1)
    (hT _ (mapsTo_longProducts (MulHom.snd S T) hx) s.2)

theorem IsReverseDefinite.prod (hS : IsReverseDefinite S k) (hT : IsReverseDefinite T k) :
    IsReverseDefinite (S × T) k :=
  fun _ hx s ↦ Prod.ext (hS _ (mapsTo_longProducts (MulHom.fst S T) hx) s.1)
    (hT _ (mapsTo_longProducts (MulHom.snd S T) hx) s.2)

theorem IsLocallyTrivial.prod (hS : IsLocallyTrivial S k) (hT : IsLocallyTrivial T k) :
    IsLocallyTrivial (S × T) k :=
  fun _ hx s ↦ Prod.ext (hS _ (mapsTo_longProducts (MulHom.fst S T) hx) s.1)
    (hT _ (mapsTo_longProducts (MulHom.snd S T) hx) s.2)

end Closure

/-! ### Idempotents

In a finite semigroup the equations hold from some length on exactly when they hold at the
idempotents. An idempotent is a product of arbitrarily many elements, and a product of at least
`|S|` elements has an idempotent factor, by
`FreeSemigroup.exists_isIdempotentElem_map_eq_mul_mul`. -/

section Idempotent

variable [Finite S]

private theorem exists_eq_mul_mul_of_mem_longProducts {x : S}
    (hx : x ∈ longProducts S (Nat.card S)) : ∃ a e b, IsIdempotentElem e ∧ x = a * e * b := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact exists_isIdempotentElem_map_eq_mul_mul (lift id) hw

/-- A finite semigroup is `k`-definite for some `k` exactly when its idempotents are right zeros
([pin-mfa], Proposition XI.4.16). -/
theorem exists_isDefinite_iff :
    (∃ k, IsDefinite S k) ↔ ∀ e : S, IsIdempotentElem e → ∀ s, s * e = e := by
  refine ⟨fun ⟨k, h⟩ e he ↦ h e (he.mem_longProducts k), fun h ↦ ⟨Nat.card S, fun x hx s ↦ ?_⟩⟩
  obtain ⟨a, e, b, he, rfl⟩ := exists_eq_mul_mul_of_mem_longProducts hx
  rw [h e he a, ← mul_assoc, h e he s]

/-- A finite semigroup is reverse `k`-definite for some `k` exactly when its idempotents are left
zeros ([pin-mfa], Proposition XI.4.15). -/
theorem exists_isReverseDefinite_iff :
    (∃ k, IsReverseDefinite S k) ↔ ∀ e : S, IsIdempotentElem e → ∀ s, e * s = e := by
  refine ⟨fun ⟨k, h⟩ e he ↦ h e (he.mem_longProducts k), fun h ↦ ⟨Nat.card S, fun x hx s ↦ ?_⟩⟩
  obtain ⟨a, e, b, he, rfl⟩ := exists_eq_mul_mul_of_mem_longProducts hx
  rw [mul_assoc a, mul_assoc a, mul_assoc e, h e he, h e he]

/-- A finite semigroup is locally `k`-trivial for some `k` exactly when `e * s * e = e` for its
idempotents `e` ([pin-mfa], Proposition XI.4.17). -/
theorem exists_isLocallyTrivial_iff :
    (∃ k, IsLocallyTrivial S k) ↔ ∀ e : S, IsIdempotentElem e → ∀ s, e * s * e = e := by
  refine ⟨fun ⟨k, h⟩ e he ↦ h e (he.mem_longProducts k), fun h ↦ ⟨Nat.card S, fun x hx s ↦ ?_⟩⟩
  obtain ⟨a, e, b, he, rfl⟩ := exists_eq_mul_mul_of_mem_longProducts hx
  rw [show a * e * b * s * (a * e * b) = a * (e * (b * s * a) * e) * b by
    simp only [mul_assoc], h e he]

end Idempotent

end Semigroup
