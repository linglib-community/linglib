/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Bilattice.Product
public import Mathlib.Order.LatticeIntervals

/-!
# Representation of interlaced bilattices

By Avron's representation theorem an interlaced bilattice whose knowledge order has a least element
is a product of two lattices. Let `B` be a type with two lattice orders that are interlaced, and let
`⊥ₖ` be the least element of the knowledge order. Then `x ↦ (x ⊔ ⊥ₖ, x ⊓ ⊥ₖ)` is an isomorphism of
`B` with the product `Set.Ici ⊥ₖ ⊙ (Set.Iic ⊥ₖ)ᵒᵈ`, for the truth order and for the knowledge order,
and its inverse is `(a, b) ↦ a ⊔ₖ b`. If `B` has a negation, then `x ↦ (x ⊔ ⊥ₖ, xᶜ ⊔ ⊥ₖ)` is an
isomorphism of `B` with `Set.Ici ⊥ₖ ⊙ Set.Ici ⊥ₖ` that preserves negation.

## Main definitions

* `Bilattice.productIso`: `B ≃o Set.Ici ⊥ₖ ⊙ (Set.Iic ⊥ₖ)ᵒᵈ`.
* `Bilattice.negProductIso`: `B ≃o Set.Ici ⊥ₖ ⊙ Set.Ici ⊥ₖ`, for `B` with a negation.
* `Bilattice.Product.iciIso`, `Bilattice.Product.iicIso`: the factors of `L ⊙ R` are determined by
  the product.

## Main results

* `Bilattice.productIso_kLE_iff`, `Bilattice.negProductIso_kLE_iff`: the isomorphisms preserve the
  knowledge order.

## References

* [avron-1996]
-/

@[expose] public section

namespace Bilattice

open OrderDual

variable {B : Type*}

/-! ### The representation -/

section Lattice

variable [Lattice B] [Lattice (Know B)] [OrderBot (Know B)] [IsInterlaced B] {a b x y : B}

theorem sup_ofKnow_bot_kSup_inf_ofKnow_bot (x : B) :
    (x ⊔ ofKnow ⊥) ⊔ₖ (x ⊓ ofKnow ⊥) = x := by
  refine kLE_antisymm (sup_le (sup_ofKnow_bot_kLE x) (inf_ofKnow_bot_kLE x)) ?_
  rw [kSup, sup_comm]
  exact ((mem_uIcc_iff_of_kLE (B := Know B) (a := toKnow (x ⊓ ofKnow ⊥)) (x := toKnow x)
    (b := toKnow (x ⊔ ofKnow ⊥)) (inf_le_left.trans le_sup_left)).2 ⟨inf_le_left, le_sup_left⟩).2

theorem kSup_sup_ofKnow_bot_of_le (ha : ofKnow ⊥ ≤ a) (hb : b ≤ ofKnow ⊥) :
    (a ⊔ₖ b) ⊔ ofKnow ⊥ = a := by
  rw [kSup_sup_ofKnow_bot, sup_eq_left.2 ha, sup_eq_right.2 hb, sup_eq_left.2 ha]

theorem kSup_inf_ofKnow_bot_of_le (ha : ofKnow ⊥ ≤ a) (hb : b ≤ ofKnow ⊥) :
    (a ⊔ₖ b) ⊓ ofKnow ⊥ = b := by
  rw [kSup_inf_ofKnow_bot, inf_eq_right.2 ha, inf_eq_left.2 hb, inf_eq_right.2 hb]

/-- `x ↦ (x ⊔ ⊥ₖ, x ⊓ ⊥ₖ)` as an isomorphism of an interlaced bilattice with a product
([avron-1996] Thm 4.3). -/
def productIso : B ≃o Set.Ici (ofKnow ⊥ : B) ⊙ (Set.Iic (ofKnow ⊥ : B))ᵒᵈ :=
  Equiv.toOrderIso
    { toFun x := Product.mk ⟨x ⊔ ofKnow ⊥, le_sup_right⟩ (toDual ⟨x ⊓ ofKnow ⊥, inf_le_right⟩)
      invFun p := p.pro.1 ⊔ₖ (ofDual p.con).1
      left_inv := sup_ofKnow_bot_kSup_inf_ofKnow_bot
      right_inv p := Product.ext (Subtype.ext (kSup_sup_ofKnow_bot_of_le p.pro.2 (ofDual p.con).2))
        (congrArg toDual (Subtype.ext (kSup_inf_ofKnow_bot_of_le p.pro.2 (ofDual p.con).2))) }
    (fun _ _ h ↦ ⟨sup_le_sup_right h _, inf_le_inf_right _ h⟩)
    fun _ _ h ↦ kSup_le_kSup h.1 h.2

theorem productIso_kLE_iff : productIso x ≤ₖ productIso y ↔ x ≤ₖ y :=
  kLE_iff_sup_le_sup_and_inf_le_inf.symm

/-! ### Negation -/

variable [InvolutiveCompl B] [Negation B]

/-- `x ↦ (x ⊔ ⊥ₖ, xᶜ ⊔ ⊥ₖ)` as an isomorphism of an interlaced bilattice with negation with a
product ([avron-1996] Prop 4.7). -/
def negProductIso : B ≃o Set.Ici (ofKnow ⊥ : B) ⊙ Set.Ici (ofKnow ⊥ : B) :=
  Equiv.toOrderIso
    { toFun x := Product.mk ⟨x ⊔ ofKnow ⊥, le_sup_right⟩ ⟨xᶜ ⊔ ofKnow ⊥, le_sup_right⟩
      invFun p := p.pro.1 ⊔ₖ p.con.1ᶜ
      left_inv x := by
        change (x ⊔ ofKnow ⊥) ⊔ₖ (xᶜ ⊔ ofKnow ⊥)ᶜ = x
        rw [InvolutiveCompl.compl_sup, InvolutiveCompl.compl_compl, compl_ofKnow_bot]
        exact sup_ofKnow_bot_kSup_inf_ofKnow_bot x
      right_inv p := Product.ext
        (Subtype.ext (kSup_sup_ofKnow_bot_of_le p.pro.2
          ((InvolutiveCompl.compl_le_compl p.con.2).trans_eq compl_ofKnow_bot)))
        (Subtype.ext <| by
          change (p.pro.1 ⊔ₖ p.con.1ᶜ)ᶜ ⊔ ofKnow ⊥ = p.con.1
          rw [compl_kSup, InvolutiveCompl.compl_compl]
          exact (congrArg (fun z ↦ ofKnow z ⊔ (ofKnow ⊥ : B)) (sup_comm _ _)).trans
            (kSup_sup_ofKnow_bot_of_le p.con.2
              ((InvolutiveCompl.compl_le_compl p.pro.2).trans_eq compl_ofKnow_bot))) }
    (fun _ _ h ↦ ⟨sup_le_sup_right h _, sup_le_sup_right (InvolutiveCompl.compl_le_compl h) _⟩)
    fun _ _ h ↦ kSup_le_kSup h.1 (InvolutiveCompl.compl_le_compl h.2)

theorem negProductIso_apply (x : B) : negProductIso x =
    Product.mk ⟨x ⊔ ofKnow ⊥, le_sup_right⟩ ⟨xᶜ ⊔ ofKnow ⊥, le_sup_right⟩ := rfl

@[simp] theorem negProductIso_compl (x : B) : negProductIso xᶜ = (negProductIso x)ᶜ := by
  simp only [negProductIso_apply, Product.mk_compl, InvolutiveCompl.compl_compl]

@[simp] theorem negProductIso_ofKnow_bot : negProductIso (ofKnow ⊥ : B) = ofKnow ⊥ :=
  Product.ext (Subtype.ext (sup_idem _)) (Subtype.ext (by simp [negProductIso_apply]; rfl))

theorem negProductIso_kLE_iff : negProductIso x ≤ₖ negProductIso y ↔ x ≤ₖ y :=
  map_kLE_map_iff negProductIso_ofKnow_bot negProductIso.injective

end Lattice

/-! ### Uniqueness of the factors -/

namespace Product

variable {L R : Type*} [PartialOrder L] [PartialOrder R] [BoundedOrder L] [BoundedOrder R]

/-- The first factor of `L ⊙ R` is determined by the product up to isomorphism, as the elements
`(a, ⊥)` ([avron-1996] Thm 4.3). -/
def iciIso : Set.Ici (ofKnow ⊥ : L ⊙ R) ≃o L where
  toFun x := x.1.pro
  invFun a := ⟨mk a ⊥, bot_le, le_rfl⟩
  left_inv x := Subtype.ext (ext rfl (le_bot_iff.1 x.2.2).symm)
  right_inv _ := rfl
  map_rel_iff' {_ y} := ⟨fun h ↦ ⟨h, (le_bot_iff.1 y.2.2).trans_le bot_le⟩, And.left⟩

/-- The second factor of `L ⊙ R` is determined by the product up to isomorphism, as the elements
`(⊥, b)` ([avron-1996] Thm 4.3). -/
def iicIso : (Set.Iic (ofKnow ⊥ : L ⊙ R))ᵒᵈ ≃o R where
  toFun x := (ofDual x).1.con
  invFun b := toDual ⟨mk ⊥ b, le_rfl, bot_le⟩
  left_inv x := congrArg toDual (Subtype.ext (ext (le_bot_iff.1 (ofDual x).2.1).symm rfl))
  right_inv _ := rfl
  map_rel_iff' {_ y} := ⟨fun h ↦ ⟨(le_bot_iff.1 (ofDual y).2.1).trans_le bot_le, h⟩, And.right⟩

end Product

end Bilattice
