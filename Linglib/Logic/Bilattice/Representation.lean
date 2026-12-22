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

This file proves Avron's representation theorem. Let `B` be a type with two lattice orders that are
interlaced, and let `⊥ₖ` be the least element of the knowledge order. Then `x ↦ (x ⊔ ⊥ₖ, x ⊓ ⊥ₖ)` is
an isomorphism of `B` with the product `Set.Ici ⊥ₖ ⊙ (Set.Iic ⊥ₖ)ᵒᵈ`, for the truth order and for
the knowledge order, and its inverse is `(a, b) ↦ a ⊔ₖ b`. If `B` has a negation, then the two
factors are isomorphic, and `x ↦ (x ⊔ ⊥ₖ, xᶜ ⊔ ⊥ₖ)` is an isomorphism of `B` with
`Set.Ici ⊥ₖ ⊙ Set.Ici ⊥ₖ` that preserves negation.

## Main definitions

* `Bilattice.productIso`: `B ≃o Set.Ici ⊥ₖ ⊙ (Set.Iic ⊥ₖ)ᵒᵈ`.
* `Bilattice.negProductIso`: `B ≃o Set.Ici ⊥ₖ ⊙ Set.Ici ⊥ₖ`, for `B` with a negation.
* `Bilattice.Product.iciIso`: the first factor of `L ⊙ R` is `L`.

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

/-! ### The two factors -/

section PartialOrder

variable [Lattice B] [PartialOrder (Know B)] [OrderBot (Know B)] [IsInterlaced B] {u v x y : B}

/-- The knowledge order and the truth order agree above the least element of the knowledge order. -/
theorem kLE_iff_le_of_ofKnow_bot_le (hu : ofKnow ⊥ ≤ u) (hv : ofKnow ⊥ ≤ v) :
    u ≤ₖ v ↔ u ≤ v := by
  rw [kLE_iff_mem_uIcc, Set.uIcc_of_le hv, Set.mem_Icc, and_iff_right hu]

theorem kLE_iff_sup_le_sup_and_inf_le_inf :
    x ≤ₖ y ↔ x ⊔ ofKnow ⊥ ≤ y ⊔ ofKnow ⊥ ∧ y ⊓ ofKnow ⊥ ≤ x ⊓ ofKnow ⊥ := by
  rw [kLE_iff_mem_uIcc, Set.uIcc, Set.mem_Icc, and_comm, sup_comm (ofKnow ⊥), inf_comm (ofKnow ⊥)]
  simp

theorem sup_ofKnow_bot_kLE (x : B) : x ⊔ ofKnow ⊥ ≤ₖ x :=
  kLE_iff_sup_le_sup_and_inf_le_inf.2 (by simp)

theorem inf_ofKnow_bot_kLE (x : B) : x ⊓ ofKnow ⊥ ≤ₖ x :=
  kLE_iff_sup_le_sup_and_inf_le_inf.2 (by simp)

end PartialOrder

/-! ### The representation -/

section Lattice

variable [Lattice B] [Lattice (Know B)] [OrderBot (Know B)] [IsInterlaced B] {a b x y : B}

theorem sup_ofKnow_bot_kSup_inf_ofKnow_bot (x : B) :
    (x ⊔ ofKnow ⊥) ⊔ₖ (x ⊓ ofKnow ⊥) = x := by
  refine kLE_antisymm (sup_le (sup_ofKnow_bot_kLE x) (inf_ofKnow_bot_kLE x)) ?_
  rw [kSup, sup_comm]
  exact ((mem_uIcc_iff_of_kLE (B := Know B) (a := toKnow (x ⊓ ofKnow ⊥)) (x := toKnow x)
    (b := toKnow (x ⊔ ofKnow ⊥)) (inf_le_left.trans le_sup_left)).2 ⟨inf_le_left, le_sup_left⟩).2

theorem kSup_sup_ofKnow_bot (ha : ofKnow ⊥ ≤ a) (hb : b ≤ ofKnow ⊥) :
    (a ⊔ₖ b) ⊔ ofKnow ⊥ = a := by
  refine le_antisymm (sup_le ?_ ha) ?_
  · exact (kSup_le_kSup le_rfl (hb.trans ha)).trans_eq (congrArg ofKnow (sup_idem _))
  · rw [← kLE_iff_le_of_ofKnow_bot_le ha le_sup_right]
    calc a = a ⊔ ofKnow ⊥ := (sup_eq_left.2 ha).symm
      _ ≤ₖ (a ⊔ₖ b) ⊔ ofKnow ⊥ := sup_kLE_sup (le_sup_left (α := Know B)) (kLE_refl _)

theorem kSup_inf_ofKnow_bot (ha : ofKnow ⊥ ≤ a) (hb : b ≤ ofKnow ⊥) :
    (a ⊔ₖ b) ⊓ ofKnow ⊥ = b := by
  rw [kSup, sup_comm]
  exact kSup_sup_ofKnow_bot (B := Bᵒᵈ) (a := toDual b) (b := toDual a) hb ha

/-- `x ↦ (x ⊔ ⊥ₖ, x ⊓ ⊥ₖ)` as an isomorphism of an interlaced bilattice with a product
([avron-1996] Thm 4.3). -/
def productIso : B ≃o Set.Ici (ofKnow ⊥ : B) ⊙ (Set.Iic (ofKnow ⊥ : B))ᵒᵈ :=
  Equiv.toOrderIso
    { toFun x := Product.mk ⟨x ⊔ ofKnow ⊥, le_sup_right⟩ (toDual ⟨x ⊓ ofKnow ⊥, inf_le_right⟩)
      invFun p := p.pro.1 ⊔ₖ (ofDual p.con).1
      left_inv := sup_ofKnow_bot_kSup_inf_ofKnow_bot
      right_inv p := Product.ext (Subtype.ext (kSup_sup_ofKnow_bot p.pro.2 (ofDual p.con).2))
        (congrArg toDual (Subtype.ext (kSup_inf_ofKnow_bot p.pro.2 (ofDual p.con).2))) }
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
        show (x ⊔ ofKnow ⊥) ⊔ₖ (xᶜ ⊔ ofKnow ⊥)ᶜ = x
        rw [InvolutiveCompl.compl_sup, InvolutiveCompl.compl_compl, compl_ofKnow_bot]
        exact sup_ofKnow_bot_kSup_inf_ofKnow_bot x
      right_inv p := Product.ext
        (Subtype.ext (kSup_sup_ofKnow_bot p.pro.2
          ((InvolutiveCompl.compl_le_compl p.con.2).trans_eq compl_ofKnow_bot)))
        (Subtype.ext <| by
          show (p.pro.1 ⊔ₖ p.con.1ᶜ)ᶜ ⊔ ofKnow ⊥ = p.con.1
          rw [compl_kSup, InvolutiveCompl.compl_compl]
          exact (congrArg (fun z ↦ ofKnow z ⊔ (ofKnow ⊥ : B)) (sup_comm _ _)).trans
            (kSup_sup_ofKnow_bot p.con.2
              ((InvolutiveCompl.compl_le_compl p.pro.2).trans_eq compl_ofKnow_bot))) }
    (fun _ _ h ↦ ⟨sup_le_sup_right h _, sup_le_sup_right (InvolutiveCompl.compl_le_compl h) _⟩)
    fun _ _ h ↦ kSup_le_kSup h.1 (InvolutiveCompl.compl_le_compl h.2)

theorem negProductIso_apply (x : B) : negProductIso x =
    Product.mk ⟨x ⊔ ofKnow ⊥, le_sup_right⟩ ⟨xᶜ ⊔ ofKnow ⊥, le_sup_right⟩ := rfl

@[simp] theorem negProductIso_compl (x : B) : negProductIso xᶜ = (negProductIso x)ᶜ := by
  simp only [negProductIso_apply, Product.mk_compl, InvolutiveCompl.compl_compl]

theorem negProductIso_kLE_iff : negProductIso x ≤ₖ negProductIso y ↔ x ≤ₖ y := by
  have h (z : B) : zᶜ ⊔ ofKnow ⊥ = (z ⊓ ofKnow ⊥)ᶜ := by
    rw [InvolutiveCompl.compl_inf, compl_ofKnow_bot]
  refine Iff.trans (and_congr_right' ?_) (productIso_kLE_iff (x := x) (y := y))
  show xᶜ ⊔ ofKnow ⊥ ≤ yᶜ ⊔ ofKnow ⊥ ↔ y ⊓ ofKnow ⊥ ≤ x ⊓ ofKnow ⊥
  rw [h, h, InvolutiveCompl.compl_le_compl_iff_le]

end Lattice

/-! ### Isomorphisms of the knowledge order -/

section KnowledgeMaps

variable {C : Type*} [LE B] [LE C] [Lattice (Know B)] [Lattice (Know C)] (e : B ≃o C)
  (he : ∀ {a b : B}, e a ≤ₖ e b ↔ a ≤ₖ b)

/-- An isomorphism of the truth orders that preserves and reflects `≤ₖ`, as an isomorphism of the
knowledge orders. -/
def knowIso : Know B ≃o Know C := ⟨ofKnow.trans (e.toEquiv.trans toKnow), he⟩

include he in
theorem map_kInf_of_kLE_iff (a b : B) : e (a ⊓ₖ b) = e a ⊓ₖ e b :=
  congrArg ofKnow ((knowIso e he).map_inf (toKnow a) (toKnow b))

include he in
theorem map_kSup_of_kLE_iff (a b : B) : e (a ⊔ₖ b) = e a ⊔ₖ e b :=
  congrArg ofKnow ((knowIso e he).map_sup (toKnow a) (toKnow b))

end KnowledgeMaps

namespace Product

variable {L R : Type*} [Lattice L] [Lattice R] [BoundedOrder L] [BoundedOrder R]

/-- The pairs `(a, ⊥)` of `L ⊙ R` are isomorphic to `L`, so the factors of a product are determined
by the product up to isomorphism ([avron-1996] Thm 4.3). -/
def iciIso : Set.Ici (ofKnow ⊥ : L ⊙ R) ≃o L where
  toFun x := x.1.pro
  invFun a := ⟨mk a ⊥, bot_le, le_rfl⟩
  left_inv x := Subtype.ext (ext rfl (le_bot_iff.1 x.2.2).symm)
  right_inv _ := rfl
  map_rel_iff' {_ y} := ⟨fun h ↦ ⟨h, (le_bot_iff.1 y.2.2).trans_le bot_le⟩, And.left⟩

end Product

end Bilattice
