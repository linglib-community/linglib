/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Bilattice.Defs
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Interval.Set.UnorderedInterval

import Mathlib.Data.Bool.Set

/-!
# Interlaced orders

This file defines the predicate `IsInterlaced B` on a type of truth values `B` with a lattice order
and a knowledge order, saying that `⊓` and `⊔` are monotone in the knowledge order. For three-valued
connectives this is Kleene's condition of regularity: more information about the arguments never
gives less information about the value.

If `B` is interlaced and `a ≤ₖ b`, then the interval between `a` and `b` in the knowledge order is
the interval `Set.uIcc a b` of the truth order. In particular, if the knowledge order has a least
element `⊥ₖ`, then `x ≤ₖ y` if and only if `x` lies between `⊥ₖ` and `y` in the truth order.

In that case `⊥ₖ` is a *neutral* element of the truth lattice, which means that
`x ↦ (x ⊔ ⊥ₖ, x ⊓ ⊥ₖ)` is an embedding into a product of lattices. Conversely, betweenness from a
neutral element is interlaced with the truth order. If the knowledge order also has a greatest
element `⊤ₖ`, then `⊥ₖ ⊓ ⊤ₖ` and `⊥ₖ ⊔ ⊤ₖ` are the least and greatest elements of the truth order,
so `⊥ₖ` has a complement. A neutral element with a complement is called *central*.

A homomorphism of truth lattices that takes `⊥ₖ` to `⊥ₖ` is therefore also a homomorphism of the
knowledge orders, and it commutes with `⊓ₖ` and `⊔ₖ` where they exist.

It also follows from interlacing that infima and suprema in the knowledge order are monotone in the
truth order.

## Main definitions

* `Bilattice.IsInterlaced B`: `⊓` and `⊔` are monotone in the knowledge order of `B`.
* `Bilattice.knowEmbedding`: an injective homomorphism of truth lattices that takes `⊥ₖ` to `⊥ₖ`, as
  an embedding of the knowledge orders.

## Main results

* `Bilattice.isInterlaced_iff`: for two lattice orders, all four operations are monotone in both.
* `Bilattice.mem_uIcc_iff_of_kLE`: intervals of the knowledge order are intervals of the truth
  order.
* `Bilattice.kLE_iff_mem_uIcc`: the knowledge order is betweenness from its least element.
* `Bilattice.IsInterlaced.of_neutral`, `Bilattice.isInterlaced_iff_neutral`: a knowledge order with
  a least element is interlaced if and only if it is betweenness from a neutral element.
* `Bilattice.le_of_isGLB_range`, `Bilattice.le_of_isLUB_range`: infima and suprema in the knowledge
  order are monotone in the truth order.
* `Bilattice.kInf_sup_ofKnow_bot`, `Bilattice.kSup_sup_ofKnow_bot`: the join with the least element
  of the knowledge order turns `⊓ₖ` and `⊔ₖ` into `⊓` and `⊔`.
* `Bilattice.map_kLE_map`, `Bilattice.map_kInf`, `Bilattice.map_kSup`: a homomorphism of truth
  lattices that takes `⊥ₖ` to `⊥ₖ` preserves the knowledge order and its operations.
* `Bilattice.isBot_ofKnow_bot_inf_ofKnow_top`, `Bilattice.isTop_ofKnow_bot_sup_ofKnow_top`,
  `Bilattice.isCompl_ofKnow_top_ofKnow_bot`: the bounds of the knowledge order are complements in
  the truth order.

## Implementation notes

Fitting's definition of an interlaced bilattice also asks that `⊓ₖ` and `⊔ₖ` be monotone in the
truth order, and so does the definition of a weak interlaced bilattice, whose knowledge order is
only a meet-semilattice, reported by Kondo from Font and Moussavi. Both conditions follow from the
two assumed here, so the class can be stated for any relation on `Know B`.

An element is neutral if it is distributive, dually distributive and separating. The
characterization of interlaced orders lists the first two conditions. The third, that `x ⊔ ⊥ₖ` and
`x ⊓ ⊥ₖ` together determine `x`, follows from the antisymmetry of the knowledge order.

## References

* [avron-1996]
* [fitting-1994]
* [kleene-1952]
* [kondo-2001]
* [stern-1999]
-/

@[expose] public section

namespace Bilattice

variable {B : Type*}

/-- The truth order and the knowledge order of `B` are interlaced if `⊓` and `⊔` are monotone in the
knowledge order. -/
class IsInterlaced (B : Type*) [Lattice B] [LE (Know B)] : Prop where
  /-- The meet of the truth order is monotone in the knowledge order. -/
  protected inf_kLE_inf_right : ∀ (c : B) {a b : B}, a ≤ₖ b → a ⊓ c ≤ₖ b ⊓ c
  /-- The join of the truth order is monotone in the knowledge order. -/
  protected sup_kLE_sup_right : ∀ (c : B) {a b : B}, a ≤ₖ b → a ⊔ c ≤ₖ b ⊔ c

open OrderDual in
instance [Lattice B] [LE (Know B)] [inst : IsInterlaced B] : IsInterlaced Bᵒᵈ where
  inf_kLE_inf_right c _ _ h := kLE_dual_iff.2 (inst.sup_kLE_sup_right (ofDual c) (kLE_dual_iff.1 h))
  sup_kLE_sup_right c _ _ h := kLE_dual_iff.2 (inst.inf_kLE_inf_right (ofDual c) (kLE_dual_iff.1 h))

instance {ι : Type*} {π : ι → Type*} [∀ i, Lattice (π i)] [∀ i, LE (Know (π i))]
    [∀ i, IsInterlaced (π i)] : IsInterlaced (∀ i, π i) where
  inf_kLE_inf_right c _ _ h i := IsInterlaced.inf_kLE_inf_right (c i) (h i)
  sup_kLE_sup_right c _ _ h i := IsInterlaced.sup_kLE_sup_right (c i) (h i)

section Preorder

variable [Lattice B] [Preorder (Know B)] [IsInterlaced B] {a b c d : B}

@[gcongr]
theorem inf_kLE_inf (h₁ : a ≤ₖ b) (h₂ : c ≤ₖ d) : a ⊓ c ≤ₖ b ⊓ d :=
  calc a ⊓ c ≤ₖ b ⊓ c := IsInterlaced.inf_kLE_inf_right c h₁
    _ = c ⊓ b := inf_comm ..
    _ ≤ₖ d ⊓ b := IsInterlaced.inf_kLE_inf_right b h₂
    _ = b ⊓ d := inf_comm ..

@[gcongr]
theorem sup_kLE_sup (h₁ : a ≤ₖ b) (h₂ : c ≤ₖ d) : a ⊔ c ≤ₖ b ⊔ d :=
  inf_kLE_inf (B := Bᵒᵈ) h₁ h₂

end Preorder

section PartialOrder

variable [Lattice B] [PartialOrder (Know B)] [IsInterlaced B] {a b x y : B}

private theorem inf_le_of_kLE_of_kLE (ha : a ≤ₖ x) (hb : x ≤ₖ b) : a ⊓ b ≤ x := by
  refine inf_eq_left.1 (kLE_antisymm ?_ ?_)
  · calc a ⊓ b ⊓ x ≤ₖ a ⊓ b ⊓ b := by gcongr
      _ = a ⊓ b := inf_eq_left.2 inf_le_right
  · calc a ⊓ b = a ⊓ b ⊓ a := (inf_eq_left.2 inf_le_left).symm
      _ ≤ₖ a ⊓ b ⊓ x := by gcongr

/-- If `a ≤ₖ b`, then `x` lies between `a` and `b` in the truth order if and only if it does in the
knowledge order. -/
theorem mem_uIcc_iff_of_kLE (h : a ≤ₖ b) : x ∈ Set.uIcc a b ↔ a ≤ₖ x ∧ x ≤ₖ b := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦
    ⟨inf_le_of_kLE_of_kLE h₁ h₂, inf_le_of_kLE_of_kLE (B := Bᵒᵈ) h₁ h₂⟩⟩
  · calc a = x ⊓ a ⊔ a ⊓ a := by simp
      _ ≤ₖ x ⊓ a ⊔ a ⊓ b := by gcongr
      _ = x ⊓ (a ⊔ a) := by simpa using h₁
      _ ≤ₖ x ⊓ (a ⊔ b) := by gcongr
      _ = x := inf_eq_left.2 h₂
  · calc x = x ⊓ (a ⊔ b) := (inf_eq_left.2 h₂).symm
      _ ≤ₖ x ⊓ (b ⊔ b) := by gcongr
      _ = x ⊓ b ⊔ a ⊓ b := by simpa using h₁
      _ ≤ₖ x ⊓ b ⊔ b ⊓ b := by gcongr
      _ = b := by simp

/-- The knowledge order is betweenness in the truth order from the least element of the knowledge
order. -/
theorem kLE_iff_mem_uIcc [OrderBot (Know B)] : x ≤ₖ y ↔ x ∈ Set.uIcc (ofKnow ⊥) y :=
  ((mem_uIcc_iff_of_kLE (bot_le (a := toKnow y))).trans
    (and_iff_right (bot_le (a := toKnow x)))).symm

end PartialOrder

/-! ### Infima and suprema in the knowledge order -/

section Bounds

variable [Lattice B] [PartialOrder (Know B)] [IsInterlaced B] {ι : Type*} {f g : ι → B} {a b : B}

/-- Infima in the knowledge order are monotone in the truth order. -/
theorem le_of_isGLB_range (ha : IsGLB (Set.range (toKnow ∘ f)) (toKnow a))
    (hb : IsGLB (Set.range (toKnow ∘ g)) (toKnow b)) (h : f ≤ g) : a ≤ b := by
  have ha' i : a ≤ₖ f i := ha.1 ⟨i, rfl⟩
  have hb' i : b ≤ₖ g i := hb.1 ⟨i, rfl⟩
  have h₁ : a ⊓ b ≤ₖ a := ha.2 <| Set.forall_mem_range.2 fun i ↦
    calc a ⊓ b ≤ₖ f i ⊓ g i := inf_kLE_inf (ha' i) (hb' i)
      _ = f i := inf_eq_left.2 (h i)
  have h₂ : a ⊔ b ≤ₖ b := hb.2 <| Set.forall_mem_range.2 fun i ↦
    calc a ⊔ b ≤ₖ f i ⊔ g i := sup_kLE_sup (ha' i) (hb' i)
      _ = g i := sup_eq_right.2 (h i)
  refine inf_eq_left.1 (kLE_antisymm h₁ ?_)
  calc a = a ⊓ (a ⊔ b) := inf_sup_self.symm
    _ ≤ₖ a ⊓ b := by gcongr

/-- Suprema in the knowledge order are monotone in the truth order. -/
theorem le_of_isLUB_range (ha : IsLUB (Set.range (toKnow ∘ f)) (toKnow a))
    (hb : IsLUB (Set.range (toKnow ∘ g)) (toKnow b)) (h : f ≤ g) : a ≤ b :=
  have : IsInterlaced (Know (Know B)ᵒᵈ) :=
    ⟨fun c _ _ h ↦ IsInterlaced.inf_kLE_inf_right (B := B) c h,
      fun c _ _ h ↦ IsInterlaced.sup_kLE_sup_right (B := B) c h⟩
  le_of_isGLB_range (B := Know (Know B)ᵒᵈ) ha.dual hb.dual h

end Bounds

section Lattice

variable [Lattice B] {a b c d : B}

@[gcongr]
theorem kInf_le_kInf [SemilatticeInf (Know B)] [IsInterlaced B] (h₁ : a ≤ b) (h₂ : c ≤ d) :
    a ⊓ₖ c ≤ b ⊓ₖ d :=
  le_of_isGLB_range (f := (cond · c a)) (g := (cond · d b))
    (by rw [Bool.range_eq]; exact isGLB_pair) (by rw [Bool.range_eq]; exact isGLB_pair)
    (Bool.forall_bool.2 ⟨h₁, h₂⟩)

@[gcongr]
theorem kSup_le_kSup [SemilatticeSup (Know B)] [IsInterlaced B] (h₁ : a ≤ b) (h₂ : c ≤ d) :
    a ⊔ₖ c ≤ b ⊔ₖ d :=
  le_of_isLUB_range (f := (cond · c a)) (g := (cond · d b))
    (by rw [Bool.range_eq]; exact isLUB_pair) (by rw [Bool.range_eq]; exact isLUB_pair)
    (Bool.forall_bool.2 ⟨h₁, h₂⟩)

instance [Lattice (Know B)] [IsInterlaced B] : IsInterlaced (Know B) where
  inf_kLE_inf_right _ _ _ h := kInf_le_kInf (B := B) h le_rfl
  sup_kLE_sup_right _ _ _ h := kSup_le_kSup (B := B) h le_rfl

/-- Two lattice orders are interlaced if and only if all four operations are monotone in both
orders. -/
theorem isInterlaced_iff [Lattice (Know B)] : IsInterlaced B ↔
    (∀ a b c : B, a ≤ₖ b → a ⊓ c ≤ₖ b ⊓ c) ∧ (∀ a b c : B, a ≤ₖ b → a ⊔ c ≤ₖ b ⊔ c) ∧
    (∀ a b c : B, a ≤ b → a ⊓ₖ c ≤ b ⊓ₖ c) ∧ ∀ a b c : B, a ≤ b → a ⊔ₖ c ≤ b ⊔ₖ c :=
  ⟨fun _ ↦ ⟨fun _ _ c h ↦ IsInterlaced.inf_kLE_inf_right c h,
    fun _ _ c h ↦ IsInterlaced.sup_kLE_sup_right c h,
    fun _ _ _ h ↦ kInf_le_kInf h le_rfl, fun _ _ _ h ↦ kSup_le_kSup h le_rfl⟩,
    fun h ↦ ⟨fun c _ _ hab ↦ h.1 _ _ c hab, fun c _ _ hab ↦ h.2.1 _ _ c hab⟩⟩

end Lattice

/-! ### Coordinates

In an interlaced order an element `x` has two coordinates, its join and its meet with the least
element of the knowledge order. The join turns the operations of the knowledge order into those of
the truth order, and the meet turns them into the reversed ones. -/

section Coordinates

variable [Lattice B] {a b x y : B}

section PartialOrder

variable [PartialOrder (Know B)] [OrderBot (Know B)] [IsInterlaced B]

/-- The knowledge order and the truth order agree above the least element of the knowledge order. -/
theorem kLE_iff_le_of_ofKnow_bot_le (ha : ofKnow ⊥ ≤ a) (hb : ofKnow ⊥ ≤ b) :
    a ≤ₖ b ↔ a ≤ b := by
  rw [kLE_iff_mem_uIcc, Set.uIcc_of_le hb, Set.mem_Icc, and_iff_right ha]

theorem kLE_iff_sup_le_sup_and_inf_le_inf :
    x ≤ₖ y ↔ x ⊔ ofKnow ⊥ ≤ y ⊔ ofKnow ⊥ ∧ y ⊓ ofKnow ⊥ ≤ x ⊓ ofKnow ⊥ := by
  rw [kLE_iff_mem_uIcc, Set.uIcc, Set.mem_Icc, and_comm, sup_comm (ofKnow ⊥), inf_comm (ofKnow ⊥)]
  simp

/-- An element is determined by its join and its meet with the least element of the knowledge
order. -/
theorem eq_of_sup_ofKnow_bot_eq_of_inf_ofKnow_bot_eq (h₁ : x ⊔ ofKnow ⊥ = y ⊔ ofKnow ⊥)
    (h₂ : x ⊓ ofKnow ⊥ = y ⊓ ofKnow ⊥) : x = y :=
  kLE_antisymm (kLE_iff_sup_le_sup_and_inf_le_inf.2 ⟨h₁.le, h₂.ge⟩)
    (kLE_iff_sup_le_sup_and_inf_le_inf.2 ⟨h₁.ge, h₂.le⟩)

theorem sup_ofKnow_bot_kLE (x : B) : x ⊔ ofKnow ⊥ ≤ₖ x :=
  kLE_iff_sup_le_sup_and_inf_le_inf.2 (by simp)

theorem inf_ofKnow_bot_kLE (x : B) : x ⊓ ofKnow ⊥ ≤ₖ x :=
  kLE_iff_sup_le_sup_and_inf_le_inf.2 (by simp)

theorem inf_sup_ofKnow_bot (x y : B) :
    x ⊓ y ⊔ ofKnow ⊥ = (x ⊔ ofKnow ⊥) ⊓ (y ⊔ ofKnow ⊥) :=
  le_antisymm (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) <|
    le_sup_left.trans (kLE_iff_sup_le_sup_and_inf_le_inf.1
      (inf_kLE_inf (sup_ofKnow_bot_kLE x) (sup_ofKnow_bot_kLE y))).1

theorem sup_inf_ofKnow_bot (x y : B) :
    (x ⊔ y) ⊓ ofKnow ⊥ = x ⊓ ofKnow ⊥ ⊔ y ⊓ ofKnow ⊥ :=
  inf_sup_ofKnow_bot (B := Bᵒᵈ) x y

end PartialOrder

/-- Betweenness from a neutral element is interlaced with the truth order. -/
theorem IsInterlaced.of_neutral [LE (Know B)] {n : B}
    (h₁ : ∀ x y : B, x ⊓ y ⊔ n = (x ⊔ n) ⊓ (y ⊔ n)) (h₂ : ∀ x y : B, (x ⊔ y) ⊓ n = x ⊓ n ⊔ y ⊓ n)
    (h : ∀ x y : B, x ≤ₖ y ↔ x ∈ Set.uIcc n y) : IsInterlaced B := by
  have key (x y : B) : x ≤ₖ y ↔ x ⊔ n ≤ y ⊔ n ∧ y ⊓ n ≤ x ⊓ n := by
    rw [h, Set.uIcc, Set.mem_Icc, and_comm, sup_comm n, inf_comm n]
    simp
  refine ⟨fun c _ _ hab ↦ ?_, fun c _ _ hab ↦ ?_⟩ <;> rw [key] at hab ⊢
  · rw [h₁, h₁, inf_right_comm, inf_right_comm _ c]
    exact ⟨inf_le_inf_right _ hab.1, inf_le_inf_right _ hab.2⟩
  · rw [h₂, h₂, sup_right_comm, sup_right_comm _ c]
    exact ⟨sup_le_sup_right hab.1 _, sup_le_sup_right hab.2 _⟩

/-- A knowledge order with a least element `⊥ₖ` is interlaced with the truth order if and only if it
is betweenness from `⊥ₖ` and `⊥ₖ` is a neutral element of the truth lattice. -/
theorem isInterlaced_iff_neutral [PartialOrder (Know B)] [OrderBot (Know B)] : IsInterlaced B ↔
    (∀ x y : B, x ⊓ y ⊔ ofKnow ⊥ = (x ⊔ ofKnow ⊥) ⊓ (y ⊔ ofKnow ⊥)) ∧
    (∀ x y : B, (x ⊔ y) ⊓ ofKnow ⊥ = x ⊓ ofKnow ⊥ ⊔ y ⊓ ofKnow ⊥) ∧
    ∀ x y : B, x ≤ₖ y ↔ x ∈ Set.uIcc (ofKnow ⊥) y :=
  ⟨fun _ ↦ ⟨inf_sup_ofKnow_bot, sup_inf_ofKnow_bot, fun _ _ ↦ kLE_iff_mem_uIcc⟩,
    fun ⟨h₁, h₂, h⟩ ↦ .of_neutral h₁ h₂ h⟩

theorem kInf_sup_ofKnow_bot [SemilatticeInf (Know B)] [OrderBot (Know B)] [IsInterlaced B]
    (x y : B) : (x ⊓ₖ y) ⊔ ofKnow ⊥ = (x ⊔ ofKnow ⊥) ⊓ (y ⊔ ofKnow ⊥) := by
  have hd : ofKnow ⊥ ≤ (x ⊔ ofKnow ⊥) ⊓ (y ⊔ ofKnow ⊥) := le_inf le_sup_right le_sup_right
  refine le_antisymm (le_inf ?_ ?_) ?_
  · exact (kLE_iff_sup_le_sup_and_inf_le_inf.1 kInf_kLE_left).1
  · exact (kLE_iff_sup_le_sup_and_inf_le_inf.1 kInf_kLE_right).1
  · have h : (x ⊔ ofKnow ⊥) ⊓ (y ⊔ ofKnow ⊥) ≤ₖ x ⊓ₖ y := kLE_kInf
      (kLE_trans ((kLE_iff_le_of_ofKnow_bot_le hd le_sup_right).2 inf_le_left)
        (sup_ofKnow_bot_kLE x))
      (kLE_trans ((kLE_iff_le_of_ofKnow_bot_le hd le_sup_right).2 inf_le_right)
        (sup_ofKnow_bot_kLE y))
    exact le_sup_left.trans (kLE_iff_sup_le_sup_and_inf_le_inf.1 h).1

theorem kInf_inf_ofKnow_bot [SemilatticeInf (Know B)] [OrderBot (Know B)] [IsInterlaced B]
    (x y : B) : (x ⊓ₖ y) ⊓ ofKnow ⊥ = (x ⊓ ofKnow ⊥) ⊔ (y ⊓ ofKnow ⊥) :=
  kInf_sup_ofKnow_bot (B := Bᵒᵈ) x y

variable [Lattice (Know B)] [OrderBot (Know B)] [IsInterlaced B]

theorem kSup_sup_ofKnow_bot (x y : B) :
    (x ⊔ₖ y) ⊔ ofKnow ⊥ = (x ⊔ ofKnow ⊥) ⊔ (y ⊔ ofKnow ⊥) := by
  refine le_antisymm (sup_le ?_ (le_sup_right.trans le_sup_left)) (sup_le ?_ ?_)
  · calc x ⊔ₖ y ≤ (x ⊔ ofKnow ⊥ ⊔ (y ⊔ ofKnow ⊥)) ⊔ₖ (x ⊔ ofKnow ⊥ ⊔ (y ⊔ ofKnow ⊥)) :=
          kSup_le_kSup (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
      _ = x ⊔ ofKnow ⊥ ⊔ (y ⊔ ofKnow ⊥) := kSup_self _
  · exact (kLE_iff_sup_le_sup_and_inf_le_inf.1 kLE_kSup_left).1
  · exact (kLE_iff_sup_le_sup_and_inf_le_inf.1 kLE_kSup_right).1

theorem kSup_inf_ofKnow_bot (x y : B) :
    (x ⊔ₖ y) ⊓ ofKnow ⊥ = (x ⊓ ofKnow ⊥) ⊓ (y ⊓ ofKnow ⊥) :=
  kSup_sup_ofKnow_bot (B := Bᵒᵈ) x y

end Coordinates

/-! ### Homomorphisms

A homomorphism of truth lattices that takes the least element of one knowledge order to that of the
other preserves betweenness from it, which is the knowledge order. -/

section Hom

variable {C F : Type*} [Lattice B] [Lattice C] [FunLike F B C] [LatticeHomClass F B C] {f : F}

section PartialOrder

variable [PartialOrder (Know B)] [OrderBot (Know B)] [IsInterlaced B] [PartialOrder (Know C)]
  [OrderBot (Know C)] [IsInterlaced C] {a b : B}

/-- A homomorphism of truth lattices that takes `⊥ₖ` to `⊥ₖ` is monotone in the knowledge order. -/
theorem map_kLE_map (hf : f (ofKnow ⊥) = ofKnow ⊥) (h : a ≤ₖ b) : f a ≤ₖ f b := by
  rw [kLE_iff_sup_le_sup_and_inf_le_inf] at h ⊢
  simp only [← hf, ← map_sup, ← map_inf]
  exact ⟨OrderHomClass.mono f h.1, OrderHomClass.mono f h.2⟩

theorem map_kLE_map_iff (hf : f (ofKnow ⊥) = ofKnow ⊥) (hi : Function.Injective f) :
    f a ≤ₖ f b ↔ a ≤ₖ b := by
  have key (x y : B) : f x ≤ f y ↔ x ≤ y := (orderEmbeddingOfInjective f hi).le_iff_le
  simp only [kLE_iff_sup_le_sup_and_inf_le_inf, ← hf, ← map_sup, ← map_inf, key]

/-- An injective homomorphism of truth lattices that takes `⊥ₖ` to `⊥ₖ`, as an embedding of the
knowledge orders. -/
def knowEmbedding (f : F) (hf : f (ofKnow ⊥) = ofKnow ⊥) (hi : Function.Injective f) :
    Know B ↪o Know C :=
  .ofMapLEIff (fun a ↦ toKnow (f (ofKnow a))) fun _ _ ↦ map_kLE_map_iff hf hi

@[simp] theorem knowEmbedding_apply (hf : f (ofKnow ⊥) = ofKnow ⊥) (hi : Function.Injective f)
    (a : Know B) : knowEmbedding f hf hi a = toKnow (f (ofKnow a)) := rfl

end PartialOrder

theorem map_kInf [SemilatticeInf (Know B)] [OrderBot (Know B)] [IsInterlaced B]
    [SemilatticeInf (Know C)] [OrderBot (Know C)] [IsInterlaced C]
    (hf : f (ofKnow ⊥) = ofKnow ⊥) (a b : B) : f (a ⊓ₖ b) = f a ⊓ₖ f b := by
  apply eq_of_sup_ofKnow_bot_eq_of_inf_ofKnow_bot_eq
  · rw [kInf_sup_ofKnow_bot, ← hf, ← map_sup, kInf_sup_ofKnow_bot, map_inf, map_sup, map_sup]
  · rw [kInf_inf_ofKnow_bot, ← hf, ← map_inf, kInf_inf_ofKnow_bot, map_sup, map_inf, map_inf]

theorem map_kSup [Lattice (Know B)] [OrderBot (Know B)] [IsInterlaced B] [Lattice (Know C)]
    [OrderBot (Know C)] [IsInterlaced C] (hf : f (ofKnow ⊥) = ofKnow ⊥) (a b : B) :
    f (a ⊔ₖ b) = f a ⊔ₖ f b := by
  apply eq_of_sup_ofKnow_bot_eq_of_inf_ofKnow_bot_eq
  · rw [kSup_sup_ofKnow_bot, ← hf, ← map_sup, kSup_sup_ofKnow_bot, map_sup, map_sup, map_sup]
  · rw [kSup_inf_ofKnow_bot, ← hf, ← map_inf, kSup_inf_ofKnow_bot, map_inf, map_inf, map_inf]

end Hom

/-! ### Bounds -/

section BoundedOrder

variable [Lattice B]

section PartialOrder

variable [PartialOrder (Know B)] [BoundedOrder (Know B)] [IsInterlaced B]

theorem isBot_ofKnow_bot_inf_ofKnow_top : IsBot (ofKnow ⊥ ⊓ ofKnow ⊤ : B) :=
  fun x ↦ (kLE_iff_mem_uIcc.1 (le_top (a := toKnow x))).1

theorem isTop_ofKnow_bot_sup_ofKnow_top : IsTop (ofKnow ⊥ ⊔ ofKnow ⊤ : B) :=
  fun x ↦ (kLE_iff_mem_uIcc.1 (le_top (a := toKnow x))).2

/-- The greatest and least elements of the knowledge order are complements in the truth order. -/
theorem isCompl_ofKnow_top_ofKnow_bot [BoundedOrder B] : IsCompl (ofKnow ⊤ : B) (ofKnow ⊥) :=
  .symm ⟨disjoint_iff_inf_le.2 (isBot_ofKnow_bot_inf_ofKnow_top ⊥),
    codisjoint_iff_le_sup.2 (isTop_ofKnow_bot_sup_ofKnow_top ⊤)⟩

end PartialOrder

variable [BoundedOrder B] [Lattice (Know B)] [BoundedOrder (Know B)] [IsInterlaced B]

theorem top_kInf_bot : (⊤ : B) ⊓ₖ ⊥ = ofKnow ⊥ :=
  (isCompl_ofKnow_top_ofKnow_bot (B := Know B)).inf_eq_bot

theorem top_kSup_bot : (⊤ : B) ⊔ₖ ⊥ = ofKnow ⊤ :=
  (isCompl_ofKnow_top_ofKnow_bot (B := Know B)).sup_eq_top

end BoundedOrder

end Bilattice
