/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Bilattice.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval

import Mathlib.Data.Bool.Set

/-!
# Interlaced orders

This file defines the predicate `IsInterlaced B` on a type of truth values `B` with a lattice order
and a knowledge order, saying that `⊓` and `⊔` are monotone in the knowledge order. For three-valued
connectives this is Kleene's condition of regularity: more information about the arguments never
gives less information about the value.

If `B` is interlaced and `a ≤ₖ b`, then the interval between `a` and `b` in the knowledge order is
the interval `Set.uIcc a b` of the truth order. In particular, if `⊥` is the least element of the
knowledge order, then `x ≤ₖ y` if and only if `x` lies between `⊥` and `y` in the truth order, so
the knowledge order is determined by the truth order and its own least element. Over a distributive
lattice this property characterizes interlaced orders.

It follows from interlacing that infima and suprema in the knowledge order are monotone in the truth
order, and that the greatest and least elements of the knowledge order are complements in the truth
order.

## Main definitions

* `Bilattice.IsInterlaced B`: `⊓` and `⊔` are monotone in the knowledge order of `B`.

## Main results

* `Bilattice.mem_uIcc_iff_of_kLE`: intervals of the knowledge order are intervals of the truth
  order.
* `Bilattice.kLE_iff_mem_uIcc`: the knowledge order is betweenness from its least element.
* `Bilattice.isInterlaced_iff_kLE_iff_mem_uIcc`: over a distributive lattice, the converse.
* `Bilattice.le_of_isGLB_range`, `Bilattice.le_of_isLUB_range`: infima and suprema in the knowledge
  order are monotone in the truth order.
* `Bilattice.isCompl_ofKnow_top_ofKnow_bot`: the bounds of the knowledge order are complements in
  the truth order.

## Implementation notes

Fitting's definition of an interlaced bilattice also asks that `⊓ₖ` and `⊔ₖ` be monotone in the
truth order, and so does the definition of a weak interlaced bilattice, whose knowledge order is
only a meet-semilattice, reported by Kondo from Font and Moussavi. Both conditions follow from the
two assumed here, so the class can be stated for any relation on `Know B`.

## References

* [avron-1996]
* [fitting-1994]
* [kleene-1952]
* [kondo-2001]
-/

@[expose] public section

namespace Bilattice

variable {B : Type*}

/-- The truth order and the knowledge order of `B` are interlaced if `⊓` and `⊔` are monotone in the
knowledge order. -/
class IsInterlaced (B : Type*) [Lattice B] [LE (Know B)] : Prop where
  inf_kmono : ∀ {a b : B}, a ≤ₖ b → ∀ c, a ⊓ c ≤ₖ b ⊓ c
  sup_kmono : ∀ {a b : B}, a ≤ₖ b → ∀ c, a ⊔ c ≤ₖ b ⊔ c

instance [Lattice B] [LE (Know B)] [IsInterlaced B] : IsInterlaced Bᵒᵈ where
  inf_kmono h c := IsInterlaced.sup_kmono (B := B) h (OrderDual.ofDual c)
  sup_kmono h c := IsInterlaced.inf_kmono (B := B) h (OrderDual.ofDual c)

instance {ι : Type*} {π : ι → Type*} [∀ i, Lattice (π i)] [∀ i, LE (Know (π i))]
    [∀ i, IsInterlaced (π i)] : IsInterlaced (∀ i, π i) where
  inf_kmono h c i := IsInterlaced.inf_kmono (h i) (c i)
  sup_kmono h c i := IsInterlaced.sup_kmono (h i) (c i)

section Preorder

variable [Lattice B] [Preorder (Know B)] [IsInterlaced B] {a b c d : B}

@[gcongr]
theorem inf_kLE_inf (h₁ : a ≤ₖ b) (h₂ : c ≤ₖ d) : a ⊓ c ≤ₖ b ⊓ d :=
  calc a ⊓ c ≤ₖ b ⊓ c := IsInterlaced.inf_kmono h₁ c
    _ = c ⊓ b := inf_comm ..
    _ ≤ₖ d ⊓ b := IsInterlaced.inf_kmono h₂ b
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

/-- Over a distributive lattice, a knowledge order with a least element is interlaced with the truth
order if and only if it is betweenness from that element. -/
theorem isInterlaced_iff_kLE_iff_mem_uIcc [DistribLattice B] [PartialOrder (Know B)]
    [OrderBot (Know B)] :
    IsInterlaced B ↔ ∀ x y : B, x ≤ₖ y ↔ x ∈ Set.uIcc (ofKnow ⊥) y := by
  refine ⟨fun _ _ _ ↦ kLE_iff_mem_uIcc, fun H ↦ ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩⟩ <;>
    obtain ⟨h₁, h₂⟩ := (H _ _).1 h <;> refine (H _ _).2 ⟨?_, ?_⟩
  · exact le_inf ((inf_le_inf_left _ inf_le_left).trans h₁) (inf_le_right.trans inf_le_right)
  · rw [sup_inf_left]
    exact inf_le_inf h₂ le_sup_right
  · rw [inf_sup_left]
    exact sup_le_sup h₁ inf_le_right
  · exact sup_le (h₂.trans (sup_le_sup_left le_sup_left _)) (le_sup_right.trans le_sup_right)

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
    ⟨IsInterlaced.inf_kmono (B := B), IsInterlaced.sup_kmono (B := B)⟩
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
  inf_kmono h _ := kInf_le_kInf (B := B) h le_rfl
  sup_kmono h _ := kSup_le_kSup (B := B) h le_rfl

end Lattice

/-! ### Bounds -/

section BoundedOrder

variable [Lattice B] [BoundedOrder B]

/-- The greatest and least elements of the knowledge order are complements in the truth order. -/
theorem isCompl_ofKnow_top_ofKnow_bot [PartialOrder (Know B)] [BoundedOrder (Know B)]
    [IsInterlaced B] : IsCompl (ofKnow ⊤ : B) (ofKnow ⊥) :=
  have h (x : B) : x ∈ Set.uIcc (ofKnow ⊥) (ofKnow ⊤) :=
    kLE_iff_mem_uIcc.1 (le_top (a := toKnow x))
  .symm ⟨disjoint_iff_inf_le.2 (h ⊥).1, codisjoint_iff_le_sup.2 (h ⊤).2⟩

variable [Lattice (Know B)] [BoundedOrder (Know B)] [IsInterlaced B]

theorem top_kInf_bot : (⊤ : B) ⊓ₖ ⊥ = ofKnow ⊥ :=
  (isCompl_ofKnow_top_ofKnow_bot (B := Know B)).inf_eq_bot

theorem top_kSup_bot : (⊤ : B) ⊔ₖ ⊥ = ofKnow ⊤ :=
  (isCompl_ofKnow_top_ofKnow_bot (B := Know B)).sup_eq_top

end BoundedOrder

end Bilattice
