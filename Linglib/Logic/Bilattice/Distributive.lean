/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Bilattice.Interlaced

/-!
# Distributive interlaced orders

A bilattice is *distributive* if each of its four operations `⊓`, `⊔`, `⊓ₖ`, `⊔ₖ` distributes over
the three others. This file shows that an interlaced order whose truth lattice is distributive
satisfies all twelve laws.

The proof uses the least element `⊥ₖ` of the knowledge order. In a distributive lattice an element
`x` is determined by `x ⊔ ⊥ₖ` and `x ⊓ ⊥ₖ`, and in an interlaced order these turn the operations of
the knowledge order into operations of the truth order.

## Main definitions

* `Bilattice.distribLatticeKnow`: the knowledge order of an interlaced order is a distributive
  lattice if the truth order is.

## Main results

* `Bilattice.inf_kInf_distrib_left` and the seven lemmas like it: the laws that mix the two orders.
  The four about `⊓ₖ` need only meets in the knowledge order.
* `Bilattice.isInterlaced_iff_kLE_iff_mem_uIcc`: a distributive truth lattice is interlaced with the
  knowledge order if and only if the knowledge order is betweenness from its least element.
* `Bilattice.isInterlaced_iff_inf_kInf_distrib`: conversely, a distributive truth lattice is
  interlaced with the knowledge order if `⊓` and `⊔` distribute over `⊓ₖ`.

## Implementation notes

There is no class of distributive bilattices. The assumptions `[DistribLattice B] [IsInterlaced B]`
say the same thing.

## References

* [avron-1996]
* [ginsberg-1988]
-/

@[expose] public section

namespace Bilattice

variable {B : Type*}

/-- Two orders are interlaced if `⊓` and `⊔` distribute over `⊓ₖ`. -/
theorem IsInterlaced.of_inf_kInf_distrib [Lattice B] [SemilatticeInf (Know B)]
    (h₁ : ∀ a b c : B, a ⊓ (b ⊓ₖ c) = (a ⊓ b) ⊓ₖ (a ⊓ c))
    (h₂ : ∀ a b c : B, a ⊔ (b ⊓ₖ c) = (a ⊔ b) ⊓ₖ (a ⊔ c)) : IsInterlaced B where
  inf_kLE_inf_right c a b h := by
    rw [inf_comm a, inf_comm b, ← kInf_eq_left.2 h, h₁]
    exact kInf_kLE_right
  sup_kLE_sup_right c a b h := by
    rw [sup_comm a, sup_comm b, ← kInf_eq_left.2 h, h₂]
    exact kInf_kLE_right

variable [DistribLattice B]

section SemilatticeInf

variable [SemilatticeInf (Know B)] [OrderBot (Know B)] [IsInterlaced B] (a b c : B)

theorem inf_kInf_distrib_left : a ⊓ (b ⊓ₖ c) = (a ⊓ b) ⊓ₖ (a ⊓ c) := by
  apply eq_of_inf_eq_sup_eq (a := ofKnow ⊥)
  · rw [inf_assoc, kInf_inf_ofKnow_bot, kInf_inf_ofKnow_bot, inf_sup_left, inf_assoc a b,
      inf_assoc a c]
  · rw [sup_inf_right, kInf_sup_ofKnow_bot, kInf_sup_ofKnow_bot, sup_inf_right a b,
      sup_inf_right a c, inf_inf_distrib_left]

theorem sup_kInf_distrib_left : a ⊔ (b ⊓ₖ c) = (a ⊔ b) ⊓ₖ (a ⊔ c) :=
  inf_kInf_distrib_left (B := Bᵒᵈ) a b c

theorem kInf_inf_distrib_left : a ⊓ₖ (b ⊓ c) = (a ⊓ₖ b) ⊓ (a ⊓ₖ c) := by
  apply eq_of_inf_eq_sup_eq (a := ofKnow ⊥)
  · rw [inf_inf_distrib_right (a ⊓ₖ b), kInf_inf_ofKnow_bot, kInf_inf_ofKnow_bot,
      kInf_inf_ofKnow_bot, inf_inf_distrib_right b c, sup_inf_left]
  · rw [sup_inf_right (a ⊓ₖ b), kInf_sup_ofKnow_bot, kInf_sup_ofKnow_bot, kInf_sup_ofKnow_bot,
      sup_inf_right b c, inf_inf_distrib_left]

theorem kInf_sup_distrib_left : a ⊓ₖ (b ⊔ c) = (a ⊓ₖ b) ⊔ (a ⊓ₖ c) :=
  kInf_inf_distrib_left (B := Bᵒᵈ) a b c

end SemilatticeInf

section Lattice

variable [Lattice (Know B)] [OrderBot (Know B)] [IsInterlaced B] (a b c : B)

theorem inf_kSup_distrib_left : a ⊓ (b ⊔ₖ c) = (a ⊓ b) ⊔ₖ (a ⊓ c) := by
  apply eq_of_inf_eq_sup_eq (a := ofKnow ⊥)
  · rw [inf_assoc, kSup_inf_ofKnow_bot, kSup_inf_ofKnow_bot, inf_inf_distrib_left, inf_assoc a b,
      inf_assoc a c]
  · rw [sup_inf_right, kSup_sup_ofKnow_bot, kSup_sup_ofKnow_bot, sup_inf_right a b,
      sup_inf_right a c, inf_sup_left]

theorem sup_kSup_distrib_left : a ⊔ (b ⊔ₖ c) = (a ⊔ b) ⊔ₖ (a ⊔ c) :=
  inf_kSup_distrib_left (B := Bᵒᵈ) a b c

theorem kSup_inf_distrib_left : a ⊔ₖ (b ⊓ c) = (a ⊔ₖ b) ⊓ (a ⊔ₖ c) := by
  apply eq_of_inf_eq_sup_eq (a := ofKnow ⊥)
  · rw [inf_inf_distrib_right (a ⊔ₖ b), kSup_inf_ofKnow_bot, kSup_inf_ofKnow_bot,
      kSup_inf_ofKnow_bot, inf_inf_distrib_right b c, inf_inf_distrib_left]
  · rw [sup_inf_right (a ⊔ₖ b), kSup_sup_ofKnow_bot, kSup_sup_ofKnow_bot, kSup_sup_ofKnow_bot,
      sup_inf_right b c, sup_inf_left]

theorem kSup_sup_distrib_left : a ⊔ₖ (b ⊔ c) = (a ⊔ₖ b) ⊔ (a ⊔ₖ c) :=
  kSup_inf_distrib_left (B := Bᵒᵈ) a b c

theorem kInf_kSup_distrib_left : a ⊓ₖ (b ⊔ₖ c) = (a ⊓ₖ b) ⊔ₖ (a ⊓ₖ c) := by
  apply eq_of_inf_eq_sup_eq (a := ofKnow ⊥)
  · simp only [kInf_inf_ofKnow_bot, kSup_inf_ofKnow_bot, sup_inf_left]
  · simp only [kInf_sup_ofKnow_bot, kSup_sup_ofKnow_bot, inf_sup_left]

variable (B) in
/-- The knowledge order of an interlaced order is a distributive lattice if the truth order is
([avron-1996] Prop 4.6). See note [reducible non-instances]. -/
abbrev distribLatticeKnow : DistribLattice (Know B) :=
  .ofInfSupLe fun a b c ↦
    (congrArg toKnow (kInf_kSup_distrib_left (ofKnow a) (ofKnow b) (ofKnow c))).le

end Lattice

/-- Every element of a distributive lattice is neutral, so a distributive truth lattice is
interlaced with the knowledge order if and only if the knowledge order is betweenness from its least
element. -/
theorem isInterlaced_iff_kLE_iff_mem_uIcc [PartialOrder (Know B)] [OrderBot (Know B)] :
    IsInterlaced B ↔ ∀ x y : B, x ≤ₖ y ↔ x ∈ Set.uIcc (ofKnow ⊥) y :=
  isInterlaced_iff_neutral.trans
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨fun _ _ ↦ sup_inf_right .., fun _ _ ↦ inf_sup_right .., h⟩⟩

/-- A distributive truth lattice is interlaced with the knowledge order if and only if `⊓` and `⊔`
distribute over `⊓ₖ`. -/
theorem isInterlaced_iff_inf_kInf_distrib [SemilatticeInf (Know B)] [OrderBot (Know B)] :
    IsInterlaced B ↔ (∀ a b c : B, a ⊓ (b ⊓ₖ c) = (a ⊓ b) ⊓ₖ (a ⊓ c)) ∧
      ∀ a b c : B, a ⊔ (b ⊓ₖ c) = (a ⊔ b) ⊓ₖ (a ⊔ c) :=
  ⟨fun _ ↦ ⟨inf_kInf_distrib_left, sup_kInf_distrib_left⟩,
    fun ⟨h₁, h₂⟩ ↦ .of_inf_kInf_distrib h₁ h₂⟩

end Bilattice
