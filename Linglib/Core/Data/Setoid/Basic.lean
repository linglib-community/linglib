/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.Setoid.Partition

/-!
# Kernels, meets, and the order of setoids

A setoid on a type is an equivalence relation, and setoids are ordered by inclusion. The *kernel* of
a map relates two points with the same value. The kernel of a map into a product is the meet of the
kernels of its coordinates, and the kernel of a composite with an injective outer map is that of the
inner one. The number of classes on a finite type is strictly antitone, and there the order and
equality of setoids are decidable.

## Main results

* `Setoid.ker_comp_of_injective`, `Setoid.ker_pi`: kernels of composites and of maps into products.
* `Setoid.card_quotient_strictAnti`: a finer setoid has more classes.
* `Setoid.classes_inf`, `Setoid.le_iff_forall_classes`: the classes of a meet, and the order in
  terms of classes.

## Implementation notes

`[UPSTREAM]` candidate for `Mathlib/Order/Setoid/Basic.lean`. Mathlib has the kernel of a composite
for algebraic kernels, as `RingHom.ker_comp_of_injective`, but not for the plain `Setoid.ker` they
specialize.
-/

@[expose] public section

theorem Setoid.ker_comp_of_injective {α β γ : Type*} (f : α → β) {g : β → γ}
    (hg : Function.Injective g) : Setoid.ker (g ∘ f) = Setoid.ker f :=
  Setoid.ext fun _ _ ↦ hg.eq_iff

theorem Setoid.iInf_iff {α : Type*} {ι : Sort*} {f : ι → Setoid α} {a b : α} :
    (⨅ i, f i) a b ↔ ∀ i, f i a b := by
  rw [iInf, Setoid.sInf_iff]
  simp

/-- The kernel of a map into a product is the meet of the kernels of its coordinates, as
`LinearMap.ker_pi`. [UPSTREAM] -/
theorem Setoid.ker_pi {α ι : Type*} {β : ι → Type*} (f : ∀ i, α → β i) :
    Setoid.ker (fun a i ↦ f i a) = ⨅ i, Setoid.ker (f i) :=
  Setoid.ext fun _ _ ↦ by simp [Setoid.ker_def, Setoid.iInf_iff, funext_iff]

/-- On a finite type a strictly finer setoid has strictly more classes. [UPSTREAM] -/
theorem Setoid.card_quotient_strictAnti {α : Type*} [Finite α] :
    StrictAnti fun r : Setoid α ↦ Nat.card (Quotient r) := by
  intro r s h
  let f : Quotient r → Quotient s := Quotient.map' id fun _ _ hab ↦ h.le hab
  have hf : Function.Surjective f := Quotient.ind fun a ↦ ⟨Quotient.mk r a, rfl⟩
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hf) fun he ↦ h.not_ge fun a b hab ↦ ?_
  exact Quotient.exact ((hf.bijective_of_nat_card_le he.ge).1 (Quotient.sound hab))

theorem Setoid.inter_mem_classes_inf {α : Type*} {r s : Setoid α} {a b : Set α}
    (ha : a ∈ r.classes) (hb : b ∈ s.classes) (h : (a ∩ b).Nonempty) :
    a ∩ b ∈ (r ⊓ s).classes := by
  obtain ⟨y, hya, hyb⟩ := h
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨z, rfl⟩ := hb
  exact ⟨y, Set.ext fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨r.trans' h₁ (r.symm' hya), s.trans' h₂ (s.symm' hyb)⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨r.trans' h₁ hya, s.trans' h₂ hyb⟩⟩⟩

theorem Setoid.classes_inf {α : Type*} (r s : Setoid α) :
    (r ⊓ s).classes = {c | ∃ a ∈ r.classes, ∃ b ∈ s.classes, c = a ∩ b ∧ c.Nonempty} := by
  ext c
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, r.mem_classes y, _, s.mem_classes y, Set.ext fun _ ↦ Setoid.inf_iff_and, y,
      r.refl' y, s.refl' y⟩
  · rintro ⟨a, ⟨x, rfl⟩, b, ⟨y, rfl⟩, rfl, z, hzx, hzy⟩
    refine ⟨z, Set.ext fun v ↦ ?_⟩
    change r v x ∧ s v y ↔ (r ⊓ s) v z
    exact ⟨fun ⟨h₁, h₂⟩ ↦
        Setoid.inf_iff_and.2 ⟨r.trans' h₁ (r.symm' hzx), s.trans' h₂ (s.symm' hzy)⟩,
      fun h ↦ let ⟨h₁, h₂⟩ := Setoid.inf_iff_and.1 h; ⟨r.trans' h₁ hzx, s.trans' h₂ hzy⟩⟩

theorem Setoid.le_iff_forall_classes {α : Type*} {r s : Setoid α} :
    r ≤ s ↔ ∀ a ∈ r.classes, ∃ b ∈ s.classes, a ⊆ b := by
  refine ⟨?_, fun h ↦ Setoid.le_def.2 fun {x y} hxy ↦ ?_⟩
  · rintro h a ⟨y, rfl⟩
    exact ⟨_, s.mem_classes y, fun _ hx ↦ h hx⟩
  · obtain ⟨b, hb, hab⟩ := h _ (r.mem_classes y)
    exact s.rel_iff_exists_classes.2 ⟨b, hb, hab hxy, hab (r.refl' y)⟩

/-- The kernel of a map into a type with decidable equality is decidable. [UPSTREAM] -/
instance Setoid.ker.decidableRel {α β : Type*} (f : α → β) [DecidableEq β] :
    DecidableRel (⇑(Setoid.ker f)) :=
  fun a b ↦ inferInstanceAs (Decidable (f a = f b))

/-- The order of setoids on a finite type is decided pairwise. [UPSTREAM] -/
instance Setoid.decidableLEOfDecidableRel {α : Type*} [Fintype α] (s t : Setoid α)
    [DecidableRel (⇑s)] [DecidableRel (⇑t)] : Decidable (s ≤ t) :=
  decidable_of_iff (∀ a b, s a b → t a b)
    ⟨fun h ↦ Setoid.le_def.2 (h _ _), fun h _ _ ↦ Setoid.le_def.1 h⟩

/-- Equality of setoids on a finite type is decided pairwise. [UPSTREAM] -/
instance Setoid.decidableEqOfDecidableRel {α : Type*} [Fintype α] (s t : Setoid α)
    [DecidableRel (⇑s)] [DecidableRel (⇑t)] : Decidable (s = t) :=
  decidable_of_iff (∀ a b, s a b ↔ t a b) Setoid.ext_iff.symm
