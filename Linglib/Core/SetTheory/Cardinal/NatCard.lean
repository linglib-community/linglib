/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Equivalences of finite types from the sizes of fibres

Two functions `f : α → γ` and `g : β → γ` on finite types differ by an equivalence of their domains
if and only if each value has as many preimages under `f` as under `g`. Applied to membership
in sets, this says when an equivalence carries given subsets of one type to given subsets of the
other.

## Main results

* `Equiv.exists_comp_eq_iff`: there is an equivalence `e` with `g ∘ e = f` if and only if the fibres
  of `f` and `g` have the same sizes.
* `Equiv.exists_preimage_eq_iff`: an equivalence carries a set to a set if and only if the two have
  the same size and so do their complements.
* `Equiv.exists_preimage_eq_and_preimage_eq_iff`: an equivalence carries a pair of sets to a pair of
  sets if and only if the four cells of their Venn diagrams have the same sizes.

[UPSTREAM]
-/

public section

namespace Equiv

variable {α β γ : Type*} [Finite α] [Finite β]

/-- Two functions on finite types differ by an equivalence of their domains if and only if their
fibres have the same sizes. -/
theorem exists_comp_eq_iff {f : α → γ} {g : β → γ} :
    (∃ e : α ≃ β, g ∘ e = f) ↔ ∀ c, {a | f a = c}.ncard = {b | g b = c}.ncard := by
  simp only [← Nat.card_coe_set_eq, Finite.card_eq]
  exact ⟨fun ⟨e, he⟩ c ↦ ⟨e.subtypeEquiv fun a ↦ by simp [← he]⟩,
    fun h ↦ ⟨ofFiberEquiv fun c ↦ (h c).some, funext (ofFiberEquiv_map _)⟩⟩

theorem exists_preimage_eq_iff {s : Set α} {t : Set β} :
    (∃ e : α ≃ β, e ⁻¹' t = s) ↔ s.ncard = t.ncard ∧ sᶜ.ncard = tᶜ.ncard := by
  have h := exists_comp_eq_iff (f := (· ∈ s)) (g := (· ∈ t))
  simpa [funext_iff, Set.ext_iff, Prop.forall, and_comm, Set.compl_def] using h

theorem exists_preimage_eq_and_preimage_eq_iff {s t : Set α} {s' t' : Set β} :
    (∃ e : α ≃ β, e ⁻¹' s' = s ∧ e ⁻¹' t' = t) ↔
      (s ∩ t).ncard = (s' ∩ t').ncard ∧ (s \ t).ncard = (s' \ t').ncard ∧
        (t \ s).ncard = (t' \ s').ncard ∧ (s ∪ t)ᶜ.ncard = (s' ∪ t')ᶜ.ncard := by
  have h := exists_comp_eq_iff (f := fun x ↦ (x ∈ s, x ∈ t)) (g := fun x ↦ (x ∈ s', x ∈ t'))
  simp only [funext_iff, Function.comp_apply, Prod.forall, Prop.forall, Prod.ext_iff, forall_and,
    eq_iff_iff, iff_true, iff_false] at h
  simp only [Set.ext_iff, Set.compl_union, Set.sdiff_eq, Set.inter_comm t, Set.inter_comm t']
  exact h.trans ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ⟨h₄, h₂, h₃, h₁⟩,
    fun ⟨h₄, h₂, h₃, h₁⟩ ↦ ⟨⟨h₁, h₂⟩, h₃, h₄⟩⟩

end Equiv
