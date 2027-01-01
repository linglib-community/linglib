/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Correspondence.Basic

/-!
# IDENT

IDENT requires correspondent elements to agree. What counts as agreement is a relation $r$ between
the elements of the two structures, and the constraint counts the corresponding pairs that do not
bear it. For IDENT(F) the relation is having the same value of the feature F. For MAX of a privative
property $p$ it is the implication from $p(x)$ to $p(y)$, which fails when the property is lost, and
for DEP of $p$ the converse implication.

These three relations are reflexive and transitive. If the relation is reflexive, the identity
correspondence satisfies the constraint, and if it is transitive, a composite violates the
constraint no more than its first correspondence when its second satisfies it.

## Main definitions

* `Correspondence.identViol r R`: the number of corresponding pairs of `R` that do not bear `r`.

## Main results

* `Correspondence.identViol_comp_le`: a composite violates IDENT no more than its first
  correspondence if its second satisfies it and does not break.

## References

* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
* [G. Magri, *Idempotency in Optimality Theory* (2018)][magri-2018]
-/

@[expose] public section

namespace OptimalityTheory.Correspondence

open scoped SetRel

variable {ι κ μ : Type*} (r : ι → κ → Prop) [DecidableRel r]

/-- IDENT for the relation `r` counts the corresponding pairs that do not bear `r`. -/
def identViol (R : Correspondence ι κ) : ℕ := (R.filter fun x ↦ ¬ r x.1 x.2).card

@[simp] theorem identViol_empty : identViol r ∅ = 0 := rfl

@[simp] theorem identViol_inv (R : Correspondence ι κ) :
    R.inv.identViol (fun j i ↦ r i j) = R.identViol r :=
  card_filter_inv ..

variable {r}

theorem identViol_eq_zero_iff {R : Correspondence ι κ} :
    R.identViol r = 0 ↔ ∀ ⦃i j⦄, (i, j) ∈ R → r i j := by
  simp [identViol, Finset.filter_eq_empty_iff]

theorem identViol_eq_zero_iff_of_graph {R : Correspondence ι κ} {f : ι → κ}
    (hf : R.rel = Function.graph f) : R.identViol r = 0 ↔ ∀ i, r i (f i) := by
  simp [identViol_eq_zero_iff, mem_iff_of_graph hf]

/-- A composite violates IDENT no more than its first correspondence, provided the second satisfies
it and does not break, and agreement is transitive. -/
theorem identViol_comp_le [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq μ]
    {R : Correspondence ι κ} {S : Correspondence κ μ} {s : κ → μ → Prop} [DecidableRel s]
    {t : ι → μ → Prop} [DecidableRel t] (h : ∀ ⦃i j k⦄, r i j → s j k → t i k)
    (hS : S.identViol s = 0) (hb : S.integrityViol = 0) :
    (R.comp S).identViol t ≤ R.identViol r := by
  rw [integrityViol_eq_zero_iff] at hb
  rw [identViol_eq_zero_iff] at hS
  refine Finset.card_le_card_of_forall_subsingleton
    (fun x y ↦ x.1 = y.1 ∧ (y.2, x.2) ∈ S) (fun ⟨i, k⟩ hx ↦ ?_) ?_
  · obtain ⟨hx, hne⟩ := Finset.mem_filter.1 hx
    obtain ⟨j, h₁, h₂⟩ := mem_comp.1 hx
    exact ⟨(i, j), Finset.mem_filter.2 ⟨h₁, fun e ↦ hne (h e (hS h₂))⟩, rfl, h₂⟩
  · rintro ⟨i, j⟩ - ⟨a, k⟩ ⟨-, rfl, h⟩ ⟨a', k'⟩ ⟨-, rfl, h'⟩
    exact Prod.ext rfl (hb h h')

end OptimalityTheory.Correspondence
