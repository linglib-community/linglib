/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.MvPolynomial.Rename
public import Linglib.Syntax.Minimalist.Workspace.Coproduct
public import Linglib.Syntax.Minimalist.Workspace.Merge

/-!
# Merge as an operator on formal sums of workspaces

Marcolli, Chomsky, and Berwick define Merge as a linear operator on the formal sums of workspaces.
For two objects `x` and `y`, the operator applies the coproduct to a workspace, keeps the terms with
exactly `x` and `y` on the left, replaces these by the object `x * y`, and puts the two sides
together again. The coproduct is the one in which a removed term leaves a mark, followed by a map
that sends what is left by a cut to its remainder for a residue `ρ`.

The coefficient of a workspace `W` in the value of the operator at `V` counts the ways in which
Merge of `x` and `y` takes `V` to `W`. It is not zero exactly when the relation of Merge holds,
apart from one case. When the daughters of an object both leave nothing, nothing is left of the
object, and the operator forms it again from them.

Internal Merge composes two operators. The first takes a term out of a member and adds it to the
workspace, and the second merges it with what was left.

## Main definitions

* `Minimalist.Workspace.extractions`: what can be taken out of a workspace, each time with what is
  left.
* `Minimalist.Workspace.residueCoproduct`: the coproduct in which a removed term leaves its residue.
* `Minimalist.Workspace.replaceOperator`: the operator that takes out some objects and adds others.
* `Minimalist.Workspace.mergeOperator`, `Minimalist.Workspace.removeOperator`: the Merge of two
  objects, and the removal of one.

## Main results

* `Minimalist.Workspace.residueCoproduct_toPoly`: the coproduct of a workspace is the sum of its
  extractions.
* `Minimalist.Workspace.coeff_mergeOperator_ne_zero_iff`: the workspaces that the operator gives are
  those that the relation of Merge gives.
* `Minimalist.Workspace.exists_coeff_mergeOperator_ne_zero_iff`: the same for some two objects, in
  terms of `Minimalist.Workspace.MergeStep`.
* `Minimalist.Workspace.InternalMerge.exists_coeff_ne_zero`: Internal Merge is given by the removal
  of a term followed by a Merge.

## Implementation notes

Marcolli, Chomsky, and Berwick define the operator with deletion, and obtain the coproduct for
deletion from the one for contraction by a projection of what is left. The same projection is
defined here for every residue.

They write the operator as a composite of the coproduct, a projection to the terms with the two
objects on the left, a map that grafts these under a new root, and the product. The projection and
the grafting are one linear map here, since the grafting is only applied to the two objects.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

open TensorProduct

variable {α : Type*}

namespace Workspace

open SyntacticObject

/-! ### What can be taken out of a workspace -/

section Extractions

variable (ρ : Residue α)

/-- What is left of an object, as a workspace with at most one member. -/
def ofWithOne : WithOne (SyntacticObject α) → Workspace α := WithOne.recOneCoe 0 ({·})

@[simp] theorem ofWithOne_one : ofWithOne (1 : WithOne (SyntacticObject α)) = 0 := rfl

@[simp] theorem ofWithOne_coe (x : SyntacticObject α) : ofWithOne (x : WithOne _) = {x} := rfl

/-- What can be taken out of an object, each time with what is left: the object itself, and the
terms removed by each of its cuts. -/
def objectExtractions (T : SyntacticObject α) : Multiset (Workspace α × Workspace α) :=
  ({T}, 0) ::ₘ (cuts Cut.whole (Cut.none T)).map fun p ↦
    (p.1.map Cut.whole, ofWithOne (Cut.remainder ρ p.2))

instance : LeftCommutative fun (T : SyntacticObject α) (s : Multiset (Workspace α × Workspace α)) ↦
    (objectExtractions ρ T ×ˢ s).map fun p ↦ p.1 + p.2 where
  left_comm T T' s := by
    simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.map_map,
      Function.comp_def]
    rw [Multiset.bind_bind]
    simp only [add_left_comm]

/-- What can be taken out of a workspace, each time with what is left. The members are taken apart
independently. -/
def extractions (V : Workspace α) : Multiset (Workspace α × Workspace α) :=
  V.foldr (fun T s ↦ (objectExtractions ρ T ×ˢ s).map fun p ↦ p.1 + p.2) {0}

@[simp] theorem extractions_zero : extractions ρ 0 = {0} := rfl

@[simp] theorem extractions_cons (T : SyntacticObject α) (V : Workspace α) :
    extractions ρ (T ::ₘ V) = (objectExtractions ρ T ×ˢ extractions ρ V).map fun p ↦ p.1 + p.2 :=
  Multiset.foldr_cons ..

variable {ρ} {E F V W R S N : Workspace α} {T x y : SyntacticObject α}

theorem mem_objectExtractions_iff : (F, R) ∈ objectExtractions ρ T ↔
    F = {T} ∧ R = 0 ∨
      ∃ u : Cut α, (∀ z, u ≠ .mark z) ∧ u.whole = T ∧ u.removed = F ∧
        ofWithOne (u.remainder ρ) = R := by
  rw [objectExtractions, Multiset.mem_cons, Prod.mk.injEq, Multiset.mem_map]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨G, u⟩, h, h'⟩
    obtain ⟨hu, rfl, rfl⟩ := mem_cuts_none_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact ⟨u, hu, rfl, by simp, rfl⟩
  · rintro ⟨u, hu, rfl, rfl, rfl⟩
    exact ⟨(u.removed.map Cut.none, u), mem_cuts_none_iff.2 ⟨hu, rfl, rfl⟩, by simp⟩

theorem mem_extractions_cons_iff : (F, R) ∈ extractions ρ (T ::ₘ V) ↔
    ∃ F₁ R₁ F₂ R₂, (F₁, R₁) ∈ objectExtractions ρ T ∧ (F₂, R₂) ∈ extractions ρ V ∧
      F₁ + F₂ = F ∧ R₁ + R₂ = R := by
  simp [and_assoc]

/-- A cut that leaves nothing marks both daughters, or removes more than two terms. -/
private theorem eq_mul_of_remainder_eq_one {u : Cut α} (hu : ∀ z, u ≠ .mark z)
    (h : u.remainder ρ = 1) :
    (∃ a b, u = .mark a * .mark b ∧ ρ a = 1 ∧ ρ b = 1) ∨ 2 < (Cut.removed u).card := by
  induction u using FreeCommMagma.inductionOn with
  | of a =>
    cases a with
    | inl a => exact absurd h WithOne.coe_ne_one
    | inr z => exact absurd rfl (hu z)
  | mul u v hu' hv' =>
    have hmul : Cut.remainder ρ u = 1 ∧ Cut.remainder ρ v = 1 := by
      rw [map_mul] at h
      revert h
      cases Cut.remainder ρ u using WithOne.cases_on <;>
        cases Cut.remainder ρ v using WithOne.cases_on <;> simp [← WithOne.coe_mul]
    have hc {u : Cut α} (ih : (∀ z, u ≠ .mark z) → Cut.remainder ρ u = 1 →
        (∃ a b, u = .mark a * .mark b ∧ ρ a = 1 ∧ ρ b = 1) ∨ 2 < (Cut.removed u).card)
        (h : Cut.remainder ρ u = 1) :
        (∃ a, u = .mark a ∧ ρ a = 1) ∨ 2 ≤ (Cut.removed u).card := by
      by_cases hz : ∀ z, u ≠ .mark z
      · rcases ih hz h with ⟨a, b, rfl, -, -⟩ | h
        · exact .inr (by simp)
        · exact .inr h.le
      · push Not at hz
        obtain ⟨z, rfl⟩ := hz
        exact .inl ⟨z, rfl, h⟩
    rw [Cut.removed_mul, Multiset.card_add]
    rcases hc hu' hmul.1 with ⟨a, rfl, ha⟩ | h₁ <;> rcases hc hv' hmul.2 with ⟨b, rfl, hb⟩ | h₂
    · exact .inl ⟨a, b, rfl, ha, hb⟩
    · exact .inr (by simp; omega)
    · exact .inr (by simp; omega)
    · exact .inr (by omega)

/-- At most two objects are taken out of a workspace in one of two ways. Some are members, and the
others are removed from the other members. Or they are the daughters of a member of which nothing is
left. -/
private theorem cases_of_mem_extractions (h : (F, R) ∈ extractions ρ V) :
    (∃ P E U, P + E = F ∧ P + U = V ∧ IsCut ρ E U R) ∨
      (∃ a b, F = {a, b} ∧ ρ a = 1 ∧ ρ b = 1 ∧ V = (a * b) ::ₘ R) ∨ 2 < F.card := by
  induction V using Multiset.induction_on generalizing F R with
  | empty =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.1 h)
    exact .inl ⟨0, 0, 0, rfl, rfl, .zero⟩
  | cons T V ih =>
    obtain ⟨F₁, R₁, F₂, R₂, h₁, h₂, rfl, rfl⟩ := mem_extractions_cons_iff.1 h
    rcases mem_objectExtractions_iff.1 h₁ with ⟨rfl, rfl⟩ | ⟨u, hu, rfl, rfl, rfl⟩
    · rcases ih h₂ with ⟨P, E, U, rfl, rfl, hc⟩ | ⟨a, b, rfl, -, -, -⟩ | h
      · exact .inl ⟨T ::ₘ P, E, U, by simp, by simp, by simpa using hc⟩
      · exact .inr (.inr (by simp))
      · exact .inr (.inr (by simp; omega))
    · cases hr : Cut.remainder ρ u using WithOne.cases_on with
      | one =>
        rcases eq_mul_of_remainder_eq_one hu hr with ⟨a, b, rfl, ha, hb⟩ | h
        · rcases Multiset.empty_or_exists_mem F₂ with rfl | ⟨z, hz⟩
          · refine .inr (.inl ⟨a, b, by simp, ha, hb, ?_⟩)
            rcases ih h₂ with ⟨P, E, U, hPE, rfl, hc⟩ | ⟨a, b, h, -⟩ | h
            · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 hPE
              simp [isCut_zero_iff.1 hc]
            · simpa using congrArg Multiset.card h
            · simp at h
          · have := Multiset.card_pos_iff_exists_mem.2 ⟨z, hz⟩
            exact .inr (.inr (by simp; omega))
        · exact .inr (.inr (by rw [Multiset.card_add]; omega))
      | coe S =>
        have hS : SyntacticObject.IsCut ρ (Cut.removed u) (Cut.whole u) S := ⟨u, hu, rfl, rfl, hr⟩
        rcases ih h₂ with ⟨P, E, U, rfl, rfl, hc⟩ | ⟨a, b, rfl, ha, hb, rfl⟩ | h
        · refine .inl ⟨P, Cut.removed u + E, Cut.whole u ::ₘ U, add_left_comm .., by simp, ?_⟩
          simpa using IsCut.cons hS hc
        · rcases Multiset.empty_or_exists_mem (Cut.removed u) with h0 | ⟨z, hz⟩
          · rw [h0, SyntacticObject.isCut_zero_iff] at hS
            subst hS
            refine .inr (.inl ⟨a, b, by simp [h0], ha, hb, ?_⟩)
            simp [Multiset.cons_swap]
          · have := Multiset.card_pos_iff_exists_mem.2 ⟨z, hz⟩
            exact .inr (.inr (by simp; omega))
        · exact .inr (.inr (by rw [Multiset.card_add]; omega))

/-- What a cut removes from a workspace can be taken out of it. -/
theorem IsCut.mem_extractions (h : IsCut ρ E W R) : (E, R) ∈ extractions ρ W := by
  induction h with
  | zero => exact Multiset.mem_singleton_self _
  | @cons F E W R T S h _ ih =>
    obtain ⟨u, hu, rfl, rfl, hS⟩ := h
    exact mem_extractions_cons_iff.2 ⟨_, {S}, _, _,
      mem_objectExtractions_iff.2 (.inr ⟨u, hu, rfl, rfl, by rw [hS, ofWithOne_coe]⟩), ih, rfl, rfl⟩

/-- Members can be taken out along with what a cut removes from the others. -/
theorem mem_extractions_add (P : Workspace α) (h : (E, R) ∈ extractions ρ W) :
    (P + E, R) ∈ extractions ρ (P + W) := by
  induction P using Multiset.induction_on with
  | empty => simpa using h
  | cons T P ih =>
    rw [Multiset.cons_add, Multiset.cons_add]
    exact mem_extractions_cons_iff.2 ⟨{T}, 0, _, _,
      mem_objectExtractions_iff.2 (.inl ⟨rfl, rfl⟩), ih, rfl, zero_add _⟩

/-- One object is taken out of a workspace as a member or as a term of a member. -/
theorem singleton_mem_extractions_iff : ({x}, R) ∈ extractions ρ V ↔
    V = x ::ₘ R ∨ IsCut ρ {x} V R := by
  constructor
  · intro h
    rcases cases_of_mem_extractions h with ⟨P, E, U, hPE, rfl, hc⟩ | ⟨a, b, h, -⟩ | h
    · rcases Multiset.add_eq_singleton hPE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (by simpa using hc)
      · exact .inl (by simp [isCut_zero_iff.1 hc])
    · simpa using congrArg Multiset.card h
    · simp at h
  · rintro (rfl | h)
    · simpa using mem_extractions_add {x} (IsCut.refl (ρ := ρ) R).mem_extractions
    · exact h.mem_extractions

/-- Two objects are taken out of a workspace as members or as terms of members, or as the daughters
of a member of which nothing is left. -/
theorem pair_mem_extractions_iff : ({x, y}, R) ∈ extractions ρ V ↔
    (∃ P E U, P + E = {x, y} ∧ P + U = V ∧ IsCut ρ E U R) ∨
      ρ x = 1 ∧ ρ y = 1 ∧ V = (x * y) ::ₘ R := by
  constructor
  · intro h
    rcases cases_of_mem_extractions h with h | ⟨a, b, hab, ha, hb, rfl⟩ | h
    · exact .inl h
    · right
      rcases Multiset.cons_eq_cons.1 (show x ::ₘ {y} = a ::ₘ {b} from hab) with
        ⟨rfl, hy⟩ | ⟨-, t, h₁, h₂⟩
      · obtain rfl := Multiset.singleton_inj.1 hy
        exact ⟨ha, hb, rfl⟩
      · obtain rfl : t = 0 := by simpa using congrArg Multiset.card h₁
        obtain rfl := Multiset.singleton_inj.1 h₁
        obtain rfl := Multiset.singleton_inj.1 h₂
        exact ⟨hb, ha, by rw [mul_comm]⟩
    · simp at h
  · rintro (⟨P, E, U, h, rfl, hc⟩ | ⟨hx, hy, rfl⟩)
    · exact h ▸ mem_extractions_add P hc.mem_extractions
    · refine mem_extractions_cons_iff.2 ⟨{x, y}, 0, 0, R, mem_objectExtractions_iff.2 (.inr
        ⟨.mark x * .mark y, Cut.mul_ne_mark _ _, rfl, ?_, ?_⟩), (IsCut.refl R).mem_extractions,
        add_zero _, zero_add _⟩
      · rw [Cut.removed_mul]; rfl
      · rw [map_mul, Cut.remainder_inr, Cut.remainder_inr, hx, hy]; rfl

end Extractions

/-! ### The operators -/

variable (R : Type*) [CommSemiring R] (ρ : Residue α)

/-- The coproduct in which a term that is removed leaves its residue. It is the coproduct on cuts,
followed by the map that sends a cut to its remainder on the right. -/
noncomputable def residueCoproduct : MvPolynomial (SyntacticObject α) R →ₐ[R]
    MvPolynomial (SyntacticObject α) R ⊗[R] MvPolynomial (SyntacticObject α) R :=
  (Algebra.TensorProduct.map (MvPolynomial.rename Cut.whole)
    (MvPolynomial.aeval fun u ↦ toPoly R (ofWithOne (Cut.remainder ρ u)))).comp
      ((coproduct R Cut.whole).comp (MvPolynomial.rename Cut.none))

private theorem rename_toPoly {β : Type*} (f : SyntacticObject α → SyntacticObject β)
    (V : Workspace α) : MvPolynomial.rename f (toPoly R V) = toPoly R (V.map f) := by
  simp [toPoly, map_multiset_prod, Multiset.map_map]

theorem residueCoproduct_X (T : SyntacticObject α) : residueCoproduct R ρ (.X T) =
    ((objectExtractions ρ T).map fun p ↦ toPoly R p.1 ⊗ₜ[R] toPoly R p.2).sum := by
  simp [residueCoproduct, objectExtractions, map_multiset_sum, Multiset.map_map, rename_toPoly]

/-- The coproduct of a workspace is the sum of what can be taken out of it, each time with what is
left. -/
theorem residueCoproduct_toPoly (V : Workspace α) : residueCoproduct R ρ (toPoly R V) =
    ((extractions ρ V).map fun p ↦ toPoly R p.1 ⊗ₜ[R] toPoly R p.2).sum := by
  induction V using Multiset.induction_on with
  | empty => simp [Algebra.TensorProduct.one_def]
  | cons T V ih =>
    rw [toPoly_cons, map_mul, ih, residueCoproduct_X, extractions_cons]
    simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.sum_bind,
      Multiset.map_map, ← Multiset.sum_map_mul_right]
    refine congrArg _ (Multiset.map_congr rfl fun p _ ↦ ?_)
    rw [← Multiset.sum_map_mul_left]
    simp [Function.comp_def]

open scoped Classical in
/-- The operator that takes the objects `S` out of a workspace and adds the objects `N` to what is
left. -/
noncomputable def replaceOperator (S N : Workspace α) :
    MvPolynomial (SyntacticObject α) R →ₗ[R] MvPolynomial (SyntacticObject α) R :=
  LinearMap.mul' R _ ∘ₗ
    TensorProduct.map ((MvPolynomial.lcoeff R (Multiset.toFinsupp S)).smulRight (toPoly R N)) .id ∘ₗ
      (residueCoproduct R ρ).toLinearMap

/-- Merge of `x` and `y`, which takes them out of a workspace and adds the object they form. -/
noncomputable def mergeOperator (x y : SyntacticObject α) :
    MvPolynomial (SyntacticObject α) R →ₗ[R] MvPolynomial (SyntacticObject α) R :=
  replaceOperator R ρ {x, y} {x * y}

/-- The removal of `x`, which takes it out of a workspace and adds it as a member. -/
noncomputable def removeOperator (x : SyntacticObject α) :
    MvPolynomial (SyntacticObject α) R →ₗ[R] MvPolynomial (SyntacticObject α) R :=
  replaceOperator R ρ {x} {x}

theorem mergeOperator_comm (x y : SyntacticObject α) :
    mergeOperator R ρ x y = mergeOperator R ρ y x := by
  rw [mergeOperator, mergeOperator, Multiset.pair_comm, mul_comm]

section Coeff

open scoped Classical

theorem toPoly_eq_monomial (V : Workspace α) :
    toPoly R V = MvPolynomial.monomial (Multiset.toFinsupp V) 1 := by
  induction V using Multiset.induction_on with
  | empty => simp
  | cons x V ih =>
    rw [toPoly_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]

theorem coeff_toPoly (V W : Workspace α) :
    (toPoly R V).coeff (Multiset.toFinsupp W) = if V = W then 1 else 0 := by
  simp [toPoly_eq_monomial, MvPolynomial.coeff_monomial, eq_comm]

/-- The value of an operator at a workspace is the sum of the workspaces it gives. -/
theorem replaceOperator_toPoly (S N V : Workspace α) : replaceOperator R ρ S N (toPoly R V) =
    ((((extractions ρ V).filter fun p ↦ p.1 = S).map fun p ↦ N + p.2).map (toPoly R)).sum := by
  simp only [replaceOperator, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    residueCoproduct_toPoly, map_multiset_sum, Multiset.map_map, Function.comp_def,
    TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.smulRight_apply,
    MvPolynomial.lcoeff_apply, coeff_toPoly, LinearMap.id_apply]
  induction extractions ρ V using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : p.1 = S <;> simp [h]

/-- The coefficient of a workspace counts the ways in which the operator gives it. -/
theorem coeff_replaceOperator (S N V W : Workspace α) :
    (replaceOperator R ρ S N (toPoly R V)).coeff (Multiset.toFinsupp W) =
      (((extractions ρ V).filter fun p ↦ p.1 = S).map fun p ↦ N + p.2).count W := by
  rw [replaceOperator_toPoly]
  induction ((extractions ρ V).filter fun p ↦ p.1 = S).map fun p ↦ N + p.2
    using Multiset.induction_on with
  | empty => simp
  | cons U s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, add_apply, ih,
      coeff_toPoly, Multiset.count_cons, Nat.cast_add, add_comm]
    simp [eq_comm]

variable [CharZero R] {R ρ} {V W : Workspace α} {x y : SyntacticObject α}

theorem coeff_replaceOperator_ne_zero_iff {S N : Workspace α} :
    (replaceOperator R ρ S N (toPoly R V)).coeff (Multiset.toFinsupp W) ≠ 0 ↔
      ∃ U, (S, U) ∈ extractions ρ V ∧ W = N + U := by
  rw [coeff_replaceOperator, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Multiset.count_pos]
  simp [eq_comm, and_comm]

/-- The workspaces that the operator gives are those that the relation of Merge gives, and the
workspace itself if it has the object `x * y` and both `x` and `y` leave nothing. -/
theorem coeff_mergeOperator_ne_zero_iff :
    (mergeOperator R ρ x y (toPoly R V)).coeff (Multiset.toFinsupp W) ≠ 0 ↔
      (∃ P E U S, P + E = {x, y} ∧ P + U = V ∧ IsCut ρ E U S ∧ W = (x * y) ::ₘ S) ∨
        ρ x = 1 ∧ ρ y = 1 ∧ x * y ∈ V ∧ W = V := by
  rw [mergeOperator, coeff_replaceOperator_ne_zero_iff]
  simp only [pair_mem_extractions_iff, Multiset.singleton_add]
  constructor
  · rintro ⟨S, ⟨P, E, U, h, hV, hc⟩ | ⟨hx, hy, rfl⟩, rfl⟩
    · exact .inl ⟨P, E, U, S, h, hV, hc, rfl⟩
    · exact .inr ⟨hx, hy, Multiset.mem_cons_self _ _, rfl⟩
  · rintro (⟨P, E, U, S, h, hV, hc, rfl⟩ | ⟨hx, hy, h, rfl⟩)
    · exact ⟨S, .inl ⟨P, E, U, h, hV, hc⟩, rfl⟩
    · obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem h
      exact ⟨S, .inr ⟨hx, hy, rfl⟩, rfl⟩

/-- The workspaces that the Merge of some two objects gives are those of one application of Merge,
and the workspace itself if it has an object whose daughters both leave nothing. -/
theorem exists_coeff_mergeOperator_ne_zero_iff :
    (∃ x y, (mergeOperator R ρ x y (toPoly R V)).coeff (Multiset.toFinsupp W) ≠ 0) ↔
      (∃ E, MergeStep ρ E V W) ∨ W = V ∧ ∃ x y, ρ x = 1 ∧ ρ y = 1 ∧ x * y ∈ V := by
  simp only [coeff_mergeOperator_ne_zero_iff]
  constructor
  · rintro ⟨x, y, ⟨P, E, U, S, h, rfl, hc, rfl⟩ | ⟨hx, hy, h, rfl⟩⟩
    · exact .inl ⟨E, .merge h hc⟩
    · exact .inr ⟨rfl, x, y, hx, hy, h⟩
  · rintro (⟨E, h⟩ | ⟨rfl, x, y, hx, hy, h⟩)
    · obtain @⟨P, E, U, S, x, y, hxy, hc⟩ := h
      exact ⟨x, y, .inl ⟨P, E, U, S, hxy, rfl, hc, rfl⟩⟩
    · exact ⟨x, y, .inr ⟨hx, hy, h, rfl⟩⟩

/-- The removal of an object gives the workspace itself if the object is a member, and otherwise
adds it to what is left when it is removed from a member. -/
theorem coeff_removeOperator_ne_zero_iff :
    (removeOperator R ρ x (toPoly R V)).coeff (Multiset.toFinsupp W) ≠ 0 ↔
      x ∈ V ∧ W = V ∨ ∃ U, IsCut ρ {x} V U ∧ W = x ::ₘ U := by
  rw [removeOperator, coeff_replaceOperator_ne_zero_iff]
  simp only [singleton_mem_extractions_iff, Multiset.singleton_add]
  constructor
  · rintro ⟨U, rfl | h, rfl⟩
    · exact .inl ⟨Multiset.mem_cons_self _ _, rfl⟩
    · exact .inr ⟨U, h, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨U, h, rfl⟩)
    · obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem h
      exact ⟨U, .inl rfl, rfl⟩
    · exact ⟨U, .inr h, rfl⟩

/-- A workspace that one operator gives from a workspace that another gives has a coefficient in the
value of their composite. -/
private theorem coeff_comp_ne_zero {S N S' N' U : Workspace α}
    (h : (replaceOperator R ρ S N (toPoly R V)).coeff (Multiset.toFinsupp U) ≠ 0)
    (h' : (replaceOperator R ρ S' N' (toPoly R U)).coeff (Multiset.toFinsupp W) ≠ 0) :
    ((replaceOperator R ρ S' N' ∘ₗ replaceOperator R ρ S N) (toPoly R V)).coeff
      (Multiset.toFinsupp W) ≠ 0 := by
  rw [coeff_replaceOperator, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Multiset.count_pos] at h
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h
  have hn (s : Multiset (Workspace α)) : ∃ n : ℕ,
      (replaceOperator R ρ S' N' (s.map (toPoly R)).sum).coeff (Multiset.toFinsupp W) = n := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | cons U s ih =>
      obtain ⟨n, hn⟩ := ih
      rw [Multiset.map_cons, Multiset.sum_cons, map_add, AddMonoidAlgebra.coeff_add, add_apply, hn,
        coeff_replaceOperator]
      exact ⟨_, (Nat.cast_add _ _).symm⟩
  obtain ⟨n, hn⟩ := hn s
  rw [LinearMap.comp_apply, replaceOperator_toPoly, hs, Multiset.map_cons, Multiset.sum_cons,
    map_add, AddMonoidAlgebra.coeff_add, add_apply, hn]
  rw [coeff_replaceOperator] at h' ⊢
  rw [← Nat.cast_add, Nat.cast_ne_zero]
  have := Nat.cast_ne_zero.1 h'
  omega

/-- Internal Merge is given by the removal of a term followed by its Merge with what is left. -/
theorem InternalMerge.exists_coeff_ne_zero (h : InternalMerge ρ V W) :
    ∃ x y, ((mergeOperator R ρ x y ∘ₗ removeOperator R ρ x) (toPoly R V)).coeff
      (Multiset.toFinsupp W) ≠ 0 := by
  obtain @⟨U, x, T, S, h⟩ := h
  refine ⟨x, S, coeff_comp_ne_zero (U := x ::ₘ S ::ₘ U) ?_ ?_⟩
  · exact coeff_removeOperator_ne_zero_iff.2
      (.inr ⟨S ::ₘ U, isCut_singleton_iff.2 ⟨T, S, U, h, rfl, rfl⟩, rfl⟩)
  · exact coeff_mergeOperator_ne_zero_iff.2
      (.inl ⟨{x, S}, 0, U, U, add_zero _, by simp, .refl U, rfl⟩)

end Coeff

end Workspace

end Minimalist
