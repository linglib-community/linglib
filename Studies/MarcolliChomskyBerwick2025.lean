/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Linglib.Syntax.Minimalist.Workspace.MergeOperator

/-!
# Marcolli, Chomsky, and Berwick (2025): Mathematical Structure of Syntactic Merge

Marcolli, Chomsky, and Berwick describe Merge by the algebra of workspaces. The product of two
workspaces puts them together, and the coproduct lists the accessible terms that can be taken out of
a workspace, each time with what is left. A term that is taken out leaves a trace under contraction
and nothing under deletion. Merge of two objects is an operator that applies the coproduct for
deletion, selects the terms with the two objects on the left, and joins them.

The coproduct of *{eaten, {the, apple}}* for deletion has eleven terms, and the operator for *eaten*
and *{the, apple}* forms this object from the workspace of the two. The workspaces that the
operators for deletion give are those of one application of Merge, and any workspace that has an
object with two daughters is also given by the operator for these, from itself.

The coproduct for contraction makes the formal sums of workspaces a bialgebra when the label of a
trace is the whole term removed, and it adds up the numbers of edges on the two sides. An object
with one leaf has no edges, and it is primitive. The counit is zero on it, so the counit is not
defined on the quotient that identifies every such object with the unit. The number of leaves does
not add up. What is removed and what is left have together one leaf more for each term removed,
which is its trace.

The coproduct for deletion is not coassociative. On an object with two leaves, one term occurs twice
in one of the iterated coproducts and once in the other. It has no counit on the right either,
since taking out both daughters leaves nothing, as taking out the object does.

Late Merge inserts an object at an edge of another, and the insertions of one object into another
give a bracket. The product of linear functionals that is dual to the coproduct for contraction
gives another. Two objects without traces have the zero bracket for the dual product on every
object, because what is left after a contraction has a trace. Their bracket for insertion need not
be zero, so the map that sends an object to its dual functional does not preserve brackets.

## Implementation notes

The coproduct for contraction is the one of `Minimalist.CutAlgebra`, which has objects with traces
among its generators and a label for every removed term, as coassociativity requires. The book
defines the label of a term without traces, and the two labels agree there.

The book identifies the Lie algebra of insertions with the primitive elements of the dual by sending
each object to its dual functional. What is shown here is about this map. Whether the two Lie
algebras are isomorphic in another way is not addressed.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace MarcolliChomskyBerwick2025

open Minimalist SyntacticObject Workspace TensorProduct

variable {α : Type*}

/-! ### The coproduct and Merge for *eaten the apple* -/

-- §1.2: what can be taken out of `{α, {β, γ}}` under deletion, each time with what is left.
theorem objectExtractions_deletion (a b c : α) :
    objectExtractions .deletion (leaf a * (leaf b * leaf c)) =
      {({leaf a * (leaf b * leaf c)}, 0), ({leaf a, leaf b * leaf c}, 0),
        ({leaf a, leaf b, leaf c}, 0), ({leaf a, leaf b}, {leaf c}), ({leaf a, leaf c}, {leaf b}),
        ({leaf a}, {leaf b * leaf c}), ({leaf b * leaf c}, {leaf a}), ({leaf b, leaf c}, {leaf a}),
        ({leaf b}, {leaf a * leaf c}), ({leaf c}, {leaf a * leaf b}),
        (0, {leaf a * (leaf b * leaf c)})} :=
  rfl

-- §1.3.4: Merge of *eaten* and *{the, apple}* forms *{eaten, {the, apple}}*, with coefficient
-- one.
theorem mergeOperator_eaten (R : Type*) [CommSemiring R] (a b c : α) :
    mergeOperator R .deletion (leaf a) (leaf b * leaf c) (toPoly R {leaf a, leaf b * leaf c}) =
      .X (leaf a * (leaf b * leaf c)) := by
  classical
  have h : extractions .deletion ({leaf a, leaf b * leaf c} : Workspace α) =
      ({leaf a, leaf b * leaf c}, 0) ::ₘ
        {({leaf a, leaf b, leaf c}, 0), ({leaf a, leaf b}, {leaf c}), ({leaf a, leaf c}, {leaf b}),
          ({leaf a}, {leaf b * leaf c}), ({leaf b * leaf c}, {leaf a}),
          ({leaf b, leaf c}, {leaf a}), ({leaf b}, {leaf a, leaf c}), ({leaf c}, {leaf a, leaf b}),
          (0, {leaf a, leaf b * leaf c})} := rfl
  have h₁ {W : Workspace α} (hW : W.card ≠ 2) : W ≠ {leaf a, leaf b * leaf c} := by
    rintro rfl
    simp at hW
  have h₂ (x y : α) : ({leaf x, leaf y} : Workspace α) ≠ {leaf a, leaf b * leaf c} := fun h ↦ by
    have : leaf b * leaf c ∈ ({leaf x, leaf y} : Workspace α) := h ▸ by simp
    simp [(FreeCommMagma.of_ne_mul _ _ _).symm] at this
  rw [mergeOperator, replaceOperator_toPoly, h, Multiset.filter_cons_of_pos _ (by rfl),
    Multiset.filter_eq_nil.2]
  · simp
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      first | exact h₂ _ _ | exact h₁ (by simp)

open scoped Classical in
/-- Lemma 1.3.6: the workspaces that the operators for deletion give are those of one application of
Merge, and the workspace itself if it has an object with two daughters. -/
theorem exists_coeff_mergeOperator_deletion_iff {R : Type*} [CommSemiring R] [CharZero R]
    {V W : Workspace α} :
    (∃ x y, (mergeOperator R .deletion x y (toPoly R V)).coeff (Multiset.toFinsupp W) ≠ 0) ↔
      (∃ E, MergeStep .deletion E V W) ∨ W = V ∧ ∃ x y : SyntacticObject α, x * y ∈ V := by
  simp [exists_coeff_mergeOperator_ne_zero_iff]

/-! ### Contraction -/

section Contraction

variable (R : Type*)

-- An object with one leaf is primitive.
theorem coproduct_leaf [CommSemiring R] (a : α) :
    coproduct R Cut.whole (.X (leaf (.inl a))) =
      .X (leaf (.inl a)) ⊗ₜ 1 + 1 ⊗ₜ .X (leaf (.inl a)) := by
  rw [coproduct_X, cuts_of]
  simp

/-- The counit is not defined on the quotient that identifies the objects with one leaf with the
unit. -/
theorem counit_not_factorsThrough [CommRing R] [Nontrivial R] [Nonempty α] :
    ¬ ∃ g : (MvPolynomial (Cut α) R ⧸
        Ideal.span (Set.range fun a : α ↦ 1 - MvPolynomial.X (leaf (.inl a)))) →ₐ[R] R,
      g.comp (Ideal.Quotient.mkₐ R _) = counit R := by
  rintro ⟨g, hg⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  have h := DFunLike.congr_fun hg (1 - MvPolynomial.X (leaf (.inl a)))
  have h0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span
    (Set.mem_range_self (f := fun a : α ↦ 1 - MvPolynomial.X (R := R) (leaf (.inl a) : Cut α)) a))
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h0, map_zero, map_sub, map_one, counit_X,
    sub_zero] at h
  exact zero_ne_one h

variable {ι : Type*} {l : SyntacticObject (α ⊕ ι) → ι}

/-- The number of edges of an object. -/
def edges : SyntacticObject α → ℕ :=
  FreeCommMagma.elim (fun _ ↦ 0) (fun _ _ m n ↦ m + n + 2) fun _ _ _ _ ↦ by omega

@[simp] theorem edges_of (a : α) : edges (FreeCommMagma.of a) = 0 := rfl

@[simp] theorem edges_mul (x y : SyntacticObject α) : edges (x * y) = edges x + edges y + 2 :=
  FreeCommMagma.elim_mul ..

/-- Lemma 1.2.10: under contraction the edges removed and the edges left are the edges of the
object. -/
theorem edges_add {T S : SyntacticObject (α ⊕ ι)} {F : Workspace (α ⊕ ι)}
    (h : (F, S) ∈ cuts l T) : (F.map edges).sum + edges S = edges T := by
  refine cuts_induction (C := fun T F S ↦ (F.map edges).sum + edges S = edges T) (by simp)
    (fun _ _ ↦ by simp) (fun h h' ↦ ?_) h
  simp only [Multiset.map_add, Multiset.sum_add, edges_mul]
  omega

-- §3.1.4: under contraction the leaves removed and the leaves left are one more than the leaves
-- of the object for each term removed.
theorem card_leaves_add {T S : SyntacticObject (α ⊕ ι)} {F : Workspace (α ⊕ ι)}
    (h : (F, S) ∈ cuts l T) : F.leaves.card + S.leaves.card = T.leaves.card + F.card := by
  refine cuts_induction
    (C := fun T F S ↦ F.leaves.card + S.leaves.card = T.leaves.card + F.card) (by simp)
    (fun _ _ ↦ by simp) (fun h h' ↦ ?_) h
  simp only [Workspace.leaves_add, leaves_mul, Multiset.card_add]
  omega

end Contraction

/-! ### Deletion -/

section Deletion

variable (ρ : Residue α)

/-- The terms of the coproduct applied to a workspace and then to what was taken out. -/
def iteratedLeft (V : Workspace α) : Multiset (Workspace α × Workspace α × Workspace α) :=
  (extractions ρ V).bind fun p ↦ (extractions ρ p.1).map fun q ↦ (q.1, q.2, p.2)

/-- The terms of the coproduct applied to a workspace and then to what was left. -/
def iteratedRight (V : Workspace α) : Multiset (Workspace α × Workspace α × Workspace α) :=
  (extractions ρ V).bind fun p ↦ (extractions ρ p.2).map fun q ↦ (p.1, q.1, q.2)

variable (R : Type*) [CommSemiring R]

/-- The polynomials on the syntactic objects. -/
local notation "𝓗" => MvPolynomial (SyntacticObject α) R

/-- A term of an iterated coproduct as an element of the threefold tensor product. -/
noncomputable def toTensor (p : Workspace α × Workspace α × Workspace α) : 𝓗 ⊗[R] (𝓗 ⊗[R] 𝓗) :=
  toPoly R p.1 ⊗ₜ (toPoly R p.2.1 ⊗ₜ toPoly R p.2.2)

theorem map_coproduct_id (V : Workspace α) :
    Algebra.TensorProduct.assoc R R R 𝓗 𝓗 𝓗 (Algebra.TensorProduct.map (residueCoproduct R ρ)
        (.id R 𝓗) (residueCoproduct R ρ (toPoly R V))) =
      ((iteratedLeft ρ V).map (toTensor R)).sum := by
  rw [residueCoproduct_toPoly, iteratedLeft, Multiset.map_bind, Multiset.sum_bind]
  simp only [map_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p _ ↦ ?_)
  have h := map_multiset_sum ((TensorProduct.mk R (𝓗 ⊗[R] 𝓗) 𝓗).flip (toPoly R p.2))
    ((extractions ρ p.1).map fun q ↦ toPoly R q.1 ⊗ₜ[R] toPoly R q.2)
  simp only [LinearMap.flip_apply, TensorProduct.mk_apply, Multiset.map_map] at h
  simp only [Function.comp_apply, Algebra.TensorProduct.map_tmul, residueCoproduct_toPoly,
    AlgHom.id_apply, h, map_multiset_sum, Multiset.map_map]
  rfl

theorem map_id_coproduct (V : Workspace α) :
    Algebra.TensorProduct.map (.id R 𝓗) (residueCoproduct R ρ) (residueCoproduct R ρ (toPoly R V)) =
      ((iteratedRight ρ V).map (toTensor R)).sum := by
  rw [residueCoproduct_toPoly, iteratedRight, Multiset.map_bind, Multiset.sum_bind]
  simp only [map_multiset_sum, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun p _ ↦ ?_)
  have h := map_multiset_sum (TensorProduct.mk R 𝓗 (𝓗 ⊗[R] 𝓗) (toPoly R p.1))
    ((extractions ρ p.2).map fun q ↦ toPoly R q.1 ⊗ₜ[R] toPoly R q.2)
  simp only [TensorProduct.mk_apply, Multiset.map_map] at h
  simp only [Function.comp_apply, Algebra.TensorProduct.map_tmul, residueCoproduct_toPoly,
    AlgHom.id_apply, h]
  rfl

/-- The coefficient of a term in the threefold tensor product. -/
noncomputable def coeff₃ [DecidableEq α] (p : Workspace α × Workspace α × Workspace α) :
    𝓗 ⊗[R] (𝓗 ⊗[R] 𝓗) →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (MvPolynomial.lcoeff R (Multiset.toFinsupp p.1))
    (LinearMap.mul' R R ∘ₗ TensorProduct.map (MvPolynomial.lcoeff R (Multiset.toFinsupp p.2.1))
      (MvPolynomial.lcoeff R (Multiset.toFinsupp p.2.2)))

-- The coefficient of a term in a sum of terms is the number of times it occurs.
theorem coeff₃_sum [DecidableEq α] (p : Workspace α × Workspace α × Workspace α)
    (s : Multiset (Workspace α × Workspace α × Workspace α)) :
    coeff₃ R p (s.map (toTensor R)).sum = s.count p := by
  have hc (V W : Workspace α) :
      (toPoly R V).coeff (Multiset.toFinsupp W) = if V = W then 1 else 0 := by
    convert coeff_toPoly R V W
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    obtain ⟨A, B, C⟩ := p
    obtain ⟨A', B', C'⟩ := q
    have h : coeff₃ R (A, B, C) (toTensor R (A', B', C')) =
        (if A' = A then 1 else 0) * ((if B' = B then 1 else 0) * if C' = C then 1 else 0) := by
      rw [← hc, ← hc, ← hc]; rfl
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, ih, h, Multiset.count_cons, Nat.cast_add,
      add_comm]
    congr 1
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_zero_mul_ite_zero, ite_zero_mul_ite_zero,
      mul_one, mul_one]
    exact if_congr (by simp [eq_comm]) rfl rfl

set_option maxRecDepth 100000 in
/-- Lemma 1.2.12: the coproduct for deletion is not coassociative. In `{α, β}` the term `α ⊗ β ⊗ 1`
has multiplicity two when what was taken out is taken apart again, and one when what was left is. -/
theorem not_coassoc_deletion [CharZero R] :
    (Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
        ((Algebra.TensorProduct.map (residueCoproduct R (.deletion : Residue (Fin 2)))
          (.id R _)).comp (residueCoproduct R .deletion)) ≠
      (Algebra.TensorProduct.map (.id R _) (residueCoproduct R .deletion)).comp
        (residueCoproduct R .deletion) := by
  intro h
  let V : Workspace (Fin 2) := {leaf 0 * leaf 1}
  let p : Workspace (Fin 2) × Workspace (Fin 2) × Workspace (Fin 2) := ({leaf 0}, {leaf 1}, 0)
  have h' := congrArg (coeff₃ R p) ((map_coproduct_id .deletion R V).symm.trans
    ((DFunLike.congr_fun h (toPoly R V)).trans (map_id_coproduct .deletion R V)))
  rw [coeff₃_sum, coeff₃_sum, Nat.cast_inj,
    show (iteratedLeft .deletion V).count p = 2 by decide,
    show (iteratedRight .deletion V).count p = 1 by decide] at h'
  exact absurd h' (by decide)

-- Under deletion the coefficient of the empty workspace on the right has the two daughters of
-- `{α, β}` beside the object itself.
theorem counit_deletion (a b : α) :
    Algebra.TensorProduct.rid R R 𝓗 (Algebra.TensorProduct.map (.id R 𝓗) (MvPolynomial.aeval 0)
        (residueCoproduct R .deletion (.X (leaf a * leaf b)))) =
      .X (leaf a * leaf b) + .X (leaf a) * .X (leaf b) := by
  rw [residueCoproduct_X, show objectExtractions .deletion (leaf a * leaf b) =
    {({leaf a * leaf b}, 0), ({leaf a, leaf b}, 0), ({leaf a}, {leaf b}), ({leaf b}, {leaf a}),
      (0, {leaf a * leaf b})} from rfl]
  simp

end Deletion

/-! ### Insertion and the dual product -/

section Insertion

/-- Definition 1.7.1: the insertions of `S` into an object, one for each edge. -/
def insertions (S : SyntacticObject α) : SyntacticObject α → Multiset (SyntacticObject α) :=
  FreeCommMagma.elim (fun _ ↦ 0)
    (fun x y s t ↦ {(x * S) * y, x * (y * S)} + (s.map (· * y) + t.map (x * ·)))
    fun x y s t ↦ by
      rw [add_comm (s.map _), Multiset.pair_comm]
      simp only [mul_comm]

-- An object without traces is not what is left when something is removed by contraction.
theorem eq_zero_of_mem_cuts {ι : Type*} {l : SyntacticObject (α ⊕ ι) → ι}
    {T : SyntacticObject (α ⊕ ι)} {F : Workspace (α ⊕ ι)} {y : SyntacticObject α}
    (h : (F, FreeCommMagma.map Sum.inl y) ∈ cuts l T) : F = 0 := by
  have key := cuts_induction
    (C := fun _ F S ↦ F.card ≤ (S.leaves.filterMap Sum.getRight?).card) (by simp)
    (fun _ _ ↦ le_refl 1) (fun h h' ↦ by
      rw [leaves_mul, Multiset.filterMap_add, Multiset.card_add, Multiset.card_add]
      exact add_le_add h h') h
  have h0 : (SyntacticObject.leaves (FreeCommMagma.map (Sum.inl : α → α ⊕ ι) y)).filterMap
      Sum.getRight? = 0 := by
    clear key h
    induction y using FreeCommMagma.inductionOn with
    | of a => rfl
    | mul x y hx hy => rw [map_mul, leaves_mul, Multiset.filterMap_add, hx, hy, add_zero]
  rw [h0] at key
  simpa using key

variable (R : Type*) [CommRing R]

/-- The linear functional dual to an object. -/
noncomputable def dual (x : Cut α) : WithConv (CutAlgebra R α →ₗ[R] R) :=
  .toConv (MvPolynomial.lcoeff R (Finsupp.single x 1))

open scoped Classical in
-- The dual product of two objects at an object counts the cuts that take out the first and leave
-- the second.
theorem dual_mul_dual_apply (x y T : Cut α) :
    (dual R x * dual R y) (MvPolynomial.X T : MvPolynomial (Cut α) R) =
      ((cuts Cut.whole T).count ({x}, y) : R) := by
  have hX (x y : Cut α) : MvPolynomial.lcoeff R (Finsupp.single x 1) (.X y) =
      if y = x then (1 : R) else 0 := by
    simp [MvPolynomial.coeff_X, Finsupp.single_left_inj, eq_comm]
  have hp (x : Cut α) (W : Workspace (α ⊕ SyntacticObject α)) :
      MvPolynomial.lcoeff R (Finsupp.single x 1) (toPoly R W) =
        if W = {x} then (1 : R) else 0 :=
    (congrArg (toPoly R W).coeff (@Multiset.toFinsupp_singleton _ (_) x).symm).trans
      ((coeff_toPoly R W {x}).trans (by congr))
  have h1 : MvPolynomial.lcoeff R (Finsupp.single y 1) 1 = (0 : R) := by
    simp [MvPolynomial.coeff_one]
  rw [LinearMap.convMul_apply, CutAlgebra.comul_eq, coproduct_X]
  change LinearMap.mul' R R (TensorProduct.map (MvPolynomial.lcoeff R (Finsupp.single x 1))
    (MvPolynomial.lcoeff R (Finsupp.single y 1)) _) = _
  rw [map_add, map_add, TensorProduct.map_tmul, h1, TensorProduct.tmul_zero, map_zero, zero_add]
  induction cuts Cut.whole T using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    obtain ⟨F, S⟩ := q
    rw [Multiset.map_cons, Multiset.sum_cons, map_add, map_add, ih, TensorProduct.map_tmul,
      LinearMap.mul'_apply, hp, hX, Multiset.count_cons, Nat.cast_add, add_comm, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, ite_zero_mul_ite_zero, mul_one]
    congr 1
    exact if_congr (by simp [eq_comm]) rfl rfl

-- The dual product of two objects without traces is zero on every object.
theorem dual_mul_dual (x y : SyntacticObject α) (T : Cut α) :
    (dual R (Cut.none x) * dual R (Cut.none y)) (MvPolynomial.X T : MvPolynomial (Cut α) R) =
      0 := by
  classical
  rw [dual_mul_dual_apply, Multiset.count_eq_zero.2 fun h ↦ ?_, Nat.cast_zero]
  simpa using eq_zero_of_mem_cuts h

set_option maxRecDepth 100000 in
/-- Lemma 1.7.3: the bracket of the dual functionals of `{α, β}` and `{γ, δ}` is zero on
`{α, {β, {γ, δ}}}`, where the bracket for insertion is one. -/
theorem dual_bracket_ne_insertion [Nontrivial R] :
    ∃ x y T : SyntacticObject (Fin 4),
      (dual R (Cut.none x) * dual R (Cut.none y) - dual R (Cut.none y) * dual R (Cut.none x))
          (MvPolynomial.X (Cut.none T) : MvPolynomial (Cut (Fin 4)) R) = 0 ∧
        ((insertions x y).count T : R) - (insertions y x).count T = 1 := by
  refine ⟨leaf 2 * leaf 3, leaf 0 * leaf 1, leaf 0 * (leaf 1 * (leaf 2 * leaf 3)), ?_, ?_⟩
  · have h := dual_mul_dual R (leaf 2 * leaf 3 : SyntacticObject (Fin 4)) (leaf 0 * leaf 1)
    have h' := dual_mul_dual R (leaf 0 * leaf 1 : SyntacticObject (Fin 4)) (leaf 2 * leaf 3)
    exact (congrArg₂ (· - ·) (h _) (h' _)).trans (sub_zero 0)
  · rw [show (insertions (leaf 2 * leaf 3) (leaf 0 * leaf 1)).count
        (leaf 0 * (leaf 1 * (leaf 2 * leaf 3)) : SyntacticObject (Fin 4)) = 1 by decide,
      show (insertions (leaf 0 * leaf 1) (leaf 2 * leaf 3)).count
        (leaf 0 * (leaf 1 * (leaf 2 * leaf 3)) : SyntacticObject (Fin 4)) = 0 by decide]
    simp

end Insertion

end MarcolliChomskyBerwick2025
