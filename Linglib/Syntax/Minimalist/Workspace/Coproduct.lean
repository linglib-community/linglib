/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Bialgebra.Basic
public import Linglib.Syntax.Minimalist.Workspace.Cut
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# The coproduct on workspaces

The formal sums of workspaces form an algebra in which the product of two workspaces puts their
members together. It is the free commutative algebra on the syntactic objects, the polynomials with
an indeterminate `X T` for each object `T`. The coproduct of Marcolli, Chomsky, and Berwick takes an
object apart in every way that its cuts allow. It is the algebra homomorphism with

`Δ (X T) = X T ⊗ 1 + ∑ F ⊗ X R`,

where the sum is over the cuts of `T`. The terms `F` that a cut removes are on the left, and what it
leaves, `R`, is on the right. Each removed term leaves a mark in its place, with a label that is a
function `l` of the term.

To apply the coproduct twice, one has to say what the mark of a term is when the term has itself
been cut. If its label is the label it had before, the coproduct is coassociative, and the algebra
is a bialgebra. This is so when the mark of a term records the term with everything put back that
was removed from it, and then the objects with marks are the cuts.

## Main definitions

* `Minimalist.Workspace.toPoly`: a workspace as an element of the algebra.
* `Minimalist.SyntacticObject.coproduct`: the coproduct in which a removed term leaves a mark.
* `Minimalist.SyntacticObject.counit`: the counit, which is zero on every object.
* `Minimalist.CutAlgebra`: the algebra on the cuts, with its bialgebra structure.

## Main results

* `Minimalist.SyntacticObject.coproduct_coassoc`: the coproduct is coassociative if the label of a
  term does not change when the term is cut.
* `Minimalist.SyntacticObject.coproduct_coassoc_iff`: in characteristic zero the converse holds.

## Implementation notes

Marcolli, Chomsky, and Berwick give the label of a mark for a term that has no marks. Bekki's
condition on the labels covers the other terms, and his restoring rule is `Minimalist.Cut.whole`. In
both the marks themselves are not removed.

The polynomials on a type already have a bialgebra structure in which each monomial is group-like,
so `Minimalist.CutAlgebra` is a type of its own. The coproduct for other labels is given as an
algebra homomorphism, and its bialgebra as a definition.

The proof of coassociativity is an induction on the object. A cut of a Merge is a pair of
independent choices for the daughters, so both iterated coproducts are multiplicative over Merge
once what is left at the end is kept as a formal sum of objects, which have a product. The induction
is carried out in the algebra of the magma of objects.

## References

* [marcolli-chomsky-berwick-2025]
* [bekki-2026]
-/

@[expose] public section

namespace Minimalist

open TensorProduct

variable {α ι : Type*} (R : Type*) [CommSemiring R]

/-! ### Workspaces as elements of an algebra -/

namespace Workspace

/-- A workspace as an element of the free commutative algebra on the syntactic objects, the product
of its members. -/
noncomputable def toPoly (W : Workspace α) : MvPolynomial (SyntacticObject α) R :=
  (W.map MvPolynomial.X).prod

@[simp] theorem toPoly_zero : toPoly R (0 : Workspace α) = 1 := rfl

@[simp] theorem toPoly_singleton (x : SyntacticObject α) :
    toPoly R {x} = MvPolynomial.X x := by simp [toPoly]

@[simp] theorem toPoly_cons (x : SyntacticObject α) (W : Workspace α) :
    toPoly R (x ::ₘ W) = MvPolynomial.X x * toPoly R W := by simp [toPoly]

@[simp] theorem toPoly_add (V W : Workspace α) : toPoly R (V + W) = toPoly R V * toPoly R W := by
  simp [toPoly]

end Workspace

namespace SyntacticObject

open Workspace

/-! ### The coproduct -/

variable (l : SyntacticObject (α ⊕ ι) → ι)

/-- The polynomials on the objects with marks. -/
local notation "𝓗" => MvPolynomial (SyntacticObject (α ⊕ ι)) R

/-- The coproduct in which a term that is removed leaves the mark labeled by `l`. -/
noncomputable def coproduct : 𝓗 →ₐ[R] 𝓗 ⊗[R] 𝓗 :=
  MvPolynomial.aeval fun T ↦ MvPolynomial.X T ⊗ₜ 1 +
    ((cuts l T).map fun p ↦ toPoly R p.1 ⊗ₜ[R] MvPolynomial.X p.2).sum

@[simp] theorem coproduct_X (T : SyntacticObject (α ⊕ ι)) :
    coproduct R l (.X T) = MvPolynomial.X T ⊗ₜ 1 +
      ((cuts l T).map fun p ↦ toPoly R p.1 ⊗ₜ[R] MvPolynomial.X p.2).sum :=
  MvPolynomial.aeval_X ..

/-- The counit, the coefficient of the empty workspace. -/
noncomputable def counit : 𝓗 →ₐ[R] R := MvPolynomial.aeval 0

@[simp] theorem counit_X (T : SyntacticObject (α ⊕ ι)) : counit R (.X T) = 0 :=
  MvPolynomial.aeval_X ..

/-! ### Coassociativity -/

section Formal

variable {A : Type*} [CommSemiring A]

/-- The sum of what is left by some cuts, each with a coefficient given by the terms removed. -/
private noncomputable def leftSum (φ : Workspace α → A)
    (s : Multiset (Workspace α × SyntacticObject α)) : MonoidAlgebra A (SyntacticObject α) :=
  (s.map fun p ↦ .single p.2 (φ p.1)).sum

private theorem leftSum_add (φ : Workspace α → A) (s t) :
    leftSum φ (s + t) = leftSum φ s + leftSum φ t := by simp [leftSum]

private theorem leftSum_singleton (φ : Workspace α → A) (p) :
    leftSum φ {p} = .single p.2 (φ p.1) := by simp [leftSum]

private theorem leftSum_mulCuts {φ : Workspace α → A} (hφ : ∀ F G, φ (F + G) = φ F * φ G)
    (s t : Multiset (Workspace α × SyntacticObject α)) :
    leftSum φ (mulCuts s t) = leftSum φ s * leftSum φ t := by
  simp only [leftSum, mulCuts, Multiset.map_map, SProd.sprod, Multiset.product, Multiset.map_bind,
    Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun p _ ↦ ?_)
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun q _ ↦ ?_)
  simp [hφ, MonoidAlgebra.single_mul_single]

end Formal

variable {R l}

/-- The sum of what is left when some terms are removed by a cut in `t` and more are removed from
what that leaves by a cut in `s`. -/
private noncomputable def twice
    (s : SyntacticObject (α ⊕ ι) → Multiset (Workspace (α ⊕ ι) × SyntacticObject (α ⊕ ι)))
    (t : Multiset (Workspace (α ⊕ ι) × SyntacticObject (α ⊕ ι))) :
    MonoidAlgebra (𝓗 ⊗[R] 𝓗) (SyntacticObject (α ⊕ ι)) :=
  (t.map fun p ↦ (toPoly R p.1 ⊗ₜ[R] (1 : 𝓗)) •
    leftSum (A := 𝓗 ⊗[R] 𝓗) (fun G ↦ (1 : 𝓗) ⊗ₜ[R] toPoly R G) (s p.2)).sum

private theorem twice_mulCuts (s t : Multiset (Workspace (α ⊕ ι) × SyntacticObject (α ⊕ ι))) :
    twice (R := R) (cuts l) (mulCuts s t) =
      twice (daughterCuts l) s * twice (daughterCuts l) t := by
  simp only [twice, mulCuts, Multiset.map_map, SProd.sprod, Multiset.product, Multiset.map_bind,
    Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun p _ ↦ ?_)
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun q _ ↦ ?_)
  simp only [Function.comp_apply, cuts_mul, toPoly_add]
  rw [leftSum_mulCuts (fun F G ↦ by simp), smul_mul_smul_comm]
  simp

private theorem leftSum_daughterCuts {T : SyntacticObject (α ⊕ ι)} (hT : ∀ i, T ≠ leaf (.inr i)) :
    leftSum (fun F ↦ coproduct R l (toPoly R F)) (daughterCuts l T) =
      leftSum (fun F ↦ coproduct R l (toPoly R F)) (cuts l T) +
        .single (leaf (.inr (l T))) (coproduct R l (.X T)) := by
  rw [daughterCuts, leftSum_add, rootCut_of_ne hT, leftSum_singleton, add_comm, toPoly_singleton]

section Coassoc

variable (hl : ∀ {T F S}, (F, S) ∈ cuts l T → l S = l T)
include hl

private theorem twice_daughterCuts {T : SyntacticObject (α ⊕ ι)} (hT : ∀ i, T ≠ leaf (.inr i)) :
    twice (R := R) (daughterCuts l) (daughterCuts l T) = twice (cuts l) (cuts l T) +
      .single (leaf (.inr (l T))) (coproduct R l (.X T)) := by
  have hr (p) (hp : p ∈ cuts l T) :
      daughterCuts l p.2 = {({p.2}, leaf (.inr (l T)))} + cuts l p.2 := by
    rw [daughterCuts, rootCut_of_ne (ne_inr_of_mem_cuts hT hp), hl hp]
  rw [daughterCuts, rootCut_of_ne hT, twice, Multiset.map_add, Multiset.sum_add,
    Multiset.map_singleton, Multiset.sum_singleton, daughterCuts_inr,
    Multiset.map_congr rfl fun p hp ↦ by rw [hr p hp, leftSum_add, smul_add, leftSum_singleton],
    Multiset.sum_map_add, coproduct_X, ← MonoidAlgebra.singleAddHom_apply, map_add,
    map_multiset_sum, Multiset.map_map]
  simp only [leftSum_singleton, toPoly_zero, toPoly_singleton, MonoidAlgebra.smul_single,
    smul_eq_mul, twice, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Function.comp_def,
    MonoidAlgebra.singleAddHom_apply]
  abel

/-- Cutting again the terms that a cut removes gives the same sum as cutting again what it
leaves. -/
private theorem leftSum_cuts_eq_twice (T : SyntacticObject (α ⊕ ι)) :
    leftSum (fun F ↦ coproduct R l (toPoly R F)) (cuts l T) = twice (cuts l) (cuts l T) := by
  induction T using FreeCommMagma.inductionOn with
  | of a => simp [twice, leftSum_singleton, Algebra.TensorProduct.one_def]
  | mul x y hx hy =>
    have key {x : SyntacticObject (α ⊕ ι)}
        (hx : leftSum (fun F ↦ coproduct R l (toPoly R F)) (cuts l x) =
          twice (cuts l) (cuts l x)) :
        leftSum (fun F ↦ coproduct R l (toPoly R F)) (daughterCuts l x) =
          twice (daughterCuts l) (daughterCuts l x) := by
      by_cases h : ∀ i, x ≠ leaf (.inr i)
      · rw [leftSum_daughterCuts h, hx, twice_daughterCuts hl h]
      · push Not at h
        obtain ⟨i, rfl⟩ := h
        simp [twice, leftSum_singleton, Algebra.TensorProduct.one_def]
    rw [cuts_mul, leftSum_mulCuts (fun F G ↦ by rw [toPoly_add, map_mul]), key hx, key hy,
      twice_mulCuts]

end Coassoc

private theorem multisetSum_tmul {M N κ : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M]
    [Module R N] (s : Multiset κ) (f : κ → M) (n : N) :
    (s.map f).sum ⊗ₜ[R] n = (s.map fun i ↦ f i ⊗ₜ[R] n).sum := by
  simpa [Multiset.map_map, Function.comp_def] using
    map_multiset_sum ((TensorProduct.mk R M N).flip n) (s.map f)

private theorem tmul_multisetSum {M N κ : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M]
    [Module R N] (s : Multiset κ) (f : κ → N) (m : M) :
    m ⊗ₜ[R] (s.map f).sum = (s.map fun i ↦ m ⊗ₜ[R] f i).sum := by
  simpa [Multiset.map_map, Function.comp_def] using
    map_multiset_sum (TensorProduct.mk R M N m) (s.map f)

/-- The sum of `c ⊗ X T` for the terms `c T` of a formal sum. -/
private noncomputable def tmulX {M : Type*} [Semiring M] [Algebra R M] :
    MonoidAlgebra M (SyntacticObject (α ⊕ ι)) →+ M ⊗[R] 𝓗 :=
  MonoidAlgebra.liftNC (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[R] 𝓗).toAddMonoidHom
    fun T ↦ 1 ⊗ₜ MvPolynomial.X T

private theorem tmulX_single {M : Type*} [Semiring M] [Algebra R M]
    (T : SyntacticObject (α ⊕ ι)) (c : M) :
    tmulX (R := R) (.single T c) = c ⊗ₜ[R] MvPolynomial.X T := by
  simp [tmulX, MonoidAlgebra.liftNC_single]

/-- The coproduct is coassociative if the label of a term does not change when the term is cut. -/
theorem coproduct_coassoc (hl : ∀ {T F S}, (F, S) ∈ cuts l T → l S = l T) :
    (Algebra.TensorProduct.assoc R R R 𝓗 𝓗 𝓗).toAlgHom.comp
        ((Algebra.TensorProduct.map (coproduct R l) (.id R 𝓗)).comp (coproduct R l)) =
      (Algebra.TensorProduct.map (.id R 𝓗) (coproduct R l)).comp (coproduct R l) := by
  ext T : 1
  have h := congrArg (fun k ↦ Algebra.TensorProduct.assoc R R R 𝓗 𝓗 𝓗 (tmulX k))
    (leftSum_cuts_eq_twice (R := R) hl T)
  simp only [leftSum, twice, map_multiset_sum, Multiset.map_map, Function.comp_def, tmulX_single,
    Multiset.smul_sum, MonoidAlgebra.smul_single, smul_eq_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.TensorProduct.assoc_tmul] at h
  change Algebra.TensorProduct.assoc R R R 𝓗 𝓗 𝓗
      (Algebra.TensorProduct.map (coproduct R l) (.id R 𝓗) (coproduct R l (.X T))) =
    Algebra.TensorProduct.map (.id R 𝓗) (coproduct R l) (coproduct R l (.X T))
  simp only [coproduct_X, map_add, map_multiset_sum, Multiset.map_map, Function.comp_def,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, TensorProduct.add_tmul,
    TensorProduct.tmul_add, Multiset.sum_map_add, multisetSum_tmul, tmul_multisetSum,
    Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.one_def]
  rw [h, add_assoc]

/-- In characteristic zero, the coproduct is coassociative exactly when the label of a term does not
change when the term is cut. -/
theorem coproduct_coassoc_iff [CharZero R] :
    (Algebra.TensorProduct.assoc R R R 𝓗 𝓗 𝓗).toAlgHom.comp
        ((Algebra.TensorProduct.map (coproduct R l) (.id R 𝓗)).comp (coproduct R l)) =
      (Algebra.TensorProduct.map (.id R 𝓗) (coproduct R l)).comp (coproduct R l) ↔
    ∀ {T F S}, (F, S) ∈ cuts l T → l S = l T := by
  classical
  refine ⟨fun h X F S hS ↦ ?_, coproduct_coassoc⟩
  by_contra hne
  have hX : ∀ i, X ≠ leaf (.inr i) := by
    rintro i rfl
    rw [cuts_of, Multiset.mem_singleton, Prod.mk.injEq] at hS
    exact hne (congrArg l hS.2)
  let Z : SyntacticObject (α ⊕ ι) := leaf (.inr (l X))
  let Y : SyntacticObject (α ⊕ ι) := leaf (.inr (l S)) * Z
  let e : 𝓗 →ₐ[R] R := MvPolynomial.aeval 1
  let c : 𝓗 →ₗ[R] R := MvPolynomial.lcoeff R (Finsupp.single Y 1)
  let φ : 𝓗 ⊗[R] (𝓗 ⊗[R] 𝓗) →ₗ[R] R := LinearMap.mul' R R ∘ₗ
    TensorProduct.map e.toLinearMap (LinearMap.mul' R R ∘ₗ TensorProduct.map e.toLinearMap c)
  have he (W : Workspace (α ⊕ ι)) : e (toPoly R W) = 1 := by
    simp [e, toPoly, map_multiset_prod, Multiset.map_map]
  have hc1 : c 1 = 0 := by simp [c, MvPolynomial.coeff_one]
  have hcX (T : SyntacticObject (α ⊕ ι)) : c (.X T) = if T = Y then 1 else 0 := by
    simp [c, MvPolynomial.coeff_X, Finsupp.single_left_inj, eq_comm]
  have hφ (x y z : 𝓗) : φ (x ⊗ₜ (y ⊗ₜ z)) = e x * (e y * c z) := rfl
  have hφ' (t : 𝓗 ⊗[R] 𝓗) (z : 𝓗) (hz : c z = 0) :
      φ (Algebra.TensorProduct.assoc R R R 𝓗 𝓗 𝓗 (t ⊗ₜ z)) = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul x y => simp [hφ, hz]
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy, add_zero]
  have hT : cuts l (X * Z) = mulCuts (daughterCuts l X) {(0, Z)} := cuts_mul ..
  have h := congrArg φ (DFunLike.congr_fun h (.X (X * Z)))
  change φ (Algebra.TensorProduct.assoc R R R 𝓗 𝓗 𝓗
      (Algebra.TensorProduct.map (coproduct R l) (.id R 𝓗) (coproduct R l (.X (X * Z))))) =
    φ (Algebra.TensorProduct.map (.id R 𝓗) (coproduct R l) (coproduct R l (.X (X * Z)))) at h
  have hl : φ (Algebra.TensorProduct.assoc R R R 𝓗 𝓗 𝓗
      (Algebra.TensorProduct.map (coproduct R l) (.id R 𝓗) (coproduct R l (.X (X * Z))))) = 0 := by
    rw [coproduct_X, map_add, map_add, map_add, Algebra.TensorProduct.map_tmul, map_one,
      hφ' _ _ hc1, zero_add]
    simp only [map_multiset_sum, Multiset.map_map]
    refine Multiset.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨⟨G, Q⟩, hp, rfl⟩ := Multiset.mem_map.1 hr
    refine hφ' _ _ ((hcX Q).trans (ite_eq_right ?_))
    rintro rfl
    rw [hT, mem_mulCuts] at hp
    obtain ⟨F₁, R₁, F₂, R₂, h₁, h₂, -, hQ⟩ := hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Multiset.mem_singleton.1 h₂)
    rcases FreeCommMagma.mul_eq_mul_iff.1 hQ with ⟨rfl, -⟩ | ⟨-, hZ⟩
    · rcases Multiset.mem_add.1 h₁ with h₁ | h₁
      · rw [rootCut_of_ne hX, Multiset.mem_singleton, Prod.mk.injEq] at h₁
        exact hne (Sum.inr_injective (FreeCommMagma.of_injective h₁.2))
      · exact ne_inr_of_mem_cuts hX h₁ _ rfl
    · exact hne (Sum.inr_injective (FreeCommMagma.of_injective hZ)).symm
  have hr : φ (Algebra.TensorProduct.map (.id R 𝓗) (coproduct R l) (coproduct R l (.X (X * Z)))) =
      (((cuts l (X * Z)).map fun p ↦ ((cuts l p.2).map Prod.snd).count Y).sum : ℕ) := by
    have hq (s : Multiset (Workspace (α ⊕ ι) × SyntacticObject (α ⊕ ι))) :
        (s.map fun q ↦ if q.2 = Y then (1 : R) else 0).sum = ((s.map Prod.snd).count Y : ℕ) := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons q s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.count_cons]
        by_cases hY : q.2 = Y <;> simp [hY, eq_comm, add_comm]
    rw [coproduct_X, map_add, map_add, Algebra.TensorProduct.map_tmul, map_one,
      Algebra.TensorProduct.one_def, AlgHom.id_apply, hφ, hc1, mul_zero, mul_zero, zero_add]
    simp only [map_multiset_sum, Multiset.map_map, Function.comp_def, Nat.cast_multiset_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, coproduct_X, TensorProduct.tmul_add, map_add,
      tmul_multisetSum, hφ, hc1, hcX, he, mul_zero, one_mul, zero_add, hq]
  rw [hl, hr, eq_comm, Nat.cast_eq_zero, Multiset.sum_eq_zero_iff] at h
  have hp : (F, S * Z) ∈ cuts l (X * Z) := by
    rw [hT, mem_mulCuts]
    exact ⟨F, S, 0, Z, Multiset.mem_add.2 (.inr hS), Multiset.mem_singleton_self _, add_zero F, rfl⟩
  have hq : ({S}, Y) ∈ cuts l (S * Z) := by
    rw [cuts_mul, mem_mulCuts]
    refine ⟨{S}, leaf (.inr (l S)), 0, Z, Multiset.mem_add.2 (.inl ?_),
      Multiset.mem_singleton_self _, add_zero _, rfl⟩
    rw [rootCut_of_ne (ne_inr_of_mem_cuts hX hS)]
    exact Multiset.mem_singleton_self _
  exact (Multiset.count_pos.2 (Multiset.mem_map_of_mem Prod.snd hq)).ne'
    (h _ (Multiset.mem_map_of_mem _ hp))

private theorem leftSum_counit (T : SyntacticObject (α ⊕ ι)) :
    leftSum (fun F ↦ counit R (toPoly R F)) (cuts l T) = .single T 1 := by
  induction T using FreeCommMagma.inductionOn with
  | of a => simp [leftSum_singleton]
  | mul x y hx hy =>
    have hd (x : SyntacticObject (α ⊕ ι)) :
        leftSum (fun F ↦ counit R (toPoly R F)) (daughterCuts l x) =
          leftSum (fun F ↦ counit R (toPoly R F)) (cuts l x) := by
      by_cases h : ∀ i, x ≠ leaf (.inr i)
      · rw [daughterCuts, rootCut_of_ne h, leftSum_add, leftSum_singleton, toPoly_singleton,
          counit_X, MonoidAlgebra.single_zero, zero_add]
      · push Not at h
        obtain ⟨i, rfl⟩ := h
        rfl
    rw [cuts_mul, leftSum_mulCuts (by simp), hd, hd, hx, hy, MonoidAlgebra.single_mul_single,
      one_mul]

variable (R l)

theorem counit_rTensor_coproduct :
    (Algebra.TensorProduct.map (counit R) (.id R 𝓗)).comp (coproduct R l) =
      (Algebra.TensorProduct.lid R 𝓗).symm := by
  ext T : 1
  have h := congrArg (tmulX (R := R)) (leftSum_counit (R := R) (l := l) T)
  simpa [leftSum, map_multiset_sum, Multiset.map_map, Function.comp_def, tmulX_single] using h

theorem counit_lTensor_coproduct :
    (Algebra.TensorProduct.map (.id R 𝓗) (counit R)).comp (coproduct R l) =
      (Algebra.TensorProduct.rid R R 𝓗).symm := by
  ext T : 1
  simp [map_multiset_sum, Multiset.map_map]

/-- The bialgebra of workspaces of objects with marks, for labels that do not change when a term is
cut. -/
noncomputable abbrev bialgebra (hl : ∀ {T F S}, (F, S) ∈ cuts l T → l S = l T) :
    Bialgebra R 𝓗 :=
  .ofAlgHom (coproduct R l) (counit R) (coproduct_coassoc hl) (counit_rTensor_coproduct R l)
    (counit_lTensor_coproduct R l)

end SyntacticObject

/-! ### The bialgebra of cuts -/

/-- The formal sums of workspaces of cuts. Its coproduct labels the mark of a term by the term with
everything put back that was removed from it. -/
def CutAlgebra (R α : Type*) [CommSemiring R] : Type _ := MvPolynomial (Cut α) R

namespace CutAlgebra

open SyntacticObject

noncomputable instance : CommSemiring (CutAlgebra R α) :=
  inferInstanceAs (CommSemiring (MvPolynomial (Cut α) R))

noncomputable instance : Algebra R (CutAlgebra R α) :=
  inferInstanceAs (Algebra R (MvPolynomial (Cut α) R))

noncomputable instance : Bialgebra R (CutAlgebra R α) :=
  SyntacticObject.bialgebra R Cut.whole whole_of_mem_cuts

theorem comul_eq (a : CutAlgebra R α) :
    Coalgebra.comul (R := R) a = coproduct (α := α) R Cut.whole a := rfl

end CutAlgebra

end Minimalist
