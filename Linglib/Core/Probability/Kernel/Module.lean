/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Probability.Kernel.Defs

/-!
# Kernels as a module

Mathlib makes `Kernel α β` an additive monoid, with `(κ + η) a = κ a + η a`. We define the scalar
action `(c • κ) a = c • κ a` of any `R` that acts on `ℝ≥0∞` through a scalar tower, as
`Mathlib/MeasureTheory/Measure/Module.lean` does for `Measure β`, so that `Kernel α β` is a module
over `ℝ≥0∞` and over `ℝ≥0`.

A finite family of kernels `κ i` mixed with weights `c i` is then the kernel `∑ i, c i • κ i`,
whose value at `a` is the measure `∑ i, c i • κ i a`. Finite kernels are closed under finite
sums and under multiplication by a finite scalar. `[UPSTREAM]` candidate for
`Mathlib/Probability/Kernel/Defs.lean`.

## Main definitions

* `ProbabilityTheory.Kernel.instSMul`: the scalar action on kernels, value by value.
* `ProbabilityTheory.Kernel.instModule`: kernels are a module.

## Main results

* `ProbabilityTheory.IsFiniteKernel.smul_of_ne_top`: a finite multiple of a finite kernel is
  finite.
* `ProbabilityTheory.IsFiniteKernel.finsetSum`: a finite sum of finite kernels is finite.

## Implementation notes

The action is defined for every `R` with `[SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]`, the
hypotheses of the action on measures, and not for `ℝ≥0∞` alone, so that the action of `ℕ` that
mathlib defines on kernels is an instance of it and the two cannot disagree.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace Kernel

section SMul

variable {R R' : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] [SMul R' ℝ≥0∞]
  [IsScalarTower R' ℝ≥0∞ ℝ≥0∞]

noncomputable instance instSMul : SMul R (Kernel α β) where
  smul c κ := ⟨c • ⇑κ, Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simpa only [Pi.smul_apply, smul_apply, smul_one_mul] using
      (κ.measurable_coe hs).const_mul (c • 1 : ℝ≥0∞)⟩

instance : IsSMulApply R (Kernel α β) where

instance [SMulCommClass R R' ℝ≥0∞] : SMulCommClass R R' (Kernel α β) := FunLike.smulCommClass

instance [SMul R R'] [IsScalarTower R R' ℝ≥0∞] : IsScalarTower R R' (Kernel α β) :=
  FunLike.isScalarTower

instance [SMul Rᵐᵒᵖ ℝ≥0∞] [IsCentralScalar R ℝ≥0∞] : IsCentralScalar R (Kernel α β) :=
  FunLike.isCentralScalar

end SMul

/-- The `ℕ`-action agrees with mathlib's `nsmul` on kernels. -/
example : (instSMulNat : SMul ℕ (Kernel α β)) = instSMul := by with_reducible_and_instances rfl

variable {R : Type*}

noncomputable instance [Monoid R] [MulAction R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] :
    MulAction R (Kernel α β) :=
  fast_instance% FunLike.mulAction

noncomputable instance [Monoid R] [DistribMulAction R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] :
    DistribMulAction R (Kernel α β) :=
  fast_instance% FunLike.distribMulAction

noncomputable instance instModule [Semiring R] [Module R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] :
    Module R (Kernel α β) :=
  fast_instance% FunLike.module

end Kernel

instance IsFiniteKernel.smul_nnreal (κ : Kernel α β) [IsFiniteKernel κ] (c : ℝ≥0) :
    IsFiniteKernel (c • κ) :=
  ⟨⟨c * κ.bound, ENNReal.mul_lt_top ENNReal.coe_lt_top κ.bound_lt_top, fun a ↦
    mul_le_mul_right (κ.measure_le_bound a _) c⟩⟩

theorem IsFiniteKernel.smul_of_ne_top (κ : Kernel α β) [IsFiniteKernel κ] {c : ℝ≥0∞}
    (hc : c ≠ ∞) : IsFiniteKernel (c • κ) := by
  lift c to ℝ≥0 using hc
  exact IsFiniteKernel.smul_nnreal κ c

theorem IsFiniteKernel.finsetSum {κs : ι → Kernel α β} (I : Finset ι)
    (h : ∀ i ∈ I, IsFiniteKernel (κs i)) : IsFiniteKernel (∑ i ∈ I, κs i) := by
  classical
  induction I using Finset.induction with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert i I hi h_ind =>
    rw [Finset.sum_insert hi]
    have := h i (Finset.mem_insert_self _ _)
    have := h_ind fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    infer_instance

end ProbabilityTheory
