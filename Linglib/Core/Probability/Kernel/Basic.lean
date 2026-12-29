/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Kernels out of countable spaces

Out of a countable space with measurable singletons every family of measures is measurable, and so
is a kernel. It is Markov if every row is a probability measure, and it is s-finite if and only if
every row is.

## Main results

* `ProbabilityTheory.Kernel.isSFiniteKernel_iff_of_countable`: the criterion for s-finiteness.
* `ProbabilityTheory.Kernel.sum_piecewise_singleton_const`: a kernel is the sum of its rows, each
  placed at its point.

## Implementation notes

The criterion for s-finiteness is a theorem and not an instance, since as an instance it would loop
with `IsSFiniteKernel.sfinite`. The instances are those for `ofFunOfCountable` with s-finite rows
and for a countable target, where every row is s-finite.

`[UPSTREAM]` candidate for `Mathlib/Probability/Kernel/Basic.lean`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [Countable α]
  [MeasurableSingletonClass α]

@[simp, norm_cast]
lemma coe_ofFunOfCountable (f : α → Measure β) : ⇑(ofFunOfCountable f) = f := rfl

lemma ofFunOfCountable_apply (f : α → Measure β) (a : α) : ofFunOfCountable f a = f a := rfl

instance ofFunOfCountable.instIsMarkovKernel {f : α → Measure β}
    [∀ a, IsProbabilityMeasure (f a)] : IsMarkovKernel (ofFunOfCountable f) :=
  ⟨fun a ↦ inferInstanceAs (IsProbabilityMeasure (f a))⟩

theorem sum_piecewise_singleton_const [DecidableEq α] (κ : Kernel α β) :
    (Kernel.sum fun a ↦ piecewise (measurableSet_singleton a) (const α (κ a)) 0) = κ := by
  ext a s hs
  rw [sum_apply' _ _ hs, tsum_eq_single a fun n hn ↦ by simp [piecewise_apply, Ne.symm hn]]
  simp [piecewise_apply]

theorem isSFiniteKernel_iff_of_countable {κ : Kernel α β} :
    IsSFiniteKernel κ ↔ ∀ a, SFinite (κ a) := by
  classical
  refine ⟨fun _ _ ↦ inferInstance, fun _ ↦ ?_⟩
  rw [← sum_piecewise_singleton_const κ]
  infer_instance

instance ofFunOfCountable.instIsSFiniteKernel {f : α → Measure β} [∀ a, SFinite (f a)] :
    IsSFiniteKernel (ofFunOfCountable f) :=
  isSFiniteKernel_iff_of_countable.2 ‹_›

instance [Countable β] (κ : Kernel α β) : IsSFiniteKernel κ :=
  isSFiniteKernel_iff_of_countable.2 fun _ ↦ inferInstance

end ProbabilityTheory.Kernel
