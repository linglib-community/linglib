/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.Basic
import Linglib.Core.InformationTheory.KullbackLeibler.ChainRule
public import Linglib.Core.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Mutual information across a channel

A *channel* from inputs `C` to outputs `W` is a Markov kernel `κ : Kernel C W`, and an input
distribution `μ` induces the joint law `μ ⊗ₘ κ` and the output marginal `κ ∘ₘ μ`. On finite types
the mutual information of the joint law is the average over the inputs of the divergence of each row
from the output marginal.

## Main results

* `InformationTheory.measureMutualInfo_compProd`: the mutual information as an average divergence.
* `InformationTheory.sum_mul_toReal_klDiv`: the compensation identity, for the average divergence
  from any other reference measure.
* `InformationTheory.measureMutualInfo_compProd_deterministic`: a deterministic channel carries the
  entropy of its output.

## References

* [cover-thomas-2006]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace InformationTheory

variable {C W : Type*} [MeasurableSpace C] [MeasurableSpace W] [Fintype C] [Fintype W]
  [MeasurableSingletonClass C] [MeasurableSingletonClass W]
  (κ : Kernel C W) [IsMarkovKernel κ] (μ : Measure C) [IsProbabilityMeasure μ]

/-- The compensation identity. Averaging the divergence of the rows of a channel from a
reference measure overshoots the mutual information by the divergence of the output marginal
from that reference. -/
theorem sum_mul_toReal_klDiv (q : Measure W) [IsProbabilityMeasure q]
    (hq : ∀ c, μ {c} ≠ 0 → κ c ≪ q) :
    ∑ c, μ.real {c} * (klDiv (κ c) q).toReal = Im[μ ⊗ₘ κ] + (klDiv (κ ∘ₘ μ) q).toReal := by
  have hac : κ ∘ₘ μ ≪ q := by
    refine (Measure.AbsolutelyContinuous.comp_left (η := Kernel.const C q) μ
      (ae_iff_of_countable.2 hq)).trans ?_
    rw [Measure.const_comp]
    exact Measure.smul_absolutelyContinuous
  have hI := klDiv_ne_top (Measure.absolutelyContinuous_fst_prod_snd (μ ⊗ₘ κ)) .of_finite
  rw [Measure.fst_compProd, Measure.snd_compProd] at hI
  rw [measureMutualInfo, Measure.fst_compProd, Measure.snd_compProd,
    ← ENNReal.toReal_add hI (klDiv_ne_top hac .of_finite), ← lintegral_klDiv_eq_add,
    lintegral_fintype, ENNReal.toReal_sum fun c _ ↦ ?_]
  · simp [measureReal_def, mul_comm]
  · obtain hc | hc := eq_or_ne (μ {c}) 0
    · simp [hc]
    · exact ENNReal.mul_ne_top (klDiv_ne_top (hq c hc) .of_finite) (measure_ne_top _ _)

/-- Mutual information across a channel is the input average of the divergence of each row from
the output marginal. -/
theorem measureMutualInfo_compProd :
    Im[μ ⊗ₘ κ] = ∑ c, μ.real {c} * (klDiv (κ c) (κ ∘ₘ μ)).toReal := by
  rw [sum_mul_toReal_klDiv κ μ _ fun c hc ↦ κ.absolutelyContinuous_comp μ hc, klDiv_self,
    ENNReal.toReal_zero, add_zero]

/-- A deterministic channel carries the entropy of its output. -/
theorem measureMutualInfo_compProd_deterministic {f : C → W} (hf : Measurable f) :
    Im[μ ⊗ₘ Kernel.deterministic f hf] = Hm[μ.map f] := by
  rw [Measure.compProd_deterministic hf, ← entropy_def]
  exact (mutualInfo_comm μ measurable_id hf).trans
    (mutualInfo_comp_self (X := id) μ measurable_id f)

theorem measureMutualInfo_compProd_le_log_card : Im[μ ⊗ₘ κ] ≤ log (Fintype.card W) :=
  (measureMutualInfo_le_measureEntropy_snd _).trans (measureEntropy_le_log_card _)

end InformationTheory
