/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.Entropy.Basic
public import Linglib.Core.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Mutual information across a channel

A channel from inputs `C` to outputs `W` is a Markov kernel `κ : Kernel C W`. An input distribution
`μ` induces the joint law `μ ⊗ₘ κ` and the output marginal `κ ∘ₘ μ`.

Over finite alphabets the mutual information of the joint law [is the input
average](##InformationTheory.measureMutualInfo_compProd) of the divergence of each row `κ c` from
the output marginal, and averaging the divergence from any other reference measure [overshoots
it](##InformationTheory.sum_mul_toReal_klDiv) by the divergence of the output marginal from that
reference (the compensation identity). A deterministic channel
[carries](##InformationTheory.measureMutualInfo_compProd_deterministic) the entropy of its output.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006)][cover-thomas-2006]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace InformationTheory

variable {C W : Type*} [MeasurableSpace C] [MeasurableSpace W] [Fintype C] [Fintype W]
  [MeasurableSingletonClass C] [MeasurableSingletonClass W]
  (κ : Kernel C W) [IsMarkovKernel κ] (μ : Measure C) [IsProbabilityMeasure μ]

private theorem measureMutualInfo_compProd_eq_sum :
    Im[μ ⊗ₘ κ] = ∑ c, μ.real {c} * ∑ w, (κ c).real {w}
      * log ((κ c).real {w} / (κ ∘ₘ μ).real {w}) := by
  rw [measureMutualInfo_eq_toReal_klDiv,
    toReal_klDiv_eq_sum_log_div (Measure.absolutelyContinuous_fst_prod_snd _),
    Measure.fst_compProd, Measure.snd_compProd, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Measure.compProd_real_singleton, Measure.prod_real_singleton]
  obtain hc | hc := eq_or_ne (μ.real {c}) 0
  · simp [hc]
  · rw [mul_div_mul_left _ _ hc, mul_assoc]

/-- The compensation identity. Averaging the divergence of the rows of a channel from a
reference measure overshoots the mutual information by the divergence of the output marginal
from that reference. -/
theorem sum_mul_toReal_klDiv (q : Measure W) [IsProbabilityMeasure q]
    (hq : ∀ c, μ {c} ≠ 0 → κ c ≪ q) :
    ∑ c, μ.real {c} * (klDiv (κ c) q).toReal = Im[μ ⊗ₘ κ] + (klDiv (κ ∘ₘ μ) q).toReal := by
  have key (c : C) (w : W) :
      μ.real {c} * ((κ c).real {w} * log ((κ c).real {w} / q.real {w}))
        = μ.real {c} * ((κ c).real {w} * log ((κ c).real {w} / (κ ∘ₘ μ).real {w}))
          + μ.real {c} * (κ c).real {w} * log ((κ ∘ₘ μ).real {w} / q.real {w}) := by
    obtain h0 | h0 := eq_or_ne (μ.real {c} * (κ c).real {w}) 0
    · rcases mul_eq_zero.mp h0 with h | h <;> simp [h]
    obtain ⟨hc, hk⟩ := mul_ne_zero_iff.mp h0
    have hq : q.real {w} ≠ 0 := by
      rw [Ne, measureReal_eq_zero_iff (measure_ne_top _ _)] at hc hk ⊢
      exact fun h ↦ hk (hq c hc h)
    have hr : (κ ∘ₘ μ).real {w} ≠ 0 := by
      rw [Ne, measureReal_eq_zero_iff (measure_ne_top _ _)] at hc hk ⊢
      exact Measure.comp_apply_singleton_ne_zero κ μ hc hk
    rw [← div_mul_div_cancel₀ hr, log_mul (div_ne_zero hk hr) (div_ne_zero hr hq)]
    ring
  have hac : κ ∘ₘ μ ≪ q := by
    refine (Measure.AbsolutelyContinuous.comp_left (η := Kernel.const C q) μ
      (ae_iff_of_countable.2 hq)).trans ?_
    rw [Measure.const_comp]
    exact Measure.smul_absolutelyContinuous
  rw [measureMutualInfo_compProd_eq_sum, toReal_klDiv_eq_sum_log_div hac]
  calc ∑ c, μ.real {c} * (klDiv (κ c) q).toReal
      = ∑ c, ∑ w, μ.real {c} * ((κ c).real {w} * log ((κ c).real {w} / q.real {w})) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        obtain hc | hc := eq_or_ne (μ {c}) 0
        · simp [measureReal_def, hc]
        · rw [toReal_klDiv_eq_sum_log_div (hq c hc), Finset.mul_sum]
    _ = _ := by
        simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun c w ↦ μ.real {c} * (κ c).real {w}
          * log ((κ ∘ₘ μ).real {w} / q.real {w}))]
        simp_rw [← Finset.sum_mul, ← Measure.comp_real_singleton]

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
  exact (mutualInfo_eq_measureMutualInfo measurable_id hf μ).symm.trans
    ((mutualInfo_comm μ measurable_id hf).trans (mutualInfo_comp_self (X := id) μ measurable_id f))

theorem measureMutualInfo_compProd_le_log_card : Im[μ ⊗ₘ κ] ≤ log (Fintype.card W) :=
  (measureMutualInfo_le_measureEntropy_snd _).trans (measureEntropy_le_log_card _)

end InformationTheory
