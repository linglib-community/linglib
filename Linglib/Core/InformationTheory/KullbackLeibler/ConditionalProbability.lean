/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.ConditionalProbability
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Kullback–Leibler divergence and conditioning

For probability measures `ρ` and `μ` with `ρ` concentrated on a set `s`, the divergence of `ρ`
from `μ` splits as `KL(ρ ‖ μ) = KL(ρ ‖ μ[|s]) - log μ(s)`. Taking `ρ = μ[|s]` gives
`KL(μ[|s] ‖ μ) = -log μ(s)`: conditioning on an event costs its information content. The general
case is then the Pythagorean identity `KL(ρ ‖ μ) = KL(ρ ‖ μ[|s]) + KL(μ[|s] ‖ μ)`, so the
conditioned measure is the closest to `μ` among the probability measures concentrated on `s`, and
the only one at that distance.

Two conditionings of one finite measure are at divergence `log (μ(t) / μ(s))` when `s` is almost
contained in `t`, and at infinite divergence otherwise.

## Main results

* `InformationTheory.klDiv_eq_klDiv_cond_add_neg_log`: the divergence from a measure in terms of
  the divergence from its conditioning.
* `InformationTheory.klDiv_cond_self`: the divergence of a conditioned measure from its base
  measure.
* `InformationTheory.klDiv_eq_klDiv_cond_add`: the Pythagorean identity.
* `InformationTheory.klDiv_cond_self_le`,
  `InformationTheory.klDiv_eq_klDiv_cond_self_iff`: the conditioned measure is the unique
  minimizer of the divergence from `μ` among the probability measures concentrated on `s`.
* `InformationTheory.klDiv_cond_cond`, `InformationTheory.klDiv_cond_cond_eq_top_iff`: the
  divergence between two conditionings.

## Implementation notes

`[UPSTREAM]` candidate for `Mathlib/InformationTheory/KullbackLeibler/`.

The statements with a general `ρ` hold for every set `s`, measurable or not, and whatever the
mass of `s`: both sides of the identities are infinite when `μ s = 0`. `ρ` and `μ` are
probability measures because the divergence between finite measures carries the correction
`μ.real univ - ρ.real univ`.

## References

* [cover-thomas-2006]
-/

public section

open MeasureTheory Real
open scoped ENNReal ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ ρ : Measure Ω} {s t : Set Ω}

namespace ProbabilityTheory

/-- The density of a conditioned measure with respect to its base measure is the reciprocal of
the mass of the event, on the event. -/
theorem rnDeriv_cond_self [IsFiniteMeasure μ] (hs : MeasurableSet s) (hs0 : μ s ≠ 0) :
    μ[|s].rnDeriv μ =ᵐ[μ] s.indicator fun _ ↦ (μ s)⁻¹ := by
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top' (μ.restrict s) μ (ENNReal.inv_ne_top.2 hs0),
    Measure.rnDeriv_restrict_self μ hs] with x h₁ h₂
  rw [cond, h₁, Pi.smul_apply, h₂]
  by_cases hx : x ∈ s <;> simp [hx]

/-- For `ρ` concentrated on `s`, conditioning the reference measure on `s` shifts the
log-likelihood ratio by `log μ(s)`. -/
theorem llr_cond_right [IsFiniteMeasure μ] [SigmaFinite ρ] (hs : MeasurableSet s)
    (hs0 : μ s ≠ 0) (hρμ : ρ ≪ μ) (hρ : ρ sᶜ = 0) :
    llr ρ μ[|s] =ᵐ[ρ] fun x ↦ llr ρ μ x + log (μ.real s) := by
  have := cond_isProbabilityMeasure (μ := μ) hs0
  have hρs := absolutelyContinuous_cond hρμ hρ
  filter_upwards [hρμ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) hρs),
    hρμ.ae_le (rnDeriv_cond_self hs hs0), Measure.rnDeriv_pos hρs,
    hρs.ae_le (Measure.rnDeriv_ne_top ρ μ[|s]), mem_ae_iff.2 hρ] with x h₁ h₂ h₃ h₄ hx
  rw [llr, llr, ← h₁, Pi.mul_apply, h₂, Set.indicator_of_mem hx, ENNReal.toReal_mul,
    log_mul (ENNReal.toReal_ne_zero.2 ⟨h₃.ne', h₄⟩)
      (ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 (measure_ne_top _ _),
        ENNReal.inv_ne_top.2 hs0⟩), ENNReal.toReal_inv, log_inv, measureReal_def,
    neg_add_cancel_right]

end ProbabilityTheory

namespace InformationTheory

open ProbabilityTheory

section Probability

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

private theorem klDiv_eq_klDiv_cond_add_neg_log_of_measurableSet (hs : MeasurableSet s)
    (hρ : ρ sᶜ = 0) : klDiv ρ μ = klDiv ρ μ[|s] + ENNReal.ofReal (-log (μ.real s)) := by
  by_cases hρμ : ρ ≪ μ
  swap
  · rw [klDiv_of_not_ac hρμ, klDiv_of_not_ac fun h ↦ hρμ (h.trans cond_absolutelyContinuous),
      top_add]
  have hs0 : μ s ≠ 0 := fun h ↦ one_ne_zero (α := ℝ≥0∞) <| by
    rw [← measure_univ (μ := ρ), ← Set.union_compl_self s]
    exact measure_union_null (hρμ h) hρ
  have := cond_isProbabilityMeasure (μ := μ) hs0
  have hρs := absolutelyContinuous_cond hρμ hρ
  have hllr := llr_cond_right hs hs0 hρμ hρ
  by_cases h_int : Integrable (llr ρ μ) ρ
  swap
  · rw [klDiv_of_not_integrable h_int, klDiv_of_not_integrable fun h ↦ h_int
      (((h.congr hllr).sub (integrable_const (log (μ.real s)))).congr
        (ae_of_all _ fun x ↦ by simp)), top_add]
  have h_int' : Integrable (llr ρ μ[|s]) ρ := (h_int.add (integrable_const _)).congr hllr.symm
  have h0 := integral_llr_add_sub_measure_univ_nonneg hρs h_int'
  rw [klDiv_of_ac_of_integrable hρμ h_int, klDiv_of_ac_of_integrable hρs h_int',
    ← ENNReal.ofReal_add h0
      (neg_nonneg.2 (log_nonpos measureReal_nonneg measureReal_le_one)),
    integral_congr_ae hllr, integral_add h_int (integrable_const _)]
  simp

/-- For `ρ` concentrated on `s`, the divergence of `ρ` from `μ` is its divergence from `μ`
conditioned on `s` plus the information content of `s`:
`KL(ρ ‖ μ) = KL(ρ ‖ μ[|s]) - log μ(s)`. -/
theorem klDiv_eq_klDiv_cond_add_neg_log (hρ : ρ sᶜ = 0) :
    klDiv ρ μ = klDiv ρ μ[|s] + ENNReal.ofReal (-log (μ.real s)) := by
  rw [← cond_toMeasurable_eq, measureReal_def, ← measure_toMeasurable s, ← measureReal_def]
  exact klDiv_eq_klDiv_cond_add_neg_log_of_measurableSet (measurableSet_toMeasurable μ s)
    (measure_mono_null (Set.compl_subset_compl.2 (subset_toMeasurable μ s)) hρ)

omit [IsProbabilityMeasure ρ] in
/-- The divergence of a conditioned measure from its base measure is the information content of
the event: `KL(μ[|s] ‖ μ) = -log μ(s)`. -/
theorem klDiv_cond_self (hs0 : μ s ≠ 0) : klDiv μ[|s] μ = ENNReal.ofReal (-log (μ.real s)) := by
  rw [← measure_toMeasurable s] at hs0
  rw [← cond_toMeasurable_eq, measureReal_def, ← measure_toMeasurable s, ← measureReal_def]
  have := cond_isProbabilityMeasure (μ := μ) hs0
  rw [klDiv_eq_klDiv_cond_add_neg_log (ρ := μ[|toMeasurable μ s]) (s := toMeasurable μ s)
    (by rw [cond_apply (measurableSet_toMeasurable μ s)]; simp), klDiv_self, zero_add]

/-- **Pythagorean identity**: for `ρ` concentrated on `s`,
`KL(ρ ‖ μ) = KL(ρ ‖ μ[|s]) + KL(μ[|s] ‖ μ)`. -/
theorem klDiv_eq_klDiv_cond_add (hρ : ρ sᶜ = 0) :
    klDiv ρ μ = klDiv ρ μ[|s] + klDiv μ[|s] μ := by
  rcases eq_or_ne (μ s) 0 with hs0 | hs0
  · rw [klDiv_eq_klDiv_cond_add_neg_log hρ, cond_eq_zero_of_meas_eq_zero hs0, klDiv_zero_right,
      top_add, top_add]
  · rw [klDiv_cond_self hs0, klDiv_eq_klDiv_cond_add_neg_log hρ]

/-- The conditioned measure is at least as close to `μ` as any probability measure concentrated
on `s`. -/
theorem klDiv_cond_self_le (hρ : ρ sᶜ = 0) : klDiv μ[|s] μ ≤ klDiv ρ μ :=
  klDiv_eq_klDiv_cond_add (μ := μ) hρ ▸ le_add_self

/-- A probability measure concentrated on `s` is as close to `μ` as the conditioned measure only
if it is the conditioned measure. -/
theorem klDiv_eq_klDiv_cond_self_iff (hs0 : μ s ≠ 0) (hρ : ρ sᶜ = 0) :
    klDiv ρ μ = klDiv μ[|s] μ ↔ ρ = μ[|s] := by
  have := cond_isProbabilityMeasure (μ := μ) hs0
  have hne : klDiv μ[|s] μ ≠ ∞ := by rw [klDiv_cond_self hs0]; exact ENNReal.ofReal_ne_top
  rw [klDiv_eq_klDiv_cond_add (μ := μ) hρ, ← klDiv_eq_zero_iff]
  exact ⟨fun h ↦ (ENNReal.add_left_inj hne).1 (h.trans (zero_add _).symm), fun h ↦ by
    rw [h, zero_add]⟩

end Probability

variable [IsFiniteMeasure μ]

/-- The divergence between two conditionings of a finite measure, the first on an event almost
contained in the second, is the logarithm of the ratio of the masses of the events. -/
theorem klDiv_cond_cond (hs : MeasurableSet s) (ht : MeasurableSet t) (hs0 : μ s ≠ 0)
    (hst : s ≤ᵐ[μ] t) :
    klDiv μ[|s] μ[|t] = ENNReal.ofReal (log (μ.real t / μ.real s)) := by
  have hts : μ[|t] s = (μ t)⁻¹ * μ s := by
    rw [cond_apply ht, Set.inter_comm, measure_congr (Filter.inter_eventuallyEqSet_left.2 hst)]
  have := cond_isProbabilityMeasure (μ := μ) fun h ↦ hs0 (measure_mono_null_ae hst h)
  rw [← cond_cond_of_ae_le hs ht hst, klDiv_cond_self (hts ▸ mul_ne_zero
    (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) hs0), measureReal_def μ[|t], hts,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div,
    ← log_inv, inv_div]

theorem klDiv_cond_cond_eq_top_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    klDiv μ[|s] μ[|t] = ∞ ↔ ¬ s ≤ᵐ[μ] t := by
  refine ⟨fun h hst ↦ ?_, fun h ↦
    klDiv_of_not_ac fun hac ↦ h ((cond_absolutelyContinuous_cond_iff hs ht).1 hac)⟩
  rcases eq_or_ne (μ s) 0 with hs0 | hs0
  · rw [cond_eq_zero_of_meas_eq_zero hs0, klDiv_zero_left] at h
    exact measure_ne_top _ _ h
  · rw [klDiv_cond_cond hs ht hs0 hst] at h
    exact ENNReal.ofReal_ne_top h

end InformationTheory
