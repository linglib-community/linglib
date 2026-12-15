/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.MeasureTheory.Constructions.List
public import Linglib.Core.Probability.ConditionalProbability

/-!
# Residuals of a measure on lists

The left quotient of a measure `μ` on lists by a list `c` is the measure `s ↦ μ {c ++ w | w ∈ s}`,
the pullback of `μ` along `c ++ ·`. Its total mass is the measure of the cylinder of `c`, and
normalizing it gives the residual of `μ` by `c`, the law of what follows `c` among the lists that
begin with `c`: the residual gives `w` the probability `μ {c ++ w} / μ c.cylinder`. Left quotients
by `c` and then by `u` compose to the left quotient by `c ++ u`, and so do residuals of a finite
measure.

## Main definitions

* `MeasureTheory.Measure.leftQuotient μ c`: the left quotient of `μ` by `c`.
* `MeasureTheory.Measure.residual μ c`: the residual of `μ` by `c`.

## Main results

* `MeasureTheory.Measure.residual_apply`: the residual of a set is the conditional probability of
  its translate by `c` given the cylinder of `c`.
* `MeasureTheory.Measure.residual_append`: the residual by `c ++ u` is the residual by `u` of the
  residual by `c`.

## Implementation notes

`Measure.leftQuotient` is the analogue for measures of mathlib's `Language.leftQuotient`. It is
linear in the measure and composes without hypotheses. The residual is neither linear nor, at a
list whose cylinder has infinite measure, compatible with composition, so statements about it are
derived from statements about the left quotient. Where the cylinder of `c` is null the residual is
the zero measure.

## References

* [denis-esposito-2008]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} (μ : Measure (List α))

/-! ### Left quotients -/

/-- The left quotient of a measure on lists by `c` gives a set `s` the measure of the lists
`c ++ w` with `w ∈ s`. -/
noncomputable def leftQuotient (c : List α) : Measure (List α) := μ.comap (c ++ ·)

theorem leftQuotient_apply (c : List α) (s : Set (List α)) :
    μ.leftQuotient c s = μ ((c ++ ·) '' s) :=
  (List.measurableEmbedding_append_left c).comap_apply μ s

@[simp] theorem leftQuotient_nil : μ.leftQuotient [] = μ := by simp [leftQuotient]

theorem leftQuotient_append (c u : List α) :
    μ.leftQuotient (c ++ u) = (μ.leftQuotient c).leftQuotient u := by
  ext s
  simp_rw [leftQuotient_apply, Set.image_image, List.append_assoc]

@[simp] theorem leftQuotient_singleton (c w : List α) : μ.leftQuotient c {w} = μ {c ++ w} := by
  rw [leftQuotient_apply, Set.image_singleton]

@[simp] theorem leftQuotient_cylinder (c w : List α) :
    μ.leftQuotient c w.cylinder = μ (c ++ w).cylinder := by
  rw [leftQuotient_apply, List.image_append_cylinder]

@[simp] theorem leftQuotient_univ (c : List α) : μ.leftQuotient c Set.univ = μ c.cylinder := by
  simpa using μ.leftQuotient_cylinder c []

theorem leftQuotient_smul (r : ℝ≥0∞) (c : List α) :
    (r • μ).leftQuotient c = r • μ.leftQuotient c :=
  comap_smul r

/-! ### Residuals -/

/-- The residual of a measure on lists by `c` is the left quotient by `c`, normalized: the law of
what follows `c` among the lists beginning with `c`. -/
noncomputable def residual (c : List α) : Measure (List α) := (μ.leftQuotient c)[|Set.univ]

theorem residual_eq_smul (c : List α) : μ.residual c = (μ c.cylinder)⁻¹ • μ.leftQuotient c := by
  rw [residual, ProbabilityTheory.cond, leftQuotient_univ, restrict_univ]

instance (c : List α) : IsZeroOrProbabilityMeasure (μ.residual c) := by
  unfold residual
  infer_instance

/-- The residual by `c` of a set `s` is the conditional probability of the lists `c ++ w` with
`w ∈ s` among the lists beginning with `c`. -/
theorem residual_apply (c : List α) (s : Set (List α)) :
    μ.residual c s = μ[(c ++ ·) '' s | c.cylinder] := by
  rw [residual_eq_smul, smul_apply, leftQuotient_apply, smul_eq_mul, cond_apply .of_discrete,
    Set.inter_eq_right.2 (List.range_append_left c ▸ Set.image_subset_range _ s)]

theorem residual_singleton (c w : List α) : μ.residual c {w} = μ[{c ++ w} | c.cylinder] := by
  rw [residual_apply, Set.image_singleton]

theorem residual_cylinder (c w : List α) :
    μ.residual c w.cylinder = μ[(c ++ w).cylinder | c.cylinder] := by
  rw [residual_apply, List.image_append_cylinder]

variable [IsFiniteMeasure μ]

variable {μ} in
theorem residual_eq_zero_iff {c : List α} : μ.residual c = 0 ↔ μ c.cylinder = 0 := by
  simp [residual]

variable {μ} in
theorem isProbabilityMeasure_residual {c : List α} (hc : μ c.cylinder ≠ 0) :
    IsProbabilityMeasure (μ.residual c) :=
  (eq_zero_or_isProbabilityMeasure _).resolve_left (residual_eq_zero_iff.not.2 hc)

/-- The residual by `c ++ u` is the residual by `u` of the residual by `c`. -/
theorem residual_append (c u : List α) : μ.residual (c ++ u) = (μ.residual c).residual u := by
  rcases eq_or_ne (μ c.cylinder) 0 with h | h
  · rw [residual_eq_zero_iff.2 (measure_mono_null (c.cylinder_append_subset u) h),
      residual_eq_zero_iff.2 h, residual_eq_zero_iff.2 rfl]
  · rw [residual_eq_smul μ c, residual, residual, leftQuotient_smul, leftQuotient_append,
      cond_smul (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (ENNReal.inv_ne_top.2 h)]

end MeasureTheory.Measure
