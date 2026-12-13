module

public import Linglib.Core.MeasureTheory.Measure.Prod
public import Linglib.Pragmatics.RSA.Speaker

/-!
# Uncertainty about the parse

A speaker unsure how the listener will parse her utterance knows the state and holds a prior over
the parses. The expected-utility speaker soft-maximizes minus the expected divergence of the
parses' listeners from the point mass at her state, so her weight for an utterance is the
geometric mean of their masses there. The listeners of the parses are also given as one listener
on pairs of a parse and a state, which the MaxiMin speaker addresses.

## References

* [spector-2025]
* [M. Franke and L. Bergen, *Theory-Driven Statistical Modeling for Semantics and Pragmatics: A
  Case Study on Grammatically Generated Implicature Readings* (2020)][franke-bergen-2020]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace RSA

section Pipeline

variable {W U O : Type*} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace O]

/-! #### Uncertainty about the parse

A speaker unsure how the listener will parse her utterance knows the state `w` and holds a prior
`ν` over the parses. The expected-utility speaker weighs the parses' listeners by their geometric
mean under `ν`. The MaxiMin speaker addresses them as one listener on pairs of a parse and a
state, believing `ν.prod (dirac w)`, and weighs them by their least value over the parses `ν`
allows. Neither uses an utterance that one of those parses rules out at `w`. -/

section Parse

variable {ι : Type*} [MeasurableSpace ι]

/-- The literal listeners of a family of parses, as one listener on pairs of a parse and a
state. -/
noncomputable def parseListener (L : ι → U → Measure W) (u : U) : Measure (ι × W) :=
  Measure.sum fun i ↦ (L i u).map (Prod.mk i)

instance [Fintype ι] (L : ι → U → Measure W) [∀ i u, IsFiniteMeasure (L i u)] (u : U) :
    IsFiniteMeasure (parseListener L u) := by
  unfold parseListener; infer_instance

variable [MeasurableSingletonClass ι] [MeasurableSingletonClass W] {L : ι → U → Measure W}
  {ν : Measure ι} {u : U} {w : W}

omit [MeasurableSpace U] in
@[simp] theorem parseListener_apply_singleton (L : ι → U → Measure W) (u : U) (i : ι) (w : W) :
    parseListener L u {(i, w)} = L i u {w} := by
  rw [parseListener, Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single i]
  · rw [Measure.map_apply measurable_prodMk_left (measurableSet_singleton _)]
    congr 1; ext; simp
  · intro j hji
    rw [Measure.map_apply measurable_prodMk_left (measurableSet_singleton _)]
    convert measure_empty (μ := L j u)
    ext; simp [hji]

omit [MeasurableSpace U] in
theorem exists_prod_dirac_parseListener_eq_zero_iff :
    (∃ p, ν.prod (Measure.dirac w) {p} ≠ 0 ∧ parseListener L u {p} = 0) ↔
      ∃ i, ν {i} ≠ 0 ∧ L i u {w} = 0 := by
  have h (i : ι) (v : W) : ν.prod (Measure.dirac w) {(i, v)} ≠ 0 ↔ ν {i} ≠ 0 ∧ v = w := by
    rw [Measure.prod_apply_singleton, Measure.dirac_apply]
    by_cases hv : v = w <;> simp [hv, Ne.symm]
  simp [h]

variable [Fintype ι] [Fintype W] [Fintype U] [Countable O] [MeasurableSingletonClass O]

/-- The expected-utility speaker under uncertainty about the parse knows the state `f o` and
holds the prior `ν` over the parses. She soft-maximizes minus the expected divergence of the
parses' listeners from the point mass at her state, less the cost. -/
noncomputable def parseSpeaker (α : ℝ) (C : U → ℝ) (L : ι → U → Measure W) (ν : Measure ι)
    (f : O → W) : Kernel O U :=
  Kernel.softmax fun o u ↦
    α * (-((∫⁻ i, klDiv (Measure.dirac (f o)) (L i u) ∂ν : ℝ≥0∞) : EReal) - (C u : EReal))

instance (α : ℝ) (C : U → ℝ) (L : ι → U → Measure W) (ν : Measure ι) (f : O → W) :
    IsFiniteKernel (parseSpeaker α C L ν f) :=
  inferInstanceAs (IsFiniteKernel (Kernel.softmax _))

variable {α : ℝ} {C : U → ℝ} [∀ i u, IsZeroOrProbabilityMeasure (L i u)] [IsFiniteMeasure ν]
  {f : O → W} {o : O}

omit [MeasurableSpace U] [Fintype U] [MeasurableSpace O] [Countable O]
  [MeasurableSingletonClass O] in
private theorem exp_parseScore (α : ℝ) (C : U → ℝ) (o : O) (u : U) :
    EReal.exp (α * (-((∫⁻ i, klDiv (Measure.dirac (f o)) (L i u) ∂ν : ℝ≥0∞) : EReal) -
        (C u : EReal))) =
      ν.geomMean (fun i ↦ L i u {f o}) ^ α * ENNReal.ofReal (Real.exp (-(α * C u))) := by
  rw [EReal.coe_mul_sub_coe, sub_eq_add_neg, EReal.exp_add, mul_comm (α : EReal), EReal.exp_mul,
    ← EReal.coe_neg, EReal.exp_coe, ← Measure.geomMean_exp_neg]
  simp_rw [klDiv_dirac, exp_neg_surprisal (prob_le_one (μ := L _ u))]

/-- Her weight for an utterance is the geometric mean under `ν` of the parses' listeners' mass at
her state, to the power `α`, times the cost weight. -/
theorem parseSpeaker_eq_ofWeights (α : ℝ) (C : U → ℝ) (L : ι → U → Measure W)
    [∀ i u, IsZeroOrProbabilityMeasure (L i u)] (ν : Measure ι) [IsFiniteMeasure ν] (f : O → W) :
    parseSpeaker α C L ν f = Kernel.ofWeights fun o u ↦
      ν.geomMean (fun i ↦ L i u {f o}) ^ α * ENNReal.ofReal (Real.exp (-(α * C u))) := by
  simp_rw [← exp_parseScore]
  rfl

variable [MeasurableSingletonClass U]

theorem parseSpeaker_apply_singleton (o : O) (u : U) :
    parseSpeaker α C L ν f o {u} =
      ν.geomMean (fun i ↦ L i u {f o}) ^ α * ENNReal.ofReal (Real.exp (-(α * C u))) /
        ∑ u', ν.geomMean (fun i ↦ L i u' {f o}) ^ α * ENNReal.ofReal (Real.exp (-(α * C u'))) := by
  rw [parseSpeaker_eq_ofWeights]
  exact Kernel.ofWeights_apply_singleton _ o u

/-- The expected-utility speaker never uses an utterance that a parse her prior allows rules out
at her state. -/
theorem parseSpeaker_apply_singleton_eq_zero_iff (hα : 0 < α) :
    parseSpeaker α C L ν f o {u} = 0 ↔ ∃ i, ν {i} ≠ 0 ∧ L i u {f o} = 0 := by
  rw [parseSpeaker, Kernel.softmax_apply_singleton_eq_zero_iff, ← EReal.exp_eq_zero_iff,
    exp_parseScore, mul_eq_zero, or_iff_left (by positivity), ENNReal.rpow_eq_zero_iff_of_pos hα,
    Measure.geomMean_eq_zero_iff]
  intro v
  rw [ne_eq, ← EReal.exp_eq_top_iff, exp_parseScore]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα.le
    (Measure.geomMean_ne_top fun _ _ ↦ measure_ne_top _ _)) ENNReal.ofReal_ne_top

end Parse

end Pipeline

end RSA
