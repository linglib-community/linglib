module

public import Linglib.Core.MeasureTheory.Measure.Prod
public import Linglib.Pragmatics.RSA.Speaker

/-!
# Uncertainty about the parse

A speaker may be unsure how the listener will parse an utterance, as with a sentence that may or may
not contain a silent exhaustivity operator. The literal listeners of the parses form one listener on
pairs of a parse and a state, and the speaker has a prior over the parses as part of the belief.

## Main definitions

* `RSA.parseListener`: the listeners of a family of parses as one listener on pairs.

## Main results

* `RSA.speaker_parseListener_apply_singleton_eq_zero_iff`: the speaker never uses an utterance that
  some parse allowed by the prior rules out.

## References

* [spector-2025]
* [franke-bergen-2020]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RSA

section Pipeline

variable {W U O : Type*} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace O]

/-! #### Uncertainty about the parse

A speaker who knows the state `w` and has the prior `ν` over the parses has the belief
`ν.prod (dirac w)`. -/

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
theorem geomMean_prod_dirac_parseListener [Fintype ι] [Fintype W] [IsFiniteMeasure ν] :
    (ν.prod (Measure.dirac w)).geomMean (fun p ↦ parseListener L u {p}) =
      ν.geomMean fun i ↦ L i u {w} := by
  simp only [Measure.geomMean_prod, Measure.geomMean_dirac, parseListener_apply_singleton]

omit [MeasurableSpace U] in
theorem exists_prod_dirac_parseListener_eq_zero_iff :
    (∃ p, ν.prod (Measure.dirac w) {p} ≠ 0 ∧ parseListener L u {p} = 0) ↔
      ∃ i, ν {i} ≠ 0 ∧ L i u {w} = 0 := by
  have h (i : ι) (v : W) : ν.prod (Measure.dirac w) {(i, v)} ≠ 0 ↔ ν {i} ≠ 0 ∧ v = w := by
    rw [Measure.prod_apply_singleton, Measure.dirac_apply]
    by_cases hv : v = w <;> simp [hv, Ne.symm]
  simp [h]

variable [Fintype ι] [Fintype W] [Fintype U] [MeasurableSingletonClass U] [Countable O]
  [MeasurableSingletonClass O] {α : ℝ} {C : U → ℝ} [∀ i u, IsFiniteMeasure (L i u)] {o : O}

/-- The expected-utility speaker never uses an utterance that some parse allowed by the prior rules
out at the state. -/
theorem speaker_parseListener_apply_singleton_eq_zero_iff [IsFiniteMeasure ν] (f : O → W)
    (hα : 0 < α) :
    speaker α C (parseListener L) (fun o ↦ ν.prod (Measure.dirac (f o))) o {u} = 0 ↔
      ∃ i, ν {i} ≠ 0 ∧ L i u {f o} = 0 := by
  rw [speaker_apply_singleton_eq_zero_iff hα, exists_prod_dirac_parseListener_eq_zero_iff]

end Parse

end Pipeline

end RSA
