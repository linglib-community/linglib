/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Probability.Decision.Risk.Basic
public import Mathlib.Probability.Decision.Risk.Countable
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Count
public import Linglib.Core.Probability.Kernel.Composition.Lemmas
public import Linglib.Core.Probability.Kernel.OfWeights

/-!
# Blackwell comparison of experiments

A statistical *experiment* is a Markov kernel `P : Kernel Θ 𝓧` that generates data in `𝓧` from a
parameter in `Θ`. An experiment `P'` is a *garbling* of `P` if `P' = η ∘ₖ P` for some Markov kernel
`η`, so that the data of `P'` can be produced from the data of `P` without knowing the parameter.

Blackwell's theorem states that `P'` is a garbling of `P` if and only if, for every decision
problem, the Bayes risk under `P` is no greater than under `P'`. It is proved here for finite
spaces.

## Main definitions

* `ProbabilityTheory.Kernel.IsGarblingOf`: `P'` is a Markov garbling of `P`.
* `ProbabilityTheory.Kernel.BlackwellDominates`: `P` has Bayes risk no greater than `P'` for every
  decision problem and prior.

## Main results

* `ProbabilityTheory.blackwellDominates_of_isGarblingOf`: a garbling is dominated (the
  data-processing direction).
* `ProbabilityTheory.isGarblingOf_of_forall_bayesRisk_le`: the converse on finite spaces, already
  for a single prior that charges every parameter (the Blackwell–Sherman–Stein direction).
* `ProbabilityTheory.isGarblingOf_iff_blackwellDominates`: the two directions combined.

## Implementation notes

`Kernel.BlackwellDominates` quantifies over all decision problems and priors, since dominance in a
single one, such as a constant loss, does not force garbling. Its action spaces live in the
universe of `𝓧'`, which the converse uses as the action space.

`[UPSTREAM]` candidate for `Mathlib/Probability/Decision/Blackwell.lean`.

## References

* [blackwell-1953]
-/

@[expose] public section

universe u

open MeasureTheory Convexity
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

-- `𝓧'` (the garbled experiment's outcome space) is pinned to the universe `u` of the action-space
-- quantifier in `Kernel.BlackwellDominates`: the converse proof uses `𝓧'` itself as an action
-- space, so the two must cohabit a universe. `Θ`, `𝓧` stay fully universe-polymorphic.
variable {Θ 𝓧 : Type*} {𝓧' : Type u} [mΘ : MeasurableSpace Θ]
  [m𝓧 : MeasurableSpace 𝓧] [m𝓧' : MeasurableSpace 𝓧']

/-- `P'` is a garbling of `P` when a Markov kernel `η` post-processes `P` into `P'`, so that
`P' = η ∘ₖ P` and `P` is at least as informative as `P'`. -/
def Kernel.IsGarblingOf (P' : Kernel Θ 𝓧') (P : Kernel Θ 𝓧) : Prop :=
  ∃ η : Kernel 𝓧 𝓧', IsMarkovKernel η ∧ P' = η ∘ₖ P

@[refl]
protected theorem Kernel.IsGarblingOf.refl (P : Kernel Θ 𝓧) [IsMarkovKernel P] :
    P.IsGarblingOf P :=
  ⟨Kernel.id, inferInstance, (Kernel.id_comp P).symm⟩

protected theorem Kernel.IsGarblingOf.trans {𝓧'' : Type*} [MeasurableSpace 𝓧'']
    {P'' : Kernel Θ 𝓧''} {P' : Kernel Θ 𝓧'} {P : Kernel Θ 𝓧}
    (h₂ : P''.IsGarblingOf P') (h₁ : P'.IsGarblingOf P) :
    P''.IsGarblingOf P := by
  obtain ⟨η₂, hη₂, rfl⟩ := h₂
  obtain ⟨η₁, hη₁, rfl⟩ := h₁
  have := hη₁; have := hη₂
  exact ⟨η₂ ∘ₖ η₁, inferInstance, (η₂.comp_assoc η₁ P).symm⟩

/-- `P` Blackwell-dominates `P'` when, for every decision problem (an action space `𝓨` with a
loss `ℓ`) and every prior `π`, the Bayes risk under `P` is at most that under `P'`. -/
def Kernel.BlackwellDominates (P : Kernel Θ 𝓧) (P' : Kernel Θ 𝓧') : Prop :=
  ∀ {𝓨 : Type u} [MeasurableSpace 𝓨] (ℓ : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ),
    bayesRisk ℓ P π ≤ bayesRisk ℓ P' π

theorem bayesRisk_le_of_isGarblingOf {𝓨 : Type u} [MeasurableSpace 𝓨]
    (ℓ : Θ → 𝓨 → ℝ≥0∞) {P : Kernel Θ 𝓧} {P' : Kernel Θ 𝓧'}
    (h : P'.IsGarblingOf P) (π : Measure Θ) :
    bayesRisk ℓ P π ≤ bayesRisk ℓ P' π := by
  obtain ⟨η, hη, rfl⟩ := h
  have := hη
  exact bayesRisk_le_bayesRisk_comp ℓ P π η

/-- A garbling of `P` is Blackwell-dominated by `P`. -/
theorem blackwellDominates_of_isGarblingOf {P : Kernel Θ 𝓧} {P' : Kernel Θ 𝓧'}
    (h : P'.IsGarblingOf P) : P.BlackwellDominates P' :=
  fun ℓ π ↦ bayesRisk_le_of_isGarblingOf ℓ h π

/-! ### The converse on finite spaces

The matrices of the garblings of `P` form a compact convex set. If the matrix of `P'` lies outside
it, a separating functional gives a loss with a smaller Bayes risk for `P'` than for `P`. -/

section Finite

variable [Fintype 𝓧] [MeasurableSingletonClass 𝓧] [Fintype 𝓧'] [MeasurableSingletonClass 𝓧']

/-- The matrix of a kernel into a finite space has the mass of `x'` under `Q θ` at `(θ, x')`. -/
private noncomputable def toMatrix (Q : Kernel Θ 𝓧') : Θ × 𝓧' → ℝ := fun p ↦ (Q p.1).real {p.2}

/-- Composition with `P`, as a linear map on matrices. -/
private noncomputable def compMap (P : Kernel Θ 𝓧) : (𝓧 → 𝓧' → ℝ) →ₗ[ℝ] (Θ × 𝓧' → ℝ) where
  toFun M p := ∑ x, (P p.1).real {x} * M x p.2
  map_add' M N := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c M := by ext; simp [Finset.mul_sum, mul_left_comm]

/-- The matrices of the garblings of `P` are the images of the stochastic matrices. -/
private theorem image_compMap (P : Kernel Θ 𝓧) [IsMarkovKernel P] :
    compMap P '' (Set.univ.pi fun _ ↦ Set.range fun w : StdSimplex ℝ 𝓧' ↦ ⇑w.weights) =
      {v | ∃ η : Kernel 𝓧 𝓧', IsMarkovKernel η ∧ toMatrix (η ∘ₖ P) = v} := by
  ext v
  simp only [Set.mem_image, Set.mem_univ_pi, StdSimplex.range_toFun_comp_weights, Set.mem_inter_iff,
    Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, hM, rfl⟩
    have hη : ∀ x x', Kernel.ofWeights (fun x x' ↦ ENNReal.ofReal (M x x')) x {x'} =
        ENNReal.ofReal (M x x') := fun x x' ↦ by
      rw [Kernel.ofWeights_ofReal_apply_singleton (hM x).1, (hM x).2, div_one]
    have : IsMarkovKernel (Kernel.ofWeights fun x x' ↦ ENNReal.ofReal (M x x')) :=
      Kernel.isMarkovKernel_ofWeights (fun x ↦ by
        by_contra! h
        have := (hM x).2
        rw [Finset.sum_eq_zero fun x' _ ↦ (ENNReal.ofReal_eq_zero.1 (h x')).antisymm ((hM x).1 x')]
          at this
        exact zero_ne_one this) fun _ _ ↦ ENNReal.ofReal_ne_top
    refine ⟨_, this, funext fun p ↦ ?_⟩
    rw [toMatrix, Kernel.comp_real_singleton]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [measureReal_def (Kernel.ofWeights _ x), hη, ENNReal.toReal_ofReal ((hM x).1 _)]
  · rintro ⟨η, hη, rfl⟩
    exact ⟨fun x x' ↦ (η x).real {x'}, fun x ↦ ⟨fun _ ↦ measureReal_nonneg, by simp⟩,
      funext fun p ↦ (Kernel.comp_real_singleton η P p.1 p.2).symm⟩

private theorem avgRisk_id_eq [Fintype Θ] [MeasurableSingletonClass Θ] (π : Measure Θ)
    [IsFiniteMeasure π] (hπ : ∀ θ, π {θ} ≠ 0) {a : Θ × 𝓧' → ℝ} (ha : ∀ p, 0 ≤ a p)
    (Q : Kernel Θ 𝓧') [IsMarkovKernel Q] :
    avgRisk (fun θ x' ↦ ENNReal.ofReal (a (θ, x')) / π {θ}) Q Kernel.id π =
      ENNReal.ofReal (∑ p, toMatrix Q p * a p) := by
  have hn p : 0 ≤ toMatrix Q p * a p := mul_nonneg measureReal_nonneg (ha p)
  rw [avgRisk_fintype, Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ Finset.sum_nonneg fun x' _ ↦ hn _]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Kernel.id_comp, lintegral_fintype, Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg fun x' _ ↦ hn _]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [toMatrix, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_right_comm,
    ENNReal.div_mul_cancel (hπ θ) (measure_ne_top _ _), mul_comm]

end Finite

/-- On finite spaces, if for some prior that charges every parameter the Bayes risk under `P` is at
most that under `P'` for every finite loss on the actions `𝓧'`, then `P'` is a garbling of `P`. -/
theorem isGarblingOf_of_forall_bayesRisk_le [Finite Θ] [Finite 𝓧] [Finite 𝓧']
    [MeasurableSingletonClass Θ] [MeasurableSingletonClass 𝓧] [MeasurableSingletonClass 𝓧']
    {P : Kernel Θ 𝓧} {P' : Kernel Θ 𝓧'} [IsMarkovKernel P] [IsMarkovKernel P']
    (π : Measure Θ) [IsFiniteMeasure π] (hπ : ∀ θ, π {θ} ≠ 0)
    (h : ∀ ℓ : Θ → 𝓧' → ℝ≥0∞, (∀ θ x', ℓ θ x' ≠ ∞) → bayesRisk ℓ P π ≤ bayesRisk ℓ P' π) :
    P'.IsGarblingOf P := by
  classical
  cases nonempty_fintype Θ
  cases nonempty_fintype 𝓧
  cases nonempty_fintype 𝓧'
  set K : Set (Θ × 𝓧' → ℝ) := {v | ∃ η : Kernel 𝓧 𝓧', IsMarkovKernel η ∧ toMatrix (η ∘ₖ P) = v}
    with hK
  have hconv : Convex ℝ K := by
    rw [hK, ← image_compMap]
    exact (convex_pi fun _ _ ↦ ConvexSpace.AffineMap.convex_range
      ⟨_, (IsAffineMap.linearMap Finsupp.lcoeFun).comp (StdSimplex.isAffineMap_weights ℝ 𝓧')⟩)
      |>.linear_image _
  have hclosed : IsClosed K := by
    rw [hK, ← image_compMap]
    exact ((isCompact_univ_pi fun _ ↦ isCompact_range
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ 𝓧').continuous).image
      (compMap P).continuous_of_finiteDimensional).isClosed
  by_cases hmem : toMatrix P' ∈ K
  · obtain ⟨η, hη, h⟩ := hmem
    refine ⟨η, hη, Kernel.ext fun θ ↦ Measure.ext_of_singleton fun x' ↦ ?_⟩
    exact ((measureReal_eq_measureReal_iff).1 (congrFun h (θ, x'))).symm
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed hconv hclosed hmem
  -- the coordinates of `f`, shifted to be nonnegative
  set b : Θ × 𝓧' → ℝ := fun p ↦ f (Pi.single p 1)
  set C : ℝ := ∑ p, |b p|
  have hb p : 0 ≤ b p + C := by
    linarith [neg_abs_le (b p), Finset.single_le_sum (fun i _ ↦ abs_nonneg (b i))
      (Finset.mem_univ p)]
  have hsum (Q : Kernel Θ 𝓧') [IsMarkovKernel Q] :
      ∑ p, toMatrix Q p * (b p + C) = f (toMatrix Q) + Fintype.card Θ * C := by
    have h1 : ∑ p, toMatrix Q p = Fintype.card Θ := by
      simp [Fintype.sum_prod_type, toMatrix]
    have h2 : f (toMatrix Q) = ∑ p, toMatrix Q p * b p := by
      conv_lhs => rw [← Finset.univ_sum_single (toMatrix Q), map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, h2]
  set ℓ : Θ → 𝓧' → ℝ≥0∞ := fun θ x' ↦ ENNReal.ofReal (b (θ, x') + C) / π {θ}
  have hrisk (Q : Kernel Θ 𝓧') [IsMarkovKernel Q] :
      avgRisk ℓ Q Kernel.id π = ENNReal.ofReal (f (toMatrix Q) + Fintype.card Θ * C) := by
    rw [← hsum Q, ← avgRisk_id_eq π hπ hb Q]
  have h0 : 0 ≤ f (toMatrix P') + Fintype.card Θ * C := by
    rw [← hsum P']
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg measureReal_nonneg (hb p)
  refine absurd (h ℓ fun θ x' ↦ ENNReal.div_ne_top ENNReal.ofReal_ne_top (hπ θ)) (not_le.2 ?_)
  calc bayesRisk ℓ P' π ≤ ENNReal.ofReal (f (toMatrix P') + Fintype.card Θ * C) :=
        (bayesRisk_le_avgRisk ℓ P' Kernel.id π).trans_eq (hrisk P')
    _ < ENNReal.ofReal (u + Fintype.card Θ * C) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    _ ≤ bayesRisk ℓ P π := le_iInf₂ fun κ hκ ↦ by
        rw [show avgRisk ℓ P κ π = avgRisk ℓ (κ ∘ₖ P) Kernel.id π by simp [avgRisk], hrisk]
        exact ENNReal.ofReal_le_ofReal (by linarith [hgt _ ⟨κ, hκ, rfl⟩])

/-- On finite spaces with Markov `P` and `P'`, `P'` is a garbling of `P` exactly when `P`
Blackwell-dominates `P'`.

Both kernels have to be Markov. The zero kernel dominates every `P'` into a nonempty space, since
its Bayes risk is `0` whenever there is an action, yet `η ∘ₖ 0 = 0`. Over a one-point sample space
`P' = 2 • P` has twice the Bayes risk of `P` for every loss, yet is no Markov garbling of `P`. -/
theorem isGarblingOf_iff_blackwellDominates [Finite Θ] [Finite 𝓧] [Finite 𝓧']
    [MeasurableSingletonClass Θ] [MeasurableSingletonClass 𝓧] [MeasurableSingletonClass 𝓧']
    {P : Kernel Θ 𝓧} {P' : Kernel Θ 𝓧'} [IsMarkovKernel P] [IsMarkovKernel P'] :
    P'.IsGarblingOf P ↔ P.BlackwellDominates P' :=
  ⟨blackwellDominates_of_isGarblingOf, fun h ↦
    isGarblingOf_of_forall_bayesRisk_le .count (by simp) fun ℓ _ ↦ h ℓ _⟩

/-! ### Deterministic experiments: partitions as kernels

A deterministic classifier `f : Θ → 𝓧` is the experiment `Kernel.deterministic f hf`, an
error-free observation of the cell of `θ` in the partition of `Θ` into the fibers of `f`.
Between deterministic experiments the garbling order is functional factoring. -/

/-- `deterministic g` is a garbling of `deterministic f` exactly when `g` factors through `f`;
randomized post-processing gains nothing between deterministic experiments. -/
theorem Kernel.deterministic_isGarblingOf_deterministic_iff {𝓨 : Type*}
    [MeasurableSpace 𝓨] [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    [MeasurableSingletonClass 𝓨] [Nonempty 𝓨]
    {f : Θ → 𝓧} {g : Θ → 𝓨} (hf : Measurable f) (hg : Measurable g) :
    (Kernel.deterministic g hg).IsGarblingOf (Kernel.deterministic f hf) ↔
      ∃ ψ : 𝓧 → 𝓨, g = ψ ∘ f := by
  constructor
  · rintro ⟨η, hη, hcomp⟩
    have hpt : ∀ θ, η (f θ) = Measure.dirac (g θ) := by
      intro θ
      have h1 : (η ∘ₖ Kernel.deterministic f hf) θ = η (f θ) := by
        rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
      rw [← h1, ← hcomp, Kernel.deterministic_apply]
    have hft : Function.FactorsThrough g f := by
      intro θ θ' hff
      have h12 : Measure.dirac (g θ) = Measure.dirac (g θ') := by
        rw [← hpt θ, ← hpt θ', hff]
      by_contra hne
      have he := congrArg (fun μ : Measure 𝓨 ↦ μ {g θ}) h12
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _)] at he
      simp [Ne.symm hne] at he
    exact ⟨Function.extend f g (fun _ ↦ Classical.arbitrary 𝓨),
      (hft.extend_comp _).symm⟩
  · rintro ⟨ψ, rfl⟩
    exact ⟨Kernel.deterministic ψ (measurable_of_countable ψ), inferInstance,
      (Kernel.deterministic_comp_deterministic hf (measurable_of_countable ψ)).symm⟩

end ProbabilityTheory
