/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.WordOrder.DirectionPattern
public import Linglib.Syntax.WordOrder.NeighborArrangement
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.UniformOn
import Mathlib.Order.Prod.Lex.Basic

/-!
# Linearizations of a dependency tree

A linearization of a digraph `G` of dependencies orders its words so that every phrase is
unbroken. Each head then precedes or follows each of its dependents. Conversely, on a branching
every choice of these directions is realized by some projective order: order each head with its
dependents as the directions require, the dependents on one side in any order, and this neighbour
arrangement determines one of the sentence.

Random linearization takes a direction pattern to the uniform law on the projective orders that
realize it. It is a Markov kernel, and a law of the directions composed with it is a law of the
sentence. Random baselines for dependency length arise in this way. They draw the direction of
each dependency independently, or keep the observed directions, and then linearize.

## Main definitions

* `WordOrder.linearizations`: the projective arrangements with given directions.
* `WordOrder.linearize`: random linearization, as a kernel.
* `WordOrder.fairDirections`: independent directions, each with equal probability.

## Main results

* `WordOrder.exists_isProjective_headDirection_eq`: every direction pattern on a branching is
  realized by a projective arrangement.
* `WordOrder.linearize_comp_preimage_pattern`: the directions of the linearized sentence have the
  law they were drawn from.
* `WordOrder.linearize_comp_withDensity`: a density on directions commutes with linearization.
* `WordOrder.measurePreserving_mirror_linearize`: a law of the directions invariant under reversal
  gives a law of the sentence invariant under mirroring.

## Implementation notes

Directions are drawn for all pairs of
words, and only those of the arcs matter.

## References

* [jing-blasi-bickel-2022]
* [kuhlmann-2007]
* [kuhlmann-nivre-2006]
-/

@[expose] public section

open Function Relation

namespace WordOrder

variable {V : Type*} {G : Digraph V}

/-- Every assignment of directions to the arcs of a branching is realized by a projective
arrangement. -/
theorem exists_isProjective_headDirection_eq [Fintype V] {n : ℕ} (hn : Fintype.card V = n)
    (hG : G.IsBranching) (d : DirectionPattern V) :
    ∃ σ : Arrangement V n, (G.comap σ.symm).IsProjective ∧
      ∀ v w, G.Adj v w → σ.headDirection v w = d (v, w) := by
  classical
  -- around `v`: the dependents before `v`, then `v`, then the dependents after it
  let side (v w : V) : ℕ := if w = v then 1 else if d (v, w) = .headFinal then 0 else 2
  let key (i : Option V) (w : V) : ℕ ×ₗ Fin (Fintype.card V) :=
    toLex (i.elim 0 (side · w), Fintype.equivFin V w)
  have hkey : ∀ i, Function.Injective fun w : Digraph.NeighborArrangement.carrier G i ↦ key i w :=
    fun i a b h ↦
    Subtype.ext ((Fintype.equivFin V).injective (Prod.ext_iff.1 (toLex.injective h)).2)
  let o : G.NeighborArrangement := fun i ↦ .ofInjective _ (hkey i) (Fintype.card_coe _)
  refine ⟨o.arrangement hn hG, o.isProjective_arrangement hn hG, fun v w h ↦ ?_⟩
  have hwv : w ≠ v := (hG.ne_of_adj h).symm
  have hlt := o.arrangement_lt_iff hn hG (i := some v) (x := ⟨v, Finset.mem_insert_self _ _⟩)
    (y := ⟨w, Finset.mem_insert_of_mem (Digraph.mem_outNeighborFinset.2 h)⟩)
  have hdir : o.arrangement hn hG v < o.arrangement hn hG w ↔ d (v, w) = .headInitial := by
    refine hlt.trans ((Arrangement.ofInjective_lt_iff _ _).trans ?_)
    cases hd : d (v, w) <;> simp [key, side, hwv, hd, Prod.Lex.toLex_lt_toLex]
  cases hd : d (v, w)
  · exact Arrangement.headDirection_eq_headInitial.2 (hdir.2 hd)
  · exact Arrangement.headDirection_eq_headFinal.2 fun h' ↦ by simp [hdir.1 h'] at hd

/-! ### Random linearization -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

instance : MeasurableSpace HeadDirection := ⊤

instance : DiscreteMeasurableSpace HeadDirection := ⟨fun _ ↦ trivial⟩

/-- The projective arrangements in which the arcs of `G` have the directions `d` gives them. -/
def linearizations {n : ℕ} (G : Digraph V) (d : DirectionPattern V) : Set (Arrangement V n) :=
  {σ | (∀ p : V × V, G.Adj p.1 p.2 → σ.pattern p = d p) ∧ (G.comap σ.symm).IsProjective}

variable {n : ℕ} {d : DirectionPattern V}

theorem linearizations_congr {d' : DirectionPattern V}
    (h : ∀ p : V × V, G.Adj p.1 p.2 → d p = d' p) :
    (linearizations G d : Set (Arrangement V n)) = linearizations G d' := by
  ext σ
  exact and_congr_left' (forall₂_congr fun p hp ↦ by rw [h p hp])

theorem linearizations_nonempty [Fintype V] (hn : Fintype.card V = n) (hG : G.IsBranching)
    (d : DirectionPattern V) : (linearizations G d : Set (Arrangement V n)).Nonempty := by
  obtain ⟨σ, h₁, h₂⟩ := exists_isProjective_headDirection_eq hn hG d
  exact ⟨σ, fun p hp ↦ h₂ _ _ hp, h₁⟩

theorem preimage_mirror_linearizations (hG : G.IsBranching) (d : DirectionPattern V) :
    Arrangement.mirror ⁻¹' (linearizations G d.swap : Set (Arrangement V n)) =
      linearizations G d := by
  ext σ
  refine and_congr (forall₂_congr fun p hp ↦ ?_) ?_
  · rw [Arrangement.pattern_apply, Arrangement.headDirection_mirror (hG.ne_of_adj hp),
      DirectionPattern.swap_apply, HeadDirection.swap_injective.eq_iff, Arrangement.pattern_apply]
  · exact Digraph.isProjective_mirror (G := G.comap σ.symm)

section Kernel

variable [Fintype V] [MeasurableSpace (Arrangement V n)] [DiscreteMeasurableSpace (Arrangement V n)]

/-- Random linearization: the uniform law on the projective arrangements with the given
directions. -/
noncomputable def linearize (G : Digraph V) : Kernel (DirectionPattern V) (Arrangement V n) :=
  Kernel.ofFunOfCountable fun d ↦ uniformOn (linearizations G d)

omit [DiscreteMeasurableSpace (Arrangement V n)] in
theorem linearize_apply (d : DirectionPattern V) :
    (linearize G d : Measure (Arrangement V n)) = uniformOn (linearizations G d) := rfl

theorem isMarkovKernel_linearize (hn : Fintype.card V = n) (hG : G.IsBranching) :
    IsMarkovKernel (linearize G : Kernel (DirectionPattern V) (Arrangement V n)) :=
  ⟨fun d ↦ isProbabilityMeasure_uniformOn (Set.toFinite _) (linearizations_nonempty hn hG d)⟩

/-- Random linearization realizes the directions it is given: a set of patterns that depends on the
directions of the arcs alone keeps its probability. -/
theorem linearize_comp_preimage_pattern (hn : Fintype.card V = n) (hG : G.IsBranching)
    (π : Measure (DirectionPattern V)) {S : Set (DirectionPattern V)}
    (hS : ∀ d d' : DirectionPattern V, (∀ p : V × V, G.Adj p.1 p.2 → d p = d' p) →
      (d ∈ S ↔ d' ∈ S)) :
    (linearize G ∘ₘ π : Measure (Arrangement V n)) (Arrangement.pattern ⁻¹' S) = π S := by
  rw [Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    ← lintegral_indicator_one (.of_discrete)]
  refine lintegral_congr fun d ↦ ?_
  rw [linearize_apply]
  by_cases h : d ∈ S
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact uniformOn_eq_one_of (Set.toFinite _) (linearizations_nonempty hn hG d)
      fun σ hσ ↦ (hS _ _ hσ.1).2 h
  · rw [Set.indicator_of_notMem h, uniformOn_eq_zero_iff (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    exact fun σ hσ ↦ h ((hS _ _ hσ.1.1).1 hσ.2)

theorem linearize_comp_agree (hn : Fintype.card V = n) (hG : G.IsBranching)
    (π : Measure (DirectionPattern V)) (d : DirectionPattern V) :
    (linearize G ∘ₘ π : Measure (Arrangement V n))
        {σ | ∀ p : V × V, G.Adj p.1 p.2 → σ.pattern p = d p} =
      π {d' | ∀ p : V × V, G.Adj p.1 p.2 → d' p = d p} :=
  linearize_comp_preimage_pattern hn hG π
    (S := {d' : DirectionPattern V | ∀ p : V × V, G.Adj p.1 p.2 → d' p = d p})
    fun _ _ h ↦ forall₂_congr fun p hp ↦ by rw [h p hp]

theorem linearize_comp_singleton (π : Measure (DirectionPattern V)) {σ : Arrangement V n}
    (hσ : (G.comap σ.symm).IsProjective) :
    (linearize G ∘ₘ π : Measure (Arrangement V n)) {σ} =
      (Measure.count (linearizations G σ.pattern : Set (Arrangement V n)))⁻¹ *
        π {d | ∀ p : V × V, G.Adj p.1 p.2 → d p = σ.pattern p} := by
  rw [Measure.bind_apply .of_discrete (Kernel.aemeasurable _), ← lintegral_indicator_const
    .of_discrete]
  refine lintegral_congr fun d ↦ ?_
  rw [linearize_apply]
  by_cases h : ∀ p : V × V, G.Adj p.1 p.2 → d p = σ.pattern p
  · rw [Set.indicator_of_mem
      (s := {d : DirectionPattern V | ∀ p : V × V, G.Adj p.1 p.2 → d p = σ.pattern p}) h,
      linearizations_congr h, uniformOn,
      cond_apply .of_discrete, Set.inter_eq_right.2, Measure.count_singleton, mul_one]
    exact Set.singleton_subset_iff.2 ⟨fun _ _ ↦ rfl, hσ⟩
  · rw [Set.indicator_of_notMem
      (s := {d : DirectionPattern V | ∀ p : V × V, G.Adj p.1 p.2 → d p = σ.pattern p}) h,
      uniformOn_eq_zero_iff (Set.toFinite _), Set.inter_singleton_eq_empty]
    exact fun hd ↦ h fun p hp ↦ (hd.1 p hp).symm

/-- A density that depends on the directions of the arcs alone can be applied before or after
linearization. -/
theorem linearize_comp_withDensity (π : Measure (DirectionPattern V))
    {f : DirectionPattern V → ℝ≥0∞}
    (hf : ∀ d d' : DirectionPattern V, (∀ p : V × V, G.Adj p.1 p.2 → d p = d' p) → f d = f d') :
    (linearize G ∘ₘ π : Measure (Arrangement V n)).withDensity (fun σ ↦ f σ.pattern) =
      linearize G ∘ₘ π.withDensity f := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [withDensity_apply _ .of_discrete, lintegral_singleton,
    Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ .of_discrete .of_discrete,
    ← lintegral_const_mul _ .of_discrete]
  refine lintegral_congr fun d ↦ ?_
  rw [Pi.mul_apply, linearize_apply]
  by_cases h : σ ∈ linearizations G d
  · rw [hf _ _ h.1]
  · rw [(uniformOn_eq_zero_iff (Set.toFinite _)).2 (Set.inter_singleton_eq_empty.2 h), mul_zero,
      mul_zero]

theorem linearize_comp_singleton_eq_zero (π : Measure (DirectionPattern V)) {σ : Arrangement V n}
    (hσ : ¬ (G.comap σ.symm).IsProjective) :
    (linearize G ∘ₘ π : Measure (Arrangement V n)) {σ} = 0 := by
  rw [Measure.bind_apply .of_discrete (Kernel.aemeasurable _)]
  refine (lintegral_congr fun d ↦ ?_).trans lintegral_zero
  rw [linearize_apply, uniformOn_eq_zero_iff (Set.toFinite _), Set.inter_singleton_eq_empty]
  exact fun hd ↦ hσ hd.2

/-- If the law of the directions is invariant under reversal, so is the law of the sentence. -/
theorem measurePreserving_mirror_linearize (hG : G.IsBranching) {π : Measure (DirectionPattern V)}
    (hπ : MeasurePreserving DirectionPattern.swap π π) :
    MeasurePreserving Arrangement.mirror (linearize G ∘ₘ π : Measure (Arrangement V n))
      (linearize G ∘ₘ π) := by
  refine ⟨.of_discrete, Measure.ext fun s _ ↦ ?_⟩
  have hc : ∀ s : Set (Arrangement V n), Measure.count (Arrangement.mirror ⁻¹' s) =
      Measure.count s := fun s ↦ by
    rw [Measure.count_apply .of_discrete, Measure.count_apply .of_discrete,
      Set.encard_preimage_of_bijective Arrangement.mirror_involutive.bijective]
  rw [Measure.map_apply .of_discrete .of_discrete,
    Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    ← hπ.lintegral_comp .of_discrete]
  refine lintegral_congr fun d ↦ ?_
  have h := preimage_mirror_linearizations (n := n) hG d.swap
  rw [DirectionPattern.swap_swap] at h
  rw [linearize_apply, linearize_apply, uniformOn, uniformOn, cond_apply .of_discrete,
    cond_apply .of_discrete, ← h, ← Set.preimage_inter, hc, hc]

end Kernel

/-! ### Fair directions -/

/-- The law of independent directions, each head-initial or head-final with equal probability. -/
noncomputable def fairDirections (V : Type*) [Fintype V] : Measure (DirectionPattern V) :=
  .pi fun _ ↦ uniformOn .univ

section Fair

variable [Fintype V]

instance : Nonempty HeadDirection := ⟨.headInitial⟩

instance : IsProbabilityMeasure (uniformOn .univ : Measure HeadDirection) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

instance : IsProbabilityMeasure (fairDirections V) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem measurePreserving_swap_fairDirections :
    MeasurePreserving DirectionPattern.swap (fairDirections V) (fairDirections V) := by
  refine measurePreserving_pi (f := fun _ ↦ HeadDirection.swap) _ _ fun _ ↦ ⟨.of_discrete, ?_⟩
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [Measure.map_apply .of_discrete .of_discrete, show HeadDirection.swap ⁻¹' {s} = {s.swap} by
    ext; simp [HeadDirection.swap_eq_iff_eq_swap], uniformOn_univ, uniformOn_univ]
  simp

theorem fairDirections_agree [DecidableEq V] [DecidableRel G.Adj] (d : DirectionPattern V) :
    fairDirections V {d' | ∀ p : V × V, G.Adj p.1 p.2 → d' p = d p} = 2⁻¹ ^ G.arcs.card := by
  have : {d' : DirectionPattern V | ∀ p : V × V, G.Adj p.1 p.2 → d' p = d p} =
      Set.pi .univ fun p ↦ if G.Adj p.1 p.2 then {d p} else .univ := by
    ext d'
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine forall_congr' fun p ↦ ?_
    split_ifs with h <;> simp [h]
  rw [this, fairDirections, Measure.pi_pi, Digraph.arcs, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs
  · simp [uniformOn_univ, show Fintype.card HeadDirection = 2 from rfl]
  · exact measure_univ

end Fair

end WordOrder
