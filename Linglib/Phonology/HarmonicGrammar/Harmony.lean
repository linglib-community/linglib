/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Constraint.Defs
public import Linglib.Core.Order.Argmax
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Harmony

A Harmonic Grammar weights the constraints of a tableau. Under a weight vector `w`, a candidate
`c` with violation vector `T c` has the harmony `-(w ⬝ᵥ T c)`, the negated weighted sum of its
violations, and a candidate of higher harmony is more grammatical. The violations need not be
counts: a lexicon may scale them, and a MaxEnt model may read real-valued features. Harmony is
linear in the weights, and additive over a tableau whose violations add up those of several
tableaux.

The language of a weighting gives each input of a constraint system its candidates of least
penalty, the sum of their violations weighted by the weights of the constraints violated. Under
real weights these are the candidates of greatest harmony. The weights may lie in any ordered
additive monoid, and a ranking is a weighting in the lexicographically ordered monoid of violation
profiles, so that the language of a ranking is the language of a weighting. For a system with
finitely many inputs, the language of the joint system, whose single tableau sums the violations
of a candidate for each input, is the product of the languages of the system.

The positive weightings agree on the order on which the rankings agree, the product order. A
candidate has a lower penalty than another under every positive weighting iff it harmonically
bounds the other, violating no constraint more often and some constraint less often. It has a
lower penalty under some positive weighting iff some constraint prefers it.

## Main definitions

* `harmony T w c`: the harmony `-(w ⬝ᵥ T c)`.
* `harmonyLinearMap T`: harmony as a linear map of the weights.
* `ConstraintSystem.weightedLanguage S w i`: the candidates of input `i` of least penalty.

## Main results

* `ConstraintSystem.weightedLanguage_eq_argmax_harmony`: under real weights, the weighted language
  is the set of candidates of greatest harmony.
* `ConstraintSystem.weightedLanguage_joint`: the language of a weighting for the joint system is
  the product of its languages for the system.
* `forall_linearCombination_lt_iff`: a candidate has a lower penalty than another under every
  positive weighting iff it harmonically bounds it.

## References

* [smolensky-legendre-2006]
* [prince-2015]
* [magri-2015]
* [magri-storme-2021]
-/

@[expose] public section

namespace HarmonicGrammar

open OptimalityTheory

variable {C ι R : Type*} [Fintype ι]

/-- The **harmony** of a candidate `c` under the weight vector `w` is `-(w ⬝ᵥ T c)`, where `T c` is
the violation vector of `c` ([smolensky-legendre-2006]). -/
def harmony [Ring R] (T : C → ι → R) (w : ι → R) (c : C) : R :=
  -(w ⬝ᵥ T c)

section Ring

variable [Ring R]

theorem harmony_add (T : C → ι → R) (w w' : ι → R) :
    harmony T (w + w') = harmony T w + harmony T w' := by
  funext c
  simp only [harmony, Pi.add_apply, add_dotProduct, neg_add]

theorem harmony_smul (T : C → ι → R) (r : R) (w : ι → R) :
    harmony T (r • w) = r • harmony T w := by
  funext c
  simp [harmony, smul_dotProduct]

/-- Harmony as a linear map from weight vectors to the harmonies of the candidates. -/
def harmonyLinearMap (T : C → ι → R) : (ι → R) →ₗ[R] C → R where
  toFun := harmony T
  map_add' := harmony_add T
  map_smul' := harmony_smul T

@[simp] theorem coe_harmonyLinearMap (T : C → ι → R) : ⇑(harmonyLinearMap T) = harmony T := rfl

@[simp] theorem harmony_comp {D : Type*} (T : D → ι → R) (f : C → D) (w : ι → R) (c : C) :
    harmony (T ∘ f) w c = harmony T w (f c) :=
  rfl

/-- If the violation vector of a tuple is the sum of the violation vectors of its coordinates, the
harmony of the tuple is the sum of the harmonies of its coordinates. -/
theorem harmony_sum {κ D : Type*} [Fintype κ] (T : κ → D → ι → R) (w : ι → R) (f : κ → D) :
    harmony (fun f ↦ ∑ k, T k (f k)) w f = ∑ k, harmony (T k) w (f k) := by
  simp [harmony, dotProduct_sum]

end Ring

/-! ### The languages of a constraint system -/

section System

variable {I O M : Type*}

/-- The **weighted language** of a weighting `w` gives each input its candidates of least penalty,
where the penalty of a candidate `o` is the sum `∑ k, S.marks i o k • w k` of its violations
weighted by `w`. -/
def _root_.OptimalityTheory.ConstraintSystem.weightedLanguage [AddCommMonoid M] [Preorder M]
    [DecidableLE M] (S : ConstraintSystem I O ι) (w : ι → M) (i : I) : Finset O :=
  (S.gen i).argmin fun o ↦ Fintype.linearCombination ℕ w (S.marks i o)

/-- The weighted language of the joint system is the product of the system's weighted languages,
so that one HG tableau suffices as one OT tableau does ([prince-2015], [magri-2015],
[magri-storme-2021]). -/
theorem _root_.OptimalityTheory.ConstraintSystem.weightedLanguage_joint [Fintype I] [DecidableEq I]
    [AddCommMonoid M] [Preorder M] [IsOrderedCancelAddMonoid M] [DecidableLE M]
    (S : ConstraintSystem I O ι) (w : ι → M) :
    S.joint.weightedLanguage w () = Fintype.piFinset (S.weightedLanguage w) := by
  have h : (fun g ↦ Fintype.linearCombination ℕ w (S.joint.marks () g)) =
      fun g ↦ ∑ i, Fintype.linearCombination ℕ w (S.marks i (g i)) :=
    funext fun g ↦ map_sum (Fintype.linearCombination ℕ w) _ _
  rw [ConstraintSystem.weightedLanguage, h]
  exact Finset.argmin_piFinset_sum S.gen fun i o ↦ Fintype.linearCombination ℕ w (S.marks i o)

/-- Under real weights, the weighted language at an input is the set of its candidates of greatest
harmony. -/
theorem _root_.OptimalityTheory.ConstraintSystem.weightedLanguage_eq_argmax_harmony [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (S : ConstraintSystem I O ι) (w : ι → R) (i : I) :
    S.weightedLanguage w i = (S.gen i).argmax (harmony (S.marks i).violations w) := by
  ext o
  simp [ConstraintSystem.weightedLanguage, harmony, Fintype.linearCombination_apply, dotProduct,
    mul_comm]

end System

/-! ### Dominance under every weighting -/

section Dominance

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M]
  {u v : ι → ℕ}

theorem linearCombination_mono {w : ι → M} (hw : ∀ i, 0 ≤ w i) :
    Monotone (Fintype.linearCombination ℕ w) := fun _ _ h ↦
  Fintype.sum_mono fun i ↦ nsmul_le_nsmul_left (hw i) (h i)

/-- Under a positive weighting, a candidate that violates every constraint at most as often as
another, and some constraint less often, has the lower penalty. -/
theorem linearCombination_strictMono {w : ι → M} (hw : ∀ i, 0 < w i) :
    StrictMono (Fintype.linearCombination ℕ w) := fun u v h ↦ by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  simp only [Fintype.linearCombination_apply]
  exact Finset.sum_lt_sum (fun j _ ↦ nsmul_le_nsmul_left (hw j).le (hle j))
    ⟨i, Finset.mem_univ i, nsmul_lt_nsmul_left (hw i) hi⟩

theorem exists_linearCombination_lt_iff (hM : ∃ ε : M, 0 < ε) :
    (∃ w : ι → M, (∀ i, 0 < w i) ∧
      Fintype.linearCombination ℕ w u < Fintype.linearCombination ℕ w v) ↔ ∃ i, u i < v i := by
  refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · by_contra! hvu
    exact (linearCombination_mono (fun j ↦ (hw j).le) hvu).not_gt h
  · classical
    obtain ⟨ε, hε⟩ := hM
    -- a weight on `i` above all the violations of `u`, the least positive weight elsewhere
    let k : ι → ℕ := fun j ↦ 1 + if j = i then ∑ j, u j else 0
    have hk (x : ι → ℕ) : Fintype.linearCombination ℕ (fun j ↦ k j • ε) x =
        (∑ j, x j + x i * ∑ j, u j) • ε := by
      simp [Fintype.linearCombination_apply, k, smul_smul, mul_add, Finset.sum_nsmul_assoc,
        Finset.sum_add_distrib]
    refine ⟨fun j ↦ k j • ε, fun j ↦ nsmul_pos hε (by simp [k]), ?_⟩
    rw [hk, hk]
    refine nsmul_lt_nsmul_left hε ?_
    have h1 : v i ≤ ∑ j, v j := Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h2 : (u i + 1) * ∑ j, u j ≤ v i * ∑ j, u j := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at h2
    omega

/-- A candidate has a lower penalty than another under every positive weighting iff it
harmonically bounds the other: its marks are below the marks of the other in the product order,
the order on which every ranking agrees. -/
theorem forall_linearCombination_lt_iff (hM : ∃ ε : M, 0 < ε) :
    (∀ w : ι → M, (∀ i, 0 < w i) →
      Fintype.linearCombination ℕ w u < Fintype.linearCombination ℕ w v) ↔ u < v := by
  refine ⟨fun h ↦ Pi.lt_def.2 ⟨fun i ↦ not_lt.1 fun hi ↦ ?_, ?_⟩,
    fun h w hw ↦ linearCombination_strictMono hw h⟩
  · obtain ⟨w, hw, hlt⟩ := (exists_linearCombination_lt_iff hM).2 ⟨i, hi⟩
    exact (h w hw).not_gt hlt
  · obtain ⟨ε, hε⟩ := hM
    exact (exists_linearCombination_lt_iff ⟨ε, hε⟩).1 ⟨_, fun _ ↦ hε, h _ fun _ ↦ hε⟩

end Dominance

end HarmonicGrammar
