/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Constraint.Defs
public import Linglib.Core.Order.Argmax
public import Mathlib.Algebra.Module.LinearMap.Defs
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
of a candidate for each input, is the product of the languages: one tableau suffices.

## Main definitions

* `harmony T w c`: the harmony `-(w ⬝ᵥ T c)`.
* `harmonyLinearMap T`: harmony as a linear map of the weights.
* `ConstraintSystem.weightedLanguage S w i`: the candidates of input `i` of least penalty.

## Main results

* `ConstraintSystem.weightedLanguage_joint`: the language of a weighting for the joint system is
  the product of its languages for the system.

## TODO

A profile is below another under every ranking iff it is below it at every constraint. The
analogue for weightings, that a candidate has a lower penalty than another under every positive
weighting iff it violates no constraint more often and some constraint less often, is not yet
stated.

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

theorem harmonyLinearMap_apply (T : C → ι → R) (w : ι → R) :
    harmonyLinearMap T w = harmony T w :=
  rfl

@[simp] theorem harmony_comp {D : Type*} (T : D → ι → R) (f : C → D) (w : ι → R) (c : C) :
    harmony (T ∘ f) w c = harmony T w (f c) :=
  rfl

/-- The harmony of a tuple whose violation vector sums those of its coordinates is the sum of
their harmonies. -/
theorem harmony_sum {κ D : Type*} [Fintype κ] (T : κ → D → ι → R) (w : ι → R) (f : κ → D) :
    harmony (fun f ↦ ∑ k, T k (f k)) w f = ∑ k, harmony (T k) w (f k) := by
  simp [harmony, dotProduct_sum]

end Ring

/-! ### The languages of a constraint system -/

section System

variable {I O M : Type*}

/-- The **weighted language** of a weighting `w` gives each input its candidates of least penalty,
the sum `∑ k, S.marks i o k • w k` of their violations weighted by `w`. -/
def _root_.OptimalityTheory.ConstraintSystem.weightedLanguage [AddCommMonoid M] [Preorder M]
    [DecidableLE M] (S : ConstraintSystem I O ι) (w : ι → M) (i : I) : Finset O :=
  (S.gen i).argmin fun o ↦ Fintype.linearCombination ℕ w (S.marks i o)

/-- The weighted language of the joint system is the product of the system's weighted languages,
so that one HG tableau suffices as one OT tableau does ([prince-2015], [magri-2015],
[magri-storme-2021]). -/
theorem _root_.OptimalityTheory.ConstraintSystem.weightedLanguage_joint [Fintype I] [DecidableEq I]
    [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M] (S : ConstraintSystem I O ι)
    (w : ι → M) :
    S.joint.weightedLanguage w () = Fintype.piFinset (S.weightedLanguage w) := by
  have h (g : I → O) : Fintype.linearCombination ℕ w (S.joint.marks () g) =
      ∑ i, Fintype.linearCombination ℕ w (S.marks i (g i)) := by
    rw [← map_sum]
    congr 1
    ext k
    simp [ConstraintSystem.joint]
  ext f
  simp only [Fintype.mem_piFinset, ConstraintSystem.weightedLanguage, h]
  exact Finset.mem_argmin_piFinset_sum S.gen fun i o ↦ Fintype.linearCombination ℕ w (S.marks i o)

end System

end HarmonicGrammar
