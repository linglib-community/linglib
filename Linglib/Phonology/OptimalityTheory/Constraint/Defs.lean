/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

/-!
# Constraints

A violable constraint of Optimality Theory is a function `C → ℕ` that counts the violations of
each candidate. Harmonic Grammar, MaxEnt, and optimality-theoretic work in syntax and semantics use
the same constraints. A tableau gives each candidate its marks, the number of its violations of
each constraint, and a constraint system gives each input its candidates and their tableau.

## Main definitions

* `Constraint C`: a function `C → ℕ` counting the violations of each candidate.
* `Constraint.binary P`: the constraint with one violation for each candidate satisfying `P`.
* `Constraint.comap f F`: the constraint `F ∘ f` on the domain of a candidate map `f`.
* `Tableau C ι`: the marks `T c k` of each candidate `c` on each constraint `k`.
* `Tableau.violations T c`: the marks of the candidate `c` as a vector over a ring.
* `ConstraintSystem I O ι`: the candidates `S.gen i` of each input `i` and their tableau
  `S.marks i`.
* `ConstraintSystem.joint S`: the system with a single input whose candidates choose a candidate
  `g i` for every input `i` of `S`, with marks `∑ i, S.marks i (g i)`.

## Implementation notes

A constraint is its evaluation function, and it stores neither a name nor a tag for faithfulness
or markedness. The distinction between faithfulness and markedness is a property of the
constraints on correspondence candidates (`OptimalityTheory.Correspondence`), where a markedness
constraint factors through the output and a faithfulness constraint vanishes on the identity
candidate.

A tableau has a row for each candidate, and the constraint `k` is its column `(T · k)`. A family
of constraints `cs : ι → Constraint C` is the tableau `fun c k ↦ cs k c`; the family has no type
of its own, so that marks are compared, summed, and weighted in one orientation. The pullback of a
tableau along a candidate map `f` is `T ∘ f`.

## References

* [prince-smolensky-1993]
* [prince-2015]
-/

@[expose] public section

namespace OptimalityTheory

/-- A **constraint** of Optimality Theory or Harmonic Grammar is a function counting the
violations of each candidate ([prince-smolensky-1993]). -/
abbrev Constraint (C : Type*) := C → ℕ

variable {C D : Type*}

/-- The **binary** constraint of a decidable predicate `P` assigns one violation to each
candidate satisfying `P` and none to the other candidates. -/
def Constraint.binary (P : C → Prop) [DecidablePred P] : Constraint C :=
  fun c => if P c then 1 else 0

@[simp] theorem Constraint.binary_apply (P : C → Prop) [DecidablePred P] (c : C) :
    Constraint.binary P c = if P c then 1 else 0 := rfl

theorem Constraint.binary_le_one (P : C → Prop) [DecidablePred P] (c : C) :
    Constraint.binary P c ≤ 1 := by
  simp only [Constraint.binary]; split <;> omega

theorem Constraint.binary_eq_zero_iff (P : C → Prop) [DecidablePred P] (c : C) :
    Constraint.binary P c = 0 ↔ ¬P c := by
  simp [Constraint.binary]

theorem Constraint.binary_eq_one_iff (P : C → Prop) [DecidablePred P] (c : C) :
    Constraint.binary P c = 1 ↔ P c := by
  simp [Constraint.binary]

/-- The pullback of a constraint on `D` along a candidate map `f : C → D` counts the violations
of `f c`, so that a constraint defined on a general candidate type applies to a specific one. -/
def Constraint.comap (f : C → D) (con : Constraint D) : Constraint C := con ∘ f

@[simp] theorem Constraint.comap_apply (f : C → D) (con : Constraint D) (c : C) :
    Constraint.comap f con c = con (f c) := rfl

/-- A **constraint tableau** ([prince-smolensky-1993]) has a row for each candidate and a column
for each constraint: `T c` is the *marks* of the candidate `c`, and `T c k` the number of its
violations of the constraint `k`. Evaluation compares the marks of candidates in `ι → ℕ`, in the
product order for harmonic bounding and lexicographically along a ranking. An OT grammar ranks the
constraints `ι`, a Harmonic Grammar weights them by a vector `ι → ℝ`, and MaxEnt takes the softmax
of the resulting harmonies. -/
abbrev Tableau (C : Type*) (ι : Type*) := C → ι → ℕ

namespace Tableau

variable {ι R : Type*} [Ring R]

/-- The marks of a candidate as a vector over the weight ring. -/
def violations (T : Tableau C ι) (c : C) : ι → R := fun k ↦ (T c k : R)

@[simp] theorem violations_apply (T : Tableau C ι) (c : C) (k : ι) :
    T.violations c k = (T c k : R) := rfl

end Tableau

/-! ### Constraint systems -/

/-- A **constraint system** gives each input its candidate outputs, GEN, and each candidate its
marks on the constraints, CON ([prince-smolensky-1993]). Optimality Theory ranks the constraints
and Harmonic Grammar weights them. -/
structure ConstraintSystem (I O ι : Type*) where
  /-- The candidate outputs of each input. -/
  gen : I → Finset O
  /-- The tableau of each input: the marks of its outputs. -/
  marks : I → Tableau O ι

/-- The **joint** system of a system with finitely many inputs has a single input, whose
candidates are the tuples choosing a candidate for every input; each constraint sums its
violations over the inputs. Its tableau is the Minkowski sum of the system's tableaux
([prince-2015]). -/
def ConstraintSystem.joint {I O ι : Type*} [Fintype I] [DecidableEq I]
    (S : ConstraintSystem I O ι) : ConstraintSystem Unit (I → O) ι where
  gen _ := Fintype.piFinset S.gen
  marks _ g := ∑ i, S.marks i (g i)

end OptimalityTheory
