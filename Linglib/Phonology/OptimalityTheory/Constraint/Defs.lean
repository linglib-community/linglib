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

This file defines the violable constraints of Optimality Theory ([prince-smolensky-1993]), which
Harmonic Grammar, MaxEnt and optimality-theoretic work in syntax and semantics adopt. A constraint
is a function `C → ℕ` that counts the violations of each candidate. It stores no name and no
faithfulness or markedness tag, since a constraint is its evaluation function. The
faithfulness–markedness distinction is a structural property of correspondence candidates
(`OptimalityTheory.Correspondence`), where markedness factors through the output and faithfulness
vanishes on the identity candidate, and a constraint over an opaque candidate type has no family.

## Main definitions

* `OptimalityTheory.Constraint C`: a violation-counting function `C → ℕ`.
* `Constraint.binary`: the indicator constraint of a decidable predicate.
* `Constraint.comap`: the pullback of a constraint along a candidate map.
* `Tableau C ι`: a constraint tableau, giving each candidate its marks on the constraints `ι`.
* `Tableau.violations`: the marks of a candidate, with entries in a ring.
* `ConstraintSystem I O ι`: a constraint system, each input's candidates (GEN) and their marks
  on the constraints (CON); `ConstraintSystem.joint` its single-input Minkowski sum, which sums
  each constraint's violations over the inputs.

The Harmonic Grammar scores of a tableau are in `HarmonicGrammar/Harmony.lean`.

## Implementation notes

A tableau has a row for each candidate, and the constraint `k` is its column `(T · k)`. A family
of constraints `cs : ι → Constraint C` is the tableau `fun c k ↦ cs k c`; the family has no type
of its own, so that marks are compared, summed and weighted in one orientation. The pullback of a
tableau along a candidate map `f` is `T ∘ f`.

## References

* [prince-smolensky-1993]
* [prince-2015]
-/

@[expose] public section

namespace OptimalityTheory

/-- An OT or Harmonic-Grammar **constraint** is a function counting the violations of each
candidate. Whether it is a faithfulness or a markedness constraint is a structural property (see
`OptimalityTheory.Correspondence`), not a stored tag. -/
abbrev Constraint (C : Type*) := C → ℕ

variable {C D : Type*}

/-- The **binary** constraint of a decidable predicate `P` assigns one violation when `P c`
holds and none otherwise. Every binary markedness or faithfulness constraint has this shape, and
which of the two it is follows from its structure, not from the constructor. -/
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

/-- The pullback of a `D`-constraint along `f : C → D` evaluates it on the image of each
candidate, so a specific candidate type can reuse a constraint defined on a more general one. -/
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
and Harmonic Grammar weights them, and either way a grammar evaluates each input's candidates. -/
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
