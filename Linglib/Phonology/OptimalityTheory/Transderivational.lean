/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Candidate.Basic
public import Linglib.Phonology.OptimalityTheory.Filtration
public import Mathlib.Tactic.DeriveFintype

/-!
# Transderivational correspondence

In Benua's *transderivational correspondence* theory a derived word and its base stand in an
output–output correspondence whose identity constraints are ranked with markedness and with the
faithfulness of each word to its own input. A candidate is a *subparadigm*, the two words with their
inputs and the three relations. Every constraint of the hierarchy is read at both words. *Recursive*
evaluation is evaluation by the recursions of the hierarchy at the base and then the derived word,
and *summed* evaluation is evaluation by its summation over the two.

## Main definitions

* `OptimalityTheory.Transderivational.Subparadigm`: a base and a derived word with an OO relation.
* `OptimalityTheory.Transderivational.paradigm`: a subparadigm, its OO relation induced by the two
  IO relations.
* `OptimalityTheory.Transderivational.ParadigmConstraint`: a constraint read at the base and at the
  derived word, with `markedness`, `ioFaith`, and `ooIdentity`.

## Implementation notes

* OO-Identity is vacuous at the base, a simplex word that bears no OO relation of its own.

## References

* [benua-1997]
-/

@[expose] public section

namespace OptimalityTheory.Transderivational

variable {α : Type*}

/-- The *site* of a surface position is the last underlying position realized at or before it. -/
def site (c : Candidate α) (j : ℕ) : WithBot ℕ :=
  (c.corr.filter fun x ↦ (x.2 : ℕ) ≤ j).sup fun x ↦ ((x.1 : ℕ) : WithBot ℕ)

/-- The OO relation that the IO relations of a base and a derived word induce, where the input of
the base stands in that of the derived word at `offset`. Two segments correspond when they realize
the same input segment, or when both are epenthetic and have the same site. -/
def induced (base derived : Candidate α) (offset : ℕ) :
    Correspondence (Fin base.output.length) (Fin derived.output.length) :=
  Finset.univ.filter fun x ↦
    (∃ p ∈ base.corr, p.2 = x.1 ∧ ∃ q ∈ derived.corr, q.2 = x.2 ∧ (q.1 : ℕ) = p.1 + offset) ∨
      x.1 ∈ base.corr.inv.unmatched ∧ x.2 ∈ derived.corr.inv.unmatched ∧
        (site base x.1).map (· + offset) = site derived x.2

/-- A *subparadigm* is a base and a derived word, each a candidate with its own input, and an OO
relation between their outputs. -/
structure Subparadigm (α : Type*) where
  /-- The base. -/
  base : Candidate α
  /-- The derived word. -/
  derived : Candidate α
  /-- The OO relation. -/
  oo : Correspondence (Fin base.output.length) (Fin derived.output.length)

/-- The subparadigm of a base `b` with input `bIn` and a derived word `d` with input `dIn`, given
the pairs of corresponding positions of each word, with the OO relation that they induce. -/
def paradigm (bIn b dIn d : List α) (ioB ioD : List (ℕ × ℕ)) (offset : ℕ := 0) : Subparadigm α where
  base := ⟨bIn, b, .ofPairs ioB⟩
  derived := ⟨dIn, d, .ofPairs ioD⟩
  oo := induced _ _ offset

/-- The two words of a subparadigm, the base first. -/
inductive Word
  | base | derived
  deriving DecidableEq, Fintype

/-- The candidate of a word of the subparadigm. -/
def Subparadigm.word (c : Subparadigm α) : Word → Candidate α
  | .base => c.base
  | .derived => c.derived

/-- A constraint of the hierarchy, read at each word of the subparadigm. -/
abbrev ParadigmConstraint (α : Type*) := Word → Constraint (Subparadigm α)

/-- A markedness constraint, read off each output. -/
def markedness (m : List α → ℕ) : ParadigmConstraint α := fun w c ↦ m (c.word w).output

/-- An IO-Faith constraint, read off each word with its input. -/
def ioFaith (f : Constraint (Candidate α)) : ParadigmConstraint α := fun w c ↦ f (c.word w)

/-- An OO-Identity constraint is read off the two outputs at the derived word, and is vacuous at the
base. -/
def ooIdentity (f : Constraint (Candidate α)) : ParadigmConstraint α
  | .base => fun _ ↦ 0
  | .derived => fun c ↦ f ⟨c.base.output, c.derived.output, c.oo⟩

end OptimalityTheory.Transderivational
