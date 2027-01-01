module

public import Linglib.Core.Order.Hom.CompleteLattice
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Coordination

A coordinator has a *semantic type*, which fixes what it denotes, an operation on the set of its
coordinands in a complete Boolean algebra. The operation is the infimum of the set for
conjunction and for adversative coordination, the supremum for disjunction, and the complement
of the supremum for negative coordination, which is the infimum of the complements. Coordinating
two constituents is the case of a two-element set.

A complete lattice homomorphism sends the coordination of a set to the coordination of its
image. Evaluating a function at an argument is such a homomorphism, so functions are coordinated
argument by argument, and one operation conjoins truth values, predicates, and generalized
quantifiers. The denotations at the conjoinable types are in
`Semantics/Coordination/Conjoinable.lean`.

This is the intersective meaning of *and*. Another view takes *and* to form pluralities, as in
*John and Mary met*. That collective meaning and its relation to the intersective one are in
`Semantics/Coordination/Collective.lean`.

## Main definitions

* `Coordinator.Role`: the semantic type of a coordinator.
* `Coordinator.Role.denote`: the operation a semantic type denotes on a set of coordinands.

## Main results

* `Coordinator.Role.map_denote`: coordination commutes with complete lattice homomorphisms.
* `Coordinator.Role.denote_apply`: the coordination of functions is computed pointwise.
* `Coordinator.Role.denote_negative_eq_sInf`: negative coordination conjoins the complements.

## Implementation notes

The denotation is the truth-conditional content only. The contrast an adversative coordinator
adds to conjunction is a relation between the coordinands in discourse, so the adversative type
denotes the infimum as the conjunctive one does. The operation needs a complete Boolean algebra,
which the domain of every conjoinable type is, since such a type ends in `t`.

## References

* [partee-rooth-1983]
-/

@[expose] public section

namespace Coordinator

/-- A coordinator's semantic type is conjunction, disjunction, adversative, or negative
coordination. -/
inductive Role where
  /-- Conjunction, English *and*. -/
  | conjunctive
  /-- Disjunction, English *or*. -/
  | disjunctive
  /-- Adversative coordination, English *but*. -/
  | adversative
  /-- Negative coordination, English *nor*, Latin *neque*. -/
  | negative
  deriving DecidableEq, Repr

variable {F ι α β : Type*} [CompleteBooleanAlgebra α] [CompleteBooleanAlgebra β]

namespace Role

/-- On a set of coordinands a semantic type denotes their infimum if it is conjunctive or
adversative, their supremum if it is disjunctive, and the complement of their supremum if it is
negative. -/
def denote : Role → Set α → α
  | conjunctive | adversative => sInf
  | disjunctive => sSup
  | negative => fun s ↦ (sSup s)ᶜ

@[simp] theorem denote_conjunctive : (conjunctive.denote : Set α → α) = sInf := rfl

@[simp] theorem denote_disjunctive : (disjunctive.denote : Set α → α) = sSup := rfl

@[simp] theorem denote_adversative : (adversative.denote : Set α → α) = sInf := rfl

@[simp] theorem denote_negative (s : Set α) : negative.denote s = (sSup s)ᶜ := rfl

/-- Negative coordination is the conjunction of the complements of the coordinands. -/
theorem denote_negative_eq_sInf (s : Set α) : negative.denote s = sInf (compl '' s) :=
  compl_sSup'

/-- A complete lattice homomorphism sends the coordination of a set to the coordination of its
image. -/
theorem map_denote [FunLike F α β] [CompleteLatticeHomClass F α β] (f : F) (r : Role)
    (s : Set α) : f (r.denote s) = r.denote (f '' s) := by
  cases r <;> simp [map_compl']

/-- The coordination of functions is computed pointwise. -/
theorem denote_apply (r : Role) (s : Set (ι → α)) (i : ι) :
    r.denote s i = r.denote ((· i) '' s) :=
  map_denote (Pi.evalCompleteLatticeHom i) r s

/-- Coordinating a constituent alone returns it, except under negative coordination. -/
theorem denote_singleton {r : Role} (hr : r ≠ negative) (p : α) : r.denote {p} = p := by
  cases r <;> simp_all

end Role

end Coordinator
