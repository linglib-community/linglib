module

public import Linglib.Semantics.Composition.Rules
public import Linglib.Semantics.Coordination.Basic

/-!
# Coordination at the conjoinable types

A type is conjoinable when it ends in `t`, and its domain is then a complete Boolean algebra,
pointwise. A semantic type of coordination has a denotation at each such type,
$\lambda q\,\lambda p.\ c\{p, q\}$, which Functional Application composes with its coordinands,
and predicate modification is the conjunctive one at a type of predicates.

## Main definitions

* `Coordinator.Role.reading`: the denotation of a semantic type at a conjoinable type.
* `Coordinator.Role.readings`: its denotations at every conjoinable type.

## Main results

* `Coordinator.Role.predicateModification_eval_eq_reading`: predicate modification is the
  conjunctive reading at a type of predicates.

## References

* [heim-kratzer-1998]
* [partee-rooth-1983]
-/

@[expose] public section

namespace Coordinator.Role

open Interpreter

variable {B : Type} {D : B → Type}

/-- A semantic type of coordination at a conjoinable type $\tau$ denotes
$\lambda q\,\lambda p.\ c\{p, q\}$, of type $\langle\tau,\langle\tau,\tau\rangle\rangle$, taking
its right coordinand first, as in $[X\ [c\ Y]]$. -/
def reading (r : Role) (τ : Ty B) (h : τ.Conjoinable) : Σ a : Ty B, a.Dom D :=
  ⟨τ ⇒ τ ⇒ τ, fun q p ↦ letI := Ty.Dom.completeBooleanAlgebra D τ h; r.denote {p, q}⟩

/-- The readings of a semantic type are its denotations at every conjoinable type. -/
def readings (r : Role) : Set (Σ a : Ty B, a.Dom D) :=
  Set.range fun τ : {τ : Ty B // τ.Conjoinable} ↦ r.reading τ τ.2

/-- The conjunctive reading is the meet of its coordinands. -/
theorem reading_conjunctive {τ : Ty B} (h : τ.Conjoinable) :
    (conjunctive.reading τ h : Σ a : Ty B, a.Dom D) =
      ⟨τ ⇒ τ ⇒ τ, fun q p ↦ letI := Ty.Dom.completeBooleanAlgebra D τ h; p ⊓ q⟩ := by
  unfold reading
  congr 2
  funext q p
  let := Ty.Dom.completeBooleanAlgebra D τ h
  exact sInf_pair

/-- The disjunctive reading is the join of its coordinands. -/
theorem reading_disjunctive {τ : Ty B} (h : τ.Conjoinable) :
    (disjunctive.reading τ h : Σ a : Ty B, a.Dom D) =
      ⟨τ ⇒ τ ⇒ τ, fun q p ↦ letI := Ty.Dom.completeBooleanAlgebra D τ h; p ⊔ q⟩ := by
  unfold reading
  congr 2
  funext q p
  let := Ty.Dom.completeBooleanAlgebra D τ h
  exact sSup_pair

/-- Predicate modification is the conjunctive reading at a type of predicates. -/
theorem predicateModification_eval_eq_reading {a : Ty B} (x y : (a ⇒ .t).Dom D) :
    PredicateModification.eval D .pm x y =
      (conjunctive.reading (D := D) (a ⇒ .t) trivial).2 y x := by
  let := Ty.Dom.completeBooleanAlgebra D (a ⇒ .t) trivial
  exact sInf_pair.symm

end Coordinator.Role
