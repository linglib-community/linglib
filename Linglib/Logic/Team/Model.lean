module

public import Linglib.Logic.Modal.Model
public import Mathlib.Data.Finset.Defs

/-!
# Models of team logics

The team logics evaluate a formula at a finite set of worlds, and a modal subformula at the set of
worlds accessible from a world. Their models are the Kripke models with one modality in which each
world has finitely many successors, given here by the successor sets.

## Main definitions

* `Team.Model`: successor sets and a valuation.
* `Team.Model.toKripkeModel`: the Kripke model with those successors.

## References

* [aloni-anttila-yang-2024]
-/

@[expose] public section

namespace Team

/-- A model of a team logic over worlds `W` and atoms `Atom` has finite successor sets and a
valuation. -/
structure Model (W Atom : Type*) where
  /-- `access w` is the set of worlds accessible from `w`. -/
  access : W → Finset W
  /-- `val p w` says that the atom `p` is true at the world `w`. -/
  val : Atom → W → Prop

variable {W Atom : Type*}

/-- The Kripke model in which the worlds accessible from `w` are the successors of `w`. -/
def Model.toKripkeModel (M : Model W Atom) : ModalLogic.KripkeModel Unit W Atom where
  rel _ := {p | p.2 ∈ M.access p.1}
  val := M.val

end Team
