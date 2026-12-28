module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Fintype.Defs

/-!
# Necessity and possibility along a relation

In Kripke semantics a proposition is *necessary* at a world if it is true at every world accessible
from it, and *possible* if it is true at some accessible world. The accessibility relation fixes the
kind of modality, such as knowledge or obligation. For a relation `R` and a proposition
`p : W → Prop`, `□[R] p` and `◇[R] p` are the propositions that `p` is necessary and that it is
possible.

## Main definitions

* `ModalLogic.Box`, `ModalLogic.Diamond`: necessity and possibility along a relation, with
  notation `□[R]` and `◇[R]`.

## Implementation notes

The relation `R : SetRel W' W` may relate two types, as an event to the worlds it projects.

## References

* [kripke-1963]
-/

@[expose] public section

namespace ModalLogic

open SetRel

variable {W W' : Type*} (R : SetRel W' W) (p : W → Prop) (w : W')

/-- A proposition is **necessary** at `w` along `R` if it holds at every world `w` accesses. -/
def Box : Prop := ∀ v, w ~[R] v → p v

/-- A proposition is **possible** at `w` along `R` if it holds at some world `w` accesses. -/
def Diamond : Prop := ∃ v, w ~[R] v ∧ p v

@[inherit_doc] scoped notation:max "□[" R "]" => Box R
@[inherit_doc] scoped notation:max "◇[" R "]" => Diamond R

variable {R p w}

theorem box_iff : □[R] p w ↔ ∀ v, w ~[R] v → p v := .rfl

theorem diamond_iff : ◇[R] p w ↔ ∃ v, w ~[R] v ∧ p v := .rfl

theorem box_iff_mem_core : □[R] p w ↔ w ∈ R.core {v | p v} := .rfl

theorem diamond_iff_mem_preimage : ◇[R] p w ↔ w ∈ R.preimage {v | p v} :=
  exists_congr fun _ ↦ and_comm

@[simp] theorem not_box : ¬ □[R] p w ↔ ◇[R] (fun v ↦ ¬ p v) w := by
  simp [Box, Diamond]

@[simp] theorem not_diamond : ¬ ◇[R] p w ↔ □[R] (fun v ↦ ¬ p v) w := by
  simp [Box, Diamond, not_and]

/-! ### Decidability over finite worlds -/

instance [Fintype W] [∀ v, Decidable (w ~[R] v)] [DecidablePred p] : Decidable (□[R] p w) :=
  inferInstanceAs (Decidable (∀ v, w ~[R] v → p v))

instance [Fintype W] [∀ v, Decidable (w ~[R] v)] [DecidablePred p] : Decidable (◇[R] p w) :=
  inferInstanceAs (Decidable (∃ v, w ~[R] v ∧ p v))

end ModalLogic
