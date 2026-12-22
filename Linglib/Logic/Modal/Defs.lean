module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Fintype.Defs

/-!
# Necessity and possibility along a relation

In Kripke semantics a proposition is *necessary* at a world when it is true at every world
accessible from it, and *possible* when it is true at some; the accessibility relation fixes the
kind of modality. This file defines the two operators along a relation `R`, on propositions
`W → Prop`: `□[R] p w` says that `p` holds at every `v` with `w ~[R] v`, and `◇[R] p w` that it
holds at some.

## Main definitions

* `ModalLogic.Box`, `ModalLogic.Diamond`: necessity and possibility along a relation, with
  notation `□[R]` and `◇[R]`.

## Implementation notes

The relation `R : SetRel W' W` may relate two types, as an event to the worlds it projects. Laws of
the operators are in `Logic/Modal/Basic.lean`.

## References

* [kripke-1963]
-/

@[expose] public section

namespace ModalLogic

open SetRel

variable {W W' : Type*} (R : SetRel W' W) (p : W → Prop) (w : W')

/-- `p` is necessary at `w` along `R` when it holds at every world `w` accesses. -/
def Box : Prop := ∀ v, w ~[R] v → p v

/-- `p` is possible at `w` along `R` when it holds at some world `w` accesses. -/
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
