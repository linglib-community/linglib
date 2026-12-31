module

public import Linglib.Logic.Aristotelian.Square.Basic
public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relator

/-!
# The modal square of opposition

Necessity and possibility along an accessibility relation form a square of opposition. Its
universal corners say that a proposition is necessary and that its negation is, so that the
proposition is impossible. Its particular corners say that the proposition is possible and that its
negation is, so that the proposition is not necessary. The diagonals are contradictory for every
relation. The other relations of the classical square hold if and only if the relation is serial,
since at a world that accesses no world everything is both necessary and impossible.

## Main definitions

* `ModalLogic.square`: the square of opposition of a proposition along a relation.

## Main results

* `ModalLogic.squareRelations_square_iff`: the modal square has the relations of the classical
  square of opposition if and only if every world accesses some world.

## References

* [horn-2001]
-/

@[expose] public section

namespace ModalLogic

open Aristotelian SetRel

variable {W W' : Type*} {R : SetRel W' W} {p : Set W}

theorem compl_core (R : SetRel W' W) (p : Set W) : (R.core p)ᶜ = R.preimage pᶜ := by
  grind

theorem compl_core_compl (R : SetRel W' W) (p : Set W) : (R.core pᶜ)ᶜ = R.preimage p := by
  rw [compl_core, compl_compl]

/-- The square of opposition of a proposition `p` along a relation `R`, with corners *necessarily
`p`*, *necessarily not `p`*, *possibly `p`*, and *possibly not `p`* ([horn-2001]). -/
@[simps]
def square (R : SetRel W' W) (p : Set W) : Square (Set W') :=
  ⟨R.core p, R.core pᶜ, R.preimage p, R.preimage pᶜ⟩

theorem square_eq_ofUniversals (R : SetRel W' W) (p : Set W) :
    square R p = .ofUniversals (R.core p) (R.core pᶜ) :=
  Square.ext rfl rfl (compl_core_compl R p).symm (compl_core R p).symm

theorem square_compl (R : SetRel W' W) (p : Set W) : square R pᶜ = (square R p).inner := by
  simp [square, Square.inner]

/-- The modal square has the relations of the classical square of opposition if and only if the
relation is serial. -/
theorem squareRelations_square_iff :
    SquareRelations (square R p) ↔ Relator.LeftTotal (· ~[R] ·) := by
  rw [square_eq_ofUniversals, squareRelations_ofUniversals, Set.disjoint_left]
  refine ⟨fun h w ↦ ?_, fun h w hA hE ↦ let ⟨_, hv⟩ := h w; hE hv (hA hv)⟩
  by_contra! hd
  exact h (a := w) (fun v hv ↦ (hd v hv).elim) fun v hv ↦ (hd v hv).elim

end ModalLogic
