module

public import Linglib.Logic.Aristotelian.Diagram.BooleanIso
public import Linglib.Logic.Aristotelian.Square.Hom

/-!
# The square of opposition as an Aristotelian diagram

The four corners of a square are an Aristotelian diagram. A square with the relations, none of whose
vertices is `⊥`, is the image of the generic square under an injective homomorphism, so its diagram
is Boolean isomorphic to that of the generic square. Any two such squares are therefore Boolean
isomorphic, and in particular Aristotelian isomorphic.

## Main definitions

* `Aristotelian.Square.diagram`: the corners `A`, `E`, `I`, and `O` as an indexed family.
* `Aristotelian.SquareRelations.cornersIso`: the Boolean isomorphism from the generic square.
* `Aristotelian.SquareRelations.booleanIso`: the Boolean isomorphism between two squares.

## References

* [demey-smessaert-2018]
-/

@[expose] public section

namespace Aristotelian

variable {α β : Type*}

/-- The diagram of a square has its corners `A`, `E`, `I`, and `O`, in that order. -/
def Square.diagram (sq : Square α) : Fin 4 → α := ![sq.A, sq.E, sq.I, sq.O]

theorem Square.diagram_map (f : α → β) (sq : Square α) : (sq.map f).diagram = f ∘ sq.diagram := by
  funext i; fin_cases i <;> rfl

namespace SquareRelations

variable [BooleanAlgebra α] [BooleanAlgebra β] {sq : Square α} {sq' : Square β}

/-- A square none of whose vertices is `⊥` is Boolean isomorphic to the generic square, whose
corners are the sets of vertices at which they hold. -/
noncomputable def cornersIso (h : SquareRelations sq) (hne : ∀ t, sq.triangle t ≠ ⊥) :
    BooleanIso Triangle.corners.diagram sq.diagram :=
  have e : h.triangleHom ∘ Triangle.corners.diagram = sq.diagram := by
    rw [← Square.diagram_map, h.map_triangleHom_corners]
  e ▸ .ofInjective h.triangleHom (h.triangleHom_injective_iff.2 hne)

/-- Two squares none of whose vertices is `⊥` are Boolean isomorphic. -/
noncomputable def booleanIso (h : SquareRelations sq) (hne : ∀ t, sq.triangle t ≠ ⊥)
    (h' : SquareRelations sq') (hne' : ∀ t, sq'.triangle t ≠ ⊥) :
    BooleanIso sq.diagram sq'.diagram :=
  (h.cornersIso hne).symm.trans (h'.cornersIso hne')

end SquareRelations

end Aristotelian
