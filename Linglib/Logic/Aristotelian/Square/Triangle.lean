module

public import Linglib.Logic.Aristotelian.Square.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.DeriveFintype

/-!
# The triangle of opposition

The vertices of the *triangle of opposition* are Jespersen's tripartition *all*, *some*, and *none*,
whose middle term is *some but not all*, the conjunction `I ⊓ O` of the two particular corners of
the square of opposition. Modally they are the necessary, the contingent, and the impossible. The
elements of a square at its vertices, those other than `⊥`, are the cells of the partition of
logical space that its two universal corners induce, which Demey and Smessaert call the anchor
formulas of the square. The three elements are pairwise disjoint and join to `⊤`, and when none is
`⊥` they are pairwise contrary, the triangle whose vertices are all linked by contrariety.

Each corner is the set of vertices at which it holds: `A = {all}`, `E = {none}`,
`I = {someNotAll, all}`, and `O = {none, someNotAll}`. These sets satisfy the relations of the
square in `Finset Triangle`, and the square they form is the generic one: every square with the
relations in a Boolean algebra is its image under a bounded lattice homomorphism.

## Main definitions

* `Aristotelian.Triangle`: the vertices *none*, *some but not all*, and *all*.
* `Aristotelian.Triangle.corners`: the square whose corners are the sets of vertices at which they
  hold.
* `Aristotelian.Square.triangle sq t`: the element of the square `sq` at the vertex `t`.

## Main results

* `Aristotelian.SquareRelations.pairwise_disjoint_triangle`,
  `Aristotelian.SquareRelations.sup_triangle`: the vertices of a square are pairwise disjoint and
  join to `⊤`.
* `Aristotelian.SquareRelations.pairwise_isContrary_triangle`: vertices none of which is `⊥` are
  pairwise contrary.

## References

* [horn-2001]
* [demey-smessaert-2018]
-/

@[expose] public section

namespace Aristotelian

/-- The vertices of the triangle of opposition. -/
inductive Triangle where
  /-- *None*, the universal negative `E`. -/
  | none
  /-- *Some but not all*, the conjunction of the two particulars `I` and `O`. -/
  | someNotAll
  /-- *All*, the universal affirmative `A`. -/
  | all
  deriving DecidableEq, Repr, Fintype

namespace Triangle

theorem univ_eq : (Finset.univ : Finset Triangle) = {.none, .someNotAll, .all} := rfl

/-- The square whose corners are the sets of vertices at which they hold. -/
def corners : Square (Finset Triangle) :=
  ⟨{.all}, {.none}, {.someNotAll, .all}, {.none, .someNotAll}⟩

/-- The sets of vertices at which the corners hold satisfy the relations of the square. -/
theorem squareRelations_corners : SquareRelations corners :=
  .of_disjoint (by decide) (by decide) (by decide)

end Triangle

variable {F α β : Type*}

/-! ### The vertices of a square -/

namespace Square

/-- The element of a square at a vertex of its triangle. -/
def triangle [Min α] (sq : Square α) : Triangle → α
  | .none => sq.E
  | .someNotAll => sq.I ⊓ sq.O
  | .all => sq.A

theorem map_triangle [Min α] [Min β] [FunLike F α β] [InfHomClass F α β] (f : F) (sq : Square α)
    (t : Triangle) : (sq.map f).triangle t = f (sq.triangle t) := by
  cases t <;> simp [triangle]

end Square

/-- The element of `corners` at each vertex is that vertex's singleton. -/
theorem Triangle.triangle_corners (t : Triangle) :
    Triangle.corners.triangle t = {t} := by
  cases t <;> decide

variable [BooleanAlgebra α] {sq : Square α}

/-! ### The triangle -/

namespace SquareRelations

open Function Finset

/-- The vertices of a square are pairwise disjoint. -/
theorem pairwise_disjoint_triangle (h : SquareRelations sq) :
    Pairwise (Disjoint on sq.triangle) := by
  have hA : Disjoint sq.A (sq.I ⊓ sq.O) := h.contradAO.disjoint.mono_right inf_le_right
  have hE : Disjoint sq.E (sq.I ⊓ sq.O) := h.contradEI.disjoint.mono_right inf_le_left
  rintro (_ | _ | _) (_ | _ | _) hne <;> first
    | exact absurd rfl hne
    | simp only [onFun, Square.triangle]
  exacts [hE, h.contraryAE.symm, hE.symm, hA.symm, h.contraryAE, hA]

/-- The vertices of a square join to `⊤`. -/
theorem sup_triangle (h : SquareRelations sq) : univ.sup sq.triangle = ⊤ := by
  rw [Triangle.univ_eq, sup_insert, sup_insert, sup_singleton]
  exact (congrArg _ h.inf_IO_sup_A).trans h.contradEI.sup_eq_top

/-- The vertices of a square none of which is `⊥` are pairwise contrary: any two leave room for
the third. -/
theorem pairwise_isContrary_triangle (h : SquareRelations sq) (hne : ∀ t, sq.triangle t ≠ ⊥) :
    Pairwise (IsContrary on sq.triangle) := fun s t hst ↦ by
  obtain ⟨r, hrs, hrt⟩ : ∃ r, r ≠ s ∧ r ≠ t := by decide +revert
  refine ⟨h.pairwise_disjoint_triangle hst, fun hc ↦ hne r <| disjoint_top.1 ?_⟩
  rw [← hc.eq_top]
  exact (h.pairwise_disjoint_triangle hrs).sup_right (h.pairwise_disjoint_triangle hrt)

end SquareRelations

end Aristotelian
