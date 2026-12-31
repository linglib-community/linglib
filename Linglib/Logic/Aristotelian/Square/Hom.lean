module

public import Linglib.Logic.Aristotelian.Square.Triangle
public import Linglib.Core.Order.Partition.Finpartition
public import Mathlib.Order.SupIndep

/-!
# Squares of opposition as homomorphisms

The elements of a square of opposition at the vertices of its triangle are pairwise disjoint and
join to `⊤`, so those other than `⊥` are the cells of the partition that the universals `A` and `E`
induce.

The square of corners in `Finset Triangle` is therefore the generic one: the squares of a Boolean
algebra `α` that satisfy the relations correspond to the bounded lattice homomorphisms
`Finset Triangle → α`, the homomorphism of a square sending a set of vertices to the join of the
square's elements at them, and each square is the image of the corners under its homomorphism.
The homomorphism is injective exactly when no vertex of the square is `⊥`, and then an inequality
between corners of the square can be checked on sets of vertices.

## Main definitions

* `SquareRelations.triangleHom`: the bounded lattice homomorphism `s ↦ s.sup sq.triangle`.
* `squareRelationsEquivHom`: the squares with the relations as the bounded lattice homomorphisms
  from `Finset Triangle`.

## Main results

* `SquareRelations.parts_minterms`: the cells of the partition induced by the universals are the
  vertices other than `⊥`.
* `SquareRelations.triangleHom_injective_iff`: the homomorphism of a square is injective exactly
  when no vertex is `⊥`.

## References

* [horn-2001]
* [demey-smessaert-2018]
-/

@[expose] public section

namespace Aristotelian

variable {F α β : Type*}

variable [BooleanAlgebra α] {sq : Square α}

namespace SquareRelations

open Function Finset

/-- The cells of the partition that the universals of a square induce are its vertices other
than `⊥`. -/
theorem parts_minterms [DecidableEq α] (h : SquareRelations sq) :
    (Finpartition.minterms ![sq.A, sq.E]).parts = (univ.image sq.triangle).erase ⊥ := by
  have hd : Pairwise (Disjoint on ![sq.A, sq.E]) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h.contraryAE, h.contraryAE.symm, absurd rfl hij]
  have hi : univ.image ![sq.A, sq.E] = {sq.A, sq.E} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [Finpartition.parts_minterms_of_pairwise_disjoint hd, Triangle.univ_eq, image_insert,
    image_insert, image_singleton, hi, show univ.sup ![sq.A, sq.E] = sq.A ⊔ sq.E by
      simp [Fin.univ_succ], ← h.inf_IO_eq]
  congr 1
  ext x
  simp only [mem_insert, mem_singleton, Square.triangle]
  tauto

theorem supIndep_triangle (h : SquareRelations sq) : univ.SupIndep sq.triangle :=
  supIndep_iff_pairwiseDisjoint.2 (h.pairwise_disjoint_triangle.set_pairwise _)

/-- The homomorphism of a square sends a set of vertices to the join of its elements there. -/
def triangleHom (h : SquareRelations sq) : BoundedLatticeHom (Finset Triangle) α where
  toFun s := s.sup sq.triangle
  map_sup' _ _ := sup_union
  map_inf' s t := h.supIndep_triangle.sup_inter (subset_univ s) (subset_univ t)
  map_top' := h.sup_triangle
  map_bot' := sup_empty

@[simp] theorem triangleHom_apply (h : SquareRelations sq) (s : Finset Triangle) :
    h.triangleHom s = s.sup sq.triangle := rfl

/-- The homomorphism of a square is injective exactly when none of its vertices is `⊥`. -/
theorem triangleHom_injective_iff (h : SquareRelations sq) :
    Injective h.triangleHom ↔ ∀ t, sq.triangle t ≠ ⊥ := by
  refine ⟨fun hi t ht ↦ (singleton_nonempty t).ne_empty (hi ?_), fun hne ↦ ?_⟩
  · simp [ht]
  have key (s : Finset Triangle) (t : Triangle) : sq.triangle t ≤ h.triangleHom s ↔ t ∈ s :=
    h.supIndep_triangle.le_sup_iff (subset_univ s) (mem_univ t) hne
  exact fun s t hst ↦ Finset.ext fun i ↦ by rw [← key, hst, key]

/-- The vertices of a square none of which is `⊥` are distinct. -/
theorem triangle_injective (h : SquareRelations sq) (hne : ∀ t, sq.triangle t ≠ ⊥) :
    Injective sq.triangle := fun s t hst ↦
  singleton_injective <| h.triangleHom_injective_iff.2 hne <| by simpa using hst

/-- A square with the relations is the image of the corners as sets of vertices. -/
theorem map_triangleHom_corners (h : SquareRelations sq) :
    Triangle.corners.map h.triangleHom = sq := by
  ext
  · exact sup_singleton
  · exact sup_singleton
  · exact (sup_insert.trans (congrArg _ sup_singleton)).trans h.inf_IO_sup_A
  · exact (sup_insert.trans (congrArg _ sup_singleton)).trans (sup_comm _ _ |>.trans h.inf_IO_sup_E)

/-- A homomorphism from sets of vertices is the homomorphism of the square it sends the corners
to. -/
theorem triangleHom_map_corners (f : BoundedLatticeHom (Finset Triangle) α) :
    (Triangle.squareRelations_corners.map f).triangleHom = f := by
  ext s
  rw [triangleHom_apply]
  conv_rhs => rw [← s.sup_singleton_eq_self, map_finset_sup]
  exact sup_congr rfl fun t _ ↦ by
    rw [Square.map_triangle, Triangle.triangle_corners, Function.comp_apply]

/-- A square with the relations none of whose vertices is `⊥` is a copy of the corners, their image
under an injective homomorphism. -/
theorem exists_injective_hom (h : SquareRelations sq) (hne : ∀ t, sq.triangle t ≠ ⊥) :
    ∃ f : BoundedLatticeHom (Finset Triangle) α, Injective f ∧ Triangle.corners.map f = sq :=
  ⟨h.triangleHom, h.triangleHom_injective_iff.2 hne, h.map_triangleHom_corners⟩

end SquareRelations

/-- The squares of a Boolean algebra that satisfy the relations are the images of the corners as
sets of vertices under the bounded lattice homomorphisms from `Finset Triangle`. -/
def squareRelationsEquivHom :
    {sq : Square α // SquareRelations sq} ≃ BoundedLatticeHom (Finset Triangle) α where
  toFun sq := sq.2.triangleHom
  invFun f := ⟨Triangle.corners.map f, Triangle.squareRelations_corners.map f⟩
  left_inv sq := Subtype.ext sq.2.map_triangleHom_corners
  right_inv := SquareRelations.triangleHom_map_corners

/-- A square satisfies the relations exactly when it is the image of the corners as sets of
vertices under a bounded lattice homomorphism. -/
theorem squareRelations_iff_exists_hom :
    SquareRelations sq ↔ ∃ f : BoundedLatticeHom (Finset Triangle) α, Triangle.corners.map f = sq :=
  ⟨fun h ↦ ⟨h.triangleHom, h.map_triangleHom_corners⟩,
    fun ⟨f, hf⟩ ↦ hf ▸ Triangle.squareRelations_corners.map f⟩

end Aristotelian
