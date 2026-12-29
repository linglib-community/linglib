module

public import Mathlib.Data.Finset.Image
public import Linglib.Core.Data.Setoid.Basic
public import Linglib.Morphology.Realization.Basic

/-!
# Paradigms

A *paradigm* assigns a surface form to each of `n` linearly ordered cells, as *good – better – best*
does to the three degrees. Two cells are *syncretic* if they have the same form.

A *paradigm system* is a table that assigns a form to each row at each cell. The rows are lexemes or
inflection classes, and the cells form any type.

## Main definitions

* `Morphology.Paradigm`: a form for each of `n` ordered cells.
* `Morphology.formsAt`: the forms an inventory offers for each cell.
* `Morphology.ParadigmSystem`: a form for each row at each cell.
* `Morphology.ParadigmSystem.toRealization`: a paradigm system as a total, univalent `Realization`.

## References

* [ackerman-malouf-2013]
* [bobaljik-2012]
-/

@[expose] public section

namespace Morphology

/-- A **paradigm** over `n` linearly ordered cells assigns a form to each cell. -/
abbrev Paradigm (n : ℕ) (F : Type*) := Fin n → F

/-! ### The paradigm of an inventory -/

section FormsAt

variable {ι Cell F : Type*} [DecidableEq Cell] [DecidableEq F]
  {cells : ι → Finset Cell} {form : ι → F} {I J : Finset ι} {c : Cell} {f : F}

/-- The forms that an inventory `I` offers for the cell `c`, where the item `i` has the form
`form i` and realizes the cells `cells i`. A cell that no item realizes gets `∅`, and an
overabundant cell several forms. -/
def formsAt (cells : ι → Finset Cell) (form : ι → F) (I : Finset ι) (c : Cell) : Finset F :=
  (I.filter (c ∈ cells ·)).image form

theorem mem_formsAt : f ∈ formsAt cells form I c ↔ ∃ i ∈ I, c ∈ cells i ∧ form i = f := by
  simp [formsAt, and_assoc]

@[gcongr]
theorem formsAt_mono (h : I ⊆ J) (c : Cell) :
    formsAt cells form I c ⊆ formsAt cells form J c :=
  Finset.image_subset_image (Finset.filter_subset_filter _ h)

theorem formsAt_union [DecidableEq ι] (I J : Finset ι) (c : Cell) :
    formsAt cells form (I ∪ J) c = formsAt cells form I c ∪ formsAt cells form J c := by
  simp [formsAt, Finset.filter_union, Finset.image_union]

end FormsAt

/-- A **paradigm system** assigns a form to each row of a table, a lexeme or an inflection class, at
each cell, as in the inflection-class table of [ackerman-malouf-2013]. -/
abbrev ParadigmSystem (D Cell Form : Type*) := D → Cell → Form

namespace ParadigmSystem

variable {D Cell Form : Type*} (M : ParadigmSystem D Cell Form)

/-- A paradigm system realizes each row at each cell by its one form. -/
def toRealization : Realization D Cell Form := ⟨fun d c ↦ {M d c}⟩

@[simp] theorem toRealization_realize (d : D) (c : Cell) : M.toRealization.realize d c = {M d c} :=
  rfl

theorem isTotal_toRealization : M.toRealization.IsTotal := fun _ _ ↦ Finset.singleton_nonempty _

theorem isUnivalent_toRealization : M.toRealization.IsUnivalent :=
  Realization.isUnivalent_iff_card.2 fun _ _ ↦ (Finset.card_singleton _).le

theorem isInvariant_toRealization_iff {d : D} :
    M.toRealization.IsInvariant d ↔ ∀ c c', M d c = M d c' := by
  simp [Realization.isInvariant_iff]

theorem isSuppletive_toRealization_iff {d : D} :
    M.toRealization.IsSuppletive d ↔ ∃ c c', M d c ≠ M d c' := by
  simp [Realization.isSuppletive_iff]

theorem isSyncretic_toRealization_iff {d : D} :
    M.toRealization.IsSyncretic d ↔ ¬ Function.Injective (M d) := by
  rw [M.isUnivalent_toRealization.isSyncretic_iff_not_injective M.isTotal_toRealization]
  exact not_congr (Finset.singleton_injective.of_comp_iff (M d))

theorem ker_toRealization_realize_apply (d : D) :
    Setoid.ker (M.toRealization.realize d) = Setoid.ker (M d) :=
  Setoid.ext fun _ _ ↦ Finset.singleton_inj

theorem ker_toRealization_realize : Setoid.ker M.toRealization.realize = Setoid.ker M := by
  ext d d'
  simp only [Setoid.ker_def, funext_iff, toRealization_realize, Finset.singleton_inj]

end ParadigmSystem

end Morphology
