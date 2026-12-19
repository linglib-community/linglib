/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Correspondence.OfRel
public import Linglib.Logic.Qualitative.IntervalAlgebra.Basic
public import Linglib.Core.Data.List.Edge

/-!
# Alignment constraints

A Generalized Alignment constraint `Align(Cat₁, Edge₁, Cat₂, Edge₂)` of [mccarthy-prince-1993b]
requires that for each constituent of the category `Cat₁` there be a constituent of `Cat₂` such
that `Edge₁` of the first and `Edge₂` of the second coincide. The coincidence of edges is a
relation between the spans of the constituents, and the constraint is MAX of
[mccarthy-prince-1995] on that relation: one violation for each constituent of `Cat₁` related to
no constituent of `Cat₂`. `Align(Cat₂, Edge₂, Cat₁, Edge₁)` is DEP of the same relation.

[mccarthy-prince-1993b] define the coincidence of edges on the substrings that the two
constituents are, without edges as entities, and a substring is an interval of the cuts of the
string. For each pair of edges `OptimalityTheory.edgesCoincide e₁ e₂` is the relation between two
such intervals, an element of the interval algebra: the two start together, end together, or one
ends where the other starts. `Correspondence.ofSpans C f g` is the correspondence between two
families of spans whose members stand in a relation of an element `C`, and the alignment
constraints are its MAX and DEP at `edgesCoincide e₁ e₂`. The Match constraints of
[selkirk-2011], which require both edges of a constituent to coincide with those of one
constituent of the other category, are MAX and DEP at the meet of the two same-edge relations.
A smaller element is a more demanding constraint (`Correspondence.maxViol_ofSpans_anti`), so
Match is violated at least as often as alignment at either edge.

## Implementation notes

The constraints are assessed categorically, one violation for a constituent aligned with
nothing, the assessment [mccarthy-2003] argues for. [mccarthy-prince-1993b] assess the alignment
of feet and of infixes by the distance between the two edges; for feet that count is
`Prosody.Footing.footOffsets`.

The relation is between the positions of the two families, so that two constituents of the same
span are counted twice.

## References

* [mccarthy-prince-1993b]
* [mccarthy-prince-1995]
* [mccarthy-2003]
* [selkirk-2011]
-/

@[expose] public section

namespace OptimalityTheory

open NonemptyInterval (relation)

/-- (4): the relation between two spans at which the edge `e₁` of the first and the edge `e₂` of
the second coincide. -/
def edgesCoincide : Edge → Edge → IntervalAlgebra
  | .left, .left => .sameStart
  | .right, .right => .sameEnd
  | .right, .left => .meets
  | .left, .right => IntervalAlgebra.meets⁻¹

instance {T : Type*} [LinearOrder T] (e₁ e₂ : Edge) (i j : NonemptyInterval T) :
    Decidable (relation i j ∈ edgesCoincide e₁ e₂) :=
  match e₁, e₂ with
  | .left, .left => inferInstanceAs (Decidable (relation i j ∈ IntervalAlgebra.sameStart))
  | .right, .right => inferInstanceAs (Decidable (relation i j ∈ IntervalAlgebra.sameEnd))
  | .right, .left => inferInstanceAs (Decidable (relation i j ∈ IntervalAlgebra.meets))
  | .left, .right => inferInstanceAs (Decidable (relation i j ∈ IntervalAlgebra.meets⁻¹))

/-- Two spans share both edges exactly when they are equal. -/
@[simp] theorem relation_mem_edgesCoincide_inf {T : Type*} [LinearOrder T]
    {i j : NonemptyInterval T} :
    relation i j ∈ edgesCoincide .left .left ⊓ edgesCoincide .right .right ↔ i = j := by
  change relation i j ∈ IntervalAlgebra.sameStart ⊓ IntervalAlgebra.sameEnd ↔ _
  simp [NonemptyInterval.ext_iff, Prod.ext_iff]

namespace Correspondence

variable {T ι κ : Type*} [LinearOrder T] [Fintype ι] [Fintype κ] {C D : IntervalAlgebra}
  {f : ι → NonemptyInterval T} {g : κ → NonemptyInterval T}

/-- The pairs of positions of two families of spans at which the span of the first stands to the
span of the second in one of the relations of `C`. -/
abbrev ofSpans (C : IntervalAlgebra)
    [DecidableRel fun a b : NonemptyInterval T ↦ relation a b ∈ C]
    (f : ι → NonemptyInterval T) (g : κ → NonemptyInterval T) : Correspondence ι κ :=
  ofRel (fun a b ↦ relation a b ∈ C) f g

variable [DecidableRel fun a b : NonemptyInterval T ↦ relation a b ∈ C]
  [DecidableRel fun a b : NonemptyInterval T ↦ relation a b ∈ D]

theorem ofSpans_mono (h : C ≤ D) : ofSpans C f g ⊆ ofSpans D f g :=
  ofRel_mono fun _ _ hC ↦ h hC

theorem inv_ofSpans [DecidableRel fun a b : NonemptyInterval T ↦ relation a b ∈ C⁻¹] :
    (ofSpans C f g).inv = ofSpans C⁻¹ g f := by
  ext ⟨j, i⟩; simp

theorem ofSpans_inf [DecidableEq ι] [DecidableEq κ]
    [DecidableRel fun a b : NonemptyInterval T ↦ relation a b ∈ C ⊓ D] :
    ofSpans (C ⊓ D) f g = ofSpans C f g ∩ ofSpans D f g := by
  ext ⟨i, j⟩; simp

/-- A smaller element of the interval algebra is a more demanding constraint. -/
theorem maxViol_ofSpans_anti [DecidableEq ι] (h : C ≤ D) :
    (ofSpans D f g).maxViol ≤ (ofSpans C f g).maxViol :=
  maxViol_anti (ofSpans_mono h)

theorem depViol_ofSpans_anti [DecidableEq κ] (h : C ≤ D) :
    (ofSpans D f g).depViol ≤ (ofSpans C f g).depViol :=
  depViol_anti (ofSpans_mono h)

-- A phrase over two words is right-aligned with the second word, not left-aligned with it, and
-- its span is the span of neither. A suffix begins where the foot before it ends.
example : (ofSpans (T := ℕ) (edgesCoincide .right .right) [⟨(0, 2), by decide⟩].get
    [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩].get).maxViol = 0 := by
  decide
example : (ofSpans (T := ℕ) (edgesCoincide .left .left)
    [⟨(1, 2), by decide⟩].get [⟨(0, 2), by decide⟩].get).maxViol = 1 := by
  decide
example : (ofSpans (T := ℕ) (edgesCoincide .left .left ⊓ edgesCoincide .right .right)
    [⟨(0, 2), by decide⟩].get [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩].get).maxViol = 1 := by
  decide
example : (ofSpans (T := ℕ) (edgesCoincide .left .right)
    [⟨(2, 3), by decide⟩].get [⟨(0, 2), by decide⟩].get).maxViol = 0 := by
  decide

end Correspondence

end OptimalityTheory
