/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Correspondence.OfRel
public import Linglib.Core.Order.Interval.Algebra.Composition

/-!
# Alignment constraints

A Generalized Alignment constraint `Align(Cat₁, Edge₁, Cat₂, Edge₂)` of [mccarthy-prince-1993b]
requires that for each constituent of the category `Cat₁` there be a constituent of `Cat₂` such
that `Edge₁` of the first and `Edge₂` of the second coincide. The coincidence of edges is a
relation between the spans of the constituents, and the constraint is MAX of
[mccarthy-prince-1995] on that relation: one violation for each constituent of `Cat₁` related to
no constituent of `Cat₂`. `Align(Cat₂, Edge₂, Cat₁, Edge₁)` is DEP of the same relation.

The ways one span may stand to another are the relations of the interval algebra, and a set of
them is an element `C` of it. For two families of spans we define `Correspondence.ofSpans C f g`,
the pairs of positions whose spans stand in a relation of `C`. Alignment of left edges is the
element `IntervalAlgebra.sameStart`, of right edges `IntervalAlgebra.sameEnd`, and of a right
edge with a left edge `IntervalAlgebra.meets`; the Match constraints of [selkirk-2011], which
require both edges to coincide, are the unit `1`, equality of spans, and a constraint requiring
a constituent to lie within one of the other category is `IntervalAlgebra.le`. A smaller element
is a more demanding constraint (`Correspondence.maxViol_ofSpans_anti`), so the order of the
interval algebra orders these constraints by stringency: equality lies below each of the others.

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
* [allen-1983]
-/

@[expose] public section

namespace OptimalityTheory.Correspondence

open NonemptyInterval (relation)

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
-- matches neither. A suffix begins where the foot before it ends.
example : (ofSpans (T := ℕ) .sameEnd [⟨(0, 2), by decide⟩].get
    [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩].get).maxViol = 0 := by
  decide
example : (ofSpans (T := ℕ) .sameStart
    [⟨(1, 2), by decide⟩].get [⟨(0, 2), by decide⟩].get).maxViol = 1 := by
  decide
example : (ofSpans (T := ℕ) 1 [⟨(0, 2), by decide⟩].get
    [⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩].get).maxViol = 1 := by
  decide
example : (ofSpans (T := ℕ) .meets
    [⟨(0, 2), by decide⟩].get [⟨(2, 3), by decide⟩].get).maxViol = 0 := by
  decide

end OptimalityTheory.Correspondence
