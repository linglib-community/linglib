/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Correspondence.Basic
public import Linglib.Logic.Temporal.IntervalAlgebra.Basic
public import Linglib.Core.Data.List.Edge

/-!
# Alignment constraints

An *alignment constraint* `Align(Cat₁, Edge₁, Cat₂, Edge₂)` requires that for each constituent of
the category `Cat₁` there be a constituent of `Cat₂` such that `Edge₁` of the first coincides with
`Edge₂` of the second. `Align(Stem, Left, PrWd, Left)`, for example, asks every stem to begin a
prosodic word.

The coincidence of edges is a relation between the spans of the constituents, and the constraint is
MAX on that relation, with one violation for each constituent of `Cat₁` that is related to no
constituent of `Cat₂`. `Align(Cat₂, Edge₂, Cat₁, Edge₁)` is DEP on the same relation. A *Match*
constraint requires both edges to coincide with those of one constituent, and is MAX or DEP on the
meet of the two same-edge relations.

## Main definitions

* `OptimalityTheory.edgesCoincide`: the coincidence of two edges, as a relation between intervals.
* `OptimalityTheory.Correspondence.ofSpans`: the correspondence between two families of spans whose
  members stand in a relation.

## Main results

* `OptimalityTheory.Correspondence.maxViol_ofSpans_anti`: a more demanding relation is violated at
  least as often, so Match is violated at least as often as alignment at either edge.

## Implementation notes

The constraints are assessed categorically, with one violation for a constituent aligned with
nothing, as McCarthy argues they should be. McCarthy and Prince assess the alignment of feet and of
infixes by the distance between the two edges. For feet that count is `Prosody.Footing.footOffsets`.

The relation is between the positions of the two families, so that two constituents of the same span
are counted twice.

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
