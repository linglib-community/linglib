/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.Hierarchy.Basic
public import Linglib.Phonology.Prosody.Structure

/-!
# The prosodic structure of an autosegmental representation

A representation along a tree of tiers denotes a prosodic structure, `AR.toStructure`: its nodes
are the positions of the representation, a position dominates the positions that descending
lines lead to, `AR.Dom`, and one position precedes another when both stand on one tier and the
first is earlier. Positions on different tiers stand in no precedence.

No Crossing of the structure gives the No-Crossing Constraint between each tier and the tier it
hangs from (`isChain_lines_of_noCrossing_toStructure`).

## Implementation notes

The structure reads a line as domination, which is transitive, where the reading of a line as
overlap in time is not. No Crossing of the structure is therefore the stronger condition: it
compares what two nodes dominate through any number of lines, and the No-Crossing Constraint
compares two lines between the same two tiers. A phonological frame of [bird-blackburn-1991]
has both relations at once, the transitive closure of dominance contained in overlap.

## References

* [sagey-1988]
* [bird-klein-1990]
* [bird-blackburn-1991]
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} (T : ParentTree ι) (X : AR τ)

/-- The prosodic structure of a representation along a tree of tiers. -/
def toStructure : Prosody.Structure (Σ i, τ i) where
  Node := X.Pos
  dominance := X.dominance T.not_transGen_isParent
  Precedes := fun v w : X.Pos ↦ v < w
  label := fun v ↦ ⟨v.1, X.label v⟩

variable {T X}

theorem toStructure_lt_iff {v w : (X.toStructure T).Node} :
    v < w ↔ X.Dom T.IsParent (v.1, v.2) (w.1, w.2) ∧ v ≠ w :=
  dominance_lt_iff T.not_transGen_isParent

instance [DecidableEq ι] : DecidableRel (X.toStructure T).Precedes := fun v w ↦
  inferInstanceAs (Decidable ((show X.Pos from v) < (show X.Pos from w)))

variable [Fintype ι]

instance : Fintype (X.toStructure T).Node := inferInstanceAs (Fintype X.Pos)

variable [DecidableEq ι]

instance : DecidableEq (X.toStructure T).Node := inferInstanceAs (DecidableEq X.Pos)

instance : DecidableLT (X.toStructure T).Node := fun _ _ ↦
  decidable_of_iff' _ toStructure_lt_iff

instance : Decidable (X.toStructure T).NoCrossing :=
  inferInstanceAs (Decidable (∀ a a' b b' : (X.toStructure T).Node,
    (X.toStructure T).Precedes a a' → a < b → a' < b' → ¬ (X.toStructure T).Precedes b' b))

omit [Fintype ι] [DecidableEq ι] in
/-- No Crossing of the structure gives the No-Crossing Constraint between a tier and the tier it
hangs from. -/
theorem isChain_lines_of_noCrossing_toStructure (h : (X.toStructure T).NoCrossing) {j : ι}
    (hj : j ≠ T.root) : IsChain (· ≤ ·) (X.lines (T.parent j) j : Set (ℕ × ℕ)) :=
  isChain_lines_iff.2 fun p q p' q' h₁ h₂ hlt ↦ by
    by_contra! hgt
    have lt {p q : ℕ} (hl : X.Link (T.parent j) j p q) :
        @LT.lt (X.toStructure T).Node _ ⟨T.parent j, ⟨p, hl.lt_left⟩⟩ ⟨j, ⟨q, hl.lt_right⟩⟩ :=
      toStructure_lt_iff.2 ⟨.single ⟨⟨rfl, hj⟩, hl⟩,
        fun he ↦ T.parent_ne hj (congrArg Sigma.fst he)⟩
    exact h (a := ⟨_, ⟨p, h₁.lt_left⟩⟩) (a' := ⟨_, ⟨p', h₂.lt_left⟩⟩)
      (Pos.lt_iff.2 ⟨rfl, hlt⟩) (lt h₁) (lt h₂) (Pos.lt_iff.2 ⟨rfl, hgt⟩)

end Autosegmental.AR
