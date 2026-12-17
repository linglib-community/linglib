/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.SuccPred.Basic
public import Linglib.Phonology.Autosegmental.Dominance
public import Linglib.Phonology.Prosody.Structure

/-!
# The prosodic structure of an autosegmental representation

When no tier of a representation stands below itself, the representation denotes a prosodic
structure. Its nodes are the positions of the representation, ordered by dominance, and one node
precedes another when it is earlier than all that the other dominates on its tier, or all that it
dominates on the tier of the other is earlier than the other.

No Crossing of the structure says that of two nodes, the first preceding the second, the first
dominates nothing on any tier that is later than something the second dominates there. If the tiers
form a tree, it is enough to compare nodes of one tier: descending lines from a node to a lower
tier pass through each tier between, so nodes of different tiers cross only if nodes of one tier
do. If a tier hangs from two others, as segments hang from morae and from syllables, a line from
the one can cross a line from the other.

## Main definitions

* `AR.toStructure`: the prosodic structure of a representation.

## Main results

* `AR.noCrossing_toStructure_iff`: No Crossing compares what two nodes dominate on each tier.
* `AR.noCrossing_toStructure_covBy_iff`: along a tree of tiers, No Crossing compares what two
  nodes of one tier dominate on each tier.
* `AR.isChain_lines_of_noCrossing_toStructure`: along a tree of tiers, No Crossing gives the
  No-Crossing Constraint between each tier and the tier it hangs from.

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

open Relation

variable {ι : Type*} {τ : ι → Type*} {below : ι → ι → Prop} (X : AR τ)
  (h : ∀ i, ¬ TransGen below i i)

/-- The prosodic structure of a representation, `below i j` saying that tier `j` stands directly
below tier `i`. -/
def toStructure : Prosody.Structure (Σ i, τ i) where
  Node := X.Pos
  dominance := X.dominance h
  Precedes := fun v w ↦ X.Precedes below (v.1, v.2) (w.1, w.2)
  label := fun v ↦ ⟨v.1, X.label v⟩

variable {X h}

theorem toStructure_lt_iff {v w : (X.toStructure h).Node} :
    v < w ↔ X.Dom below (v.1, v.2) (w.1, w.2) ∧ v ≠ w :=
  dominance_lt_iff h

/-- Of two nodes, the first preceding the second, the first dominates nothing that is later on its
tier than something the second dominates. -/
theorem noCrossing_toStructure_iff : (X.toStructure h).NoCrossing ↔
    ∀ ⦃v w : ι × ℕ⦄, X.Precedes below v w → ∀ ⦃j q q'⦄, v ≠ (j, q) → X.Dom below v (j, q) →
      w ≠ (j, q') → X.Dom below w (j, q') → q ≤ q' := by
  constructor
  · intro hX v w hvw j q q' hv hvq hw hwq
    have h₁ := hvq.lt_length_left hv
    have h₂ := hwq.lt_length_left hw
    exact not_lt.1 fun hlt ↦ hX (a := ⟨v.1, v.2, h₁⟩) (a' := ⟨w.1, w.2, h₂⟩)
      (b := ⟨j, q, hvq.lt_length_right h₁⟩) (b' := ⟨j, q', hwq.lt_length_right h₂⟩) hvw
      (toStructure_lt_iff.2 ⟨hvq, fun he ↦ hv (Pos.mk_inj.2 he)⟩)
      (toStructure_lt_iff.2 ⟨hwq, fun he ↦ hw (Pos.mk_inj.2 he)⟩) ((precedes_iff_lt h).2 hlt)
  · intro hX a a' b b' haa hab hab' hbb
    obtain ⟨hab, hne⟩ := toStructure_lt_iff.1 hab
    obtain ⟨hab', hne'⟩ := toStructure_lt_iff.1 hab'
    obtain ⟨⟨q, hq⟩, hlt⟩ | ⟨⟨q, hq⟩, hlt⟩ := hbb
    · refine (hlt q hq).not_ge (hX haa (fun he ↦ hne ?_) (hab.trans hq) (mt Pos.mk_inj.1 hne') hab')
      exact Pos.mk_inj.1 (hab.antisymm h (he ▸ hq))
    · refine (hlt q hq).not_ge (hX haa (mt Pos.mk_inj.1 hne) hab (fun he ↦ hne' ?_) (hab'.trans hq))
      exact Pos.mk_inj.1 (hab'.antisymm h (he ▸ hq))

instance [DecidableRel (X.Dom below)] : DecidableRel (X.toStructure h).Precedes := fun v w ↦
  inferInstanceAs (Decidable (X.Precedes below (v.1, v.2) (w.1, w.2)))

instance [Fintype ι] : Fintype (X.toStructure h).Node := inferInstanceAs (Fintype X.Pos)

instance [DecidableEq ι] : DecidableEq (X.toStructure h).Node :=
  inferInstanceAs (DecidableEq X.Pos)

instance [DecidableEq ι] [DecidableRel (X.Dom below)] : DecidableLT (X.toStructure h).Node :=
  fun _ _ ↦ decidable_of_iff' _ toStructure_lt_iff

/-- No Crossing in the order in which it is decided: dominated tokens first and precedence last. -/
theorem forall_pos_iff_noCrossing_toStructure :
    (∀ v b : X.Pos, v.1 ≠ b.1 → X.Dom below (v.1, v.2) (b.1, b.2) → ∀ q' < (b.2 : ℕ),
      ∀ w : X.Pos, w.1 ≠ b.1 → X.Dom below (w.1, w.2) (b.1, q') →
        ¬ X.Precedes below (v.1, v.2) (w.1, w.2)) ↔ (X.toStructure h).NoCrossing := by
  rw [noCrossing_toStructure_iff]
  constructor
  · intro hX v w hvw j q q' hv hvq hw hwq
    have h₁ := hvq.lt_length_left hv
    exact not_lt.1 fun hlt ↦ hX ⟨v.1, v.2, h₁⟩ ⟨j, q, hvq.lt_length_right h₁⟩
      (fun he ↦ hv (hvq.eq_of_fst_eq h he)) hvq q' hlt ⟨w.1, w.2, hwq.lt_length_left hw⟩
      (fun he ↦ hw (hwq.eq_of_fst_eq h he)) hwq hvw
  · intro hX v b hv hvq q' hlt w hw hwq hvw
    exact hlt.not_ge (hX hvw (fun he ↦ hv (congrArg Prod.fst he)) hvq
      (fun he ↦ hw (congrArg Prod.fst he)) hwq)

instance [Fintype ι] [DecidableEq ι] [DecidableRel (X.Dom below)] :
    Decidable (X.toStructure h).NoCrossing :=
  decidable_of_iff _ forall_pos_iff_noCrossing_toStructure

/-! ### Trees of tiers -/

/-- Along a tree of tiers, descending lines pass through each tier between the two they join. -/
theorem Dom.exists_between [PartialOrder ι] [PredOrder ι] {v w : ι × ℕ} (hd : X.Dom (· ⋖ ·) v w)
    {i : ι} (hv : v.1 ≤ i) (hw : i ≤ w.1) :
    ∃ q, X.Dom (· ⋖ ·) v (i, q) ∧ X.Dom (· ⋖ ·) (i, q) w := by
  induction hd with
  | refl =>
    obtain rfl := hv.antisymm hw
    exact ⟨v.2, .refl, .refl⟩
  | @tail b c hd hc ih =>
    obtain rfl | hlt := hw.eq_or_lt
    · exact ⟨c.2, hd.tail hc, .refl⟩
    · obtain ⟨q, h₁, h₂⟩ := ih ((Order.le_pred_of_lt hlt).trans_eq hc.1.pred_eq)
      exact ⟨q, h₁, h₂.tail hc⟩

/-- What a token dominates along covering tiers lies on a tier at or below its own. -/
theorem Dom.fst_le [Preorder ι] {v w : ι × ℕ} (hd : X.Dom (· ⋖ ·) v w) : v.1 ≤ w.1 := by
  induction hd with
  | refl => exact le_rfl
  | tail _ hc ih => exact ih.trans hc.1.le

variable [PartialOrder ι] [PredOrder ι]

/-- Along a tree of tiers, No Crossing says that of two nodes of one tier the earlier dominates
nothing on any tier that is later than something the other dominates there. -/
theorem noCrossing_toStructure_covBy_iff :
    (X.toStructure not_transGen_covBy).NoCrossing ↔ ∀ ⦃i j p p' q q'⦄, p < p' →
      X.Dom (· ⋖ ·) (i, p) (j, q) → X.Dom (· ⋖ ·) (i, p') (j, q') → q ≤ q' := by
  have acyc := not_transGen_covBy (α := ι)
  refine noCrossing_toStructure_iff.trans ⟨fun hX i j p p' q q' hlt hd hd' ↦ ?_,
    fun hX v w hvw j q q' _ hv _ hw ↦ ?_⟩
  · by_cases hij : i = j
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (hd.eq_of_fst_eq acyc hij)
      obtain ⟨-, rfl⟩ := Prod.mk.inj (hd'.eq_of_fst_eq acyc hij)
      exact hlt.le
    · exact hX ((precedes_iff_lt acyc).2 hlt) (fun h ↦ hij (congrArg Prod.fst h)) hd
        (fun h ↦ hij (congrArg Prod.fst h)) hd'
  · obtain ⟨⟨r, hr⟩, hlt⟩ | ⟨⟨r, hr⟩, hlt⟩ := hvw
    · obtain ⟨r', h₁, h₂⟩ := hw.exists_between hr.fst_le hv.fst_le
      exact hX (hlt r' h₁) hv h₂
    · obtain ⟨r', h₁, h₂⟩ := hv.exists_between hr.fst_le hw.fst_le
      exact hX (hlt r' h₁) h₂ hw

/-- Along a tree of tiers, No Crossing of the structure gives the No-Crossing Constraint between a
tier and the tier it hangs from. -/
theorem isChain_lines_of_noCrossing_toStructure
    (h : (X.toStructure not_transGen_covBy).NoCrossing) {i j : ι} (hij : i ⋖ j) :
    IsChain (· ≤ ·) (X.lines i j : Set (ℕ × ℕ)) :=
  isChain_lines_iff.2 fun _ _ _ _ h₁ h₂ hlt ↦ noCrossing_toStructure_covBy_iff.1 h hlt
    (.single ⟨hij, h₁⟩) (.single ⟨hij, h₂⟩)

end Autosegmental.AR
