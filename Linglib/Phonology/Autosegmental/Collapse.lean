/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.List.Destutter
public import Linglib.Phonology.OCP
public import Linglib.Phonology.Autosegmental.Map
public import Linglib.Phonology.Autosegmental.TwoTier

/-!
# Collapse of autosegmental representations

The collapse of a representation at a melody tier merges every run of identical nodes of the tier
into one node, which keeps the lines of all of them: a melody `Hⁿ` collapses to one `H` linked to
`n` timing slots. It satisfies the Obligatory Contour Principle on that tier, and it preserves the
No-Crossing Constraint, since the positions move along a monotone map.

## Main definitions

* `Autosegmental.AR.IsCleanAt`: the OCP at one tier of a representation.
* `Autosegmental.AR.collapse`: the fusion of every run of identical nodes on one tier.

## Main results

* `Autosegmental.AR.isCleanAt_collapse`, `Autosegmental.AR.IsCleanAt.collapse_eq`: the collapse
  is clean at the collapsed tier, and collapsing a clean tier changes nothing.
* `Autosegmental.AR.link_collapse_upper_lower`: on two tiers, collapsing the upper tier moves
  each line through the run index of that tier.

## References

* [jardine-2019]
* [jardine-heinz-2015]
* [jardine-2016b]
-/

@[expose] public section

namespace Autosegmental

open OCP

namespace AR

/-! ### The collapse -/

section Collapse
variable {ι : Type*} {τ : ι → Type*} (X : AR τ) (m : ι)

/-- `X` is **OCP-clean** at melody tier `m` when that tier word has no adjacent repeats. -/
def IsCleanAt : Prop := IsClean (X.word m)

variable [DecidableEq ι] [DecidableEq (τ m)]

instance : Decidable (X.IsCleanAt m) := inferInstanceAs (Decidable (IsClean (X.word m)))

variable {X m} in
theorem IsCleanAt.repointIdx_runIdx (h : X.IsCleanAt m) {i : ι} {p : ℕ}
    (hp : p < (X.word i).length) : repointIdx m (List.runIdx (X.word m)) i p = p := by
  rcases eq_or_ne i m with rfl | hi
  · exact (repointIdx_self p).trans (h.runIdx_eq hp)
  · exact repointIdx_of_ne hi p

/-- The **OCP-merging collapse** of melody tier `m` merges every run of identical melody nodes,
repointing the tier through its run index. -/
def collapse : AR τ :=
  X.repoint m ((X.word m).destutter (· ≠ ·)) fun _ hp ↦ List.runIdx_lt_length_destutter _ hp

@[simp] theorem word_collapse_self : (X.collapse m).word m = (X.word m).destutter (· ≠ ·) :=
  word_repoint_self ..

@[simp] theorem word_collapse_of_ne {i : ι} (h : i ≠ m) : (X.collapse m).word i = X.word i :=
  word_repoint_of_ne _ _ _ _ h

variable {X m}

theorem link_collapse {i j : ι} {r s : ℕ} :
    (X.collapse m).Link i j r s ↔
      ∃ p q, X.Link i j p q ∧ repointIdx m (List.runIdx (X.word m)) i p = r ∧
        repointIdx m (List.runIdx (X.word m)) j q = s :=
  link_repoint _

/-- The collapse is OCP-clean at the collapsed tier. -/
theorem isCleanAt_collapse : (X.collapse m).IsCleanAt m := by
  simpa [IsCleanAt] using List.isChain_destutter (· ≠ ·) (X.word m)

/-- The collapse preserves the NCC, since it repoints links monotonically. -/
theorem NoCrossing.collapse (h : X.NoCrossing) : (X.collapse m).NoCrossing :=
  h.repoint _ (List.runIdx_monotone _)

/-- Collapsing a representation that is clean at `m` changes nothing. -/
theorem IsCleanAt.collapse_eq (h : X.IsCleanAt m) : X.collapse m = X := by
  refine ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · rcases eq_or_ne i m with rfl | hi
    · exact (word_collapse_self X i).trans (List.destutter_of_isChain _ _ h)
    · exact word_collapse_of_ne X m hi
  · rw [link_collapse]
    constructor
    · rintro ⟨p, q, hl, rfl, rfl⟩
      rwa [h.repointIdx_runIdx hl.lt_left, h.repointIdx_runIdx hl.lt_right]
    · intro hl
      exact ⟨r, s, hl, h.repointIdx_runIdx hl.lt_left, h.repointIdx_runIdx hl.lt_right⟩

end Collapse

/-! ### Collapsing the upper tier of a representation on two tiers -/

open Tier in
theorem link_collapse_upper_lower {τ : Tier → Type*} [DecidableEq (τ upper)] {X : AR τ}
    {r s : ℕ} :
    (X.collapse upper).Link upper lower r s ↔
      ∃ p, X.Link upper lower p s ∧ List.runIdx (X.word upper) p = r := by
  rw [link_collapse]
  simp only [repointIdx_self, repointIdx_of_ne (by decide : lower ≠ upper)]
  exact ⟨fun ⟨p, q, hl, hr, hs⟩ ↦ ⟨p, hs ▸ hl, hr⟩, fun ⟨p, hl, hr⟩ ↦ ⟨p, s, hl, hr, rfl⟩⟩

end AR

end Autosegmental
