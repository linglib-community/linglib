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

The collapse of a representation at a set of tiers merges every run of identical nodes on each of
them into one node, which keeps the lines of all of them: a melody `Hⁿ` collapses to one `H` linked
to `n` timing slots. It satisfies the Obligatory Contour Principle on those tiers, and it preserves
the No-Crossing Constraint, since the positions move along monotone maps.

## Main definitions

* `Autosegmental.AR.IsCleanAt`: the OCP at one tier of a representation.
* `Autosegmental.AR.collapse`: the fusion of every run of identical nodes on a set of tiers.

## Main results

* `Autosegmental.AR.isCleanAt_collapse`, `Autosegmental.AR.collapse_eq`: the collapse is clean at
  the collapsed tiers, and collapsing clean tiers changes nothing.
* `Autosegmental.AR.collapse_collapse`: collapsing two sets of tiers in turn collapses their union.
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

section Collapse
variable {ι : Type*} {τ : ι → Type*} (X : AR τ)

/-- `X` is **OCP-clean** at tier `m` when that tier word has no adjacent repeats. -/
def IsCleanAt (m : ι) : Prop := IsClean (X.word m)

variable [∀ i, DecidableEq (τ i)]

instance (m : ι) : Decidable (X.IsCleanAt m) :=
  inferInstanceAs (Decidable (IsClean (X.word m)))

variable (M N : Set ι) [DecidablePred (· ∈ M)] [DecidablePred (· ∈ N)]

/-- Where the collapse moves a position: to its run on a tier of `M`, and nowhere on the others. -/
def collapseIdx (i : ι) (p : ℕ) : ℕ := if i ∈ M then List.runIdx (X.word i) p else p

variable {M N} {i j : ι} {p r s : ℕ}

@[simp] theorem collapseIdx_of_mem (h : i ∈ M) :
    X.collapseIdx M i p = List.runIdx (X.word i) p := ite_eq_left h

@[simp] theorem collapseIdx_of_notMem (h : i ∉ M) : X.collapseIdx M i p = p := ite_eq_right h

variable (M) in
theorem collapseIdx_monotone (i : ι) : Monotone (X.collapseIdx M i) := by
  unfold collapseIdx
  split_ifs
  exacts [List.runIdx_monotone _, monotone_id]

variable {X} in
theorem collapseIdx_eq_self (h : ∀ m ∈ M, X.IsCleanAt m) (hp : p < (X.word i).length) :
    X.collapseIdx M i p = p := by
  by_cases hi : i ∈ M
  · rw [collapseIdx_of_mem X hi, List.IsChain.runIdx_eq (h i hi) hp]
  · exact collapseIdx_of_notMem X hi

variable (M) in
/-- The **OCP-merging collapse** of the tiers in `M` merges every run of identical nodes on each of
them, moving each position to its run. -/
def collapse : AR τ :=
  X.map (fun i ↦ if i ∈ M then (X.word i).destutter (· ≠ ·) else X.word i) (X.collapseIdx M)
    fun i p hp ↦ by
      by_cases h : i ∈ M
      · simpa [h] using List.runIdx_lt_length_destutter _ hp
      · simpa [h] using hp

@[simp] theorem word_collapse_of_mem (h : i ∈ M) :
    (X.collapse M).word i = (X.word i).destutter (· ≠ ·) := ite_eq_left h

@[simp] theorem word_collapse_of_notMem (h : i ∉ M) : (X.collapse M).word i = X.word i :=
  ite_eq_right h

variable {X}

theorem link_collapse : (X.collapse M).Link i j r s ↔
    ∃ p q, X.Link i j p q ∧ X.collapseIdx M i p = r ∧ X.collapseIdx M j q = s :=
  link_map

/-- The collapse is OCP-clean at the collapsed tiers. -/
theorem isCleanAt_collapse (h : i ∈ M) : (X.collapse M).IsCleanAt i := by
  simpa [IsCleanAt, h] using List.isChain_destutter (· ≠ ·) (X.word i)

/-- The collapse preserves the NCC, since it moves the positions monotonically. -/
theorem NoCrossing.collapse (h : X.NoCrossing) : (X.collapse M).NoCrossing :=
  NoCrossing.map _ _ _ (fun i ↦ (X.collapseIdx_monotone M i).monotoneOn _) h

/-- Collapsing tiers that are clean changes nothing. -/
theorem collapse_eq (h : ∀ m ∈ M, X.IsCleanAt m) : X.collapse M = X := by
  refine ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · by_cases hi : i ∈ M
    · exact (word_collapse_of_mem X hi).trans (List.destutter_of_isChain _ _ (h i hi))
    · exact word_collapse_of_notMem X hi
  · rw [link_collapse]
    constructor
    · rintro ⟨p, q, hl, rfl, rfl⟩
      rwa [collapseIdx_eq_self h hl.lt_left, collapseIdx_eq_self h hl.lt_right]
    · intro hl
      exact ⟨r, s, hl, collapseIdx_eq_self h hl.lt_left, collapseIdx_eq_self h hl.lt_right⟩

private theorem collapseIdx_collapse (h : p < (X.word i).length) :
    (X.collapse M).collapseIdx N i (X.collapseIdx M i p) = X.collapseIdx (M ∪ N) i p := by
  by_cases hM : i ∈ M <;> by_cases hN : i ∈ N <;>
    simp [collapseIdx, hM, hN, List.runIdx_destutter_runIdx h]

/-- Collapsing two sets of tiers in turn collapses their union. -/
theorem collapse_collapse : (X.collapse M).collapse N = X.collapse (M ∪ N) := by
  refine ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · by_cases hM : i ∈ M <;> by_cases hN : i ∈ N <;> simp [hM, hN, List.destutter_idem]
  · simp only [link_collapse]
    constructor
    · rintro ⟨_, _, ⟨p, q, hl, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨p, q, hl, (collapseIdx_collapse hl.lt_left).symm,
        (collapseIdx_collapse hl.lt_right).symm⟩
    · rintro ⟨p, q, hl, rfl, rfl⟩
      exact ⟨_, _, ⟨p, q, hl, rfl, rfl⟩, collapseIdx_collapse hl.lt_left,
        collapseIdx_collapse hl.lt_right⟩

end Collapse

/-! ### Collapsing the upper tier of a representation on two tiers -/

open Tier in
theorem link_collapse_upper_lower {τ : Tier → Type*} [∀ i, DecidableEq (τ i)] {X : AR τ}
    {r s : ℕ} :
    (X.collapse {upper}).Link upper lower r s ↔
      ∃ p, X.Link upper lower p s ∧ List.runIdx (X.word upper) p = r := by
  rw [link_collapse]
  simp only [Set.mem_singleton_iff, collapseIdx_of_mem, collapseIdx_of_notMem, reduceCtorEq,
    not_false_eq_true]
  exact ⟨fun ⟨p, q, hl, hr, hs⟩ ↦ ⟨p, hs ▸ hl, hr⟩, fun ⟨p, hl, hr⟩ ↦ ⟨p, s, hl, hr, rfl⟩⟩

end AR

end Autosegmental
