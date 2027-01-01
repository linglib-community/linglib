/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Vector
public import Mathlib.SetTheory.Cardinal.Finite
public import Linglib.Core.Combinatorics.Enumerative.Delannoy
public import Linglib.Phonology.Autosegmental.PaddleWheel

/-!
# Counting representations on two tiers

A representation on two tiers consists of two words and a set of pairs of positions, and it obeys
the No-Crossing Constraint when that set is a chain in the grid of positions. So the number of
well-formed representations with given lengths is the number of pairs of words times the number of
chains in the grid, and the Delannoy numbers count the sets of lines that leave no node floating.

## Main definitions

* `AR.noCrossingEquiv`: a well-formed representation as two words and a chain of a grid.

## Main results

* `AR.card_noCrossing`: the number of well-formed representations of given lengths.
* `AR.card_noCrossing_noFloating`: the number of those without floating nodes.

## References

* [kornai-1995]
-/

@[expose] public section

namespace Autosegmental.AR

open Tier Finset

universe u
variable {α β : Type u} {n k : ℕ} {X : AR (TwoTier α β)}

theorem noCrossing_iff_lines_mem_gridChains (hn : (X.word upper).length = n)
    (hk : (X.word lower).length = k) : X.NoCrossing ↔ X.lines upper lower ∈ gridChains n k := by
  rw [noCrossing_iff_two_tier, mem_gridChains, iff_and_self]
  subst hn hk
  exact fun _ x hx ↦ ⟨Link.lt_left (mem_lines.1 hx), Link.lt_right (mem_lines.1 hx)⟩

theorem noCrossing_noFloating_iff_lines_mem_fullGridChains (hn : (X.word upper).length = n)
    (hk : (X.word lower).length = k) : X.NoCrossing ∧ X.NoFloating upper ∧ X.NoFloating lower ↔
      X.lines upper lower ∈ fullGridChains n k := by
  rw [mem_fullGridChains, ← noCrossing_iff_lines_mem_gridChains hn hk,
    and_comm (a := X.NoFloating upper)]
  subst hn hk
  refine and_congr_right' (and_congr ⟨fun h p hp ↦ h upper nofun p hp, fun h i hi p hp ↦ ?_⟩
    ⟨fun h q hq ↦ (h lower nofun q hq).imp fun _ h ↦ h.symm, fun h i hi p hp ↦ ?_⟩)
  · cases i
    exacts [h p hp, absurd rfl hi]
  · cases i
    exacts [absurd rfl hi, (h p hp).imp fun _ h ↦ Link.symm h]

private theorem lines_ofLines_of_mem {u : List α} {v : List β} {L : Finset (ℕ × ℕ)}
    (h : L ∈ gridChains u.length v.length) : (ofLines u v L).lines upper lower = L := by
  rw [lines_ofLines, filter_eq_self]
  exact (mem_gridChains.1 h).1

variable (α β n k) in
/-- A representation on two tiers that obeys the No-Crossing Constraint consists of two words and a
chain in the grid of their positions. -/
def noCrossingEquiv : {X : AR (TwoTier α β) // X.NoCrossing ∧ (X.word upper).length = n ∧
    (X.word lower).length = k} ≃ List.Vector α n × List.Vector β k × gridChains n k where
  toFun X := (⟨X.1.word upper, X.2.2.1⟩, ⟨X.1.word lower, X.2.2.2⟩, ⟨X.1.lines upper lower,
    (noCrossing_iff_lines_mem_gridChains X.2.2.1 X.2.2.2).1 X.2.1⟩)
  invFun x := ⟨ofLines x.1.1 x.2.1.1 x.2.2.1, by
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩, L, hL⟩ := x
    refine ⟨(noCrossing_iff_lines_mem_gridChains rfl rfl).2 ?_, rfl, rfl⟩
    rw [lines_ofLines_of_mem hL]
    exact hL⟩
  left_inv X := Subtype.ext (ofLines_eta X.1)
  right_inv := by
    rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩, L, hL⟩
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (lines_ofLines_of_mem hL)))

instance [Finite α] [Finite β] : Finite {X : AR (TwoTier α β) // X.NoCrossing ∧
    (X.word upper).length = n ∧ (X.word lower).length = k} :=
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  .of_equiv _ (noCrossingEquiv α β n k).symm

variable [Fintype α] [Fintype β]

variable (α β n k) in
/-- The number of representations on two tiers of lengths `n` and `k` that obey the No-Crossing
Constraint. -/
theorem card_noCrossing : Nat.card {X : AR (TwoTier α β) // X.NoCrossing ∧
    (X.word upper).length = n ∧ (X.word lower).length = k} =
      Fintype.card α ^ n * (Fintype.card β ^ k * #(gridChains n k)) := by
  rw [Nat.card_congr (noCrossingEquiv α β n k)]
  simp

variable (α β n k) in
/-- The number of those that have no floating node on either tier. -/
theorem card_noCrossing_noFloating : Nat.card {X : AR (TwoTier α β) //
    (X.NoCrossing ∧ X.NoFloating upper ∧ X.NoFloating lower) ∧
      (X.word upper).length = n ∧ (X.word lower).length = k} =
        Fintype.card α ^ n * (Fintype.card β ^ k * #(fullGridChains n k)) := by
  have e : {X : AR (TwoTier α β) // (X.NoCrossing ∧ X.NoFloating upper ∧ X.NoFloating lower) ∧
      (X.word upper).length = n ∧ (X.word lower).length = k} ≃
      List.Vector α n × List.Vector β k × fullGridChains n k :=
    { toFun X := (⟨X.1.word upper, X.2.2.1⟩, ⟨X.1.word lower, X.2.2.2⟩, ⟨X.1.lines upper lower,
        (noCrossing_noFloating_iff_lines_mem_fullGridChains X.2.2.1 X.2.2.2).1 X.2.1⟩)
      invFun x := ⟨ofLines x.1.1 x.2.1.1 x.2.2.1, by
        obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩, L, hL⟩ := x
        refine ⟨(noCrossing_noFloating_iff_lines_mem_fullGridChains rfl rfl).2 ?_, rfl, rfl⟩
        rw [lines_ofLines_of_mem (mem_fullGridChains.1 hL).1]
        exact hL⟩
      left_inv X := Subtype.ext (ofLines_eta X.1)
      right_inv := by
        rintro ⟨⟨u, rfl⟩, ⟨v, rfl⟩, L, hL⟩
        exact Prod.ext rfl (Prod.ext rfl (Subtype.ext
          (lines_ofLines_of_mem (mem_fullGridChains.1 hL).1))) }
  rw [Nat.card_congr e]
  simp

end Autosegmental.AR
