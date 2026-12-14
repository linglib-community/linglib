/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.HarmonicGrammar.Harmony
public import Linglib.Phonology.OptimalityTheory.Typology
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Exponential weighting

A ranking of `n` constraints, read as a Harmonic Grammar, gives the constraint of rank `p` the
weight `B ^ (n - 1 - p)`: its exponential weighting in base `B`. When every candidate violates
each constraint fewer than `B` times, the harmony of a candidate under this weighting is minus its
violation profile read as a numeral in base `B`, the most dominant constraint the most significant
digit. The candidates of greatest harmony are then the optimal candidates under the ranking, and
the HG language of the weighting is the OT language of the ranking: Optimality Theory with
boundedly many violations is the Harmonic Grammar of exponential weights.

The bound cannot be dropped. For every weighting of a ranking of two or more constraints, some
tableau of two candidates, one violating the higher constraint once and the other the lower
constraint often enough, has different optimal candidates under the ranking and under the
weighting.

## Main definitions

* `Ranking.Enumeration.expWeighting σ B`: the constraint of rank `p` weighs `B ^ (n - 1 - p)`.

## Main results

* `Ranking.Enumeration.argmax_harmony_expWeighting`: under the exponential weighting in a base
  above every mark, the candidates of greatest harmony are the optimal candidates.
* `ConstraintSystem.hgLanguage_expWeighting`: the HG language of the exponential weighting is the
  OT language of the ranking.
* `Ranking.Enumeration.exists_argmax_harmony_ne_optimal`: no weighting of two or more ranked
  constraints selects the optimal candidates of every tableau.

## References

* [prince-smolensky-1993]
* [smolensky-legendre-2006]
-/

@[expose] public section

open Finset HarmonicGrammar

namespace OptimalityTheory

namespace Ranking.Enumeration

variable {C ι : Type*} [Fintype ι] {n : ℕ}

/-- The **exponential weighting** of a ranking in base `B` gives the constraint of rank `p` the
weight `B ^ (n - 1 - p)` ([prince-smolensky-1993]). -/
noncomputable def expWeighting (σ : Ranking.Enumeration ι n) (B : ℕ) : ι → ℝ :=
  fun i ↦ (B : ℝ) ^ ((σ.symm i).rev : ℕ)

theorem harmony_expWeighting (σ : Ranking.Enumeration ι n) (B : ℕ) (T : Tableau C ι) (c : C) :
    harmony (fun c i ↦ (T c i : ℝ)) (σ.expWeighting B) c =
      -((∑ p, σ.profile T c p * B ^ (p.rev : ℕ) : ℕ) : ℝ) := by
  simp only [harmony, dotProduct, expWeighting, profile_apply]
  rw [← σ.sum_comp]
  push_cast
  simp [mul_comm]

/-- Under the exponential weighting in a base above every mark, the candidates of greatest harmony
are the optimal candidates ([prince-smolensky-1993], [smolensky-legendre-2006]). -/
theorem argmax_harmony_expWeighting (σ : Ranking.Enumeration ι n) {T : Tableau C ι}
    {s : Finset C} {B : ℕ} (hB : ∀ c ∈ s, ∀ i, T c i < B) :
    s.argmax (harmony (fun c i ↦ (T c i : ℝ)) (σ.expWeighting B)) = σ.optimal T s := by
  refine (argmin_eq_argmax_of_le_iff fun a ha b hb ↦ ?_).symm
  rw [harmony_expWeighting, harmony_expWeighting, neg_le_neg_iff, Nat.cast_le]
  exact Pi.toLex_le_toLex_iff_sum_mul_pow_rev_le (fun _ ↦ hB a ha _) (fun _ ↦ hB b hb _)

/-- No weighting of a ranking of two or more constraints selects the optimal candidates of every
tableau ([prince-smolensky-1993]). -/
theorem exists_argmax_harmony_ne_optimal [DecidableEq ι] (σ : Ranking.Enumeration ι (n + 2))
    (w : ι → ℝ) :
    ∃ T : Tableau Bool ι, univ.argmax (harmony (fun c i ↦ (T c i : ℝ)) w) ≠ σ.optimal T univ := by
  have hdom : σ.Dominates (σ 0) (σ 1) := by simp [Dominates]
  rcases le_or_gt (w (σ 1)) 0 with hw | hw
  · -- `true` violates nothing; `false` violates the lower constraint once
    let T : Tableau Bool ι := fun c k ↦ if c = false ∧ k = σ 1 then 1 else 0
    refine ⟨T, fun h ↦ ?_⟩
    have hF : false ∉ σ.optimal T univ :=
      notMem_optimal_of_lt (c := true) (mem_univ _) <| Pi.lt_def.2
        ⟨fun k ↦ by simp [T], σ 1, by simp [T]⟩
    refine hF (h ▸ mem_argmax.2 ⟨mem_univ _, fun b _ ↦ ?_⟩)
    cases b <;> simp [T, harmony, dotProduct, hw]
  · -- `true` violates the higher constraint once; `false` the lower one `m` times
    obtain ⟨m, hm⟩ := exists_nat_gt (w (σ 0) / w (σ 1))
    rw [div_lt_iff₀ hw] at hm
    let T : Tableau Bool ι := fun c k ↦
      if c then (if k = σ 0 then 1 else 0) else (if k = σ 1 then m else 0)
    refine ⟨T, fun h ↦ ?_⟩
    have hT : true ∉ σ.optimal T univ := fun ht ↦
      ((mem_optimal_iff.1 ht).2 false (mem_univ _)).not_gt <|
        profile_lt_iff_exists_dominates.2 ⟨σ 0, by simp [T], fun k hk ↦ by
          obtain rfl : k = σ 1 := by by_contra hk1; simp [T, hk1] at hk
          exact hdom⟩
    refine hT (h ▸ mem_argmax.2 ⟨mem_univ _, fun b _ ↦ ?_⟩)
    cases b <;> simp [T, harmony, dotProduct]
    linarith

end Ranking.Enumeration

namespace ConstraintSystem

variable {I O ι : Type*} [Fintype ι] {n : ℕ}

/-- The HG language of the exponential weighting of a ranking, in a base above every mark of an
input's candidates, is the OT language of the ranking at that input. -/
theorem hgLanguage_expWeighting (S : ConstraintSystem I O ι) (r : Ranking.Enumeration ι n)
    {i : I} {B : ℕ} (hB : ∀ o ∈ S.gen i, ∀ k, S.marks i o k < B) :
    S.hgLanguage (r.expWeighting B) i = S.language r i :=
  r.argmax_harmony_expWeighting hB

end ConstraintSystem

end OptimalityTheory
