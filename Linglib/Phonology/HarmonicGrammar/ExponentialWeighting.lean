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

Nor does every weighting come from a ranking. Under a weighting, two constraints can gang up on a
third of greater weight: Japanese loanwords keep a voiced geminate, and keep a pair of voiced
obstruents, but devoice a voiced geminate in a word with another voiced obstruent. A ranking that
lets faithfulness beat each markedness constraint alone also lets it beat both together. So even
in a system whose marks are at most one, where the language of every ranking is the language of
its exponential weighting in base two, some positive weighting gives a language that no ranking
gives.

## Main definitions

* `Ranking.Enumeration.expWeighting σ B`: the constraint of rank `p` weighs `B ^ (n - 1 - p)`.

## Main results

* `Ranking.Enumeration.argmax_harmony_expWeighting`: under the exponential weighting in a base
  above every mark, the candidates of greatest harmony are the optimal candidates.
* `ConstraintSystem.hgLanguage_expWeighting`: the HG language of the exponential weighting is the
  OT language of the ranking.
* `Ranking.Enumeration.exists_argmax_harmony_ne_optimal`: no weighting of two or more ranked
  constraints selects the optimal candidates of every tableau.
* `ConstraintSystem.exists_hgLanguage_ne_language`: a gang effect gives an HG language that is the
  OT language of no ranking.

## References

* [prince-smolensky-1993]
* [smolensky-legendre-2006]
* [pater-2009]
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

/-- Two constraints can gang up on a third of greater weight: some system whose marks are at most
one has, under a positive weighting, an HG language that is the OT language of no ranking
([pater-2009]). -/
theorem exists_hgLanguage_ne_language [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ (S : ConstraintSystem (Fin 3) Bool ι) (w : ι → ℝ), (∀ k, 0 < w k) ∧
      (∀ i o k, S.marks i o k ≤ 1) ∧
      ∀ {m} (r : Ranking.Enumeration ι m), S.hgLanguage w ≠ S.language r := by
  -- `a` is faithfulness, violated by `false`; the faithful `true` violates both `b` and `c` at
  -- input `0`, only `b` at input `1` and only `c` at input `2`
  let S : ConstraintSystem (Fin 3) Bool ι :=
    ⟨fun _ ↦ {true, false}, fun i o k ↦ if o then
      (if i ≠ 2 ∧ k = b then 1 else 0) + (if i ≠ 1 ∧ k = c then 1 else 0)
      else if k = a then 1 else 0⟩
  let w : ι → ℝ := fun k ↦ if k = a then 3 / 2 else 1
  refine ⟨S, w, fun k ↦ ?_, fun i o k ↦ ?_, fun r h ↦ ?_⟩
  · simp only [w]; split_ifs <;> norm_num
  · cases o <;> simp only [S] <;> split_ifs <;> simp_all
  have h0 : true ∉ S.language r 0 := by
    rw [← h]
    simp only [hgLanguage, mem_argmax, harmony, dotProduct, S, Nat.cast_add, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, mul_add, mul_ite, mul_one, mul_zero]
    simp [w, sum_add_distrib, hab.symm, hac.symm]
    norm_num
  have h1 : false ∉ S.language r 1 := by
    rw [← h]; simp [hgLanguage, mem_argmax, S, w, harmony, dotProduct, hab.symm]; norm_num
  have h2 : false ∉ S.language r 2 := by
    rw [← h]; simp [hgLanguage, mem_argmax, S, w, harmony, dotProduct, hac.symm]; norm_num
  -- each loser is beaten by a constraint that dominates every constraint preferring it
  have p0 := (Ranking.Enumeration.mem_optimal_iff_pair (σ := r) (T := S.marks 0) rfl).not.1 h0
  have p1 := (Ranking.Enumeration.mem_optimal_iff_pair (σ := r) (T := S.marks 1)
    (pair_comm _ _)).not.1 h1
  have p2 := (Ranking.Enumeration.mem_optimal_iff_pair (σ := r) (T := S.marks 2)
    (pair_comm _ _)).not.1 h2
  rw [not_not, Ranking.Enumeration.profile_lt_iff_exists_dominates] at p0 p1 p2
  obtain ⟨k0, hk0, hd0⟩ := p0
  obtain ⟨k1, hk1, hd1⟩ := p1
  obtain ⟨k2, hk2, hd2⟩ := p2
  have e1 : k1 = a := by by_contra hk; simp [S, hk] at hk1
  have e2 : k2 = a := by by_contra hk; simp [S, hk] at hk2
  have hab' := e1 ▸ hd1 b (by simp [S, hab.symm])
  have hac' := e2 ▸ hd2 c (by simp [S, hac.symm])
  have hka := hd0 a (by simp [S, hab, hac])
  obtain rfl | rfl : k0 = b ∨ k0 = c := by
    by_contra hk
    simp [S, (not_or.1 hk).1, (not_or.1 hk).2] at hk0
  · exact lt_asymm hab' hka
  · exact lt_asymm hac' hka

end ConstraintSystem

end OptimalityTheory
