/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.HarmonicGrammar.Harmony
public import Linglib.Phonology.OptimalityTheory.Typology
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Module.Equiv

/-!
# Rankings as weightings

A weighting `w` of the constraints, with weights in an ordered additive monoid, penalizes a
candidate by the sum of its violations weighted by `w`. Read along a ranking `σ` of `n`
constraints, the penalty is a linear map on violation profiles, and the penalty of a candidate is
the penalty of its profile. The relations between Optimality Theory and Harmonic Grammar are
properties of this linear map.

A ranking is itself a weighting, with weights in the lexicographically ordered monoid of profiles:
the constraint of rank `p` weighs the profile with a single violation at `p`. The penalty of a
profile is then the profile itself, so the candidates of least penalty are the optimal candidates
and the language of the ranking is a weighted language. No multiple of the weight of a constraint
reaches the weight of a constraint ranked above it: each weight is infinitely greater than the
weights below it.

When every candidate violates each constraint fewer than `B` times, the exponential weighting in
base `B`, which gives the constraint of rank `p` the weight `B ^ (n - 1 - p)`, has the same
language. Its penalty reads a profile as a numeral in base `B`, the most dominant constraint the
most significant digit, and is strictly monotone on profiles below `B`. The bound cannot be
dropped: a weighting in an Archimedean monoid, such as the reals, whose penalty were strictly
monotone would make the lexicographic monoid Archimedean, so for two or more constraints some
tableau of two candidates has different optimal candidates under the ranking and under the
weighting.

Nor does every weighting come from a ranking. Under a weighting, two constraints can gang up on a
third of greater weight: Japanese loanwords keep a voiced geminate, and keep a pair of voiced
obstruents, but devoice a voiced geminate in a word with another voiced obstruent. A ranking that
lets faithfulness beat each markedness constraint alone also lets it beat both together. So even
in a system whose marks are at most one, where the language of every ranking is the language of
its exponential weighting in base two, some positive weighting gives a language that no ranking
gives.

## Main definitions

* `Ranking.Enumeration.penalty σ w`: the penalty of a violation profile under `w`, a linear map.
* `Ranking.Enumeration.lexWeighting σ`: the ranking as a weighting in the monoid of profiles.
* `Ranking.Enumeration.expWeighting σ B`: the constraint of rank `p` weighs `B ^ (n - 1 - p)`.

## Main results

* `Ranking.Enumeration.penalty_profile`: the penalty of a candidate is the penalty of its
  profile.
* `ConstraintSystem.weightedLanguage_lexWeighting`: the language of a ranking is the weighted
  language of its lexicographic weighting.
* `ConstraintSystem.weightedLanguage_expWeighting`: in a base above every mark, the weighted
  language of the exponential weighting is the language of the ranking.
* `Ranking.Enumeration.exists_argmin_ne_optimal`: no weighting in an Archimedean monoid selects the
  optimal candidates of every tableau under a ranking of two or more constraints.
* `ConstraintSystem.exists_weightedLanguage_ne_language`: a gang effect gives a weighted language
  that is the language of no ranking.

## References

* [prince-smolensky-1993]
* [smolensky-legendre-2006]
* [pater-2009]
-/

@[expose] public section

open Finset

namespace OptimalityTheory

variable {C ι M : Type*} {n : ℕ}

namespace Ranking.Enumeration

section Weighting

variable [AddCommMonoid M]

/-- The **penalty** of a violation profile `v` under a weighting `w`, read along a ranking `σ`, is
the total weight `∑ p, v p • w (σ p)` of its violations ([prince-smolensky-1993]). -/
def penalty (σ : Ranking.Enumeration ι n) (w : ι → M) : Lex (Fin n → ℕ) →ₗ[ℕ] M :=
  Fintype.linearCombination ℕ (w ∘ σ) ∘ₗ (ofLexLinearEquiv ℕ (Fin n → ℕ)).toLinearMap

theorem penalty_apply (σ : Ranking.Enumeration ι n) (w : ι → M) (v : Lex (Fin n → ℕ)) :
    σ.penalty w v = ∑ p, ofLex v p • w (σ p) :=
  rfl

/-- The penalty of a candidate is the penalty of its violation profile. -/
theorem penalty_profile [Fintype ι] (σ : Ranking.Enumeration ι n) (w : ι → M) (T : Tableau C ι)
    (c : C) : σ.penalty w (σ.profile T c) = Fintype.linearCombination ℕ w (T c) :=
  σ.sum_comp fun i ↦ T c i • w i

end Weighting

/-! ### The lexicographic weighting -/

/-- The **lexicographic weighting** of a ranking gives each constraint the profile with a single
violation at its rank. -/
def lexWeighting (σ : Ranking.Enumeration ι n) (i : ι) : Lex (Fin n → ℕ) :=
  toLex (Pi.single (σ.symm i) 1)

/-- The penalty of a profile under the lexicographic weighting is the profile itself. -/
theorem penalty_lexWeighting (σ : Ranking.Enumeration ι n) :
    σ.penalty σ.lexWeighting = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ofLex.injective (funext fun p ↦ ?_)
  change (∑ q, ofLex v q • (Pi.single (σ.symm (σ q)) 1 : Fin n → ℕ)) p = ofLex v p
  simp [Finset.sum_apply, Pi.single_apply]

section Fintype

variable [Fintype ι]

theorem linearCombination_lexWeighting (σ : Ranking.Enumeration ι n) (T : Tableau C ι) (c : C) :
    Fintype.linearCombination ℕ σ.lexWeighting (T c) = σ.profile T c := by
  rw [← penalty_profile, penalty_lexWeighting, LinearMap.id_apply]

/-- Under the lexicographic weighting, the candidates of least penalty are the optimal
candidates. -/
theorem argmin_lexWeighting (σ : Ranking.Enumeration ι n) (T : Tableau C ι) (s : Finset C) :
    s.argmin (fun c ↦ Fintype.linearCombination ℕ σ.lexWeighting (T c)) = σ.optimal T s := by
  simp only [linearCombination_lexWeighting]
  rfl

end Fintype

/-! ### The exponential weighting -/

/-- The **exponential weighting** of a ranking in base `B` gives the constraint of rank `p` the
weight `B ^ (n - 1 - p)` ([prince-smolensky-1993]). -/
def expWeighting (σ : Ranking.Enumeration ι n) (B : ℕ) (i : ι) : ℕ :=
  B ^ ((σ.symm i).rev : ℕ)

theorem penalty_expWeighting_apply (σ : Ranking.Enumeration ι n) (B : ℕ)
    (v : Lex (Fin n → ℕ)) :
    σ.penalty (σ.expWeighting B) v = ∑ p, ofLex v p * B ^ (p.rev : ℕ) := by
  simp [penalty_apply, expWeighting]

section Fintype

variable [Fintype ι]

private theorem sum_mul_pow_rev_lt {B : ℕ} (v : Fin n → ℕ) (hv : ∀ p, v p < B) :
    ∑ p, v p * B ^ (p.rev : ℕ) < B ^ n := by
  have := (finFunctionFinEquiv (fun q : Fin n ↦ (⟨v q.rev, hv _⟩ : Fin B))).isLt
  rw [finFunctionFinEquiv_apply, ← Equiv.sum_comp Fin.revPerm] at this
  simpa using this

/-- Read as numerals in base `B`, the first coordinate most significant, tuples of naturals below
`B` are ordered lexicographically. -/
private theorem strictMonoOn_sum_mul_pow_rev {B : ℕ} :
    StrictMonoOn (fun v : Lex (Fin n → ℕ) ↦ ∑ p, ofLex v p * B ^ (p.rev : ℕ))
      {v | ∀ p, ofLex v p < B} := by
  induction n with
  | zero => exact fun u _ v _ h ↦ absurd h (by rw [Subsingleton.elim u v]; exact lt_irrefl _)
  | succ n ih =>
    intro u hu v hv h
    simp only [Fin.sum_univ_succ, Fin.rev_zero, Fin.val_last, Fin.rev_succ, Fin.val_castSucc]
    rcases (Pi.toLex_lt_toLex_iff_succ (ofLex u) (ofLex v)).1 h with h0 | ⟨h0, ht⟩
    · calc _ < ofLex u 0 * B ^ n + B ^ n :=
            Nat.add_lt_add_left (sum_mul_pow_rev_lt (Fin.tail (ofLex u)) fun p ↦ hu p.succ) _
        _ = (ofLex u 0 + 1) * B ^ n := (Nat.succ_mul _ _).symm
        _ ≤ ofLex v 0 * B ^ n := Nat.mul_le_mul_right _ h0
        _ ≤ _ := Nat.le_add_right _ _
    · rw [h0]
      exact Nat.add_lt_add_left (ih (fun p ↦ hu p.succ) (fun p ↦ hv p.succ) ht) _

/-- Under the exponential weighting in a base above every mark, the candidates of least penalty
are the optimal candidates ([prince-smolensky-1993], [smolensky-legendre-2006]). -/
theorem argmin_expWeighting (σ : Ranking.Enumeration ι n) {T : Tableau C ι} {s : Finset C}
    {B : ℕ} (hB : ∀ c ∈ s, ∀ i, T c i < B) :
    s.argmin (fun c ↦ Fintype.linearCombination ℕ (σ.expWeighting B) (T c)) = σ.optimal T s := by
  have key {c d : C} (hc : c ∈ s) (hd : d ∈ s) :
      Fintype.linearCombination ℕ (σ.expWeighting B) (T c) ≤
        Fintype.linearCombination ℕ (σ.expWeighting B) (T d) ↔ σ.profile T c ≤ σ.profile T d := by
    rw [← penalty_profile σ _ T c, ← penalty_profile σ _ T d, penalty_expWeighting_apply,
      penalty_expWeighting_apply]
    exact strictMonoOn_sum_mul_pow_rev.le_iff_le (fun _ ↦ hB c hc _) (fun _ ↦ hB d hd _)
  ext c
  simp only [optimal, mem_argmin]
  exact and_congr_right fun hc ↦ forall₂_congr fun d hd ↦ key hc hd

/-! ### Weightings in an Archimedean monoid -/

/-- No weighting in an Archimedean monoid selects the optimal candidates of every tableau under a
ranking of two or more constraints ([prince-smolensky-1993]). -/
theorem exists_argmin_ne_optimal [AddCommMonoid M] [LinearOrder M] [Archimedean M]
    (σ : Ranking.Enumeration ι (n + 2)) (w : ι → M) :
    ∃ T : Tableau Bool ι,
      univ.argmin (fun c ↦ Fintype.linearCombination ℕ w (T c)) ≠ σ.optimal T univ := by
  -- no multiple of a violation of the second constraint reaches one of the first
  have hlex : ¬ Archimedean (Lex (Fin (n + 2) → ℕ)) := fun h ↦ by
    have hpos : (0 : Lex (Fin (n + 2) → ℕ)) < toLex (Pi.single 1 1) :=
      ⟨1, fun j hj ↦ by
        change (0 : ℕ) = (Pi.single 1 1 : Fin (n + 2) → ℕ) j
        simp [hj.ne], by
        change (0 : ℕ) < (Pi.single 1 1 : Fin (n + 2) → ℕ) 1
        simp⟩
    obtain ⟨m, hm⟩ := h.arch (toLex (Pi.single 0 1)) hpos
    refine hm.not_gt ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), ?_⟩
    change (m • (Pi.single 1 1 : Fin (n + 2) → ℕ)) 0 < (Pi.single 0 1 : Fin (n + 2) → ℕ) 0
    simp
  -- so the penalty is not strictly monotone
  have hmono : ¬ StrictMono (σ.penalty w) := fun h ↦
    hlex (.comap (σ.penalty w).toAddMonoidHom h)
  simp only [StrictMono, not_forall, not_lt] at hmono
  obtain ⟨u, v, huv, hvu⟩ := hmono
  -- `true` has the profile `u` and `false` the greater profile `v`, but no greater penalty
  let T : Tableau Bool ι := fun c i ↦ ofLex (if c then u else v) (σ.symm i)
  have hT (c : Bool) : σ.profile T c = if c then u else v :=
    ofLex.injective (funext fun p ↦ by simp [T])
  have hpen (c : Bool) :
      Fintype.linearCombination ℕ w (T c) = σ.penalty w (if c then u else v) := by
    rw [← penalty_profile σ w T c, hT]
  refine ⟨T, fun h ↦ ?_⟩
  have hF : false ∈ univ.argmin fun c ↦ Fintype.linearCombination ℕ w (T c) :=
    mem_argmin.2 ⟨mem_univ _, fun b _ ↦ by cases b <;> simp [hpen, hvu]⟩
  rw [h, mem_optimal_iff] at hF
  exact (hF.2 true (mem_univ _)).not_gt (by simpa [hT] using huv)

end Fintype

end Ranking.Enumeration

/-! ### Constraint systems -/

namespace ConstraintSystem

variable {I O : Type*} [Fintype ι]

/-- The language of a ranking is the weighted language of its lexicographic weighting. -/
theorem weightedLanguage_lexWeighting (S : ConstraintSystem I O ι) (r : Ranking.Enumeration ι n) :
    S.weightedLanguage r.lexWeighting = S.language r :=
  funext fun _ ↦ r.argmin_lexWeighting _ _

/-- The weighted language of the exponential weighting of a ranking, in a base above every mark of
an input's candidates, is the language of the ranking at that input. -/
theorem weightedLanguage_expWeighting (S : ConstraintSystem I O ι) (r : Ranking.Enumeration ι n)
    {i : I} {B : ℕ} (hB : ∀ o ∈ S.gen i, ∀ k, S.marks i o k < B) :
    S.weightedLanguage (r.expWeighting B) i = S.language r i :=
  r.argmin_expWeighting hB

/-- Two constraints can gang up on a third of greater weight: some system whose marks are at most
one has, under a positive weighting, a weighted language that is the language of no ranking
([pater-2009]). -/
theorem exists_weightedLanguage_ne_language [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∃ (S : ConstraintSystem (Fin 3) Bool ι) (w : ι → ℕ), (∀ k, 0 < w k) ∧
      (∀ i o k, S.marks i o k ≤ 1) ∧
      ∀ {m} (r : Ranking.Enumeration ι m), S.weightedLanguage w ≠ S.language r := by
  -- `a` is faithfulness, violated by `false`; the faithful `true` violates both `b` and `c` at
  -- input `0`, only `b` at input `1` and only `c` at input `2`; the weights double Pater's
  let S : ConstraintSystem (Fin 3) Bool ι :=
    ⟨fun _ ↦ {true, false}, fun i o k ↦ if o then
      (if i ≠ 2 ∧ k = b then 1 else 0) + (if i ≠ 1 ∧ k = c then 1 else 0)
      else if k = a then 1 else 0⟩
  let w : ι → ℕ := fun k ↦ if k = a then 3 else 2
  refine ⟨S, w, fun k ↦ ?_, fun i o k ↦ ?_, fun r h ↦ ?_⟩
  · simp only [w]; split_ifs <;> norm_num
  · cases o <;> simp only [S] <;> split_ifs <;> simp_all
  have h0 : true ∉ S.language r 0 := by
    rw [← h]
    simp [weightedLanguage, mem_argmin, S, Fintype.linearCombination_apply, add_mul,
      sum_add_distrib]
    simp [w, hab.symm, hac.symm]
  have h1 : false ∉ S.language r 1 := by
    rw [← h]
    simp [weightedLanguage, mem_argmin, S, Fintype.linearCombination_apply]
    simp [w, hab.symm]
  have h2 : false ∉ S.language r 2 := by
    rw [← h]
    simp [weightedLanguage, mem_argmin, S, Fintype.linearCombination_apply]
    simp [w, hac.symm]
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
