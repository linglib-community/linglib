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
public import Mathlib.Algebra.Order.Archimedean.Class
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

A weighting selects the optimal candidates of every tableau under a ranking iff its penalty is
strictly monotone on profiles; where it is not, a tableau of two candidates tells them apart. With
weights in a linearly ordered group, the penalty is strictly monotone iff the weights are positive
and each lies in a lower Archimedean class than the weights of the constraints ranked below it,
so that no multiple of a lower weight reaches it. A ranking is thus a weighting whose weights lie
in distinct Archimedean classes, ordered by rank. In an Archimedean monoid, such as the reals, the
penalty of two or more constraints is never strictly monotone.

Bounded marks escape this. When every candidate violates each constraint fewer than `B` times,
the exponential weighting in base `B`, which gives the constraint of rank `p` the weight
`B ^ (n - 1 - p)`, has the same language as the ranking. Its penalty reads a profile as a numeral
in base `B`, the most dominant constraint the most significant digit, and is strictly monotone on
profiles below `B`.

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
* `Ranking.Enumeration.strictMono_penalty_iff`: in a linearly ordered group, the penalty of a
  ranking is strictly monotone iff the weights are positive, in Archimedean classes increasing down
  the ranking.
* `Ranking.Enumeration.forall_argmin_eq_optimal_iff`: a weighting in a linearly ordered group
  selects the optimal candidates of every tableau under a ranking iff its weights are so ordered.
* `ConstraintSystem.weightedLanguage_lexWeighting`: the language of a ranking is the weighted
  language of its lexicographic weighting.
* `ConstraintSystem.weightedLanguage_expWeighting`: in a base above every mark, the weighted
  language of the exponential weighting is the language of the ranking.
* `Ranking.Enumeration.exists_argmin_ne_optimal`: no weighting in an Archimedean monoid selects the
  optimal candidates of every tableau under a ranking of two or more constraints.
* `ConstraintSystem.exists_weightedLanguage_ne_language`: a gang effect gives a weighted language
  that is the language of no ranking.

## Implementation notes

Archimedean classes are those of a linearly ordered group, so the characterization by classes
assumes one. The lexicographic weighting takes values in the monoid `Lex (Fin n → ℕ)`, which lies
in the group `Lex (Fin n → ℤ)`; the failure in an Archimedean monoid needs no group.

## TODO

Strictly ranked strata of weighted constraints have been proposed, to keep faithfulness and
markedness constraints from ganging up, as has a grammar in which strictly dominating grammatical
constraints combine with weighted pragmatic ones. A weighting in a linearly ordered group whose
weights fall into `k` Archimedean classes should select the same candidates on every tableau as a
weighting in `Lex (Fin k → ℝ)`: the constraints in `k` ranked strata, with real weights within each,
by the Hahn embedding of the group the weights generate. Rankings would be the case of strata of one
constraint, and real weightings the case of one stratum. This is not yet stated.

## References

* [prince-smolensky-1993]
* [smolensky-legendre-2006]
* [pater-2009]
* [bane-riggle-2010]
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

theorem penalty_single (σ : Ranking.Enumeration ι n) (w : ι → M) (p : Fin n) (k : ℕ) :
    σ.penalty w (toLex (Pi.single p k)) = k • w (σ p) :=
  Fintype.linearCombination_apply_single ℕ (w ∘ σ) p k

/-- The penalty of a candidate is the penalty of its violation profile. -/
theorem penalty_profile [Fintype ι] (σ : Ranking.Enumeration ι n) (w : ι → M) (T : Tableau C ι)
    (c : C) : σ.penalty w (σ.profile T c) = Fintype.linearCombination ℕ w (T c) :=
  σ.sum_comp fun i ↦ T c i • w i

end Weighting

/-! ### Strictly monotone penalties -/

section Fintype

variable [Fintype ι] [AddCommMonoid M]

/-- Where the penalty is strictly monotone on the profiles of the candidates, the candidates of
least penalty are the optimal candidates. -/
theorem argmin_eq_optimal_of_strictMonoOn [Preorder M] [DecidableLE M]
    (σ : Ranking.Enumeration ι n) {w : ι → M} {T : Tableau C ι} {s : Finset C}
    {t : Set (Lex (Fin n → ℕ))} (h : StrictMonoOn (σ.penalty w) t)
    (hs : ∀ c ∈ s, σ.profile T c ∈ t) :
    s.argmin (fun c ↦ Fintype.linearCombination ℕ w (T c)) = σ.optimal T s := by
  ext c
  simp only [optimal, mem_argmin, ← penalty_profile σ w T]
  exact and_congr_right fun hc ↦ forall₂_congr fun d hd ↦ h.le_iff_le (hs c hc) (hs d hd)

/-- Where the penalty is not strictly monotone, some tableau of two candidates has different
candidates of least penalty and optimal candidates. -/
theorem exists_argmin_ne_optimal_of_not_strictMono [LinearOrder M] (σ : Ranking.Enumeration ι n)
    {w : ι → M} (h : ¬ StrictMono (σ.penalty w)) :
    ∃ T : Tableau Bool ι,
      univ.argmin (fun c ↦ Fintype.linearCombination ℕ w (T c)) ≠ σ.optimal T univ := by
  simp only [StrictMono, not_forall, not_lt] at h
  obtain ⟨u, v, huv, hvu⟩ := h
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

/-! ### Weights in distinct Archimedean classes -/

section ArchimedeanClass

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private theorem strictMono_sum_nsmul {x : Fin n → G} (hpos : ∀ p, 0 < x p)
    (hx : StrictMono (ArchimedeanClass.mk ∘ x)) :
    StrictMono fun v : Lex (Fin n → ℕ) ↦ ∑ p, ofLex v p • x p := by
  induction n with
  | zero => exact fun u v h ↦ absurd h (by rw [Subsingleton.elim u v]; exact lt_irrefl _)
  | succ n ih =>
    intro u v h
    simp only [Fin.sum_univ_succ]
    rcases (Pi.toLex_lt_toLex_iff_succ (ofLex u) (ofLex v)).1 h with h0 | ⟨h0, ht⟩
    · -- the violations of the constraints below the first lie in its ball, below its weight
      have hc : ArchimedeanClass.mk (x 0) ≠ ⊤ := by
        rw [Ne, ArchimedeanClass.mk_eq_top_iff]
        exact (hpos 0).ne'
      have hA : ∑ p : Fin n, ofLex u p.succ • x p.succ ∈
          ArchimedeanClass.ballAddSubgroup (ArchimedeanClass.mk (x 0)) :=
        sum_mem fun p _ ↦ nsmul_mem
          ((ArchimedeanClass.mem_ballAddSubgroup_iff hc).2 (hx (Fin.succ_pos p))) _
      rw [ArchimedeanClass.mem_ballAddSubgroup_iff hc, ArchimedeanClass.mk_lt_mk] at hA
      have hlt := hA 1
      rw [one_nsmul, abs_of_pos (hpos 0)] at hlt
      calc _ < ofLex u 0 • x 0 + x 0 := (add_lt_add_iff_left _).2 ((le_abs_self _).trans_lt hlt)
        _ = (ofLex u 0 + 1) • x 0 := (succ_nsmul _ _).symm
        _ ≤ ofLex v 0 • x 0 := nsmul_le_nsmul_left (hpos 0).le h0
        _ ≤ _ := le_add_of_nonneg_right (sum_nonneg fun p _ ↦ nsmul_nonneg (hpos _).le _)
    · rw [h0]
      exact (add_lt_add_iff_left _).2
        (ih (x := fun p ↦ x p.succ) (fun p ↦ hpos p.succ) (hx.comp Fin.strictMono_succ) ht)

/-- Infinite weights realize strict domination ([smolensky-legendre-2006]), and only they do: with
weights in a linearly ordered group, the penalty of a ranking is strictly monotone iff the weights
are positive and each is infinitely greater than the weights of the constraints ranked below it,
lying in a lower Archimedean class. -/
theorem strictMono_penalty_iff (σ : Ranking.Enumeration ι n) (w : ι → G) :
    StrictMono (σ.penalty w) ↔ (∀ i, 0 < w i) ∧ StrictMono (ArchimedeanClass.mk ∘ w ∘ σ) := by
  refine ⟨fun h ↦ ?_, fun ⟨hpos, hx⟩ ↦ strictMono_sum_nsmul (fun p ↦ hpos _) hx⟩
  -- a single violation has a positive penalty
  have hpos (i : ι) : 0 < w i := by
    have h0 : (0 : Lex (Fin n → ℕ)) < toLex (Pi.single (σ.symm i) 1) :=
      ⟨σ.symm i, fun j hj ↦ by
        change (0 : ℕ) = (Pi.single (σ.symm i) 1 : Fin n → ℕ) j
        simp [hj.ne], by
        change (0 : ℕ) < (Pi.single (σ.symm i) 1 : Fin n → ℕ) (σ.symm i)
        simp⟩
    simpa [penalty_single] using h h0
  refine ⟨hpos, fun p q hpq ↦ ?_⟩
  -- any number of violations of a constraint is below one violation of a constraint above it
  have hlt (k : ℕ) : toLex (Pi.single q k : Fin n → ℕ) < toLex (Pi.single p 1) :=
    ⟨p, fun j hj ↦ by
      change (Pi.single q k : Fin n → ℕ) j = (Pi.single p 1 : Fin n → ℕ) j
      simp [hj.ne, (hj.trans hpq).ne], by
      change (Pi.single q k : Fin n → ℕ) p < (Pi.single p 1 : Fin n → ℕ) p
      simp [hpq.ne]⟩
  change ArchimedeanClass.mk (w (σ p)) < ArchimedeanClass.mk (w (σ q))
  rw [ArchimedeanClass.mk_lt_mk]
  intro k
  simpa [penalty_single, abs_of_pos (hpos (σ p)), abs_of_pos (hpos (σ q))] using h (hlt k)

/-- A weighting in a linearly ordered group selects the optimal candidates of every tableau under
a ranking iff its weights are positive and each is infinitely greater than the weights of the
constraints ranked below it. -/
theorem forall_argmin_eq_optimal_iff [Fintype ι] (σ : Ranking.Enumeration ι n) (w : ι → G) :
    (∀ T : Tableau Bool ι,
        univ.argmin (fun c ↦ Fintype.linearCombination ℕ w (T c)) = σ.optimal T univ) ↔
      (∀ i, 0 < w i) ∧ StrictMono (ArchimedeanClass.mk ∘ w ∘ σ) := by
  rw [← strictMono_penalty_iff]
  refine ⟨fun h ↦ ?_, fun h T ↦ σ.argmin_eq_optimal_of_strictMonoOn (h.strictMonoOn _)
    fun _ _ ↦ Set.mem_univ _⟩
  by_contra h'
  obtain ⟨T, hT⟩ := σ.exists_argmin_ne_optimal_of_not_strictMono h'
  exact hT (h T)

end ArchimedeanClass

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

/-- Under the lexicographic weighting, the candidates of least penalty are the optimal
candidates. -/
theorem argmin_lexWeighting [Fintype ι] (σ : Ranking.Enumeration ι n) (T : Tableau C ι)
    (s : Finset C) :
    s.argmin (fun c ↦ Fintype.linearCombination ℕ σ.lexWeighting (T c)) = σ.optimal T s := by
  refine σ.argmin_eq_optimal_of_strictMonoOn (t := Set.univ) ?_ fun _ _ ↦ Set.mem_univ _
  rw [penalty_lexWeighting]
  exact fun _ _ _ _ h ↦ h

/-! ### The exponential weighting -/

/-- The **exponential weighting** of a ranking in base `B` gives the constraint of rank `p` the
weight `B ^ (n - 1 - p)` ([prince-smolensky-1993]). -/
def expWeighting (σ : Ranking.Enumeration ι n) (B : ℕ) (i : ι) : ℕ :=
  B ^ ((σ.symm i).rev : ℕ)

theorem penalty_expWeighting_apply (σ : Ranking.Enumeration ι n) (B : ℕ)
    (v : Lex (Fin n → ℕ)) :
    σ.penalty (σ.expWeighting B) v = ∑ p, ofLex v p * B ^ (p.rev : ℕ) := by
  simp [penalty_apply, expWeighting]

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
theorem argmin_expWeighting [Fintype ι] (σ : Ranking.Enumeration ι n) {T : Tableau C ι}
    {s : Finset C} {B : ℕ} (hB : ∀ c ∈ s, ∀ i, T c i < B) :
    s.argmin (fun c ↦ Fintype.linearCombination ℕ (σ.expWeighting B) (T c)) = σ.optimal T s := by
  refine σ.argmin_eq_optimal_of_strictMonoOn (t := {v | ∀ p, ofLex v p < B}) ?_
    fun c hc p ↦ hB c hc _
  rw [show ⇑(σ.penalty (σ.expWeighting B)) = _ from funext (penalty_expWeighting_apply σ B)]
  exact strictMonoOn_sum_mul_pow_rev

/-! ### Weightings in an Archimedean monoid -/

/-- No weighting in an Archimedean monoid selects the optimal candidates of every tableau under a
ranking of two or more constraints ([prince-smolensky-1993], [smolensky-legendre-2006]). -/
theorem exists_argmin_ne_optimal [Fintype ι] [AddCommMonoid M] [LinearOrder M] [Archimedean M]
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
  exact σ.exists_argmin_ne_optimal_of_not_strictMono fun h ↦
    hlex (.comap (σ.penalty w).toAddMonoidHom h)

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
