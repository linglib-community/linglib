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
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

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
strictly monotone on profiles; where it is not, a tableau of two candidates tells them apart. On
profiles with at most `m q` violations of the constraint of rank `q`, the penalty is strictly
monotone iff the weight of each constraint `p` that can be violated exceeds
`∑ q > p, m q • w (σ q)`, the penalty of every violation the constraints below it can incur. The
exponential weighting in base `m + 1`, which gives the constraint of rank `p` the weight
`(m + 1) ^ (n - 1 - p)`, meets this for the bound `m` on every constraint by the geometric sum,
and so has the same language as the ranking on such tableaux. The marks of a system with finitely
many inputs are bounded, so the language of each of its rankings is the weighted language of a
positive weighting in `ℕ`.

With weights in a linearly ordered group, the condition holds at every bound iff the weights are
positive and each lies in a lower Archimedean class than the weights of the constraints ranked
below it, so that no multiple of a lower weight reaches it. A ranking is thus a weighting whose
weights lie in distinct Archimedean classes, ordered by rank. In an Archimedean monoid, such as the
reals, the penalty of two or more constraints is never strictly monotone, and a weighting agrees
with a ranking only on tableaux with bounded marks.

Nor does every weighting come from a ranking. Under a weighting, two constraints can gang up on a
third of greater weight: Japanese loanwords keep a voiced geminate, and keep a pair of voiced
obstruents, but devoice a voiced geminate in a word with another voiced obstruent. A ranking that
lets faithfulness beat each markedness constraint alone also lets it beat both together. So even
in a system whose marks are at most one, where the language of every ranking is the language of
its exponential weighting in base two, some positive weighting gives a language that no ranking
gives: the languages of the rankings are a proper part of the languages of the positive
weightings.

## Main definitions

* `Ranking.Enumeration.penalty σ w`: the penalty of a violation profile under `w`, a linear map.
* `Ranking.Enumeration.lexWeighting σ`: the ranking as a weighting in the monoid of profiles.
* `Ranking.Enumeration.expWeighting σ B`: the constraint of rank `p` weighs `B ^ (n - 1 - p)`.

## Main results

* `Ranking.Enumeration.penalty_profile`: the penalty of a candidate is the penalty of its
  profile.
* `Ranking.Enumeration.forall_le_argmin_eq_optimal_iff`: a weighting selects the optimal
  candidates of every tableau with marks at most `m` iff each weight exceeds the penalty of every
  violation the constraints below it can incur.
* `Ranking.Enumeration.forall_sum_nsmul_lt_iff`: in a linearly ordered group, that holds for all
  bounds iff the weights are positive, in Archimedean classes increasing down the ranking.
* `Ranking.Enumeration.forall_argmin_eq_optimal_iff`: a weighting in a linearly ordered group
  selects the optimal candidates of every tableau under a ranking iff its weights are so ordered.
* `ConstraintSystem.weightedLanguage_lexWeighting`: the language of a ranking is the weighted
  language of its lexicographic weighting.
* `ConstraintSystem.weightedLanguage_expWeighting`: in a base above every mark, the weighted
  language of the exponential weighting is the language of the ranking.
* `ConstraintSystem.exists_weightedLanguage_eq_language`: with finitely many inputs, the language
  of each ranking is the weighted language of a positive weighting in `ℕ`.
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

variable {C ι M : Type*} [AddCommMonoid M] {n : ℕ}

namespace Ranking.Enumeration

section Weighting

/-- The **penalty** of a violation profile `v` under a weighting `w`, read along a ranking `σ`, is
the total weight `∑ p, v p • w (σ p)` of its violations ([prince-smolensky-1993]). -/
def penalty (σ : Ranking.Enumeration ι n) (w : ι → M) : Lex (Fin n → ℕ) →ₗ[ℕ] M :=
  Fintype.linearCombination ℕ (w ∘ σ) ∘ₗ (ofLexLinearEquiv ℕ (Fin n → ℕ)).toLinearMap

theorem penalty_apply (σ : Ranking.Enumeration ι n) (w : ι → M) (v : Lex (Fin n → ℕ)) :
    σ.penalty w v = ∑ p, ofLex v p • w (σ p) :=
  rfl

@[simp]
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

variable [Fintype ι]

/-- Where the penalty is strictly monotone on the profiles of the candidates, the candidates of
least penalty are the optimal candidates. -/
theorem argmin_eq_optimal_of_strictMonoOn [Preorder M] [DecidableLE M]
    (σ : Ranking.Enumeration ι n) {w : ι → M} {T : Tableau C ι} {s : Finset C}
    (h : StrictMonoOn (σ.penalty w) (σ.profile T '' s)) :
    s.argmin (fun c ↦ Fintype.linearCombination ℕ w (T c)) = σ.optimal T s :=
  argmin_eq_argmin_of_le_iff fun c hc d hd ↦ by
    simpa only [← penalty_profile σ w T] using h.le_iff_le ⟨d, hd, rfl⟩ ⟨c, hc, rfl⟩

/-- Where the penalty is not strictly monotone on a set of profiles, some tableau of two candidates
with profiles in the set has different candidates of least penalty and optimal candidates. -/
theorem exists_argmin_ne_optimal_of_not_strictMonoOn [LinearOrder M]
    (σ : Ranking.Enumeration ι n) {w : ι → M} {t : Set (Lex (Fin n → ℕ))}
    (h : ¬ StrictMonoOn (σ.penalty w) t) :
    ∃ T : Tableau Bool ι, (∀ c, σ.profile T c ∈ t) ∧
      univ.argmin (fun c ↦ Fintype.linearCombination ℕ w (T c)) ≠ σ.optimal T univ := by
  simp only [StrictMonoOn, not_forall, not_lt] at h
  obtain ⟨u, hu, v, hv, huv, hvu⟩ := h
  -- `true` has the profile `u` and `false` the greater profile `v`, but no greater penalty
  let T : Tableau Bool ι := fun c i ↦ ofLex (if c then u else v) (σ.symm i)
  have hT (c : Bool) : σ.profile T c = if c then u else v :=
    ofLex.injective (funext fun p ↦ by simp [T])
  have hpen (c : Bool) :
      Fintype.linearCombination ℕ w (T c) = σ.penalty w (if c then u else v) := by
    rw [← penalty_profile σ w T c, hT]
  refine ⟨T, fun c ↦ by cases c <;> simp [hT, hu, hv], fun h ↦ ?_⟩
  have hF : false ∈ univ.argmin fun c ↦ Fintype.linearCombination ℕ w (T c) :=
    mem_argmin.2 ⟨mem_univ _, fun b _ ↦ by cases b <;> simp [hpen, hvu]⟩
  rw [h, mem_optimal_iff] at hF
  exact (hF.2 true (mem_univ _)).not_gt (by simpa [hT] using huv)

end Fintype

/-! ### Bounded marks -/

section Bounded

variable [PartialOrder M]

private theorem nsmul_le_nsmul_of_le_bound [IsOrderedAddMonoid M] {x : M} {j k m : ℕ}
    (hx : m ≠ 0 → 0 < x) (hjk : j ≤ k) (hk : k ≤ m) : j • x ≤ k • x := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl : k = 0 := Nat.le_zero.1 hk
    obtain rfl : j = 0 := Nat.le_zero.1 hjk
    rfl
  · exact nsmul_le_nsmul_left (hx hm).le hjk

private theorem pos_of_sum_nsmul_lt [IsOrderedAddMonoid M] {x : Fin n → M} {m : Fin n → ℕ}
    (hx : ∀ p, m p ≠ 0 → ∑ q > p, m q • x q < x p) (p : Fin n) (hp : m p ≠ 0) : 0 < x p := by
  induction p using WellFoundedGT.induction with
  | _ p ih =>
    refine (sum_nonneg fun q hq ↦ ?_).trans_lt (hx p hp)
    simpa using nsmul_le_nsmul_of_le_bound (ih q (mem_Ioi.1 hq)) (Nat.zero_le _) le_rfl

private theorem strictMonoOn_sum_nsmul_of_lt [IsOrderedCancelAddMonoid M] {x : Fin n → M}
    {m : Fin n → ℕ} (hx : ∀ p, m p ≠ 0 → ∑ q > p, m q • x q < x p) :
    StrictMonoOn (fun v : Lex (Fin n → ℕ) ↦ ∑ p, ofLex v p • x p) (ofLex ⁻¹' Set.Iic m) := by
  induction n with
  | zero => exact fun u _ v _ h ↦ absurd h (by rw [Subsingleton.elim u v]; exact lt_irrefl _)
  | succ n ih =>
    have hpos := pos_of_sum_nsmul_lt hx
    intro u hu v hv h
    simp only [Fin.sum_univ_succ]
    rcases (Pi.toLex_lt_toLex_iff_succ (ofLex u) (ofLex v)).1 h with h0 | ⟨h0, ht⟩
    · -- the violations of the constraints below the first weigh less than one of the first
      have hm0 : m 0 ≠ 0 := by
        have hv0 : ofLex v 0 ≤ m 0 := hv 0
        omega
      have htail : ∑ q : Fin n, ofLex u q.succ • x q.succ < x 0 := by
        refine (sum_le_sum fun q _ ↦ nsmul_le_nsmul_of_le_bound (hpos q.succ) (hu q.succ)
          le_rfl).trans_lt ?_
        simpa [Fin.sum_Ioi_zero] using hx 0 hm0
      calc _ < ofLex u 0 • x 0 + x 0 := (add_lt_add_iff_left _).2 htail
        _ = (ofLex u 0 + 1) • x 0 := (succ_nsmul _ _).symm
        _ ≤ ofLex v 0 • x 0 := nsmul_le_nsmul_left (hpos 0 hm0).le h0
        _ ≤ _ := le_add_of_nonneg_right (sum_nonneg fun q _ ↦ by
          simpa using nsmul_le_nsmul_of_le_bound (hpos q.succ) (Nat.zero_le _) (hv q.succ))
    · rw [h0]
      exact (add_lt_add_iff_left _).2 (ih (x := fun q ↦ x q.succ) (m := fun q ↦ m q.succ)
        (fun p hp ↦ by simpa using hx p.succ hp) (fun p ↦ hu p.succ) (fun p ↦ hv p.succ) ht)

/-- On profiles with at most `m q` violations of the constraint of rank `q`, the penalty of a
ranking is strictly monotone iff the weight of each constraint that can be violated exceeds the
penalty of every violation the constraints below it can incur ([smolensky-legendre-2006]). -/
theorem strictMonoOn_penalty_iff [IsOrderedCancelAddMonoid M] (σ : Ranking.Enumeration ι n)
    (w : ι → M) (m : Fin n → ℕ) :
    StrictMonoOn (σ.penalty w) (ofLex ⁻¹' Set.Iic m) ↔
      ∀ p, m p ≠ 0 → ∑ q > p, m q • w (σ q) < w (σ p) := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ strictMonoOn_sum_nsmul_of_lt h⟩
  -- every violation the constraints below `p` can incur, against one violation of `p`
  let u : Fin n → ℕ := fun q ↦ if p < q then m q else 0
  have hu : toLex u ∈ ofLex ⁻¹' Set.Iic m := fun q ↦ by
    change (if p < q then m q else 0) ≤ m q
    split_ifs <;> omega
  have hp' : toLex (Pi.single p 1 : Fin n → ℕ) ∈ ofLex ⁻¹' Set.Iic m := fun q ↦ by
    change (Pi.single p 1 : Fin n → ℕ) q ≤ m q
    rw [Pi.single_apply]
    split_ifs with hq
    · subst hq; omega
    · omega
  have hlt : toLex u < toLex (Pi.single p 1 : Fin n → ℕ) :=
    ⟨p, fun j hj ↦ by
      change (if p < j then m j else 0) = (Pi.single p 1 : Fin n → ℕ) j
      simp [lt_asymm hj, hj.ne], by
      change (if p < p then m p else 0) < (Pi.single p 1 : Fin n → ℕ) p
      simp⟩
  have hpu : σ.penalty w (toLex u) = ∑ q > p, m q • w (σ q) := by
    rw [penalty_apply, ← filter_lt_eq_Ioi, sum_filter]
    exact sum_congr rfl fun q _ ↦ by simp [u, ite_smul]
  simpa [hpu] using h hu hp' hlt

end Bounded

/-- On tableaux whose candidates violate each constraint `i` at most `m i` times, a weighting
selects the optimal candidates under a ranking iff the weight of each constraint that can be
violated exceeds the penalty of every violation the constraints below it can incur. -/
theorem forall_le_argmin_eq_optimal_iff [LinearOrder M] [IsOrderedCancelAddMonoid M] [Fintype ι]
    (σ : Ranking.Enumeration ι n) (w : ι → M) (m : ι → ℕ) :
    (∀ T : Tableau Bool ι, (∀ c, T c ≤ m) →
        univ.argmin (fun c ↦ Fintype.linearCombination ℕ w (T c)) = σ.optimal T univ) ↔
      ∀ p, m (σ p) ≠ 0 → ∑ q > p, m (σ q) • w (σ q) < w (σ p) := by
  refine Iff.trans ?_ (strictMonoOn_penalty_iff σ w (m ∘ σ))
  refine ⟨fun h ↦ ?_, fun h T hT ↦ σ.argmin_eq_optimal_of_strictMonoOn
    (h.mono (Set.image_subset_iff.2 fun c _ p ↦ hT c _))⟩
  by_contra h'
  obtain ⟨T, hT, hne⟩ := σ.exists_argmin_ne_optimal_of_not_strictMonoOn h'
  exact hne (h T fun c i ↦ by simpa using hT c (σ.symm i))

/-! ### Weights in distinct Archimedean classes -/

section ArchimedeanClass

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private theorem strictMono_iff_forall_strictMonoOn_Iic {β : Type*} [Preorder β]
    {f : Lex (Fin n → ℕ) → β} :
    StrictMono f ↔ ∀ m, StrictMonoOn f (ofLex ⁻¹' Set.Iic m) :=
  ⟨fun h _ ↦ h.strictMonoOn _, fun h u v huv ↦
    h (ofLex u ⊔ ofLex v) (le_sup_left : ofLex u ≤ _) (le_sup_right : ofLex v ≤ _) huv⟩

/-- With weights in a linearly ordered group, the weight of each constraint that can be violated
exceeds the penalty of every violation the constraints below it can incur, whatever the bounds,
iff the weights are positive and each lies in a lower Archimedean class than the weights below
it. -/
theorem forall_sum_nsmul_lt_iff (σ : Ranking.Enumeration ι n) (w : ι → G) :
    (∀ m : Fin n → ℕ, ∀ p, m p ≠ 0 → ∑ q > p, m q • w (σ q) < w (σ p)) ↔
      (∀ i, 0 < w i) ∧ StrictMono (ArchimedeanClass.mk ∘ w ∘ σ) := by
  classical
  constructor
  · intro h
    -- one violation of `p`, and `k` violations of a constraint `q` below it
    have key (p q : Fin n) (hpq : p < q) (k : ℕ) : k • w (σ q) < w (σ p) := by
      let m : Fin n → ℕ := fun r ↦ if r = p then 1 else if r = q then k else 0
      have hs : ∑ r > p, m r • w (σ r) = k • w (σ q) := by
        rw [sum_eq_single_of_mem q (mem_Ioi.2 hpq) fun r hr hrq ↦ by
          simp [m, (mem_Ioi.1 hr).ne', hrq]]
        simp [m, hpq.ne']
      exact hs ▸ h m p (by simp [m])
    have hpos (p : Fin n) : 0 < w (σ p) := by
      let m : Fin n → ℕ := fun r ↦ if r = p then 1 else 0
      have hs : ∑ r > p, m r • w (σ r) = 0 :=
        sum_eq_zero fun r hr ↦ by simp [m, (mem_Ioi.1 hr).ne']
      exact hs ▸ h m p (by simp [m])
    refine ⟨fun i ↦ by simpa using hpos (σ.symm i), fun p q hpq ↦ ?_⟩
    change ArchimedeanClass.mk (w (σ p)) < ArchimedeanClass.mk (w (σ q))
    rw [ArchimedeanClass.mk_lt_mk]
    intro k
    rw [abs_of_pos (hpos p), abs_of_pos (hpos q)]
    exact key p q hpq k
  · rintro ⟨hpos, hx⟩ m p -
    -- the weights below `p` lie in its ball, and so does any sum of their multiples
    have hc : ArchimedeanClass.mk (w (σ p)) ≠ ⊤ := by
      rw [Ne, ArchimedeanClass.mk_eq_top_iff]
      exact (hpos _).ne'
    have hA : ∑ q > p, m q • w (σ q) ∈
        ArchimedeanClass.ballAddSubgroup (ArchimedeanClass.mk (w (σ p))) :=
      sum_mem fun q hq ↦ nsmul_mem
        ((ArchimedeanClass.mem_ballAddSubgroup_iff hc).2 (hx (mem_Ioi.1 hq))) _
    rw [ArchimedeanClass.mem_ballAddSubgroup_iff hc, ArchimedeanClass.mk_lt_mk] at hA
    exact (le_abs_self _).trans_lt (by simpa [abs_of_pos (hpos _)] using hA 1)

/-- Infinite weights realize strict domination ([smolensky-legendre-2006]), and only they do: with
weights in a linearly ordered group, the penalty of a ranking is strictly monotone iff the weights
are positive and each is infinitely greater than the weights of the constraints ranked below it,
lying in a lower Archimedean class. -/
theorem strictMono_penalty_iff (σ : Ranking.Enumeration ι n) (w : ι → G) :
    StrictMono (σ.penalty w) ↔ (∀ i, 0 < w i) ∧ StrictMono (ArchimedeanClass.mk ∘ w ∘ σ) := by
  rw [← forall_sum_nsmul_lt_iff, strictMono_iff_forall_strictMonoOn_Iic]
  exact forall_congr' fun m ↦ strictMonoOn_penalty_iff σ w m

/-- A weighting in a linearly ordered group selects the optimal candidates of every tableau under
a ranking iff its weights are positive and each is infinitely greater than the weights of the
constraints ranked below it. -/
theorem forall_argmin_eq_optimal_iff [Fintype ι] (σ : Ranking.Enumeration ι n) (w : ι → G) :
    (∀ T : Tableau Bool ι,
        univ.argmin (fun c ↦ Fintype.linearCombination ℕ w (T c)) = σ.optimal T univ) ↔
      (∀ i, 0 < w i) ∧ StrictMono (ArchimedeanClass.mk ∘ w ∘ σ) := by
  rw [← strictMono_penalty_iff]
  refine ⟨fun h ↦ ?_, fun h T ↦ σ.argmin_eq_optimal_of_strictMonoOn (h.strictMonoOn _)⟩
  by_contra h'
  obtain ⟨T, -, hT⟩ := σ.exists_argmin_ne_optimal_of_not_strictMonoOn (t := Set.univ)
    fun h ↦ h' (strictMonoOn_univ.1 h)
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
    s.argmin (fun c ↦ Fintype.linearCombination ℕ σ.lexWeighting (T c)) = σ.optimal T s :=
  σ.argmin_eq_optimal_of_strictMonoOn <| penalty_lexWeighting σ ▸ strictMono_id.strictMonoOn _

/-! ### The exponential weighting -/

/-- The **exponential weighting** of a ranking in base `B` gives the constraint of rank `p` the
weight `B ^ (n - 1 - p)` ([prince-smolensky-1993]). -/
def expWeighting (σ : Ranking.Enumeration ι n) (B : ℕ) (i : ι) : ℕ :=
  B ^ ((σ.symm i).rev : ℕ)

theorem sum_nsmul_expWeighting_lt (σ : Ranking.Enumeration ι n) (m : ℕ) (p : Fin n) :
    ∑ q > p, m • σ.expWeighting (m + 1) (σ q) < σ.expWeighting (m + 1) (σ p) := by
  have h : ∑ q > p, σ.expWeighting (m + 1) (σ q) = ∑ k ∈ range p.rev, (m + 1) ^ k := by
    rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, ← Fin.map_revPerm_Ioi, sum_map, sum_map]
    simp [expWeighting]
  rw [← smul_sum, h, smul_eq_mul, expWeighting, Equiv.symm_apply_apply, mul_comm]
  exact (Nat.lt_succ_self _).trans_eq (geom_sum_mul_add m _)

/-- Under the exponential weighting in base `m + 1`, on candidates violating each constraint at most
`m` times, the candidates of least penalty are the optimal candidates ([prince-smolensky-1993],
[smolensky-legendre-2006]). -/
theorem argmin_expWeighting [Fintype ι] (σ : Ranking.Enumeration ι n) {T : Tableau C ι}
    {s : Finset C} {m : ℕ} (hm : ∀ c ∈ s, ∀ i, T c i ≤ m) :
    s.argmin (fun c ↦ Fintype.linearCombination ℕ (σ.expWeighting (m + 1)) (T c)) =
      σ.optimal T s :=
  σ.argmin_eq_optimal_of_strictMonoOn <| (strictMonoOn_sum_nsmul_of_lt (m := fun _ ↦ m)
    fun p _ ↦ sum_nsmul_expWeighting_lt σ m p).mono
      (Set.image_subset_iff.2 fun c hc p ↦ hm c hc (σ p))

/-! ### Weightings in an Archimedean monoid -/

/-- No weighting in an Archimedean monoid selects the optimal candidates of every tableau under a
ranking of two or more constraints ([prince-smolensky-1993], [smolensky-legendre-2006]). -/
theorem exists_argmin_ne_optimal [Fintype ι] [LinearOrder M] [Archimedean M]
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
  obtain ⟨T, -, hT⟩ := σ.exists_argmin_ne_optimal_of_not_strictMonoOn (t := Set.univ)
    fun h ↦ hlex (.comap (σ.penalty w).toAddMonoidHom (strictMonoOn_univ.1 h))
  exact ⟨T, hT⟩

end Ranking.Enumeration

/-! ### Constraint systems -/

namespace ConstraintSystem

variable {I O : Type*} [Fintype ι]

/-- The language of a ranking is the weighted language of its lexicographic weighting. -/
theorem weightedLanguage_lexWeighting (S : ConstraintSystem I O ι) (r : Ranking.Enumeration ι n) :
    S.weightedLanguage r.lexWeighting = S.language r :=
  funext fun _ ↦ r.argmin_lexWeighting _ _

/-- In a base above every mark of the system's candidates, the weighted language of the
exponential weighting of a ranking is the language of the ranking. -/
theorem weightedLanguage_expWeighting (S : ConstraintSystem I O ι) (r : Ranking.Enumeration ι n)
    {m : ℕ} (hm : ∀ i, ∀ o ∈ S.gen i, ∀ k, S.marks i o k ≤ m) :
    S.weightedLanguage (r.expWeighting (m + 1)) = S.language r :=
  funext fun i ↦ r.argmin_expWeighting (hm i)

/-- In a system with finitely many inputs, the language of each ranking is the weighted language
of a positive weighting in `ℕ`. -/
theorem exists_weightedLanguage_eq_language [Finite I] (S : ConstraintSystem I O ι)
    (r : Ranking.Enumeration ι n) :
    ∃ w : ι → ℕ, (∀ k, 0 < w k) ∧ S.weightedLanguage w = S.language r := by
  have := Fintype.ofFinite I
  -- the greatest mark of the system
  let m := univ.sup fun i ↦ (S.gen i).sup fun o ↦ univ.sup (S.marks i o)
  refine ⟨r.expWeighting (m + 1), fun k ↦ pow_pos m.succ_pos _,
    S.weightedLanguage_expWeighting r fun i o ho k ↦ ?_⟩
  exact (le_sup (mem_univ k)).trans <| (le_sup (f := fun o ↦ univ.sup (S.marks i o)) ho).trans <|
    le_sup (f := fun i ↦ (S.gen i).sup fun o ↦ univ.sup (S.marks i o)) (mem_univ i)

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
