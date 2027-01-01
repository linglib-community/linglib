/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.HarmonicGrammar.Harmony
public import Linglib.Phonology.OptimalityTheory.Typology
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Class
public import Mathlib.Algebra.Order.Module.Equiv
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Rankings as weightings

In Harmonic Grammar a *weighting* penalizes a candidate by the sum of its violations, each
multiplied by the weight of its constraint. In Optimality Theory a *ranking* compares candidates on
the highest constraint on which they differ. A ranking is itself a weighting, with weights in the
lexicographically ordered monoid of violation profiles, where each weight is infinitely greater than
the weights below it.

With real or natural weights the two agree only on bounded violations. If no constraint is violated
more than `m` times, the *exponential weighting* in base `m + 1` selects the optimal candidates of
the ranking.

Some comparisons come out the same under every positive weighting whose weights descend along the
ranking. They are those in which, down to each rank, the better candidate has in total at most as
many violations as the worse one.

Not every weighting comes from a ranking, since two constraints can *gang up* on a third of greater
weight. No ranking allows this, because the violation profiles better than a single violation of a
constraint are closed under addition.

## Main definitions

* `OptimalityTheory.Ranking.Enumeration.penalty σ w`: the penalty of a violation profile under `w`,
  a linear map.
* `OptimalityTheory.Ranking.Enumeration.lexWeighting σ`: the ranking as a weighting in the monoid of
  profiles.
* `OptimalityTheory.Ranking.Enumeration.expWeighting σ B`: the constraint of rank `p` weighs
  `B ^ (n - 1 - p)`.

## Main results

* `OptimalityTheory.Ranking.Enumeration.forall_le_argmin_eq_optimal_iff`: a weighting selects the
  optimal candidates of every tableau with bounded marks if and only if each weight exceeds the
  greatest penalty that the constraints below it can incur.
* `OptimalityTheory.Ranking.Enumeration.forall_argmin_eq_optimal_iff`: a weighting in a linearly
  ordered group selects the optimal candidates of every tableau if and only if its weights are
  positive and in Archimedean classes ordered by rank.
* `OptimalityTheory.Ranking.Enumeration.forall_penalty_lt_iff`: a profile has a lower penalty than
  another under every positive weighting that descends along the ranking if and only if the profiles
  differ and no partial sum of the first exceeds that of the second.
* `OptimalityTheory.Ranking.Enumeration.add_lt_single`: two profiles that are each better than a
  single violation of a constraint are together better than it.
* `OptimalityTheory.Ranking.Enumeration.exists_argmin_ne_optimal`: no weighting in an Archimedean
  monoid does so for two or more constraints.
* `OptimalityTheory.ConstraintSystem.exists_weightedLanguage_eq_language`: with finitely many
  inputs, the language of each ranking is the weighted language of a positive weighting in `ℕ`.

## Implementation notes

Archimedean classes are those of a linearly ordered group, so the characterization by classes
assumes one. The lexicographic weighting takes values in the monoid `Lex (Fin n → ℕ)`, which lies in
the group `Lex (Fin n → ℤ)`; the failure in an Archimedean monoid needs no group.

## TODO

Strictly ranked strata of weighted constraints have been proposed, to keep faithfulness and
markedness constraints from ganging up, as has a grammar in which strictly dominating grammatical
constraints combine with weighted pragmatic ones. Both are weightings in `Lex (Fin k → ℝ)` whose
weights each have a single nonzero coordinate. By the Hahn embedding, every weighting in a linearly
ordered group should select the same candidates as one in `Lex (Fin k → ℝ)`, with `k` the number of
Archimedean classes of nonzero elements in the group that the weights generate. That number can
exceed the number of classes of the weights themselves, as it does for the weights `(1, 0)` and
`(1, 1)` in `Lex (Fin 2 → ℤ)`. This is not yet stated.

## References

* [prince-smolensky-1993]
* [prince-2002b]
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

/-! ### Descending weights -/

section Descending

variable {u v : Lex (Fin n → ℕ)}

private theorem sum_nsmul_lt_of_accumulation [PartialOrder M] [IsOrderedCancelAddMonoid M]
    {u v : Fin n → ℕ} {x : Fin n → M} {y : M} {d : ℕ} (hx : StrictAnti x)
    (hpos : ∀ p, 0 < x p) (hy : 0 < y) (hxy : ∀ p, x p < y)
    (h : ∀ k, ∑ p ∈ Iic k, u p ≤ d + ∑ p ∈ Iic k, v p) (hne : d ≠ 0 ∨ u ≠ v) :
    ∑ p, u p • x p < d • y + ∑ p, v p • x p := by
  induction n generalizing y d with
  | zero =>
    obtain hd | hd := hne
    · simpa using nsmul_pos hy hd
    · exact absurd (Subsingleton.elim u v) hd
  | succ n ih =>
    have h0 : u 0 ≤ d + v 0 := by
      have hI : Iic (0 : Fin (n + 1)) = {0} := by ext; simp
      simpa [hI] using h 0
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h0
    have htail (k : Fin n) : ∑ p ∈ Iic k, u p.succ ≤ e + ∑ p ∈ Iic k, v p.succ := by
      have := h k.succ
      have hI (f : Fin (n + 1) → ℕ) :
          ∑ p ∈ Iic k.succ, f p = f 0 + ∑ p ∈ Iic k, f p.succ := by
        simp only [← filter_ge_eq_Iic, sum_filter, Fin.sum_univ_succ, Fin.succ_le_succ_iff]
        simp
      rw [hI, hI] at this
      omega
    simp only [Fin.sum_univ_succ]
    have key : d • x 0 + v 0 • x 0 = u 0 • x 0 + e • x 0 := by rw [← add_nsmul, ← add_nsmul, he]
    have hle : d • x 0 ≤ d • y := nsmul_le_nsmul_right (hxy 0).le d
    have hrest (hne' : e ≠ 0 ∨ (fun p : Fin n ↦ u p.succ) ≠ fun p ↦ v p.succ) :=
      ih (hx.comp_strictMono (Fin.strictMono_succ)) (fun p ↦ hpos p.succ) (hpos 0)
        (fun p ↦ hx (Fin.succ_pos p)) htail hne'
    by_cases hcase : e ≠ 0 ∨ (fun p : Fin n ↦ u p.succ) ≠ fun p ↦ v p.succ
    · calc _ < u 0 • x 0 + (e • x 0 + ∑ p : Fin n, v p.succ • x p.succ) :=
            (add_lt_add_iff_left _).2 (hrest hcase)
        _ = d • x 0 + (v 0 • x 0 + ∑ p : Fin n, v p.succ • x p.succ) := by
            rw [← add_assoc, ← key, add_assoc]
        _ ≤ _ := by gcongr
    · push Not at hcase
      obtain ⟨rfl, ht⟩ := hcase
      have hd : d ≠ 0 := by
        rintro rfl
        refine (hne.resolve_left (by simp)) (funext fun p ↦ ?_)
        cases p using Fin.cases with
        | zero => omega
        | succ p => exact congrFun ht p
      have ht' (p : Fin n) : u p.succ = v p.succ := congrFun ht p
      simp only [ht', zero_nsmul, add_zero] at key ⊢
      rw [← key, add_assoc]
      exact add_lt_add_of_lt_of_le (nsmul_lt_nsmul_right hd (hxy 0)) le_rfl

theorem lt_of_sum_Iic_le (hne : u ≠ v)
    (h : ∀ k, ∑ p ∈ Iic k, ofLex u p ≤ ∑ p ∈ Iic k, ofLex v p) : u < v := by
  refine hne.lt_or_gt.resolve_right ?_
  rintro ⟨k, hk, hlt⟩
  exact (h k).not_gt (sum_lt_sum (fun p hp ↦ (mem_Iic.1 hp).lt_or_eq.elim (fun hp ↦ (hk p hp).le)
    fun hp ↦ hp ▸ hlt.le) ⟨k, mem_Iic.2 le_rfl, hlt⟩)

/-- A violation profile has a lower penalty than another under every positive weighting whose
weights descend along the ranking iff the two differ and no partial sum of the first, down to any
rank, exceeds that of the second. This is the *Anything Goes* theorem of [prince-2002b]. -/
theorem forall_penalty_lt_iff [PartialOrder M] [IsOrderedCancelAddMonoid M]
    (hM : ∃ ε : M, 0 < ε) (σ : Ranking.Enumeration ι n) :
    (∀ w : ι → M, (∀ i, 0 < w i) → StrictAnti (w ∘ σ) → σ.penalty w u < σ.penalty w v) ↔
      u ≠ v ∧ ∀ k, ∑ p ∈ Iic k, ofLex u p ≤ ∑ p ∈ Iic k, ofLex v p := by
  obtain ⟨ε, hε⟩ := hM
  -- a descending weighting with `B` added to the weights of the constraints up to rank `k`
  let x (B : ℕ) (k p : Fin n) : ℕ := (if p ≤ k then B else 0) + (p.rev + 1)
  have hx (B : ℕ) (k : Fin n) : StrictAnti (x B k) := fun p q hpq ↦ by
    have : (q.rev : ℕ) < p.rev := Fin.rev_lt_rev.2 hpq
    simp only [x]
    split_ifs <;> omega
  have hpen (B : ℕ) (k : Fin n) (a : Lex (Fin n → ℕ)) :
      σ.penalty (fun i ↦ x B k (σ.symm i) • ε) a =
        ((∑ p ∈ Iic k, ofLex a p) * B + ∑ p, ofLex a p * (p.rev + 1)) • ε := by
    simp only [penalty_apply, Equiv.symm_apply_apply, smul_smul, sum_nsmul_assoc, x, mul_add,
      sum_add_distrib, mul_ite, mul_zero, ← filter_ge_eq_Iic, sum_filter, sum_mul, ite_mul,
      zero_mul]
  constructor
  · intro h
    have h' (B : ℕ) (k : Fin n) := h (fun i ↦ x B k (σ.symm i) • ε)
      (fun i ↦ nsmul_pos hε (by simp [x])) fun p q hpq ↦ by
        simpa using nsmul_lt_nsmul_left hε (hx B k hpq)
    refine ⟨?_, fun k ↦ ?_⟩
    · rintro rfl
      exact (h (fun i ↦ ((σ.symm i).rev + 1 : ℕ) • ε) (fun i ↦ nsmul_pos hε (by simp))
        fun p q hpq ↦ by
          have : (q.rev : ℕ) < p.rev := Fin.rev_lt_rev.2 hpq
          simpa using nsmul_lt_nsmul_left hε (Nat.succ_lt_succ this)).false
    · by_contra! hk
      have := h' (∑ p, ofLex v p * (p.rev + 1)) k
      rw [hpen, hpen] at this
      refine this.not_ge (nsmul_le_nsmul_left hε.le ?_)
      have := Nat.mul_le_mul_right (∑ p, ofLex v p * (p.rev + 1)) (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this
      omega
  · rintro ⟨hne, h⟩ w hw hanti
    have := sum_nsmul_lt_of_accumulation (d := 0) (y := ∑ p, w (σ p) + ε) hanti (fun p ↦ hw _)
      (add_pos_of_nonneg_of_pos (sum_nonneg fun p _ ↦ (hw _).le) hε)
      (fun p ↦ lt_add_of_le_of_pos (single_le_sum (fun p _ ↦ (hw (σ p)).le) (mem_univ p)) hε)
      (by simpa using h) (.inr fun e ↦ hne (ofLex.injective e))
    simpa [penalty_apply] using this

private theorem mem_argmin_comp_iff {α β γ : Type*} [Preorder γ] [DecidableLE γ] {s : Finset α}
    {g : α → β} {f : β → γ} {c : α} (hc : c ∈ s) (h : ∀ d ∈ s, g c ≠ g d → f (g c) < f (g d))
    {d : α} : d ∈ s.argmin (fun a ↦ f (g a)) ↔ d ∈ s ∧ g c = g d := by
  rw [mem_argmin]
  refine and_congr_right fun hd ↦ ⟨fun hmin ↦ ?_, fun e b hb ↦ ?_⟩
  · by_contra hne
    exact (h d hd hne).not_ge (hmin c hc)
  · obtain hb' | hb' := eq_or_ne (g c) (g b)
    · rw [← e, hb']
    · exact e ▸ (h b hb hb').le

/-- If down to each rank a candidate has in total at most as many violations as every other, then
every positive weighting whose weights descend along the ranking selects the optimal candidates
([prince-2002b]). -/
theorem argmin_eq_optimal_of_sum_Iic_le [Fintype ι] [PartialOrder M] [IsOrderedCancelAddMonoid M]
    [DecidableLE M] (σ : Ranking.Enumeration ι n) {w : ι → M} (hw : ∀ i, 0 < w i)
    (hanti : StrictAnti (w ∘ σ)) {T : Tableau C ι} {s : Finset C} {c : C} (hc : c ∈ s)
    (h : ∀ d ∈ s, ∀ k, ∑ p ∈ Iic k, T c (σ p) ≤ ∑ p ∈ Iic k, T d (σ p)) :
    s.argmin (fun c ↦ Fintype.linearCombination ℕ w (T c)) = σ.optimal T s := by
  simp only [← penalty_profile σ]
  ext d
  rw [mem_argmin_comp_iff hc fun d hd hne ↦ ?_]
  · exact (mem_argmin_comp_iff (f := id) hc fun d hd hne ↦ lt_of_sum_Iic_le hne (h d hd)).symm
  · obtain ⟨p, -⟩ := Function.ne_iff.1 fun e ↦ hne (ofLex.injective e)
    exact (forall_penalty_lt_iff ⟨_, hw (σ p)⟩ σ).2 ⟨hne, h d hd⟩ w hw hanti

end Descending

/-! ### Gang effects -/

theorem lt_single_iff {u : Lex (Fin n → ℕ)} {p : Fin n} :
    u < toLex (Pi.single p 1) ↔ ∀ q ≤ p, ofLex u q = 0 := by
  constructor
  · rintro ⟨q, hq, hlt⟩
    have hlt' : ofLex u q < (Pi.single p 1 : Fin n → ℕ) q := hlt
    obtain rfl : q = p := by by_contra hne; simp [hne] at hlt'
    intro r hr
    obtain rfl | hr := hr.eq_or_lt
    · simpa using hlt'
    · exact (hq r hr).trans (by simp [hr.ne])
  · exact fun h ↦ ⟨p, fun j hj ↦ (h j hj.le).trans (by simp [hj.ne]), by
      change ofLex u p < (Pi.single p 1 : Fin n → ℕ) p
      simp [h p le_rfl]⟩

/-- No gang effect arises under a ranking: two profiles that are each better than a single violation
of a constraint are together better than it. Under a weighting, two weights below a third can have a
sum above it ([pater-2009]). -/
theorem add_lt_single {p : Fin n} {u v : Lex (Fin n → ℕ)} (hu : u < toLex (Pi.single p 1))
    (hv : v < toLex (Pi.single p 1)) : u + v < toLex (Pi.single p 1) := by
  rw [lt_single_iff] at *
  exact fun q hq ↦ by
    change ofLex u q + ofLex v q = 0
    rw [hu q hq, hv q hq]

/-- If a candidate's violations split into two parts, each better than a single violation of `i`
under a ranking, then together they are better than it. -/
theorem profileAddEquiv_add_lt_single [DecidableEq ι] (σ : Ranking.Enumeration ι n) {i : ι}
    {a b : ι → ℕ} (ha : σ.profileAddEquiv a < σ.profileAddEquiv (Pi.single i 1))
    (hb : σ.profileAddEquiv b < σ.profileAddEquiv (Pi.single i 1)) :
    σ.profileAddEquiv (a + b) < σ.profileAddEquiv (Pi.single i 1) := by
  have h : σ.profileAddEquiv (Pi.single i 1) = toLex (Pi.single (σ.symm i) 1) :=
    ofLex.injective <| funext fun p ↦ by
      simp [Pi.single_apply, Equiv.eq_symm_apply]
  rw [map_add, h]
  exact add_lt_single (h ▸ ha) (h ▸ hb)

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

end ConstraintSystem

end OptimalityTheory
