module

public import Linglib.Phonology.OptimalityTheory.Filtration
public import Linglib.Phonology.OptimalityTheory.Ranking.Basic
public import Linglib.Phonology.OptimalityTheory.ViolationProfile
public import Mathlib.Algebra.Order.Group.Equiv
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Evaluation under a ranking

Under a ranking, the marks of a candidate are read in rank order and compared lexicographically:
the optimal candidates are the candidates of least profile, the *harmonic ordering of forms* of
Prince and Smolensky. The marks are given by a tableau `T`, with `T c` the marks of the candidate
`c`, and the candidates by a finite set.

Reading a violation vector in rank order is an additive equivalence onto the profiles, monotone
for the product order. Profiles are compared as the violation vectors are in the lexicographic
order of the constraints under dominance. One candidate therefore beats another iff some
constraint preferring it dominates every constraint preferring the other, and it beats the other
under every ranking iff it harmonically bounds the other. Two winners have the same marks under
any ranking.

## Main definitions

* `Ranking.Enumeration.profile σ T c`: the marks of the candidate `c` in rank order.
* `Ranking.Enumeration.profileAddEquiv σ`: reading a violation vector in rank order, as an
  additive equivalence.
* `Ranking.Enumeration.optimal σ T s`: the candidates of `s` of least profile.

## Main results

* `Ranking.Enumeration.profile_lt_iff_exists_dominates`: one candidate beats another iff some
  constraint preferring it dominates every constraint preferring the other.
* `Ranking.Enumeration.mem_optimal_iff_of_mem`: given a winner, the winners are the candidates
  with the same marks.
* `Ranking.Enumeration.optimal_eq_filtration`: the optimal candidates are the survivors of
  filtration along the ranking.
* `Ranking.Enumeration.forall_profile_lt_iff`: one candidate beats another under every ranking iff
  its marks are below the marks of the other in the product order.

## References

* [prince-smolensky-1993]
* [prince-2002]
-/

@[expose] public section

namespace OptimalityTheory.Ranking.Enumeration

variable {C ι : Type*} {n : ℕ} (σ : Ranking.Enumeration ι n) (T : Tableau C ι) (s : Finset C)
  {c d : C}

/-! ### Profiles and optimal candidates -/

/-- The **profile** of a candidate under a ranking is its marks in rank order, compared
lexicographically. -/
def profile (c : C) : ViolationProfile n := toLex fun p ↦ T c (σ p)

@[simp] theorem profile_apply (c : C) (p : Fin n) : σ.profile T c p = T c (σ p) := rfl

/-- Reading a violation vector in rank order, as an additive equivalence onto the profiles. -/
def profileAddEquiv : (ι → ℕ) ≃+ ViolationProfile n :=
  (AddEquiv.arrowCongr σ.symm (.refl ℕ)).trans (toLexAddEquiv (Fin n → ℕ))

@[simp] theorem profileAddEquiv_apply (v : ι → ℕ) (p : Fin n) :
    σ.profileAddEquiv v p = v (σ p) := rfl

theorem profile_eq_profileAddEquiv (c : C) : σ.profile T c = σ.profileAddEquiv (T c) := rfl

theorem profileAddEquiv_monotone : Monotone σ.profileAddEquiv := fun _ _ h ↦
  Pi.toLex_monotone fun p ↦ h (σ p)

/-- The **optimal** candidates under a ranking, its winners, are the candidates of least
profile. -/
def optimal : Finset C := s.argmin (σ.profile T)

variable {σ T s}

theorem profile_inj {C' : Type*} {T' : Tableau C' ι} {d : C'} :
    σ.profile T c = σ.profile T' d ↔ T c = T' d :=
  σ.profileAddEquiv.apply_eq_iff_eq

theorem profile_eq_zero : σ.profile T c = 0 ↔ T c = 0 :=
  σ.profileAddEquiv.map_eq_zero_iff

theorem mem_optimal_iff :
    c ∈ σ.optimal T s ↔ c ∈ s ∧ ∀ d ∈ s, σ.profile T c ≤ σ.profile T d :=
  Finset.mem_argmin

theorem optimal_subset : σ.optimal T s ⊆ s := Finset.argmin_subset ..

theorem optimal_nonempty (h : s.Nonempty) : (σ.optimal T s).Nonempty :=
  Finset.argmin_nonempty h

/-- A candidate is the sole winner iff it belongs to the candidate set and its profile is below the
profile of every other candidate. -/
theorem optimal_eq_singleton_iff_profile_lt :
    σ.optimal T s = {c} ↔ c ∈ s ∧ ∀ d ∈ s, d ≠ c → σ.profile T c < σ.profile T d :=
  Finset.argmin_eq_singleton_iff

/-- Marks that every candidate incurs do not change the optimal candidates. -/
theorem optimal_congr_add {T' : Tableau C ι} {g : ι → ℕ} (h : ∀ c ∈ s, T' c = T c + g) :
    σ.optimal T' s = σ.optimal T s := by
  ext c
  simp only [mem_optimal_iff]
  refine and_congr_right fun hc ↦ forall₂_congr fun d hd ↦ ?_
  simp only [profile_eq_profileAddEquiv, h c hc, h d hd, map_add, add_le_add_iff_right]

/-- The optimal candidates are the survivors of filtration along the ranking. -/
theorem optimal_eq_filtration : σ.optimal T s = filtration T s (List.ofFn σ) := by
  ext c
  rw [mem_optimal_iff, mem_filtration]
  refine and_congr_right fun _ ↦ forall₂_congr fun d _ ↦ ?_
  rw [List.map_ofFn, List.map_ofFn, List.ofFn_le_ofFn_iff]
  rfl

/-! ### Comparison of two candidates -/

/-- Profiles under a ranking are compared as the violation vectors are in the lexicographic order
of the constraints under dominance. -/
theorem profile_lt_iff_lex :
    σ.profile T c < σ.profile T d ↔ Pi.Lex σ.Dominates (· < ·) (T c) (T d) :=
  Pi.toLex_comp_lt_toLex_comp_iff σ

/-- One candidate beats another iff some constraint preferring it dominates every constraint
preferring the other. -/
theorem profile_lt_iff_exists_dominates :
    σ.profile T c < σ.profile T d ↔
      ∃ i, T c i < T d i ∧ ∀ j, T d j < T c j → σ.Dominates i j :=
  profile_lt_iff_lex.trans Pi.lex_iff_exists_forall

/-- If `i` is the only constraint preferring `c` to `d`, then `c` beats `d` iff `i` dominates every
constraint preferring `d`. -/
theorem profile_lt_iff_forall_dominates {i : ι} (hi : ∀ k, T c k < T d k ↔ k = i) :
    σ.profile T c < σ.profile T d ↔ ∀ j, T d j < T c j → σ.Dominates i j :=
  profile_lt_iff_exists_dominates.trans
    ⟨fun ⟨_, hk, h⟩ ↦ (hi _).1 hk ▸ h, fun h ↦ ⟨i, (hi i).2 rfl, h⟩⟩

/-- If `i` is the only constraint preferring `c` to `d` and `j` the only constraint preferring `d`
to `c`, then `c` beats `d` iff `i` dominates `j`. -/
theorem profile_lt_iff_dominates {i j : ι} (hi : ∀ k, T c k < T d k ↔ k = i)
    (hj : ∀ k, T d k < T c k ↔ k = j) : σ.profile T c < σ.profile T d ↔ σ.Dominates i j :=
  (profile_lt_iff_forall_dominates hi).trans
    ⟨fun h ↦ h j ((hj j).2 rfl), fun h _ hk ↦ (hj _).1 hk ▸ h⟩

/-- A candidate is not optimal if some constraint that prefers a competitor dominates every
constraint preferring the candidate. -/
theorem notMem_optimal_of_forall_dominates {i : ι} (hd : d ∈ s) (hi : T d i < T c i)
    (h : ∀ k, T c k < T d k → σ.Dominates i k) : c ∉ σ.optimal T s := fun hc ↦
  ((mem_optimal_iff.1 hc).2 d hd).not_gt (profile_lt_iff_exists_dominates.2 ⟨i, hi, h⟩)

/-- The winners depend only on the order that a ranking gives the constraints distinguishing the
candidates. For an injection `f` of constraints, some ranking of the domain of `f` orders it as `σ`
orders the image of `f`, and has the winners of `σ` on any candidates that agree on every
constraint outside the image. -/
theorem exists_optimal_comp {κ : Type*} [Fintype κ] (σ : Ranking.Enumeration ι n)
    (f : κ → ι) (hf : Function.Injective f) :
    ∃ τ : Ranking κ, (∀ a b, τ.Dominates a b ↔ σ.Dominates (f a) (f b)) ∧
      ∀ (T : Tableau C ι) (s : Finset C),
        (∀ c ∈ s, ∀ d ∈ s, ∀ i, (∀ a, f a ≠ i) → T c i = T d i) →
          τ.optimal (fun c a ↦ T c (f a)) s = σ.optimal T s := by
  obtain ⟨τ, hτ⟩ := exists_dominates_iff (fun a ↦ σ.symm (f a)) (σ.symm.injective.comp hf) rfl
  refine ⟨τ, hτ, fun T s h ↦ ?_⟩
  ext c
  simp only [mem_optimal_iff, ← not_lt, profile_lt_iff_exists_dominates]
  refine and_congr_right fun hc ↦ forall₂_congr fun d hd ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨a, h1, h2⟩
    refine ⟨f a, h1, fun j hj ↦ ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b, f b = j := by_contra fun hj' ↦
      hj.ne (h c hc d hd j (not_exists.1 hj'))
    exact (hτ a b).1 (h2 b hj)
  · rintro ⟨i, h1, h2⟩
    obtain ⟨a, rfl⟩ : ∃ a, f a = i := by_contra fun hi ↦
      h1.ne (h d hd c hc i (not_exists.1 hi))
    exact ⟨a, h1, fun b hb ↦ (hτ a b).2 (h2 (f b) hb)⟩

/-- A candidate that violates every constraint at most as often as another candidate, and some
constraint less often, beats the other candidate under every ranking. -/
theorem profile_lt_of_lt (h : T c < T d) : σ.profile T c < σ.profile T d :=
  profile_lt_iff_lex.2 (Pi.lex_lt_of_lt (InvImage.wf _ wellFounded_lt) h)

/-! ### Winners and sole winners -/

/-- A candidate is the sole winner iff it belongs to the candidate set and, against each
competitor, some constraint preferring it dominates every constraint preferring the competitor. -/
theorem optimal_eq_singleton_iff :
    σ.optimal T s = {c} ↔ c ∈ s ∧ ∀ d ∈ s, d ≠ c →
      ∃ i, T c i < T d i ∧ ∀ j, T d j < T c j → σ.Dominates i j :=
  optimal_eq_singleton_iff_profile_lt.trans <| and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    imp_congr_right fun _ ↦ profile_lt_iff_exists_dominates

/-- Ties do not depend on the ranking: given a winner, the winners are the candidates with the
same marks. -/
theorem mem_optimal_iff_of_mem (hc : c ∈ σ.optimal T s) :
    d ∈ σ.optimal T s ↔ d ∈ s ∧ T d = T c := by
  refine ⟨fun hd ↦ ⟨optimal_subset hd, profile_inj.1 <| le_antisymm
    ((mem_optimal_iff.1 hd).2 c (optimal_subset hc))
    ((mem_optimal_iff.1 hc).2 d (optimal_subset hd))⟩, fun ⟨hd, h⟩ ↦ ?_⟩
  exact mem_optimal_iff.2
    ⟨hd, fun e he ↦ (profile_inj.2 h).trans_le ((mem_optimal_iff.1 hc).2 e he)⟩

/-- A winner is the sole winner iff no other candidate has the same marks. -/
theorem optimal_eq_singleton_iff_of_mem (hc : c ∈ σ.optimal T s) :
    σ.optimal T s = {c} ↔ ∀ d ∈ s, T d = T c → d = c := by
  refine ⟨fun h d hd he ↦ ?_, fun h ↦ Finset.eq_singleton_iff_unique_mem.2 ⟨hc, fun d hd ↦ ?_⟩⟩
  · exact Finset.mem_singleton.1 (h ▸ (mem_optimal_iff_of_mem hc).2 ⟨hd, he⟩)
  · exact h d (optimal_subset hd) ((mem_optimal_iff_of_mem hc).1 hd).2

/-- Among candidates with distinct marks, every ranking has a sole winner. -/
theorem exists_optimal_eq_singleton (h : s.Nonempty) (hinj : Set.InjOn T s)
    (σ : Ranking.Enumeration ι n) : ∃ c ∈ s, σ.optimal T s = {c} := by
  obtain ⟨c, hc⟩ := optimal_nonempty (σ := σ) (T := T) h
  exact ⟨c, optimal_subset hc, (optimal_eq_singleton_iff_of_mem hc).2 fun d hd he ↦
    hinj hd (optimal_subset hc) he⟩

/-- If each candidate violates a constraint of its own once, beyond marks that every candidate
incurs, then a candidate is the sole winner iff its constraint is ranked below the constraints of
the other candidates. -/
theorem optimal_eq_singleton_iff_of_single [DecidableEq ι] {f : C → ι} {g : ι → ℕ}
    (hf : Set.InjOn f s) (hT : ∀ c ∈ s, T c = Pi.single (f c) 1 + g) (hc : c ∈ s) :
    σ.optimal T s = {c} ↔ ∀ d ∈ s, d ≠ c → σ.Dominates (f d) (f c) := by
  rw [optimal_congr_add (T := fun c ↦ Pi.single (f c) 1) hT, optimal_eq_singleton_iff_profile_lt,
    and_iff_right hc]
  refine forall₂_congr fun d hd ↦ imp_congr_right fun hne ↦ ?_
  have hfne : f d ≠ f c := fun h ↦ hne (hf hd hc h)
  refine profile_lt_iff_dominates (fun k ↦ ?_) fun k ↦ ?_ <;>
    simp only [Pi.single_apply] <;> split_ifs <;> simp_all

/-- A candidate is the sole winner under every ranking that extends a relation `R` on the
constraints, such as the Hasse diagram an analysis prints, if against each competitor some
constraint preferring it is `R`-above every constraint preferring the competitor. -/
theorem optimal_eq_singleton_of_rel {R : ι → ι → Prop} (hr : R ≤ σ.Dominates) (hc : c ∈ s)
    (h : ∀ d ∈ s, d ≠ c → ∃ i, T c i < T d i ∧ ∀ j, T d j < T c j → R i j) :
    σ.optimal T s = {c} :=
  optimal_eq_singleton_iff.2 ⟨hc, fun d hd hne ↦
    (h d hd hne).imp fun i ⟨hi, hj⟩ ↦ ⟨hi, fun j hjd ↦ hr i j (hj j hjd)⟩⟩

/-- A candidate that violates every constraint at least as often as a competitor, and some
constraint more often, is *harmonically bounded*: it is optimal under no ranking. -/
theorem notMem_optimal_of_lt (hc : c ∈ s) (hlt : T c < T d) : d ∉ σ.optimal T s :=
  fun hd ↦ ((mem_optimal_iff.1 hd).2 c hc).not_gt (profile_lt_of_lt hlt)

theorem optimal_eq_singleton_of_forall_lt (hc : c ∈ s) (hlt : ∀ d ∈ s, d ≠ c → T c < T d) :
    σ.optimal T s = {c} :=
  optimal_eq_singleton_iff_profile_lt.2 ⟨hc, fun d hd hne ↦ profile_lt_of_lt (hlt d hd hne)⟩

/-- A candidate with no violations wins under every ranking. -/
theorem zero_mem_optimal (hc : c ∈ s) (hzero : T c = 0) : c ∈ σ.optimal T s :=
  mem_optimal_iff.2 ⟨hc, fun _ _ ↦ (profile_eq_zero.2 hzero).trans_le bot_le⟩

/-- If some candidate satisfies every constraint, then every winner under every ranking satisfies
every constraint. -/
theorem eq_zero_of_mem_optimal (hc : c ∈ σ.optimal T s) (hd : d ∈ s) (h0 : T d = 0) :
    T c = 0 :=
  profile_eq_zero.1 <| le_antisymm
    (((mem_optimal_iff.1 hc).2 d hd).trans_eq (profile_eq_zero.2 h0)) bot_le

/-- If the constraints of `U` dominate all other constraints, a candidate that satisfies every
constraint of `U` beats a candidate that violates some constraint of `U`. -/
theorem profile_lt_of_forall_dominates {U : Set ι} (hU : ∀ i ∈ U, ∀ j ∉ U, σ.Dominates i j)
    (hc : ∀ i ∈ U, T c i = 0) {i : ι} (hi : i ∈ U) (hd : T d i ≠ 0) :
    σ.profile T c < σ.profile T d := by
  refine profile_lt_iff_exists_dominates.2
    ⟨i, by rw [hc i hi]; omega, fun j hj ↦ hU i hi j fun hjU ↦ ?_⟩
  simp [hc j hjU] at hj

/-- Optimality transfers along constraint-wise bounds: a candidate `d` of a second candidate set
that violates each constraint no more than a winner `c` of the first is itself a winner, provided
every candidate of the second set violates each constraint at least as much as some candidate of
the first. -/
theorem mem_optimal_of_forall_le {C' : Type*} {T' : Tableau C' ι} {s' : Finset C'} {d : C'}
    (hc : c ∈ σ.optimal T s) (hd : d ∈ s') (hdc : T' d ≤ T c)
    (h : ∀ d' ∈ s', ∃ c' ∈ s, T c' ≤ T' d') : d ∈ σ.optimal T' s' := by
  refine mem_optimal_iff.2 ⟨hd, fun d' hd' ↦ ?_⟩
  obtain ⟨c', hc', hle⟩ := h d' hd'
  exact (σ.profileAddEquiv_monotone hdc).trans <|
    ((mem_optimal_iff.1 hc).2 c' hc').trans (σ.profileAddEquiv_monotone hle)

/-! ### Two candidates -/

/-- Against its only competitor a candidate is the sole winner iff its profile is below the profile
of the competitor. -/
theorem optimal_eq_singleton_iff_pair [DecidableEq C] (hs : s = {c, d}) (hne : c ≠ d) :
    σ.optimal T s = {c} ↔ σ.profile T c < σ.profile T d := by
  simp [optimal_eq_singleton_iff_profile_lt, hs, hne.symm]

/-- Against its only competitor a candidate wins iff its profile is at most the profile of the
competitor. -/
theorem mem_optimal_iff_pair [DecidableEq C] (hs : s = {c, d}) :
    c ∈ σ.optimal T s ↔ ¬ σ.profile T d < σ.profile T c := by
  simp [mem_optimal_iff, hs]

/-- Two candidates with no other competitor both win iff they have the same marks. -/
theorem optimal_eq_pair_iff [DecidableEq C] (hs : s = {c, d}) :
    σ.optimal T s = {c, d} ↔ T c = T d := by
  subst hs
  have base : σ.optimal T {c, d} = {c, d} ↔ σ.profile T c = σ.profile T d := by
    refine ⟨fun h ↦ ?_, fun h ↦ optimal_subset.antisymm fun e he ↦ ?_⟩
    · exact le_antisymm
        ((mem_optimal_iff.1 (h.symm ▸ (by simp : c ∈ ({c, d} : Finset C)))).2 d (by simp))
        ((mem_optimal_iff.1 (h.symm ▸ (by simp : d ∈ ({c, d} : Finset C)))).2 c (by simp))
    · have hle : ∀ x ∈ ({c, d} : Finset C), ∀ y ∈ ({c, d} : Finset C),
          σ.profile T x ≤ σ.profile T y := by simp [h]
      exact mem_optimal_iff.2 ⟨he, fun y hy ↦ hle e he y hy⟩
  rw [base, profile_inj]

/-- If some candidate violates none of the constraints that a ranking puts above its last
constraint, the winners are the candidates that violate none of those constraints and violate the
last constraint least. -/
theorem optimal_eq_argmin_filter [Fintype ι] [DecidableEq ι] {σ : Ranking.Enumeration ι (n + 1)}
    (h : ∃ c ∈ s, ∀ i ≠ σ (Fin.last n), T c i = 0) :
    σ.optimal T s =
      (s.filter fun c ↦ ∀ i ≠ σ (Fin.last n), T c i = 0).argmin (T · (σ (Fin.last n))) := by
  set j := σ (Fin.last n)
  have hr : ∀ i ≠ j, σ.Dominates i j := fun i hi ↦ by
    rw [Ranking.Enumeration.Dominates, Equiv.symm_apply_apply, Fin.lt_last_iff_ne_last]
    exact fun h ↦ hi (σ.symm_apply_eq.1 h)
  obtain ⟨m, hm, hm0⟩ := h
  ext c
  simp only [mem_optimal_iff, ← not_lt, profile_lt_iff_exists_dominates, Finset.mem_argmin,
    Finset.mem_filter, and_imp]
  constructor
  · rintro ⟨hc, hopt⟩
    have hc0 : ∀ i ≠ j, T c i = 0 := fun i hi ↦ by
      by_contra hne
      refine hopt m hm ⟨i, by rw [hm0 i hi]; omega, fun k hk ↦ ?_⟩
      obtain rfl : k = j := by_contra fun hkj ↦ by simp [hm0 k hkj] at hk
      exact hr i hi
    refine ⟨⟨hc, hc0⟩, fun d hd hd0 hlt ↦ hopt d hd ⟨j, hlt, fun k hk ↦ ?_⟩⟩
    obtain rfl | hkj := eq_or_ne k j
    · exact absurd hk hlt.not_gt
    · simp [hd0 k hkj] at hk
  · rintro ⟨⟨hc, hc0⟩, hmin⟩
    refine ⟨hc, fun d hd ⟨i, hi, hdom⟩ ↦ ?_⟩
    obtain rfl : i = j := by_contra fun hij ↦ by simp [hc0 i hij] at hi
    by_cases hd0 : ∀ k ≠ j, T d k = 0
    · exact hmin d hd hd0 hi
    · push Not at hd0
      obtain ⟨k, hk, hpos⟩ := hd0
      exact asymm (hdom k (by rw [hc0 k hk]; omega)) (hr k hk)

/-! ### Winning under some ranking and under every ranking -/

section Bounding

variable [DecidableEq C] [Fintype ι] (hn : Fintype.card ι = n)
include hn

omit [DecidableEq C] in
/-- One candidate beats another under some ranking iff some constraint prefers it. -/
theorem exists_profile_lt_iff :
    (∃ σ : Ranking.Enumeration ι n, σ.profile T c < σ.profile T d) ↔ ∃ i, T c i < T d i := by
  refine ⟨fun ⟨σ, h⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi, -⟩ := profile_lt_iff_exists_dominates.1 h
    exact ⟨i, hi⟩
  · obtain ⟨σ, hσ⟩ := Ranking.Enumeration.exists_forall_dominates i hn
    exact ⟨σ, profile_lt_iff_exists_dominates.2
      ⟨i, hi, fun j hj ↦ hσ j fun hji ↦ (hji ▸ hj).asymm hi⟩⟩

omit [DecidableEq C] in
/-- One candidate beats another under every ranking iff it harmonically bounds the other: its
marks are below the marks of the other in the product order. -/
theorem forall_profile_lt_iff :
    (∀ σ : Ranking.Enumeration ι n, σ.profile T c < σ.profile T d) ↔ T c < T d := by
  refine ⟨fun h ↦ Pi.lt_def.2 ⟨fun i ↦ not_lt.1 fun hi ↦ ?_, ?_⟩, fun h σ ↦ profile_lt_of_lt h⟩
  · obtain ⟨σ, hσ⟩ := (exists_profile_lt_iff hn).2 ⟨i, hi⟩
    exact (h σ).asymm hσ
  · exact (exists_profile_lt_iff hn).1 ⟨_, h (Fintype.equivFinOfCardEq hn).symm⟩

/-- A candidate wins against its only competitor under some ranking iff the competitor does not
harmonically bound it. -/
theorem exists_mem_optimal_iff_pair (hs : s = {c, d}) :
    (∃ σ : Ranking.Enumeration ι n, c ∈ σ.optimal T s) ↔ ¬ T d < T c := by
  rw [← forall_profile_lt_iff hn (T := T) (c := d) (d := c), not_forall]
  exact exists_congr fun σ ↦ mem_optimal_iff_pair hs

/-- A candidate is the sole winner against its only competitor under some ranking iff some
constraint prefers it. -/
theorem exists_optimal_eq_singleton_iff_pair (hs : s = {c, d}) (hne : c ≠ d) :
    (∃ σ : Ranking.Enumeration ι n, σ.optimal T s = {c}) ↔ ∃ i, T c i < T d i := by
  rw [← exists_profile_lt_iff hn (T := T) (c := c) (d := d)]
  exact exists_congr fun σ ↦ optimal_eq_singleton_iff_pair hs hne

omit [DecidableEq C] in
/-- Among candidates that violate each constraint at most once, a candidate wins under some
ranking iff the violations of no candidate are a proper subset of its violations. -/
theorem exists_mem_optimal_iff_minimalFor (h : ∀ d ∈ s, ∀ i, T d i ≤ 1) :
    (∃ σ : Ranking.Enumeration ι n, c ∈ σ.optimal T s) ↔ MinimalFor (· ∈ s) T c := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨optimal_subset hσ, fun d hd hle ↦ by_contra fun hnle ↦ ?_⟩, fun hc ↦ ?_⟩
  · exact notMem_optimal_of_lt hd (lt_of_le_not_ge hle hnle) hσ
  · obtain ⟨σ, hσ⟩ := Ranking.Enumeration.exists_dominates_iff
      (fun i ↦ toLex (T c i, Fintype.equivFinOfCardEq hn i))
      (fun i j hij ↦ (Fintype.equivFinOfCardEq hn).injective (Prod.ext_iff.1 hij).2) hn
    refine ⟨σ, mem_optimal_iff.2 ⟨hc.prop, fun d hd ↦ not_lt.1 fun hlt ↦ ?_⟩⟩
    obtain ⟨i, hi, hdom⟩ := profile_lt_iff_exists_dominates.1 hlt
    obtain ⟨j, hj⟩ : ∃ j, T c j < T d j := by
      by_contra hno
      exact (hc.le_of_le hd fun j ↦ not_lt.1 fun hj ↦ hno ⟨j, hj⟩) i |>.not_gt hi
    have hij : T c i ≤ T c j :=
      (Prod.Lex.toLex_lt_toLex.1 ((hσ i j).1 (hdom j hj))).elim le_of_lt fun h ↦ h.1.le
    have := h d hd j
    omega

end Bounding

end OptimalityTheory.Ranking.Enumeration
