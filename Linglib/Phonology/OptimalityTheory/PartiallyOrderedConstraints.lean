module

public import Linglib.Phonology.OptimalityTheory.Grammar.Measure
public import Linglib.Phonology.OptimalityTheory.ComparativeTableau
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Preorder.Finite

/-!
# Partially ordered constraints

In the model of variation of Kiparsky and Anttila, a grammar is a partial order `r` on the
constraints, and each evaluation uses one of its linear extensions, a total ranking, whose sole
winner is the output. The grammar has a quantitative reading: a candidate that wins under $n$ of
the $t$ linear extensions has probability $n/t$, so that the grammar is the uniform measure on its
linear extensions and the probabilities of the candidates sum to one. The same measure is defined
on the rankings of any `Grammar.Enumeration`, where the probability of a candidate is the fraction
of the rankings of the grammar that satisfy the ERCs of the candidate.

Of two candidates with no other competitor, one is the sole winner iff the ranking strictly
satisfies its ERC against the other, so that the rate of an ERC under a grammar is the rate at
which a candidate wins. The rates are computed for free ranking of all the constraints and for the
stratified hierarchies of Tesar and Smolensky.

## Implementation notes

A candidate is the sole winner iff the ranking satisfies its ERC strictly,
`toLex 0 < toLex (α ∘ σ)`, whereas `ERC.SatisfiedBy` is the weak inequality. The theorems on rates
are stated for the strict inequality, which needs no side condition that some constraint be
non-neutral.

## References

* [kiparsky-1993b]
* [anttila-1997]
* [tesar-smolensky-1995]
* [prince-2002]
* [merchant-riggle-2016]
* [riggle-2010]
-/

@[expose] public section

namespace OptimalityTheory

open Finset MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-! ### The quantitative interpretation

A grammar draws one of its linear extensions uniformly at each evaluation, so that it is the
probability measure `uniformOn ↑(Ranking.Enumeration.linearExtensions r)` on rankings. The
probability that it selects `o` for the input `i` is the measure of `{σ | S.language σ i = {o}}`,
the fraction of the linear extensions with `o` as sole winner. -/

variable {Input Output : Type*}
variable {S : ConstraintSystem Input Output ι} {T : Tableau Output ι}
  {r : ι → ι → Prop} {σ : Ranking.Enumeration ι n} {i : Input} {o o' chosen other : Output}

omit [Fintype ι] [DecidableEq ι] in
/-- If the candidates have pairwise distinct marks, every ranking has a sole winner, so that the
probabilities of the candidates sum to one under any probability measure on rankings, that of a
partially ordered grammar or of stochastic OT. -/
theorem sum_measure_setOf_language_eq_singleton (μ : Measure (Ranking.Enumeration ι n))
    [IsProbabilityMeasure μ]
    (h_ne : (S.gen i).Nonempty) (h_inj : Set.InjOn (S.marks i) (S.gen i)) :
    ∑ o ∈ S.gen i, μ {σ | S.language σ i = {o}} = 1 := by
  rw [← measure_biUnion_finset (f := fun o ↦ {σ | S.language σ i = {o}})
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h h' ↦
        hne (Finset.singleton_injective (h.symm.trans h')))
      fun _ _ ↦ .of_discrete, ← measure_univ (μ := μ)]
  congr 1
  refine Set.eq_univ_of_forall fun σ ↦ ?_
  obtain ⟨o, ho, h⟩ := Ranking.Enumeration.exists_optimal_eq_singleton h_ne h_inj σ
  exact Set.mem_biUnion ho h

/-- If the candidates have pairwise distinct marks, the sole winners partition the linear
extensions of a grammar. -/
theorem sum_card_filter_language_eq_singleton [DecidableEq Output] [DecidableRel r]
    (h_ne : (S.gen i).Nonempty)
    (h_inj : Set.InjOn (S.marks i) (S.gen i)) :
    ∑ o ∈ S.gen i, #{σ ∈ Ranking.Enumeration.linearExtensions (n := n) r | S.language σ i = {o}} =
      #(Ranking.Enumeration.linearExtensions (n := n) r) := by
  classical
  rw [← card_biUnion fun o _ o' _ hne ↦ disjoint_left.2 fun σ h h' ↦
    hne (singleton_injective ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2))]
  congr 1
  ext σ
  simp only [mem_biUnion, mem_filter]
  refine ⟨fun ⟨_, _, hσ, _⟩ ↦ hσ, fun hσ ↦ ?_⟩
  obtain ⟨o, ho, h⟩ := Ranking.Enumeration.exists_optimal_eq_singleton h_ne h_inj σ
  exact ⟨o, ho, hσ, h⟩

theorem card_filter_language_eq_singleton_binary_add [DecidableEq Output] [DecidableRel r]
    {o₁ o₂ : Output}
    (h_two : S.gen i = {o₁, o₂}) (h_ne : o₁ ≠ o₂)
    (h_vp : (S.marks i o₁) ≠ (S.marks i o₂)) :
    #{σ ∈ Ranking.Enumeration.linearExtensions (n := n) r | S.language σ i = {o₁}} +
        #{σ ∈ Ranking.Enumeration.linearExtensions (n := n) r | S.language σ i = {o₂}} =
      #(Ranking.Enumeration.linearExtensions (n := n) r) := by
  have h_inj : Set.InjOn (S.marks i) (S.gen i) := by
    intro o ho o' ho' hvv
    rw [h_two] at ho ho'
    simp only [coe_insert, Set.mem_insert_iff, coe_singleton, Set.mem_singleton_iff] at ho ho'
    rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;>
      first | rfl | exact absurd hvv h_vp | exact absurd hvv.symm h_vp
  have h := sum_card_filter_language_eq_singleton (n := n) (r := r)
    (h_two ▸ insert_nonempty _ _) h_inj
  rwa [h_two, sum_pair h_ne] at h

/-! ### The measure of a grammar

The uniform measure is defined on the rankings of any grammar. If the candidates have pairwise
distinct marks, a candidate is the sole winner under a ranking iff the ranking satisfies its ERC
against each competitor. Its probability is therefore the number of rankings of the grammar that
satisfy those ERCs over the number of all rankings of the grammar, two counts that Riggle calls
r-volumes. -/

section Grammar.Enumeration

open scoped ENNReal

omit [Fintype ι] [DecidableEq ι] in
/-- The probability of a candidate under a grammar is the fraction of the rankings of the grammar
that satisfy the ERCs of the candidate, Anttila's $n/t$ as a ratio of r-volumes. -/
theorem Grammar.Enumeration.uniformOn_extent_language_eq_singleton (G : Grammar.Enumeration ι n)
    (ho : o ∈ S.gen i)
    (hvp : ∀ o' ∈ S.gen i, o' ≠ o → (S.marks i o) ≠ (S.marks i o')) :
    uniformOn G.extent {σ | S.language σ i = {o}} =
      ((G ⊓ .ofWinner (S.marks i) (S.gen i) o).extent.ncard : ℝ≥0∞) / G.extent.ncard := by
  rw [← Grammar.Enumeration.uniformOn_extent]
  congr 1
  ext σ
  exact ConstraintSystem.language_eq_singleton_iff_mem_extent_ofWinner ho hvp

omit [Fintype ι] [DecidableEq ι] in
/-- A grammar predicts a candidate, giving it nonzero probability, iff the candidate wins under
one of its rankings ([anttila-1997]). -/
theorem Grammar.Enumeration.uniformOn_extent_language_eq_singleton_ne_zero_iff
    (G : Grammar.Enumeration ι n) :
    uniformOn G.extent {σ | S.language σ i = {o}} ≠ 0 ↔ ∃ σ ∈ G.extent, S.language σ i = {o} :=
  uniformOn_ne_zero_iff G.extent.toFinite

end Grammar.Enumeration

/-! ### Categorical outcomes -/

omit [Fintype ι] [DecidableEq ι] in
/-- A candidate is the sole winner under every linear extension of a grammar if, against each
competitor, the grammar ranks some constraint that favors the candidate above every constraint
that favors the competitor. -/
theorem Ranking.Enumeration.IsLinearExtension.language_eq_singleton (hσ : σ.IsLinearExtension r)
    (ho : o ∈ S.gen i)
    (h : ∀ o' ∈ S.gen i, o' ≠ o → ∃ w, S.marks i o w < S.marks i o' w ∧
      ∀ l, S.marks i o' l < S.marks i o l → r w l) :
    S.language σ i = {o} :=
  Ranking.Enumeration.optimal_eq_singleton_iff.2 ⟨ho, fun o' ho' hne ↦
    (h o' ho' hne).imp fun w ⟨hw, hl⟩ ↦ ⟨hw, fun l hlt ↦ lt_of_le_of_ne (hσ w l (hl l hlt))
      fun heq ↦ lt_asymm hw (σ.symm.injective heq ▸ hlt)⟩⟩

/-! ### Binary competitions

For a candidate set `{chosen, other}`, the candidate `chosen` is the sole winner under a ranking
iff the ranking strictly satisfies the winner–loser ERC of `chosen` against `other`, that is, iff
the earliest of the constraints active on the pair favors `chosen`. The rates of the ERC are
therefore the rates at which `chosen` wins. Anttila observes accordingly that the tableaux need not
be drawn: the number of freely ranked constraints on each side determines the rate. -/

/-- The constraints *active* on the candidates `o` and `o'` of a tableau are those assigning
them different violations, the non-neutral constraints of the winner–loser ERC of `o` against
`o'`. An inactive constraint cannot affect the competition ([anttila-1997]). -/
def active (T : Tableau Output ι) (o o' : Output) : Finset ι :=
  (ercOfProfiles (T o) (T o')).support

/-- The constraints *favoring* `o` over `o'` are those assigning `o` strictly fewer violations,
the winner-preferring constraints of the winner–loser ERC of `o` against `o'`. -/
def favoring (T : Tableau Output ι) (o o' : Output) : Finset ι :=
  (ercOfProfiles (T o) (T o')).W

omit [DecidableEq ι] in
@[simp] theorem mem_active {c : ι} : c ∈ active T o o' ↔ T o c ≠ T o' c :=
  mem_support_ercOfProfiles

omit [DecidableEq ι] in
@[simp] theorem mem_favoring {c : ι} : c ∈ favoring T o o' ↔ T o c < T o' c :=
  mem_W_ercOfProfiles

omit [DecidableEq ι] in
theorem favoring_subset_active : favoring T o o' ⊆ active T o o' :=
  ERC.W_subset_support

variable [DecidableEq Output]

omit [Fintype ι] [DecidableEq ι] in
/-- The candidate `chosen` is the sole winner among the candidates `{chosen, other}` under a
ranking iff the ranking strictly satisfies the winner–loser ERC of `chosen` against `other`. -/
theorem language_eq_singleton_binary_iff_lex_pos (h_two : S.gen i = {chosen, other})
    (h_ne : chosen ≠ other)
    (σ : Ranking.Enumeration ι n) :
    S.language σ i = {chosen} ↔
      toLex 0 < toLex (ercOfProfiles (S.marks i chosen) (S.marks i other) ∘ σ) :=
  (Ranking.Enumeration.optimal_eq_singleton_iff_pair h_two h_ne).trans
    (lex_pos_ercOfProfiles_iff_lt σ (S.marks i chosen) (S.marks i other)).symm

omit [DecidableEq ι] in
/-- The candidate `chosen` is the sole winner among the candidates `{chosen, other}` under a
ranking iff the earliest constraint active on the pair favors `chosen`. -/
theorem language_eq_singleton_binary_iff_exists_favoring_isMinOn
    (h_two : S.gen i = {chosen, other}) (h_ne : chosen ≠ other) (σ : Ranking.Enumeration ι n) :
    S.language σ i = {chosen} ↔
      ∃ x ∈ favoring (S.marks i) chosen other, IsMinOn σ.symm (active (S.marks i) chosen other) x :=
  (language_eq_singleton_binary_iff_lex_pos h_two h_ne σ).trans ERC.lex_pos_iff_exists_isMinOn

/-- If a grammar ranks a set `D` of active constraints above the other active constraints, and
its automorphisms preserving `D` act transitively on `D`, then the number of linear extensions
under which `chosen` is the sole winner, times `|D|`, is the number of all linear extensions times
`|favoring ∩ D|`. -/
theorem card_filter_language_eq_singleton_mul_card [DecidableRel r] {D : Finset ι}
    (h_two : S.gen i = {chosen, other}) (h_ne : chosen ≠ other)
    (hD : D ⊆ active (S.marks i) chosen other)
    (h_lead : ∀ a ∈ active (S.marks i) chosen other, a ∉ D → ∃ d ∈ D, r d a)
    (h_aut : ∀ d ∈ D, ∀ d' ∈ D, ∃ g : Equiv.Perm ι,
      g d = d' ∧ (∀ z, g z ∈ D ↔ z ∈ D) ∧ g ⁻¹'o r = r) :
    #{σ ∈ Ranking.Enumeration.linearExtensions (n := n) r | S.language σ i = {chosen}} * #D =
      #(Ranking.Enumeration.linearExtensions
          (n := n) r) * #(favoring (S.marks i) chosen other ∩ D) := by
  rw [filter_congr fun σ _ ↦ language_eq_singleton_binary_iff_lex_pos h_two h_ne σ]
  exact ERC.card_filter_lex_pos_mul_card hD h_lead h_aut

/-- Under the same hypotheses, `chosen` is the sole winner with probability `|favoring ∩ D| / |D|`
under the uniform measure on the linear extensions. -/
theorem uniformOn_real_language_eq_singleton_binary [IsPartialOrder ι r] [DecidableRel r]
    {D : Finset ι} (h_two : S.gen i = {chosen, other}) (h_ne : chosen ≠ other)
    (hD : D ⊆ active (S.marks i) chosen other)
    (h_lead : ∀ a ∈ active (S.marks i) chosen other, a ∉ D → ∃ d ∈ D, r d a)
    (h_aut : ∀ d ∈ D, ∀ d' ∈ D, ∃ g : Equiv.Perm ι,
      g d = d' ∧ (∀ z, g z ∈ D ↔ z ∈ D) ∧ g ⁻¹'o r = r)
    (hn : Fintype.card ι = n := by simp) :
    (uniformOn ((Ranking.Enumeration.linearExtensions r : Finset (Ranking.Enumeration ι n)) : Set
        (Ranking.Enumeration ι n))).real
        {σ | S.language σ i = {chosen}} =
      (#(favoring (S.marks i) chosen other ∩ D) : ℝ) / #D := by
  have h : {σ | S.language σ i = {chosen}} =
      {σ : Ranking.Enumeration ι n |
        toLex 0 < toLex (ercOfProfiles (S.marks i chosen) (S.marks i other) ∘ σ)} :=
    Set.ext fun σ ↦ language_eq_singleton_binary_iff_lex_pos h_two h_ne σ
  rw [h]
  exact ERC.uniformOn_real_lex_pos hD h_lead h_aut hn

/-- Under the discrete grammar, of which every ranking is a linear extension, `chosen` is the
sole winner with probability `|favoring| / |active|` under the uniform measure on rankings, the
r-volume of a candidate of a pair in [riggle-2010]. -/
theorem uniformOn_real_language_eq_singleton_discrete_binary
    (h_two : S.gen i = {chosen, other}) (h_ne : chosen ≠ other)
    (hn : Fintype.card ι = n := by simp) :
    (uniformOn (Set.univ : Set (Ranking.Enumeration ι n))).real {σ | S.language σ i = {chosen}} =
      (#(favoring (S.marks i) chosen other) : ℝ) / #(active (S.marks i) chosen other) := by
  have h := uniformOn_real_language_eq_singleton_binary (r := (· = ·)) (hn := hn) h_two h_ne
    Subset.rfl
    (fun a ha h ↦ absurd ha h) fun d hd d' hd' ↦
      ⟨Equiv.swap d d', Equiv.swap_apply_left d d', Equiv.Perm.swap_apply_mem_iff hd hd', by
        ext a b
        exact (Equiv.swap d d').injective.eq_iff⟩
  rwa [Ranking.Enumeration.linearExtensions_eq, coe_univ,
    inter_eq_left.2 favoring_subset_active] at h

section Stratified

variable {s : ℕ} {stratumOf : ι → Fin s} {inner : ι → ι → Prop} {k : Fin s}

/-- A competition between two candidates that tie on every stratum before `k` is decided within
stratum `k`. For `Dₖ` the active constraints of stratum `k`, the number of linear extensions of a
stratified grammar under which `chosen` is the sole winner, times `|Dₖ|`, is the number of all
linear extensions times `|favoring ∩ Dₖ|`. The later strata, and any inner order on them, do not
enter the count. -/
theorem card_filter_language_eq_singleton_stratified_binary [IsPartialOrder ι inner]
    [DecidableRel inner]
    (h_two : S.gen i = {chosen, other}) (h_ne : chosen ≠ other)
    (h_triv : ∀ a b, stratumOf a = k → stratumOf b = k → inner a b → a = b)
    (h_tie : ∀ c, stratumOf c < k → S.marks i chosen c = S.marks i other c)
    (h_dec : ((active (S.marks i) chosen other).filter (stratumOf · = k)).Nonempty) :
    #{σ ∈ Ranking.Enumeration.linearExtensions (n := n) (stratified stratumOf inner) |
        S.language σ i = {chosen}} *
        #((active (S.marks i) chosen other).filter (stratumOf · = k)) =
      #(Ranking.Enumeration.linearExtensions (n := n) (stratified stratumOf inner)) *
        #(favoring (S.marks i) chosen other ∩
          (active (S.marks i) chosen other).filter (stratumOf · = k)) := by
  obtain ⟨d, hd⟩ := h_dec
  refine card_filter_language_eq_singleton_mul_card h_two h_ne (filter_subset _ _)
    (fun a ha haD ↦ ?_)
    fun d hd d' hd' ↦ ⟨Equiv.swap d d', Equiv.swap_apply_left d d',
      Equiv.Perm.swap_apply_mem_iff hd hd',
      swap_preimage_stratified h_triv (mem_filter.1 hd).2 (mem_filter.1 hd').2⟩
  refine ⟨d, hd, stratified_iff.2 (.inl ?_)⟩
  rw [(mem_filter.1 hd).2]
  exact lt_of_le_of_ne (not_lt.1 fun hlt ↦ mem_active.1 ha (h_tie a hlt))
    fun hk ↦ haD (mem_filter.2 ⟨ha, hk.symm⟩)

/-- Under a stratified grammar, `chosen` is the sole winner with probability
`|favoring ∩ Dₖ| / |Dₖ|` under the uniform measure on the linear extensions, for `Dₖ` the active
constraints of the deciding stratum `k`. -/
theorem uniformOn_real_language_eq_singleton_stratified_binary [IsPartialOrder ι inner]
    [DecidableRel inner] (h_two : S.gen i = {chosen, other}) (h_ne : chosen ≠ other)
    (h_triv : ∀ a b, stratumOf a = k → stratumOf b = k → inner a b → a = b)
    (h_tie : ∀ c, stratumOf c < k → S.marks i chosen c = S.marks i other c)
    (h_dec : ((active (S.marks i) chosen other).filter (stratumOf · = k)).Nonempty)
    (hn : Fintype.card ι = n := by simp) :
    (uniformOn ((Ranking.Enumeration.linearExtensions (stratified stratumOf inner) :
      Finset (Ranking.Enumeration ι n)) : Set (Ranking.Enumeration ι n))).real
        {σ | S.language σ i = {chosen}} =
      (#(favoring (S.marks i) chosen other ∩
          (active (S.marks i) chosen other).filter (stratumOf · = k)) : ℝ) /
        #((active (S.marks i) chosen other).filter (stratumOf · = k)) := by
  rw [uniformOn_finset_real_setOf, div_eq_div_iff
    (by exact_mod_cast (Ranking.Enumeration.linearExtensions_nonempty _ hn).card_pos.ne')
    (by exact_mod_cast h_dec.card_pos.ne')]
  exact_mod_cast
    (card_filter_language_eq_singleton_stratified_binary h_two h_ne h_triv h_tie h_dec).trans
    (Nat.mul_comm _ _)

omit [Fintype ι] [DecidableEq Output] [DecidableEq ι] in
/-- Under a stratified grammar a candidate is the sole winner if, against each competitor, the
two tie on every stratum before a stratum on which the candidate has no more violations of any
constraint and fewer violations of some constraint. -/
theorem language_eq_singleton_stratified_of_dominates
    (hσ : σ.IsLinearExtension (stratified stratumOf inner)) (ho : o ∈ S.gen i)
    (h : ∀ o' ∈ S.gen i, o' ≠ o → ∃ k : Fin s,
      (∀ c, stratumOf c < k → S.marks i o c = S.marks i o' c) ∧
      (∀ c, stratumOf c = k → S.marks i o c ≤ S.marks i o' c) ∧
      ∃ c, stratumOf c = k ∧ S.marks i o c < S.marks i o' c) :
    S.language σ i = {o} :=
  hσ.language_eq_singleton ho fun o' ho' hne ↦ by
    obtain ⟨k, h_tie, h_le, x, hxk, hx⟩ := h o' ho' hne
    refine ⟨x, hx, fun l hl ↦ stratified_iff.2 (.inl ?_)⟩
    rw [hxk]
    exact lt_of_le_of_ne (not_lt.1 fun hlt ↦ hl.ne' (h_tie l hlt)) fun hk ↦
      (h_le l hk.symm).not_gt hl

omit [Fintype ι] [DecidableEq ι] in
/-- The marks of a candidate arranged by stratum: the `k`th component keeps the violations of the
constraints of stratum `k`. Components are compared in the product order and the strata
lexicographically, so marks add and the comparison is preserved by adding marks. -/
def stratalMarks (stratumOf : ι → Fin s) : (ι → ℕ) →+ Lex (Fin s → ι → ℕ) where
  toFun m := toLex fun k c ↦ if stratumOf c = k then m c else 0
  map_zero' := congrArg toLex (funext₂ fun _ _ ↦ ite_self 0)
  map_add' m m' := congrArg toLex (funext₂ fun k c ↦ by
    by_cases h : stratumOf c = k <;> simp [h])

omit [Fintype ι] [DecidableEq ι] in
/-- The stratal marks of `m` are below the stratal marks of `m'` iff `m` and `m'` tie on every
stratum before a stratum on which `m` has no more violations of any constraint and fewer
violations of some constraint. -/
theorem stratalMarks_lt_stratalMarks_iff {m m' : ι → ℕ} :
    stratalMarks stratumOf m < stratalMarks stratumOf m' ↔ ∃ k : Fin s,
      (∀ c, stratumOf c < k → m c = m' c) ∧ (∀ c, stratumOf c = k → m c ≤ m' c) ∧
        ∃ c, stratumOf c = k ∧ m c < m' c := by
  change (∃ k : Fin s, (∀ j < k, (fun c ↦ if stratumOf c = j then m c else 0) =
      fun c ↦ if stratumOf c = j then m' c else 0) ∧
    (fun c ↦ if stratumOf c = k then m c else 0) <
      fun c ↦ if stratumOf c = k then m' c else 0) ↔ _
  refine exists_congr fun k ↦ and_congr ⟨fun h c hc ↦ ?_, fun h j hj ↦ ?_⟩ ?_
  · simpa using congrFun (h _ hc) c
  · funext c
    by_cases hcj : stratumOf c = j
    · simp [hcj, h c (hcj ▸ hj)]
    · simp [hcj]
  · rw [Pi.lt_def]
    refine and_congr ⟨fun h c hc ↦ by simpa [hc] using h c, fun h c ↦ ?_⟩
      (exists_congr fun c ↦ ?_)
    · by_cases hc : stratumOf c = k
      · simpa [hc] using h c hc
      · simp [hc]
    · by_cases hc : stratumOf c = k <;> simp [hc]

/-- Stratal domination as a computation, for checking a tableau by evaluation. Among the `fuel`
strata from the `i`th on, at the first on which the candidates `c` and `d` differ on a constraint
of the list `cons`, `c` has no more violations than `d` of any of its constraints. -/
def Tableau.dominatesFrom {C : Type*} (T : Tableau C ι) (stratumOf : ι → Fin s) (cons : List ι)
    (c d : C) : ℕ → ℕ → Bool
  | _, 0 => false
  | i, fuel + 1 =>
    if cons.all fun x ↦ (stratumOf x : ℕ) != i || T c x == T d x then
      T.dominatesFrom stratumOf cons c d (i + 1) fuel
    else cons.all fun x ↦ (stratumOf x : ℕ) != i || decide (T c x ≤ T d x)

omit [Fintype ι] [DecidableEq ι] in
theorem Tableau.exists_of_dominatesFrom {C : Type*} {T : Tableau C ι} {cons : List ι} {c d : C}
    (hcons : ∀ x, x ∈ cons) {i fuel : ℕ} (hs : i + fuel ≤ s)
    (htie : ∀ x, (stratumOf x : ℕ) < i → T c x = T d x)
    (h : T.dominatesFrom stratumOf cons c d i fuel = true) :
    ∃ k : Fin s, (∀ x, stratumOf x < k → T c x = T d x) ∧
      (∀ x, stratumOf x = k → T c x ≤ T d x) ∧ ∃ x, stratumOf x = k ∧ T c x < T d x := by
  induction fuel generalizing i with
  | zero => cases h
  | succ fuel ih =>
    rw [Tableau.dominatesFrom] at h
    split_ifs at h with hall
    · refine ih (by omega) (fun x hx ↦ ?_) h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
      · exact htie x hx
      · simpa [hx] using List.all_eq_true.1 hall x (hcons x)
    · obtain ⟨x, -, hx⟩ : ∃ x ∈ cons, ¬((stratumOf x : ℕ) != i || T c x == T d x) = true := by
        simpa using hall
      have hle (y : ι) (hy : (stratumOf y : ℕ) = i) : T c y ≤ T d y := by
        simpa [hy] using List.all_eq_true.1 h y (hcons y)
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, not_not] at hx
      refine ⟨⟨i, by omega⟩, fun y hy ↦ htie y hy, fun y hy ↦ hle y (congrArg Fin.val hy),
        x, Fin.ext hx.1, lt_of_le_of_ne (hle x hx.1) hx.2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The computation of stratal domination is sound: if it succeeds on a list of all the
constraints, the stratal marks of the first candidate are below the stratal marks of the
second. -/
theorem Tableau.stratalMarks_lt_of_dominatesFrom {C : Type*} {T : Tableau C ι} {cons : List ι}
    {c d : C} (hcons : ∀ x, x ∈ cons) (h : T.dominatesFrom stratumOf cons c d 0 s = true) :
    stratalMarks stratumOf (T c) < stratalMarks stratumOf (T d) :=
  stratalMarks_lt_stratalMarks_iff.2 <| Tableau.exists_of_dominatesFrom hcons (Nat.zero_add s).le
    (fun _ hx ↦ absurd hx (Nat.not_lt_zero _)) h

omit [DecidableEq Output] in
/-- Under a stratified grammar, a candidate whose stratal marks are below the stratal marks of
every competitor is the sole winner with probability one. -/
theorem uniformOn_language_eq_singleton_stratified_eq_one [IsPartialOrder ι inner]
    [DecidableRel inner]
    (ho : o ∈ S.gen i)
    (h : ∀ o' ∈ S.gen i, o' ≠ o → ∃ k : Fin s,
      (∀ c, stratumOf c < k → S.marks i o c = S.marks i o' c) ∧
      (∀ c, stratumOf c = k → S.marks i o c ≤ S.marks i o' c) ∧
      ∃ c, stratumOf c = k ∧ S.marks i o c < S.marks i o' c)
    (hn : Fintype.card ι = n := by simp) :
    uniformOn ((Ranking.Enumeration.linearExtensions (stratified stratumOf inner) : Finset
        (Ranking.Enumeration ι n)) :
      Set (Ranking.Enumeration ι n)) {σ | S.language σ i = {o}} = 1 :=
  uniformOn_eq_one_of (Set.toFinite _)
      (Ranking.Enumeration.linearExtensions_nonempty _ hn) fun _ hσ ↦
    language_eq_singleton_stratified_of_dominates
      (Ranking.Enumeration.mem_linearExtensions.1 (mem_coe.1 hσ)) ho h

end Stratified

end OptimalityTheory
