module

public import Linglib.Syntax.DependencyGrammar.TreeCatena
public import Linglib.Core.Order.ParentMap
public import Linglib.Syntax.WordOrder.ArcLength
public import Linglib.Morphology.Word.Basic
public import Linglib.Syntax.WordOrder.Harmony
public import Linglib.Syntax.WordOrder.DirectionPattern
public import Linglib.Syntax.WordOrder.Linearization
public import Linglib.Syntax.WordOrder.PatternWeight
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn

/-!
# Jing, Blasi and Bickel (2022): Dependency-length minimization and its limits: A possible role for a probabilistic version of the final-over-final condition

A two-dependency catena is a dependency together with a dependency of its dependent
(hierarchical) or two dependencies of one head (parallel). It is harmonic in a linearization when
its two dependencies point the same way. The DLM score of a sentence is the probability that a
baseline relinearization of its tree has longer catenae.

Mirroring a linearization keeps the harmonic catenae and the score, and exchanges the head-final
pairs with the head-initial ones. Under a law invariant under mirroring, such as one weighting
dependency length alone, the score has the same distribution at $k$ head-final pairs as at $k$
head-initial pairs. A score falling with head-finality needs a cause that sees direction.

A probabilistic final-over-final condition is a penalty on every catena that is final over
initial. Under a proper penalty a hierarchical catena is less often harmonic when its lower
dependency is head-final, and two dependents of a head that is itself a dependent pile up before
the head more often than after it. The first of these holds at each hierarchical catena of a
sentence whose dependencies have independent directions, provided that none of them is head-final
more often than head-initial. The proviso is needed: where a head-final order of the upper
dependency is frequent enough, the asymmetry is reversed.

A penalty on final over initial is a penalty on disharmony with other proportions of the two
directions. Independent directions under the first penalty have the law of independent directions
with other proportions under the second. Each dependency becomes less often head-final for every
dependent of its dependent, and more often if its head is itself a dependent. The condition thus
contributes no interaction between heads beyond harmony. The penalty depends on directions alone,
so it relates the score to head-finality only through the frequencies of the patterns of
directions. At each pattern the score has the distribution it has at the reversed pattern. In
particular a sentence whose dependencies are all head-final scores like one whose dependencies are
all head-initial.

In free word order a verb with two adverbs under a higher verb is less often in its shorter order
at two head-final dependencies than at one. For a noun with two adjectives, one of them modified
by an adverb, the dependencies of the noun are more often at their shortest when both adjectives
precede it than when both follow it.

## Implementation notes

* A sentence is a linearization `σ` of a tree `G`, the graph `(Digraph.hasse α).comap σ.symm`: catenae and their
  head–dependent pairs are read off `G`, directions and lengths off `σ`. Only dependencies
  between verbs, nouns, adjectives and adverbs are measured, at distances counting every word;
  on catenae covering every arc the length is the total dependency length.
* `dlm` is the exact probability under any baseline law, of which 100 baseline samples give an
  estimate; `fig2a` is one sample.
* The probabilistic condition is modelled by a density: each final-over-initial catena multiplies
  the weight of a linearization by `ε`, starting from a mirror-invariant law. The results are
  about linearizations of one tree. The comparison of hierarchical catenae at full head-finality
  survives pooling over sentences, since it equates probabilities and not only conditional ones.
  For parallel catenae a pool can contain different trees on the two sides.
* The model drops both restrictions of Biberauer, Holmberg and Roberts, that the two heads lie in
  one extended projection and share their value of ±V.
* The three baselines linearize a sentence in one way and differ in the law of the directions:
  independent fair choices for free word order, independent choices with the proportion of each
  relation in the language for the baseline used in the paper, and the observed directions for
  fixed head positions. Dependents on one side of a head are ordered at random, taken here to mean
  uniformly. The results on the trees of Table 3 are for free word order.
* The reduction to harmony takes the penalty as a square, since one final-over-initial catena
  counts twice in the identity between the two penalties.
* The symmetry argument is the one Roberts makes against harmony as the source of the condition,
  in his chapter of the book of Sheehan, Biberauer, Roberts and Holmberg, whose chapter by
  Sheehan weighs the parsing accounts of the condition.

## TODO

* Words outside the four categories, which the baselines keep in place.
* The asymmetry on an arbitrary tree when some dependencies are head-final more often than not.
* Behaghel's law against nested ordering: the second is mirror-symmetric and the first is not.

## References

* [jing-blasi-bickel-2022]
* [biberauer-holmberg-roberts-2014]
* [sheehan-biberauer-roberts-holmberg-2017]
* [sheehan-2017b]
-/

@[expose] public section

namespace JingBlasiBickel2022

open DependencyGrammar WordOrder MeasureTheory ProbabilityTheory Finset Relation
open scoped ENNReal Nat

local instance {α : Type*} {k : ℕ} : MeasurableSpace (Arrangement α k) := ⊤

local instance {α : Type*} {k : ℕ} : DiscreteMeasurableSpace (Arrangement α k) := ⟨fun _ ↦ trivial⟩

variable {n : ℕ} {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
  [DecidableRel (α := α) (· ⋖ ·)]



/-! ### Two-dependency catenae, §2.2 -/

/-- The parallel two-dependency catenae of `G`: two arcs out of one head, each pair counted once,
with the first dependent the earlier one in `τ`. -/
def parallel (τ : Arrangement α n) :
    Finset ((α × α) × (α × α)) :=
  {x ∈ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs | x.1.1 = x.2.1 ∧ τ x.1.2 < τ x.2.2}

-- §2.2: the catenae of three words are the hierarchical and the parallel ones
theorem isCatena_iff_of_card_eq_three [PredOrder α] (τ : Arrangement α n) {s : Finset α} (hs : #s = 3) :
    IsCatena (s : Set α) ↔ ∃ x ∈ (Digraph.hasse α).consecutiveArcs ∪ parallel τ,
      ({x.1.1, x.1.2, x.2.2} : Finset α) = s := by
  simp only [Digraph.consecutiveArcs, parallel, mem_union, mem_filter, mem_product,
    Digraph.mem_arcs, Digraph.hasse_Adj]
  constructor
  · rw [isCatena_iff_card_arcs, hs, show 3 = 2 + 1 from rfl, Nat.add_right_cancel_iff,
      card_eq_two]
    rintro ⟨⟨a, b⟩, ⟨c, d⟩, hne, h⟩
    have hp : (a, b) ∈ ({(a, b), (c, d)} : Finset (α × α)) := by simp
    have hq : (c, d) ∈ ({(a, b), (c, d)} : Finset (α × α)) := by simp
    simp only [← h, mem_filter, Digraph.mem_arcs, Digraph.hasse_Adj] at hp hq
    obtain ⟨hab, ha, hb⟩ := hp
    obtain ⟨hcd, hc, hd⟩ := hq
    have hbd : b ≠ d := fun e ↦ hne (Prod.ext (hab.pred_eq.symm.trans ((congrArg _ e).trans hcd.pred_eq)) e)
    have hab' := hab.ne
    have hcd' := hcd.ne
    have key {x y z : α} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hxy : x ≠ y) (hxz : x ≠ z)
        (hyz : y ≠ z) : ({x, y, z} : Finset α) = s :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hy, hz])
        (by rw [hs, card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩])
    by_cases hac : a = c
    · subst hac
      rcases lt_or_gt_of_ne (τ.injective.ne hbd) with h | h
      · exact ⟨((a, b), (a, d)), .inr ⟨⟨hab, hcd⟩, rfl, h⟩,
          key ha hb hd hab' hcd' hbd⟩
      · exact ⟨((a, d), (a, b)), .inr ⟨⟨hcd, hab⟩, rfl, h⟩,
          key ha hd hb hcd' hab' hbd.symm⟩
    by_cases hbc : b = c
    · subst hbc
      exact ⟨((a, b), (b, d)), .inl ⟨⟨hab, hcd⟩, rfl⟩, key ha hb hd hac
        (hab.lt.trans hcd.lt).ne hcd'⟩
    by_cases hda : d = a
    · subst hda
      exact ⟨((c, d), (d, b)), .inl ⟨⟨hcd, hab⟩, rfl⟩, key hc hd hb hcd'
        (Ne.symm hbc) hab'⟩
    · have hd' := hd
      rw [← key ha hb hc hab' hac hbc] at hd'
      simp [hda, hbd.symm, hcd'.symm] at hd'
  · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hx, rfl⟩
    obtain ⟨⟨hab, hcd⟩, h⟩ : (a ⋖ b ∧ c ⋖ d) ∧ (b = c ∨ a = c) := by
      dsimp only at hx
      tauto
    clear hx hs
    have had : a < d := h.elim (fun e ↦ hab.lt.trans (e ▸ hcd.lt)) fun e ↦ e ▸ hcd.lt
    refine isCatena_iff_existsUnique.2 ⟨a, ⟨by simp, fun u hu h' ↦ ?_⟩, fun v ⟨hv, h'⟩ ↦ ?_⟩
    · obtain rfl | rfl | rfl := by simpa using hu
      exacts [h'.ne rfl, hab.lt.not_gt h'.lt, had.not_gt h'.lt]
    · obtain rfl | rfl | rfl := by simpa using hv
      · rfl
      · exact (h' a (by simp) hab).elim
      · exact (h' c (by obtain rfl | rfl := h <;> simp) hcd).elim

/-! ### Harmony, head-finality, length and the DLM score -/

section Measures

variable (σ : Arrangement α n) (C : Finset ((α × α) × (α × α)))
  (x : (α × α) × (α × α))

/-- The directions in `σ` of the two arcs of a catena. -/
def directions : HeadDirection × HeadDirection :=
  (σ.pattern x.1, σ.pattern x.2)

/-- A catena is harmonic in `σ` when its two arcs have one direction. -/
def IsHarmonic : Prop := (directions σ x).1 = (directions σ x).2

instance : Decidable (IsHarmonic σ x) := inferInstanceAs (Decidable (_ = _))

/-- The head–dependent pairs of the catenae `C`. -/
def pairs : Finset (α × α) := C.image Prod.fst ∪ C.image Prod.snd

/-- The catenae of `C` that are harmonic in `σ`. -/
def harmonic : Finset ((α × α) × (α × α)) := {y ∈ C | IsHarmonic σ y}

/-- The pairs of `C` with direction `d` in `σ`. -/
def pairsIn (d : HeadDirection) : Finset (α × α) :=
  {p ∈ pairs C | σ.headDirection p.1 p.2 = d}

/-- The summed length in `σ` of the pairs of `C`. -/
def length : ℕ := ∑ p ∈ pairs C, Nat.dist (σ p.1) (σ p.2)

/-- §2.4: the DLM score of `σ` against the baseline law `ν`, the probability of a baseline
linearization in which the pairs of `C` are strictly longer. -/
noncomputable def dlm (ν : Measure (Arrangement α n)) : ℝ≥0∞ :=
  ν {τ | length σ C < length τ C}

variable {σ C x}

private theorem ne_of_mem_arcs {p : α × α} (hp : p ∈ (Digraph.hasse α).arcs) :
    p.1 ≠ p.2 := (Digraph.mem_arcs.1 hp).ne

theorem directions_mirror (hx : x ∈ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) :
    directions σ.mirror x = (directions σ x).map .swap .swap := by
  have hx := mem_product.1 hx
  simp [directions, Arrangement.headDirection_mirror (ne_of_mem_arcs hx.1),
    Arrangement.headDirection_mirror (ne_of_mem_arcs hx.2)]

private theorem mem_arcs_of_mem_pairs (hC : C ⊆ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) {p : α × α}
    (hp : p ∈ pairs C) : p ∈ (Digraph.hasse α).arcs := by
  simp only [pairs, mem_union, mem_image] at hp
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  exacts [(mem_product.1 (hC hx)).1, (mem_product.1 (hC hx)).2]

-- mirroring keeps the harmonic catenae
theorem harmonic_mirror (hC : C ⊆ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) :
    harmonic σ.mirror C = harmonic σ C :=
  filter_congr fun _ hy ↦ by
    rw [IsHarmonic, IsHarmonic, directions_mirror (hC hy)]
    exact HeadDirection.swap_injective.eq_iff

-- mirroring exchanges the head-final and the head-initial pairs
theorem pairsIn_mirror (hC : C ⊆ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) (d : HeadDirection) :
    pairsIn σ.mirror C d = pairsIn σ C d.swap :=
  filter_congr fun p hp ↦ by
    rw [Arrangement.headDirection_mirror (ne_of_mem_arcs (mem_arcs_of_mem_pairs hC hp)),
      HeadDirection.swap_eq_iff_eq_swap]

@[simp] theorem length_mirror : length σ.mirror C = length σ C :=
  sum_congr rfl fun p _ ↦ by simp only [Arrangement.mirror_apply, Fin.dist_rev_rev]

-- mirroring keeps the DLM score against any baseline
@[simp] theorem dlm_mirror (ν : Measure (Arrangement α n)) :
    dlm σ.mirror C ν = dlm σ C ν := by
  simp only [dlm, length_mirror]

-- a longer linearization has no higher score
theorem dlm_anti {τ : Arrangement α n} (h : length σ C ≤ length τ C)
    (ν : Measure (Arrangement α n)) : dlm τ C ν ≤ dlm σ C ν :=
  measure_mono fun _ hρ ↦ h.trans_lt hρ

-- §2.4: the score is the same against a mirrored baseline
theorem dlm_map_mirror (ν : Measure (Arrangement α n)) :
    dlm σ C (ν.map Arrangement.mirror) = dlm σ C ν := by
  rw [dlm, dlm, Measure.map_apply .of_discrete .of_discrete]
  congr 1
  ext τ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, length_mirror]

-- on catenae covering every arc, the length is the total dependency length
theorem length_eq_totalLength (hC : pairs C = (Digraph.hasse α).arcs) : length σ C =
    ((Digraph.hasse α).comap σ.symm).totalLength := by
  rw [Digraph.totalLength_comap_symm_eq_sum, length, hC]
  simp only [Digraph.arcs, Digraph.outNeighborFinset, sum_filter, Fintype.sum_prod_type]

end Measures

/-! ### Figures 1 and 2a, §§2.1–2.4 -/

/-- §2.1: verbs, nouns, adjectives and adverbs, the categories whose dependencies are
measured. -/
def IsLexical (w : Word) : Prop :=
  w.cat = .VERB ∨ w.cat = .NOUN ∨ w.cat = .ADJ ∨ w.cat = .ADV

instance : DecidablePred IsLexical := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The catenae of `C` whose words are lexical. -/
def lexical (words : α → Word) (C : Finset ((α × α) × (α × α))) :
    Finset ((α × α) × (α × α)) :=
  {x ∈ C | (IsLexical (words x.1.1) ∧ IsLexical (words x.1.2)) ∧
    IsLexical (words x.2.1) ∧ IsLexical (words x.2.2)}

/-- The words of Figure 1: *We certainly fit into certain parts of the article*. -/
def fig1Words : Fin 9 → Word :=
  ![⟨"We", .PRON, .of⟩, ⟨"certainly", .ADV, .of⟩, ⟨"fit", .VERB, .of⟩, ⟨"into", .ADP, .of⟩,
    ⟨"certain", .ADJ, .of⟩, ⟨"parts", .NOUN, .of⟩, ⟨"of", .ADP, .of⟩, ⟨"the", .DET, .of⟩,
    ⟨"article", .NOUN, .of⟩]

/-- The tree of Figure 1. -/
abbrev fig1 : ParentMap (Fin 9) := ⟨![2, 2, 2, 5, 5, 2, 8, 8, 5], 2, by decide⟩

/-- The hierarchical catenae of lexical words in Figure 1. -/
abbrev fig1Hierarchical := lexical (fig1Words ∘ fig1.equiv) (Digraph.hasse fig1).consecutiveArcs

/-- The parallel catenae of lexical words in Figure 1. -/
abbrev fig1Parallel := lexical (fig1Words ∘ fig1.equiv) (parallel fig1.equiv)

-- Table 2: in Figure 1 the two catenae.consecutiveArcs, one of them harmonic, have three pairs of
-- summed length 7, one of them head-final, and the two parallel catenae, neither harmonic, have
-- four pairs of summed length 8, two of them head-final.
theorem table2 :
    (#fig1Hierarchical, #(harmonic fig1.equiv fig1Hierarchical), #(pairs fig1Hierarchical),
        length fig1.equiv fig1Hierarchical, #(pairsIn fig1.equiv fig1Hierarchical .headFinal)) =
          (2, 1, 3, 7, 1) ∧
      (#fig1Parallel, #(harmonic fig1.equiv fig1Parallel), #(pairs fig1Parallel),
        length fig1.equiv fig1Parallel, #(pairsIn fig1.equiv fig1Parallel .headFinal)) =
          (2, 0, 4, 8, 2) := by
  decide

/-- Figure 2a: *We fit certainly into certain of the article parts*, a linearization of the tree
of Figure 1 drawn by a baseline. -/
def fig2a : Arrangement fig1 9 :=
  fig1.equiv.trans
    ⟨![0, 2, 1, 3, 4, 8, 5, 6, 7], ![0, 2, 1, 3, 4, 6, 7, 8, 5], by decide, by decide⟩

-- §2.4: the baseline sample is projective and its hierarchical catenae are 12 words long
theorem length_fig2a : fig2a.IsProjective ∧ length fig2a fig1Hierarchical = 12 := by
  decide

/-! ### The four orders of a chain, (6) -/

/-- The chain of (6): `A` heads `B`, which heads `C`. -/
abbrev chain : ParentMap (Fin 3) := ⟨![0, 0, 1], 0, by decide⟩

/-- (6a): the order `A B C`. -/
abbrev ex6a : Arrangement chain 3 := chain.equiv

/-- (6c): the order `A C B`, initial over final; (6b) is the mirror image of (6a) and (6d) that of
(6c). -/
def ex6c : Arrangement chain 3 := chain.equiv.trans (Equiv.swap 1 2)

-- (6): the harmonic orders of the chain have length 2 and the disharmonic ones length 3; (6d),
-- the mirror image of (6c), has its length, and is final over initial where (6c) is initial over
-- final.
theorem ex6 :
    length ex6a (Digraph.hasse chain).consecutiveArcs = 2 ∧
      length ex6a.mirror (Digraph.hasse chain).consecutiveArcs = 2 ∧
      length ex6c (Digraph.hasse chain).consecutiveArcs = 3 ∧
        length ex6c.mirror (Digraph.hasse chain).consecutiveArcs = 3 ∧
      directions ex6c.mirror ((0, 1), (1, 2)) = (.headFinal, .headInitial) ∧
      directions ex6c ((0, 1), (1, 2)) = (.headInitial, .headFinal) := by
  decide

-- (6) lists the projective orders of the chain, one for each pair of directions
theorem projective_chain :
    {σ : Arrangement chain 3 | σ.IsProjective} =
        ↑({ex6a, ex6a.mirror, ex6c, ex6c.mirror} : Finset (Arrangement chain 3)) ∧
      Set.BijOn (directions · ((0, 1), (1, 2))) {σ : Arrangement chain 3 | σ.IsProjective}
        .univ := by
  have e : {σ : Arrangement chain 3 | σ.IsProjective} =
      ↑({ex6a, ex6a.mirror, ex6c, ex6c.mirror} : Finset (Arrangement chain 3)) := by
    ext σ
    simp only [Set.mem_ofPred_eq, mem_coe]
    revert σ
    decide
  refine ⟨e, ?_⟩
  rw [e]
  refine ⟨fun _ _ ↦ trivial, ?_, ?_⟩
  · intro σ hσ τ hτ h
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ hτ
    rcases hσ with rfl | rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  · rintro ⟨_ | _, _ | _⟩ -
    · exact ⟨ex6a, by simp, by decide⟩
    · exact ⟨ex6c, by simp, by decide⟩
    · exact ⟨ex6c.mirror, by simp, by decide⟩
    · exact ⟨ex6a.mirror, by simp, by decide⟩

/-! ### Mirror-invariant laws -/

section Laws

variable {μ ν κ : Measure (Arrangement α n)} {f : ℕ → ℝ≥0∞}
  {C D : Finset ((α × α) × (α × α))} {x : (α × α) × (α × α)}
  {ε : ℝ≥0∞}

theorem measurePreserving_mirror (hμ : ∀ σ, μ {σ} = f ((Digraph.hasse α).comap σ.symm).totalLength) :
    MeasurePreserving Arrangement.mirror μ μ := by
  refine ⟨.of_discrete, Measure.ext_iff_singleton.2 fun σ ↦ ?_⟩
  have : Arrangement.mirror ⁻¹' {σ} = {σ.mirror} := by
    ext τ
    exact Arrangement.mirror_involutive.eq_iff
  rw [Measure.map_apply .of_discrete .of_discrete, this, hμ, hμ,
    Digraph.totalLength_comap_mirror_symm]

private theorem measure_preimage_mirror (hμ : MeasurePreserving Arrangement.mirror μ μ)
    (s : Set (Arrangement α n)) : μ (Arrangement.mirror ⁻¹' s) = μ s :=
  hμ.measure_preimage (MeasurableSet.of_discrete (s := s)).nullMeasurableSet

-- Under a law of linearizations invariant under mirroring, the DLM score has one distribution
-- at `k` head-final pairs and at `k` head-initial pairs, so no such law makes the score fall with
-- head-finality. Every law weighting dependency length alone is one
-- (`measurePreserving_mirror`).
theorem measure_dlm_card_pairsIn (hμ : MeasurePreserving Arrangement.mirror μ μ)
    (hC : C ⊆ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) (S : Set ℝ≥0∞) (k : ℕ) :
    μ {σ | dlm σ C κ ∈ S ∧ #(pairsIn σ C .headFinal) = k} =
      μ {σ | dlm σ C κ ∈ S ∧ #(pairsIn σ C .headInitial) = k} := by
  rw [← measure_preimage_mirror hμ]
  simp only [Set.preimage_ofPred_eq, dlm_mirror, pairsIn_mirror hC,
    HeadDirection.swap_headFinal]

-- p. 412: reversing the directions of two dependencies preserves their probability
theorem measure_directions_swap (hμ : MeasurePreserving Arrangement.mirror μ μ)
    (hx : x ∈ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) (top bottom : HeadDirection) :
    μ {σ | directions σ x = (top.swap, bottom.swap)} = μ {σ | directions σ x = (top, bottom)} := by
  rw [← measure_preimage_mirror hμ]
  simp only [Set.preimage_ofPred_eq, directions_mirror hx]
  simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, HeadDirection.swap_injective.eq_iff]

-- the final-over-final effect on a catena: its upper dependency is head-final less often than its
-- lower one
theorem finalOverFinalEffect_iff [IsFiniteMeasure μ] :
    FinalOverFinalEffect (fun top bottom ↦ μ {σ | directions σ x = (top, bottom)}) ↔
      μ {σ | (directions σ x).1 = .headFinal} < μ {σ | (directions σ x).2 = .headFinal} := by
  rw [finalOverFinalEffect_iff_sum_lt_sum
    (ENNReal.addLECancellable_iff_ne_top.2 (measure_ne_top _ _))]
  simp only [HeadDirection.sum_univ]
  rw [← measure_union (Set.disjoint_left.2 fun σ h₁ h₂ ↦ ?_) .of_discrete,
    ← measure_union (Set.disjoint_left.2 fun σ h₁ h₂ ↦ ?_) .of_discrete]
  · refine iff_of_eq (congrArg₂ (μ · < μ ·) ?_ ?_) <;> ext σ <;>
      rcases h : directions σ x with ⟨_ | _, _ | _⟩ <;> simp [h]
  · simpa using (show directions σ x = _ from h₁).symm.trans h₂
  · simpa using (show directions σ x = _ from h₁).symm.trans h₂

private theorem cond_lt_cond_iff {s t A : Set (Arrangement α n)} (hs₀ : μ s ≠ 0)
    (hs : μ s ≠ ⊤) (ht : μ t ≠ ⊤) :
    μ[A | s] < μ[A | t] ↔ μ (s ∩ A) * μ (t \ A) < μ (t ∩ A) * μ (s \ A) := by
  rw [cond_apply .of_discrete, cond_apply .of_discrete]
  have es := measure_inter_add_sdiff (μ := μ) s (.of_discrete (s := A))
  have et := measure_inter_add_sdiff (μ := μ) t (.of_discrete (s := A))
  rw [← es] at hs hs₀ ⊢
  rw [← et] at ht ⊢
  generalize μ (s ∩ A) = a at *
  generalize μ (s \ A) = b at *
  generalize μ (t ∩ A) = c at *
  generalize μ (t \ A) = d at *
  rw [ENNReal.add_ne_top] at hs ht
  lift a to NNReal using hs.1
  lift b to NNReal using hs.2
  lift c to NNReal using ht.1
  lift d to NNReal using ht.2
  have hab : 0 < a + b := pos_iff_ne_zero.2 (by exact_mod_cast hs₀)
  rcases eq_or_ne (c + d) 0 with h | h
  · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 h
    simp
  · rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_inv hab.ne', ← ENNReal.coe_inv h]
    norm_cast
    rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_lt_div_iff₀ hab (pos_iff_ne_zero.2 h), mul_add,
      mul_add, mul_comm a c, add_lt_add_iff_left]

/-! ### The baselines of §2.3 -/

/-- §2.3: the proportional baseline, in which the direction of each dependency is drawn
independently, with the proportion of its relation in the language, and the sentence is linearized
projectively with those directions. -/
noncomputable def proportionalOrder (n : ℕ)
    (q : α × α → Measure HeadDirection) : Measure (Arrangement α n) :=
  linearize α n ∘ₘ Measure.pi q

/-- §2.3: the free-word-order baseline, in which every dependency is head-initial or head-final
with equal probability. -/
noncomputable def freeWordOrder (α : Type*) [PartialOrder α] [Fintype α] (n : ℕ) : Measure (Arrangement α n) :=
  proportionalOrder n fun _ ↦ uniformOn .univ

theorem isProbabilityMeasure_proportionalOrder [OrderBot α] [PredOrder α]
    (hn : Fintype.card α = n)
    (q : α × α → Measure HeadDirection) [∀ p, IsProbabilityMeasure (q p)] :
    IsProbabilityMeasure (proportionalOrder n q) :=
  have := isMarkovKernel_linearize hn
  inferInstanceAs (IsProbabilityMeasure (linearize α n ∘ₘ Measure.pi q))

theorem isProbabilityMeasure_freeWordOrder [OrderBot α] [PredOrder α] (hn : Fintype.card α = n) :
    IsProbabilityMeasure (freeWordOrder α n) := isProbabilityMeasure_proportionalOrder hn _

theorem measurePreserving_mirror_freeWordOrder :
    MeasurePreserving Arrangement.mirror (freeWordOrder α n) (freeWordOrder α n) :=
  measurePreserving_mirror_linearize measurePreserving_swap_fairDirections

-- every assignment of directions to the dependencies is equally likely
theorem freeWordOrder_agree [OrderBot α] [PredOrder α] (hn : Fintype.card α = n) (d : DirectionPattern α) :
    freeWordOrder α n {σ | ∀ p ∈ (Digraph.hasse α).arcs, σ.pattern p = d p} = 2⁻¹ ^ #(Digraph.hasse α).arcs := by
  simp only [Digraph.mem_arcs, Digraph.hasse_Adj]
  exact (linearize_comp_agree hn _ d).trans (fairDirections_agree d)

theorem freeWordOrder_ne_zero [OrderBot α] [PredOrder α] (hn : Fintype.card α = n) (d : DirectionPattern α)
    {s : Set (Arrangement α n)} (hs : {σ | ∀ p ∈ (Digraph.hasse α).arcs, σ.pattern p = d p} ⊆ s) :
    freeWordOrder α n s ≠ 0 := fun h ↦
  pow_ne_zero _ (by simp) ((freeWordOrder_agree hn d).symm.trans (measure_mono_null hs h))

/-! ### A penalty on final over initial, (6) -/

/-- The law `ν` with every final-over-initial catena of `C` downweighted by the factor `ε`. -/
noncomputable def penalize (ν : Measure (Arrangement α n))
    (C : Finset ((α × α) × (α × α))) (ε : ℝ≥0∞) :
    Measure (Arrangement α n) :=
  ν.withDensity fun σ ↦ ε ^ #(σ.pattern.finalOverInitial C)

theorem penalize_apply {s : Set (Arrangement α n)} {k : ℕ}
    (h : ∀ σ ∈ s, #(σ.pattern.finalOverInitial C) = k) : penalize ν C ε s = ε ^ k * ν s := by
  rw [penalize, withDensity_apply _ .of_discrete, ← setLIntegral_const]
  exact setLIntegral_congr_fun .of_discrete fun σ hσ ↦ congrArg (ε ^ ·) (h σ hσ)

theorem isFiniteMeasure_penalize [IsFiniteMeasure ν] (hε : ε ≠ ⊤) :
    IsFiniteMeasure (penalize ν C ε) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := max 1 ε ^ #C * ν .univ) ?_ ?_)
  · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp [hε])) (measure_ne_top _ _)
  · rw [← lintegral_const]
    exact lintegral_mono fun σ ↦ (pow_le_pow_left' (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (card_filter_le _ _))

-- the penalty is invisible once the number of final-over-initial catenae is fixed
theorem cond_penalize {s : Set (Arrangement α n)} {k : ℕ}
    (h : ∀ σ ∈ s, #(σ.pattern.finalOverInitial C) = k) (h₀ : ε ^ k ≠ 0) (h₁ : ε ^ k ≠ ⊤) :
    (penalize ν C ε)[|s] = ν[|s] := by
  ext t -
  rw [cond_apply .of_discrete, cond_apply .of_discrete, penalize_apply h,
    penalize_apply (s := s ∩ t) fun σ hσ ↦ h σ hσ.1, ← ENNReal.div_eq_inv_mul,
    ← ENNReal.div_eq_inv_mul, ENNReal.mul_div_mul_left _ _ h₀ h₁]

private theorem finalOverInitial_eq_filter_headFinal (σ : Arrangement α n) :
    σ.pattern.finalOverInitial C =
      {y ∈ C | y.1 ∈ pairsIn σ C .headFinal ∧ y.2 ∉ pairsIn σ C .headFinal} := by
  refine filter_congr fun y hy ↦ ?_
  have h₁ : y.1 ∈ pairs C := mem_union_left _ (mem_image_of_mem _ hy)
  have h₂ : y.2 ∈ pairs C := mem_union_right _ (mem_image_of_mem _ hy)
  simp [pairsIn, h₁, h₂]

private theorem finalOverInitial_eq_filter_headInitial (σ : Arrangement α n) :
    σ.pattern.finalOverInitial C =
      {y ∈ C | y.1 ∉ pairsIn σ C .headInitial ∧ y.2 ∈ pairsIn σ C .headInitial} := by
  refine filter_congr fun y hy ↦ ?_
  have h₁ : y.1 ∈ pairs C := mem_union_left _ (mem_image_of_mem _ hy)
  have h₂ : y.2 ∈ pairs C := mem_union_right _ (mem_image_of_mem _ hy)
  simp [pairsIn, h₁, h₂]

-- The penalty on final over initial, squared, is a penalty on disharmony together with a factor
-- for each head-final dependency, raised by the dependents below it and lowered by the heads above
-- it.
theorem penalize_sq_withDensity :
    (penalize ν (Digraph.hasse α).consecutiveArcs (ε ^ 2)).withDensity
        (fun σ ↦ ε ^ ∑ p ∈ (Digraph.hasse α).arcs with σ.pattern p = .headFinal, #((Digraph.hasse α).inNeighborFinset p.1)) =
      (ν.withDensity fun σ ↦ ε ^ #(σ.pattern.disharmonic (Digraph.hasse α).consecutiveArcs)).withDensity
        fun σ ↦ ε ^ ∑ p ∈ (Digraph.hasse α).arcs with σ.pattern p = .headFinal, #((Digraph.hasse α).outNeighborFinset p.2) := by
  rw [penalize, ← withDensity_mul _ .of_discrete .of_discrete,
    ← withDensity_mul _ .of_discrete .of_discrete]
  congr 1
  ext σ
  simp only [Pi.mul_apply, ← pow_mul, ← pow_add, σ.pattern.two_mul_card_finalOverInitial_add_sum (Digraph.hasse α)]

/-- Given which dependencies of a sentence are head-final, the DLM score has the same
distribution as when the same ones are head-initial and the rest head-final. The penalty can
relate the score to head-finality only by changing which patterns of directions are frequent. -/
theorem cond_dlm_pairsIn (hν : MeasurePreserving Arrangement.mirror ν ν)
    (hD : D ⊆ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) (h₀ : ε ≠ 0) (h₁ : ε ≠ ⊤) (S : Set ℝ≥0∞)
    (P : Finset (α × α)) :
    (penalize ν D ε)[{σ | dlm σ C κ ∈ S} | {σ | pairsIn σ D .headFinal = P}] =
      (penalize ν D ε)[{σ | dlm σ C κ ∈ S} | {σ | pairsIn σ D .headInitial = P}] := by
  rw [cond_penalize (k := #{y ∈ D | y.1 ∈ P ∧ y.2 ∉ P}) ?_ (pow_ne_zero _ h₀)
      (ENNReal.pow_ne_top h₁),
    cond_penalize (k := #{y ∈ D | y.1 ∉ P ∧ y.2 ∈ P}) ?_ (pow_ne_zero _ h₀)
      (ENNReal.pow_ne_top h₁),
    cond_apply .of_discrete, cond_apply .of_discrete, ← measure_preimage_mirror hν,
    ← measure_preimage_mirror hν (_ ∩ _)]
  · simp only [Set.preimage_inter, Set.preimage_ofPred_eq, dlm_mirror, pairsIn_mirror hD,
      HeadDirection.swap_headFinal]
  · rintro σ rfl
    rw [finalOverInitial_eq_filter_headInitial]
  · rintro σ rfl
    rw [finalOverInitial_eq_filter_headFinal]

-- Under the penalty a sentence is as likely to have all its dependencies head-final with a
-- given DLM score as to have them all head-initial with that score.
theorem penalize_dlm_pairsIn_eq_pairs (hν : MeasurePreserving Arrangement.mirror ν ν)
    (hD : D ⊆ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) (S : Set ℝ≥0∞) :
    penalize ν D ε {σ | dlm σ C κ ∈ S ∧ pairsIn σ D .headFinal = pairs D} =
      penalize ν D ε {σ | dlm σ C κ ∈ S ∧ pairsIn σ D .headInitial = pairs D} := by
  rw [penalize_apply (k := 0) ?_, penalize_apply (k := 0) ?_, ← measure_preimage_mirror hν]
  · simp only [Set.preimage_ofPred_eq, dlm_mirror, pairsIn_mirror hD,
      HeadDirection.swap_headFinal]
  · rintro σ ⟨-, h⟩
    rw [finalOverInitial_eq_filter_headInitial, h, card_eq_zero, filter_eq_empty_iff]
    exact fun y hy h ↦ h.1 (mem_union_left _ (mem_image_of_mem _ hy))
  · rintro σ ⟨-, h⟩
    rw [finalOverInitial_eq_filter_headFinal, h, card_eq_zero, filter_eq_empty_iff]
    exact fun y hy h ↦ h.2 (mem_union_right _ (mem_image_of_mem _ hy))

/-! ### Hierarchical catenae, Table 4 and Fig. 6 -/

private theorem penalize_singleton_apply (c : HeadDirection × HeadDirection) :
    penalize ν {x} ε {σ | directions σ x = c} =
      (if c = (.headFinal, .headInitial) then ε else 1) * ν {σ | directions σ x = c} := by
  rw [penalize_apply (k := if c = (.headFinal, .headInitial) then 1 else 0)]
  · split_ifs <;> simp
  · rintro σ rfl
    simp only [DirectionPattern.finalOverInitial, filter_singleton, directions, Prod.mk.injEq]
    split_ifs <;> rfl

-- Fig. 6: a head-final lower dependency is harmonic as often as without the penalty
theorem cond_penalize_singleton_headFinal :
    (penalize ν {x} ε)[|{σ | (directions σ x).2 = .headFinal}] =
      ν[|{σ | (directions σ x).2 = .headFinal}] := by
  refine cond_penalize (k := 0) (fun σ hσ ↦ ?_) (by simp) (by simp)
  rw [DirectionPattern.finalOverInitial, filter_singleton, ite_eq_right, card_empty]
  exact fun h ↦ absurd (hσ.symm.trans h.2) (by decide)

private theorem inter_isHarmonic (d : HeadDirection) :
    {σ : Arrangement α n | (directions σ x).2 = d} ∩ {σ | IsHarmonic σ x} =
      {σ | directions σ x = (d, d)} := by
  ext σ; simp only [IsHarmonic, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.ext_iff]; grind

private theorem sdiff_isHarmonic (d : HeadDirection) :
    {σ : Arrangement α n | (directions σ x).2 = d} \ {σ | IsHarmonic σ x} =
      {σ | directions σ x = (d.swap, d)} := by
  ext σ
  rcases h : directions σ x with ⟨_ | _, _ | _⟩ <;> cases d <;> simp [IsHarmonic, h]

-- Fig. 6: under a mirror-invariant law with final over initial downweighted by `ε`, the lower of
-- two dependencies is less often harmonic with the upper one when head-final than when head-
-- initial exactly if the penalty is proper.
theorem cond_isHarmonic_penalize_lt_iff [IsFiniteMeasure ν]
    (hν : MeasurePreserving Arrangement.mirror ν ν)
    (hx : x ∈ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) (hε : ε ≠ ⊤)
    (hII : ν {σ | directions σ x = (.headInitial, .headInitial)} ≠ 0)
    (hFI : ν {σ | directions σ x = (.headFinal, .headInitial)} ≠ 0) :
    (penalize ν {x} ε)[{σ | IsHarmonic σ x} | {σ | (directions σ x).2 = .headFinal}] <
        (penalize ν {x} ε)[{σ | IsHarmonic σ x} | {σ | (directions σ x).2 = .headInitial}] ↔
      ε < 1 := by
  have := isFiniteMeasure_penalize (ν := ν) (C := {x}) hε
  have hFF := measure_directions_swap hν hx .headInitial .headInitial
  have hIF := measure_directions_swap hν hx .headFinal .headInitial
  simp only [HeadDirection.swap_headInitial, HeadDirection.swap_headFinal] at hFF hIF
  rw [cond_lt_cond_iff ?_ (measure_ne_top _ _) (measure_ne_top _ _), inter_isHarmonic,
    inter_isHarmonic, sdiff_isHarmonic, sdiff_isHarmonic]
  · simp only [penalize_singleton_apply, HeadDirection.swap_headInitial,
      HeadDirection.swap_headFinal, hFF, hIF, Prod.mk.injEq, reduceCtorEq, and_self, and_false,
      and_true, ↓reduceIte, one_mul]
    rw [ENNReal.mul_lt_mul_iff_right hII (measure_ne_top _ _)]
    nth_rw 2 [← one_mul (ν _)]
    exact ENNReal.mul_lt_mul_iff_left hFI (measure_ne_top _ _)
  · refine fun h ↦ hII (hFF ▸ ?_)
    have h₀ := measure_mono_null (inter_isHarmonic (n := n) (x := x) .headFinal ▸ Set.inter_subset_left) h
    rwa [penalize_singleton_apply, ite_eq_right (by decide), one_mul] at h₀

-- a penalty on directions can be put on the directions before they are linearized
theorem penalize_linearize (π : Measure (DirectionPattern α)) (ε : ℝ≥0∞) :
    penalize (linearize α n ∘ₘ π) (Digraph.hasse α).consecutiveArcs ε =
      linearize α n ∘ₘ π.withDensity fun d ↦ ε ^ #(d.finalOverInitial (Digraph.hasse α).consecutiveArcs) := by
  refine linearize_comp_withDensity π
    (f := fun d ↦ ε ^ #(d.finalOverInitial (Digraph.hasse α).consecutiveArcs)) fun d d' h ↦
      congrArg (ε ^ #·) (filter_congr fun y hy ↦ ?_)
  obtain ⟨h₁, h₂⟩ := mem_product.1 ((Digraph.hasse α).consecutiveArcs_subset hy)
  rw [h _ (Digraph.mem_arcs.1 h₁), h _ (Digraph.mem_arcs.1 h₂)]

private theorem penalize_proportionalOrder_directions [OrderBot α] [PredOrder α]
    (hn : Fintype.card α = n)
    (q : α × α → Measure HeadDirection) [∀ p, IsProbabilityMeasure (q p)]
    (hx : x ∈ (Digraph.hasse α).consecutiveArcs) (s t : HeadDirection) :
    penalize (proportionalOrder n q) (Digraph.hasse α).consecutiveArcs ε {σ | directions σ x = (s, t)} =
      ∑ d : DirectionPattern α with d x.1 = s ∧ d x.2 = t,
        (∏ p, q p {d p}) * ε ^ #(d.finalOverInitial (Digraph.hasse α).consecutiveArcs) := by
  obtain ⟨hx₁, hx₂⟩ := mem_product.1 ((Digraph.hasse α).consecutiveArcs_subset hx)
  have e : {σ : Arrangement α n | directions σ x = (s, t)} = Arrangement.pattern ⁻¹'
      ↑({d | d x.1 = s ∧ d x.2 = t} : Finset (DirectionPattern α)) := by
    ext σ; simp [directions, -Arrangement.pattern_apply]
  rw [proportionalOrder, penalize_linearize, e,
    linearize_comp_preimage_pattern hn, ← sum_measure_singleton]
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [withDensity_apply _ .of_discrete, lintegral_singleton, Measure.pi_singleton, mul_comm]
  · intro d d' h
    simp [h _ (Digraph.mem_arcs.1 hx₁), h _ (Digraph.mem_arcs.1 hx₂)]

/-- Fig. 6 for a whole sentence: when no dependency is head-final more often than head-initial
and each final-over-initial pair is downweighted by `ε < 1`, at every hierarchical catena the lower
dependency is less often harmonic when head-final than when head-initial. -/
theorem cond_isHarmonic_penalize_proportionalOrder_lt [OrderBot α] [PredOrder α]
    (hn : Fintype.card α = n)
    (q : α × α → Measure HeadDirection) [∀ p, IsProbabilityMeasure (q p)]
    (hq₀ : ∀ p, q p {.headFinal} ≠ 0) (hq : ∀ p, q p {.headFinal} ≤ q p {.headInitial})
    (hx : x ∈ (Digraph.hasse α).consecutiveArcs) (hε : ε < 1) :
    (penalize (proportionalOrder n q) (Digraph.hasse α).consecutiveArcs ε)[{σ | IsHarmonic σ x} |
        {σ | (directions σ x).2 = .headFinal}] <
      (penalize (proportionalOrder n q) (Digraph.hasse α).consecutiveArcs ε)[{σ | IsHarmonic σ x} |
        {σ | (directions σ x).2 = .headInitial}] := by
  have := isProbabilityMeasure_proportionalOrder hn q
  have := isFiniteMeasure_penalize (ν := proportionalOrder n q) (C := (Digraph.hasse α).consecutiveArcs) hε.ne_top
  have hq₁ : ∀ p s, q p {s} ≠ 0 := fun p s ↦ by
    cases s
    exacts [fun h ↦ hq₀ p (le_zero_iff.1 (h ▸ hq p)), hq₀ p]
  rw [cond_lt_cond_iff ?_ (measure_ne_top _ _) (measure_ne_top _ _), inter_isHarmonic,
    inter_isHarmonic, sdiff_isHarmonic, sdiff_isHarmonic]
  · simp only [penalize_proportionalOrder_directions hn q hx, HeadDirection.swap_headInitial,
      HeadDirection.swap_headFinal]
    lift ε to NNReal using hε.ne_top
    obtain ⟨g, hg⟩ : ∃ g : α × α → HeadDirection → NNReal, ∀ p s, q p {s} = g p s :=
      ⟨fun p s ↦ (q p {s}).toNNReal, fun p s ↦ (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm⟩
    simp only [hg] at hq hq₁ ⊢
    have h := DirectionPattern.sum_weight_mul_sum_weight_lt (R := ℝ) (x := x)
      (v := fun s t ↦ if s = .headFinal ∧ t = .headInitial then (ε : ℝ) else 1)
      (g := fun p s ↦ (g p s : ℝ)) (G := Digraph.hasse α)
      (wellFounded_gt.mono fun _ _ h ↦ h.lt) (fun _ _ _ h h' ↦ h.pred_eq.symm.trans h'.pred_eq)
      (by simp) (by simp) (by simp) (by simpa [FinalOverFinalEffect] using hε) (by simpa using hε)
      (fun p s ↦ NNReal.coe_pos.2 (pos_iff_ne_zero.2 (ENNReal.coe_ne_zero.1 (hq₁ p s))))
      (fun p ↦ NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 (hq p))) hx
    simp only [DirectionPattern.weight_ite] at h
    exact_mod_cast h
  · intro h
    have h₀ := measure_mono_null (inter_isHarmonic (n := n) (x := x) .headFinal ▸ Set.inter_subset_left) h
    rw [penalize_proportionalOrder_directions hn q hx, sum_eq_zero_iff] at h₀
    have h₁ := h₀ (fun _ ↦ .headFinal) (by simp)
    have e : DirectionPattern.finalOverInitial (fun _ ↦ .headFinal) (Digraph.hasse α).consecutiveArcs = ∅ :=
      filter_eq_empty_iff.2 fun _ _ h ↦ by simp at h
    rw [e, card_empty, pow_zero, mul_one, prod_eq_zero_iff] at h₁
    obtain ⟨p, -, hp⟩ := h₁
    exact hq₀ p hp

-- for a sentence with one hierarchical catena the proportion of head-final order in its upper
-- dependency decides: a strongly head-final one reverses the asymmetry under a proper penalty
theorem cond_isHarmonic_penalize_proportionalOrder_lt_iff [OrderBot α] [PredOrder α]
    (hn : Fintype.card α = n)
    (q : α × α → Measure HeadDirection) [∀ p, IsProbabilityMeasure (q p)]
    (hq : ∀ p s, q p {s} ≠ 0) (hx : (Digraph.hasse α).consecutiveArcs = {x}) (hε : ε ≠ ⊤) :
    (penalize (proportionalOrder n q) (Digraph.hasse α).consecutiveArcs ε)[{σ | IsHarmonic σ x} |
        {σ | (directions σ x).2 = .headFinal}] <
      (penalize (proportionalOrder n q) (Digraph.hasse α).consecutiveArcs ε)[{σ | IsHarmonic σ x} |
        {σ | (directions σ x).2 = .headInitial}] ↔
      ε * q x.1 {.headFinal} ^ 2 < q x.1 {.headInitial} ^ 2 := by
  have := isProbabilityMeasure_proportionalOrder hn q
  have := isFiniteMeasure_penalize (ν := proportionalOrder n q) (C := (Digraph.hasse α).consecutiveArcs) hε
  have hx' : x ∈ (Digraph.hasse α).consecutiveArcs := hx ▸ mem_singleton_self x
  have hne : x.1 ≠ x.2 := fun h ↦ by
    obtain ⟨h₁, h₂⟩ := mem_filter.1 hx'
    exact (Digraph.mem_arcs.1 (mem_product.1 h₁).1).ne (h ▸ h₂.symm)
  have hsum : ∀ s t, ∑ d : DirectionPattern α with d x.1 = s ∧ d x.2 = t,
      ∏ p, q p {d p} = q x.1 {s} * q x.2 {t} := fun s t ↦ by
    have e : (↑({d | d x.1 = s ∧ d x.2 = t} : Finset (DirectionPattern α)) :
        Set (DirectionPattern α)) =
        Set.univ.pi fun p ↦ if p = x.1 then {s} else if p = x.2 then {t} else .univ := by
      ext d
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_univ_pi]
      refine ⟨fun h p ↦ ?_, fun h ↦ ⟨by simpa using h x.1, by simpa [hne.symm] using h x.2⟩⟩
      split_ifs with h₁ h₂
      exacts [h₁ ▸ h.1, h₂ ▸ h.2, trivial]
    simp only [← Measure.pi_singleton]
    rw [sum_measure_singleton, e, Measure.pi_pi, ← mul_prod_erase _ _ (mem_univ x.1),
      ← mul_prod_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ x.2⟩), prod_eq_one]
    · simp [hne.symm]
    · intro p hp
      simp only [mem_erase] at hp
      simp [hp.1, hp.2.1]
  have hval : ∀ s t, penalize (proportionalOrder n q) (Digraph.hasse α).consecutiveArcs ε
      {σ | directions σ x = (s, t)} =
        q x.1 {s} * q x.2 {t} * if s = .headFinal ∧ t = .headInitial then ε else 1 := fun s t ↦ by
    rw [penalize_proportionalOrder_directions hn q hx', ← hsum, sum_mul]
    refine sum_congr rfl fun d hd ↦ ?_
    obtain ⟨-, rfl, rfl⟩ := mem_filter.1 hd
    rw [DirectionPattern.finalOverInitial, hx, filter_singleton]
    split_ifs <;> simp
  rw [cond_lt_cond_iff ?_ (measure_ne_top _ _) (measure_ne_top _ _), inter_isHarmonic,
    inter_isHarmonic, sdiff_isHarmonic, sdiff_isHarmonic]
  · simp only [hval, HeadDirection.swap_headInitial, HeadDirection.swap_headFinal, reduceCtorEq,
      and_self, and_true, and_false, ite_true, ite_false, mul_one]
    have h₀ : q x.2 {.headFinal} * q x.2 {.headInitial} ≠ 0 := mul_ne_zero (hq _ _) (hq _ _)
    refine Iff.trans (iff_of_eq (congrArg₂ _ ?_ ?_)) (ENNReal.mul_lt_mul_iff_right h₀
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))) <;> ring
  · intro h
    have h₀ := measure_mono_null (inter_isHarmonic (n := n) (x := x) .headFinal ▸ Set.inter_subset_left) h
    rw [hval] at h₀
    simp [hq] at h₀

/-! ### Final over final as harmony -/

/-- A penalty on final over initial turns the proportional baseline into one with other
proportions and a penalty on disharmony. The odds of head-final order are lowered by a factor for
each dependent of the dependent and raised by one for each head of the head. -/
theorem exists_penalize_proportionalOrder_eq (q : α × α → Measure HeadDirection)
    [∀ p, IsProbabilityMeasure (q p)] {δ : ℝ≥0∞} (h₀ : δ ≠ 0) (hδ : δ ≠ ⊤) :
    ∃ q' : α × α → Measure HeadDirection, (∀ p, IsProbabilityMeasure (q' p)) ∧
      (∀ p ∈ (Digraph.hasse α).arcs, q' p {.headFinal} * q p {.headInitial} * δ ^ #((Digraph.hasse α).inNeighborFinset p.1) =
        q p {.headFinal} * q' p {.headInitial} * δ ^ #((Digraph.hasse α).outNeighborFinset p.2)) ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ penalize (proportionalOrder n q) (Digraph.hasse α).consecutiveArcs (δ ^ 2) =
        c • (proportionalOrder n q').withDensity
          fun σ ↦ δ ^ #(σ.pattern.disharmonic (Digraph.hasse α).consecutiveArcs) := by
  let f : α × α → HeadDirection → ℝ≥0∞ := fun p s ↦
    if p ∈ (Digraph.hasse α).arcs ∧ s = .headFinal then
      δ ^ #((Digraph.hasse α).outNeighborFinset p.2) * (δ ^ #((Digraph.hasse α).inNeighborFinset p.1))⁻¹ else 1
  have hf₀ : ∀ p s, f p s ≠ 0 := fun p s ↦ by
    dsimp only [f]
    split_ifs
    exacts [mul_ne_zero (pow_ne_zero _ h₀) (ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top hδ)),
      one_ne_zero]
  have hf : ∀ p s, f p s ≠ ⊤ := fun p s ↦ by
    dsimp only [f]
    split_ifs
    exacts [ENNReal.mul_ne_top (ENNReal.pow_ne_top hδ) (ENNReal.inv_ne_top.2 (pow_ne_zero _ h₀)),
      ENNReal.one_ne_top]
  let Z : α × α → ℝ≥0∞ := fun p ↦ (q p).withDensity (f p) .univ
  have hZ₀ : ∀ p, Z p ≠ 0 := fun p h ↦ by
    have := (withDensity_apply_eq_zero' (μ := q p) (f := f p) (s := .univ) .of_discrete).1 h
    simp [hf₀] at this
  have hZ : ∀ p, Z p ≠ ⊤ := fun p ↦ by
    simp only [Z, withDensity_apply _ MeasurableSet.of_discrete, Measure.restrict_univ,
      lintegral_fintype]
    exact ENNReal.sum_ne_top.2 fun s _ ↦ ENNReal.mul_ne_top (hf p s) (measure_ne_top _ _)
  let q' : α × α → Measure HeadDirection := fun p ↦ (Z p)⁻¹ • (q p).withDensity (f p)
  have hq' : ∀ p s, q' p {s} = (Z p)⁻¹ * (f p s * q p {s}) := fun p s ↦ by
    rw [smul_apply, smul_eq_mul, withDensity_apply _ .of_discrete, lintegral_singleton]
  have hP : ∀ p, IsProbabilityMeasure (q' p) := fun p ↦
    ⟨ENNReal.inv_mul_cancel (hZ₀ p) (hZ p)⟩
  refine ⟨q', hP, fun p hp ↦ ?_, ∏ p, Z p, prod_ne_zero_iff.2 fun p _ ↦ hZ₀ p,
    ENNReal.prod_ne_top fun p _ ↦ hZ p, ?_⟩
  · have : (δ ^ #((Digraph.hasse α).inNeighborFinset p.1))⁻¹ * δ ^ #((Digraph.hasse α).inNeighborFinset p.1) = 1 :=
      ENNReal.inv_mul_cancel (pow_ne_zero _ h₀) (ENNReal.pow_ne_top hδ)
    simp only [hq', f, hp, true_and, ite_true, reduceCtorEq, and_false, ite_false, one_mul]
    calc _ = (Z p)⁻¹ * q p {.headFinal} * q p {.headInitial} * δ ^ #((Digraph.hasse α).outNeighborFinset p.2) *
        ((δ ^ #((Digraph.hasse α).inNeighborFinset p.1))⁻¹ * δ ^ #((Digraph.hasse α).inNeighborFinset p.1)) := by ring
      _ = _ := by rw [this]; ring
  · have hdis : (proportionalOrder n q').withDensity
        (fun σ ↦ δ ^ #(σ.pattern.disharmonic (Digraph.hasse α).consecutiveArcs)) = linearize α n ∘ₘ
          (Measure.pi q').withDensity fun d : DirectionPattern α ↦
            δ ^ #(d.disharmonic (Digraph.hasse α).consecutiveArcs) := by
      refine linearize_comp_withDensity _
        (f := fun d ↦ δ ^ #(d.disharmonic (Digraph.hasse α).consecutiveArcs)) fun d d' h ↦
          congrArg (δ ^ #·) (filter_congr fun y hy ↦ ?_)
      obtain ⟨h₁, h₂⟩ := mem_product.1 ((Digraph.hasse α).consecutiveArcs_subset hy)
      rw [h _ (Digraph.mem_arcs.1 h₁), h _ (Digraph.mem_arcs.1 h₂)]
    rw [hdis, proportionalOrder, penalize_linearize, ← Measure.comp_smul]
    refine congrArg (linearize α n ∘ₘ ·) (Measure.ext_of_singleton fun d ↦ ?_)
    have hid : (δ ^ 2) ^ #(d.finalOverInitial (Digraph.hasse α).consecutiveArcs) =
        δ ^ #(d.disharmonic (Digraph.hasse α).consecutiveArcs) * ∏ p, f p (d p) := by
      have h := congrArg (δ ^ ·) (d.two_mul_card_finalOverInitial_add_sum (Digraph.hasse α))
      simp only [pow_add, pow_mul, ← prod_pow_eq_pow_sum] at h
      have e : ∏ p, f p (d p) =
          (∏ p ∈ (Digraph.hasse α).arcs with d p = .headFinal, δ ^ #((Digraph.hasse α).outNeighborFinset p.2)) *
          (∏ p ∈ (Digraph.hasse α).arcs with d p = .headFinal, δ ^ #((Digraph.hasse α).inNeighborFinset p.1))⁻¹ := by
        rw [ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ .inl (pow_ne_zero _ h₀), ← prod_mul_distrib,
          ← prod_filter]
        refine prod_congr ?_ fun _ _ ↦ rfl
        ext p; simp
      rw [e, ← mul_assoc, ← h, mul_assoc, ENNReal.mul_inv_cancel, mul_one]
      · exact prod_ne_zero_iff.2 fun _ _ ↦ pow_ne_zero _ h₀
      · exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.pow_ne_top hδ
    simp only [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.of_discrete,
      lintegral_singleton, Measure.pi_singleton, hq', hid, prod_mul_distrib]
    have hc : (∏ p, Z p) * ∏ p, (Z p)⁻¹ = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun p _ ↦ ENNReal.mul_inv_cancel (hZ₀ p) (hZ p)
    calc _ = ((∏ p, Z p) * ∏ p, (Z p)⁻¹) * (δ ^ #(d.disharmonic (Digraph.hasse α).consecutiveArcs) *
        (∏ p, f p (d p)) * ∏ p, q p {d p}) := by rw [hc, one_mul]
      _ = _ := by ring

-- the penalized law shows a final-over-final effect exactly when the penalty is proper
theorem finalOverFinalEffect_penalize_iff [IsFiniteMeasure ν]
    (hν : MeasurePreserving Arrangement.mirror ν ν)
    (hx : x ∈ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs)
    (hFI : ν {σ | directions σ x = (.headFinal, .headInitial)} ≠ 0) :
    FinalOverFinalEffect
        (fun top bottom ↦ penalize ν {x} ε {σ | directions σ x = (top, bottom)}) ↔ ε < 1 := by
  have hIF := measure_directions_swap hν hx .headFinal .headInitial
  simp only [HeadDirection.swap_headInitial, HeadDirection.swap_headFinal] at hIF
  simp only [FinalOverFinalEffect, penalize_singleton_apply, hIF, Prod.mk.injEq, reduceCtorEq,
    and_self, ↓reduceIte]
  exact ENNReal.mul_lt_mul_iff_left hFI (measure_ne_top _ _)

-- the penalized law prefers harmony exactly when the unpenalized law does
theorem prefersHarmony_penalize_iff (hν : MeasurePreserving Arrangement.mirror ν ν)
    (hx : x ∈ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs) (hε : ε ≤ 1) :
    PrefersHarmony (fun top bottom ↦ penalize ν {x} ε {σ | directions σ x = (top, bottom)}) ↔
      PrefersHarmony (fun top bottom ↦ ν {σ | directions σ x = (top, bottom)}) := by
  have hs := measure_directions_swap hν hx
  refine ⟨fun h ↦ (prefersHarmony_iff_of_swap hs).2 ?_, fun h top bottom d hne ↦ ?_⟩
  · simpa [penalize_singleton_apply] using h .headInitial .headFinal .headInitial (by decide)
  · replace h := h top bottom d hne
    have hd : (d, d) ≠ (.headFinal, .headInitial) := by cases d <;> decide
    simp only [penalize_singleton_apply, ite_eq_right hd, one_mul]
    split_ifs
    exacts [(mul_le_of_le_one_left' hε).trans_lt h, by rwa [one_mul]]

/-! ### Parallel catenae under a head, Table 3 and Fig. 5 -/

section Parallel

variable {h m d₁ d₂ : α}

/-- The hierarchical catenae of a head `h` over a head `m` with the two dependents `d₁` and
`d₂`. -/
def overPair (h m d₁ d₂ : α) : Finset ((α × α) × (α × α)) :=
  {((h, m), (m, d₁)), ((h, m), (m, d₂))}

/-- The directions in `σ` of `h` over `m`, `m` over `d₁` and `m` over `d₂`. -/
def triple (h m d₁ d₂ : α) (σ : Arrangement α n) :
    HeadDirection × HeadDirection × HeadDirection :=
  (σ.headDirection h m, σ.headDirection m d₁, σ.headDirection m d₂)

/-- The number of dependents of `m` in final over initial configuration with `h`. -/
def violations : HeadDirection × HeadDirection × HeadDirection → ℕ
  | (.headInitial, _, _) => 0
  | (.headFinal, d, e) => (if d = .headInitial then 1 else 0) + if e = .headInitial then 1 else 0

private theorem penalize_triple_apply (hd : d₁ ≠ d₂)
    (c : HeadDirection × HeadDirection × HeadDirection) :
    penalize ν (overPair h m d₁ d₂) ε (triple h m d₁ d₂ ⁻¹' {c}) =
      ε ^ violations c * ν (triple h m d₁ d₂ ⁻¹' {c}) := by
  refine penalize_apply fun σ hσ ↦ ?_
  obtain rfl : triple h m d₁ d₂ σ = c := hσ
  have hne : ((h, m), (m, d₁)) ≠ ((h, m), (m, d₂)) := by simp [hd]
  rw [DirectionPattern.finalOverInitial, overPair, card_filter, sum_pair hne]
  have key : ∀ a b c : HeadDirection, ((if a = .headFinal ∧ b = .headInitial then 1 else 0) +
      if a = .headFinal ∧ c = .headInitial then 1 else 0) = violations (a, b, c) := by decide
  exact key _ _ _

private theorem measure_triple_swap (hν : MeasurePreserving Arrangement.mirror ν ν)
    (h₀ : h ≠ m) (h₁ : m ≠ d₁) (h₂ : m ≠ d₂) (a b c : HeadDirection) :
    ν (triple h m d₁ d₂ ⁻¹' {(a.swap, b.swap, c.swap)}) =
      ν (triple h m d₁ d₂ ⁻¹' {(a, b, c)}) := by
  rw [← measure_preimage_mirror hν]
  congr 1
  ext σ
  simp [triple, Arrangement.headDirection_mirror, h₀, h₁, h₂,
    HeadDirection.swap_injective.eq_iff]

private theorem measure_triple (s : Finset (HeadDirection × HeadDirection × HeadDirection)) :
    μ (triple h m d₁ d₂ ⁻¹' s) = ∑ c ∈ s, μ (triple h m d₁ d₂ ⁻¹' {c}) :=
  (sum_measure_preimage_singleton s fun _ _ ↦ .of_discrete).symm

-- p. 411: two dependents pile up before their head more often than after it exactly if the
-- penalty is proper, in a mirror-invariant law that can place their head before a higher head and
-- both of them after it
theorem penalize_pileUp_lt_iff [IsFiniteMeasure ν]
    (hν : MeasurePreserving Arrangement.mirror ν ν)
    (h₀ : h ≠ m) (h₁ : m ≠ d₁) (h₂ : m ≠ d₂) (hd : d₁ ≠ d₂)
    (hFII : ν (triple h m d₁ d₂ ⁻¹' {(.headFinal, .headInitial, .headInitial)}) ≠ 0) :
    penalize ν (overPair h m d₁ d₂) ε
        {σ | (triple h m d₁ d₂ σ).2 = (.headInitial, .headInitial)} <
      penalize ν (overPair h m d₁ d₂) ε
        {σ | (triple h m d₁ d₂ σ).2 = (.headFinal, .headFinal)} ↔ ε < 1 := by
  have e : ∀ c, {σ : Arrangement α n | (triple h m d₁ d₂ σ).2 = c} =
      triple h m d₁ d₂ ⁻¹' (({(.headInitial, c), (.headFinal, c)} :
        Finset (HeadDirection × HeadDirection × HeadDirection)) : Set _) := fun c ↦ by
    ext σ
    rcases hc : triple h m d₁ d₂ σ with ⟨_ | _, c'⟩ <;> simp [hc]
  have hs := measure_triple_swap hν h₀ h₁ h₂
  have hFF := hs .headInitial .headInitial .headInitial
  have hIF := hs .headFinal .headInitial .headInitial
  simp only [HeadDirection.swap_headInitial, HeadDirection.swap_headFinal] at hFF hIF
  rw [e, e, measure_triple, measure_triple, sum_pair (by simp), sum_pair (by simp)]
  simp only [penalize_triple_apply hd, violations, hFF, hIF, reduceCtorEq, ↓reduceIte, pow_zero,
    one_mul, add_zero, Nat.reduceAdd]
  rw [add_comm (ν _) (ν _),
    ENNReal.add_lt_add_iff_left (measure_ne_top _ _)]
  nth_rw 2 [← one_mul (ν _)]
  rw [ENNReal.mul_lt_mul_iff_left hFII (measure_ne_top _ _), pow_lt_one_iff two_ne_zero]

-- p. 411: under a proper penalty two dependents of a head are more often on one side of it when
-- the head is before a higher head than when it is after one, if all three dependencies have one
-- direction at least as often as the upper one is against the other two
theorem cond_penalize_harmonic_lt [IsFiniteMeasure ν]
    (hν : MeasurePreserving Arrangement.mirror ν ν)
    (h₀ : h ≠ m) (h₁ : m ≠ d₁) (h₂ : m ≠ d₂) (hd : d₁ ≠ d₂) (hε : ε < 1)
    (hIII : ν (triple h m d₁ d₂ ⁻¹' {(.headInitial, .headInitial, .headInitial)}) ≠ 0)
    (hIIF : ν (triple h m d₁ d₂ ⁻¹' {(.headInitial, .headInitial, .headFinal)}) ≠ 0)
    (hle : ν (triple h m d₁ d₂ ⁻¹' {(.headFinal, .headInitial, .headInitial)}) ≤
      ν (triple h m d₁ d₂ ⁻¹' {(.headInitial, .headInitial, .headInitial)})) :
    (penalize ν (overPair h m d₁ d₂) ε)[{σ | (triple h m d₁ d₂ σ).2.1 = (triple h m d₁ d₂ σ).2.2} |
        {σ | (triple h m d₁ d₂ σ).1 = .headInitial}] <
      (penalize ν (overPair h m d₁ d₂) ε)[
        {σ | (triple h m d₁ d₂ σ).2.1 = (triple h m d₁ d₂ σ).2.2} |
          {σ | (triple h m d₁ d₂ σ).1 = .headFinal}] := by
  have := isFiniteMeasure_penalize (ν := ν) (C := overPair h m d₁ d₂) hε.ne_top
  have e₁ : ∀ d, {σ : Arrangement α n | (triple h m d₁ d₂ σ).1 = d} ∩
      {σ | (triple h m d₁ d₂ σ).2.1 = (triple h m d₁ d₂ σ).2.2} =
      triple h m d₁ d₂ ⁻¹' (({(d, .headInitial, .headInitial), (d, .headFinal, .headFinal)} :
        Finset (HeadDirection × HeadDirection × HeadDirection)) : Set _) := fun d ↦ by
    ext σ
    rcases hc : triple h m d₁ d₂ σ with ⟨a, _ | _, _ | _⟩ <;> simp [hc]
  have e₂ : ∀ d, {σ : Arrangement α n | (triple h m d₁ d₂ σ).1 = d} \
      {σ | (triple h m d₁ d₂ σ).2.1 = (triple h m d₁ d₂ σ).2.2} =
      triple h m d₁ d₂ ⁻¹' (({(d, .headInitial, .headFinal), (d, .headFinal, .headInitial)} :
        Finset (HeadDirection × HeadDirection × HeadDirection)) : Set _) := fun d ↦ by
    ext σ
    rcases hc : triple h m d₁ d₂ σ with ⟨a, _ | _, _ | _⟩ <;> simp [hc]
  have hs := measure_triple_swap hν h₀ h₁ h₂
  have hFFF := hs .headInitial .headInitial .headInitial
  have hIFF := hs .headFinal .headInitial .headInitial
  have hFFI := hs .headInitial .headInitial .headFinal
  have hFIF := hs .headInitial .headFinal .headInitial
  simp only [HeadDirection.swap_headInitial, HeadDirection.swap_headFinal] at hFFF hIFF hFFI hFIF
  rw [cond_lt_cond_iff ?_ (measure_ne_top _ _) (measure_ne_top _ _), e₁, e₁, e₂, e₂]
  · simp only [measure_triple, sum_pair (a := (_, HeadDirection.headInitial, _))
      (b := (_, HeadDirection.headFinal, _)) (by simp)]
    simp only [penalize_triple_apply hd, violations, hFFF, hIFF, hFFI, hFIF, reduceCtorEq,
      ↓reduceIte, pow_zero, one_mul, add_zero, zero_add, pow_one, Nat.reduceAdd]
    generalize hA : ν (triple h m d₁ d₂ ⁻¹' {(.headInitial, .headInitial, .headInitial)}) = A at *
    generalize hE : ν (triple h m d₁ d₂ ⁻¹' {(.headFinal, .headInitial, .headInitial)}) = E at *
    generalize hB : ν (triple h m d₁ d₂ ⁻¹' {(.headInitial, .headInitial, .headFinal)}) = B at *
    generalize hD : ν (triple h m d₁ d₂ ⁻¹' {(.headInitial, .headFinal, .headInitial)}) = D at *
    lift ε to NNReal using hε.ne_top
    lift A to NNReal using hA ▸ measure_ne_top _ _
    lift E to NNReal using hE ▸ measure_ne_top _ _
    lift B to NNReal using hB ▸ measure_ne_top _ _
    lift D to NNReal using hD ▸ measure_ne_top _ _
    norm_cast at *
    have hA₀ := pos_iff_ne_zero.2 hIII
    have hB₀ := pos_iff_ne_zero.2 hIIF
    rw [← NNReal.coe_lt_coe] at *
    rw [← NNReal.coe_le_coe] at hle
    push_cast at *
    have hD₀ := D.coe_nonneg
    have hε₀ := ε.coe_nonneg
    have key : (0 : ℝ) < (1 - ε) * (A - ε * E) * (B + D) := by
      refine mul_pos (mul_pos (by linarith) ?_) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hle hε₀]
    nlinarith
  · refine fun h₀ ↦ hIII ?_
    have := measure_mono_null (t := {σ | (triple h m d₁ d₂ σ).1 = .headInitial})
      (s := triple h m d₁ d₂ ⁻¹' {(.headInitial, .headInitial, .headInitial)})
      (fun σ hσ ↦ congrArg Prod.fst (show triple h m d₁ d₂ σ = _ from hσ)) h₀
    rwa [penalize_triple_apply hd, violations, pow_zero, one_mul] at this

end Parallel

/-! ### The trees of Table 3 under the uniform law -/

section Table3

variable [DecidableLE α]

/-- The projective orders with the directions of `σ`. -/
private def fellows (σ : Arrangement α n) :
    Finset (Arrangement α n) :=
  {τ | (∀ p ∈ (Digraph.hasse α).arcs, τ.pattern p = σ.pattern p) ∧ τ.IsProjective}

private theorem freeWordOrder_singleton (σ : Arrangement α n) :
    freeWordOrder α n {σ} =
      if σ.IsProjective then 2⁻¹ ^ #(Digraph.hasse α).arcs * (#(fellows σ) : ℝ≥0∞)⁻¹ else 0 := by
  split_ifs with h
  · have e : (linearizations σ.pattern : Set (Arrangement α n)) = ↑(fellows σ) := by
      ext τ; simp [linearizations, fellows]
    have h' := linearize_comp_singleton (fairDirections α) h
    rw [fairDirections_agree, e, Measure.count_apply_finset, mul_comm] at h'
    exact h'
  · exact linearize_comp_singleton_eq_zero _ h

-- the weight of a set of orders is a polynomial in the penalty, when at most two orders have the
-- same directions
private theorem penalize_freeWordOrder_apply (s : Finset (Arrangement α n)) {m : ℕ}
    (c : Fin m → ℕ) (hm : #C < m)
    (h₂ : ∀ σ ∈ s, σ.IsProjective → #(fellows σ) ∣ 2)
    (hc : ∀ k : Fin m, ∑ σ ∈ s with #(σ.pattern.finalOverInitial C) = k,
      (if σ.IsProjective then 2 / #(fellows σ) else 0) = c k) :
    penalize (freeWordOrder α n) C ε ↑s = 2⁻¹ ^ #(Digraph.hasse α).arcs * 2⁻¹ * ∑ k, c k * ε ^ (k : ℕ) := by
  rw [← sum_measure_singleton]
  have hσ : ∀ σ ∈ s, penalize (freeWordOrder α n) C ε {σ} = 2⁻¹ ^ #(Digraph.hasse α).arcs * 2⁻¹ *
      (((if σ.IsProjective then 2 / #(fellows σ) else 0 : ℕ) : ℝ≥0∞) *
        ε ^ #(σ.pattern.finalOverInitial C)) := fun σ hσ ↦ by
    rw [penalize_apply (k := #(σ.pattern.finalOverInitial C)) (by simp), freeWordOrder_singleton]
    split_ifs with h
    · have hf : (#(fellows σ) : ℝ≥0∞)⁻¹ = 2⁻¹ * ((2 / #(fellows σ) : ℕ) : ℝ≥0∞) := by
        obtain h | h := (Nat.dvd_prime Nat.prime_two).1 (h₂ σ hσ h) <;> rw [h]
        · simp [ENNReal.inv_mul_cancel]
        · simp
      rw [hf]
      ring
    · simp
  have hv : ∀ σ ∈ s, #(σ.pattern.finalOverInitial C) ∈ range m := fun σ _ ↦
    mem_range.2 ((card_le_card (filter_subset _ _)).trans_lt hm)
  rw [sum_congr rfl hσ, ← mul_sum, ← sum_fiberwise_of_maps_to hv]
  simp only [← hc]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((∑ σ ∈ s with #(σ.pattern.finalOverInitial C) = k,
    (if σ.IsProjective then 2 / #(fellows σ) else 0) : ℕ) : ℝ≥0∞) * ε ^ k)]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  rw [Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.1 hσ).2]

private theorem cond_finset_lt_iff [IsFiniteMeasure μ] (s t : Finset (Arrangement α n))
    (p : Arrangement α n → Prop) [DecidablePred p] (hs : μ ↑s ≠ 0) :
    μ[{σ | p σ} | ↑s] < μ[{σ | p σ} | ↑t] ↔
      μ ↑{σ ∈ s | p σ} * μ ↑{σ ∈ t | ¬ p σ} < μ ↑{σ ∈ t | p σ} * μ ↑{σ ∈ s | ¬ p σ} := by
  rw [cond_lt_cond_iff hs (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [coe_filter, Set.inter_def, Set.sdiff_eq, Set.compl_ofPred, Set.mem_ofPred_eq, mem_coe]

private theorem mul_mul_lt_iff {m : ℕ} (a b c d : ℝ≥0∞) :
    2⁻¹ ^ m * 2⁻¹ * a * (2⁻¹ ^ m * 2⁻¹ * b) < 2⁻¹ ^ m * 2⁻¹ * c * (2⁻¹ ^ m * 2⁻¹ * d) ↔
      a * b < c * d := by
  rw [← pow_succ, mul_mul_mul_comm, mul_mul_mul_comm _ c]
  exact ENNReal.mul_lt_mul_iff_right (by simp) (by simp [ENNReal.mul_eq_top])

/-- Table 3: a verb over a verb with two adverbs. -/
abbrev adverbs : ParentMap (Fin 4) := ⟨![0, 0, 1, 1], 0, by decide⟩

/-- Table 3: a noun over two adjectives, the first modified by an adverb. -/
abbrev adjectives : ParentMap (Fin 4) := ⟨![0, 0, 0, 1], 0, by decide⟩

-- the projective orders of the tree: two of the upper verb with the lower, six of the lower verb
-- with its adverbs
example : Nat.card {σ : Arrangement adverbs 4 // σ.IsProjective} = 12 := by
  rw [card_isProjective (α := adverbs) (Fintype.card_fin 4)]
  decide

/-- Table 3, adverbs: in free word order an order with two head-final dependencies is the shorter
one, of length 4 and not 6, less often than an order with one exactly if the penalty is proper. -/
theorem cond_length_adverbs_lt_iff (hε : ε ≠ ⊤) :
    (penalize (freeWordOrder adverbs 4) (Digraph.hasse adverbs).consecutiveArcs ε)[
        {σ | length σ (Digraph.hasse adverbs).consecutiveArcs = 4} |
          {σ | #(pairsIn σ (Digraph.hasse adverbs).consecutiveArcs .headFinal) = 2}] <
      (penalize (freeWordOrder adverbs 4) (Digraph.hasse adverbs).consecutiveArcs ε)[
        {σ | length σ (Digraph.hasse adverbs).consecutiveArcs = 4} |
          {σ | #(pairsIn σ (Digraph.hasse adverbs).consecutiveArcs .headFinal) = 1}] ↔ ε < 1 := by
  have := isProbabilityMeasure_freeWordOrder (α := adverbs) (Fintype.card_fin 4)
  have := isFiniteMeasure_penalize (ν := freeWordOrder adverbs 4) (C := (Digraph.hasse adverbs).consecutiveArcs) hε
  simp only [← coe_filter_univ]
  rw [coe_filter_univ (fun σ : Arrangement _ 4 ↦ length σ (Digraph.hasse adverbs).consecutiveArcs = 4), cond_finset_lt_iff,
    penalize_freeWordOrder_apply _ ![0, 4, 0] (by decide) (by decide +kernel) (by decide +kernel),
    penalize_freeWordOrder_apply _ ![0, 0, 2] (by decide) (by decide +kernel) (by decide +kernel),
    penalize_freeWordOrder_apply _ ![4, 0, 0] (by decide) (by decide +kernel) (by decide +kernel),
    penalize_freeWordOrder_apply _ ![2, 0, 0] (by decide) (by decide +kernel) (by decide +kernel),
    mul_mul_lt_iff]
  · simp only [Fin.sum_univ_three]
    lift ε to NNReal using hε
    norm_cast
    suffices 4 * ε * (2 * ε ^ 2) < 4 * 2 ↔ ε < 1 by simpa using this
    rw [show 4 * ε * (2 * ε ^ 2) = 4 * 2 * ε ^ 3 by ring, mul_lt_iff_lt_one_right (by norm_num),
      pow_lt_one_iff three_ne_zero]
  · rw [penalize_freeWordOrder_apply _ ![2, 4, 0] (by decide) (by decide +kernel)
      (by decide +kernel)]
    simp [Fin.sum_univ_three]

/-- Table 3, adjectives: in free word order, when both adjectives precede the noun their
dependencies have the least length 3 more often than when both follow it, exactly if the penalty is
proper. -/
theorem cond_length_adjectives_lt_iff (hε : ε ≠ ⊤) :
    (penalize (freeWordOrder adjectives 4) (Digraph.hasse adjectives).consecutiveArcs ε)[
        {σ | length σ (parallel adjectives.equiv) = 3} |
          {σ | #(pairsIn σ (parallel adjectives.equiv) .headFinal) = 0}] <
      (penalize (freeWordOrder adjectives 4) (Digraph.hasse adjectives).consecutiveArcs ε)[
        {σ | length σ (parallel adjectives.equiv) = 3} |
          {σ | #(pairsIn σ (parallel adjectives.equiv) .headFinal) = 2}] ↔ ε < 1 := by
  have := isProbabilityMeasure_freeWordOrder (α := adjectives) (Fintype.card_fin 4)
  have := isFiniteMeasure_penalize (ν := freeWordOrder adjectives 4)
    (C := (Digraph.hasse adjectives).consecutiveArcs) hε
  simp only [← coe_filter_univ]
  rw [coe_filter_univ (fun σ : Arrangement _ 4 ↦ length σ (parallel adjectives.equiv) = 3), cond_finset_lt_iff,
    penalize_freeWordOrder_apply _ ![1, 0] (by decide) (by decide +kernel) (by decide +kernel),
    penalize_freeWordOrder_apply _ ![1, 2] (by decide) (by decide +kernel) (by decide +kernel),
    penalize_freeWordOrder_apply _ ![1, 0] (by decide) (by decide +kernel) (by decide +kernel),
    penalize_freeWordOrder_apply _ ![3, 0] (by decide) (by decide +kernel) (by decide +kernel),
    mul_mul_lt_iff]
  · simp only [Fin.sum_univ_two]
    lift ε to NNReal using hε
    norm_cast
    suffices 1 + 2 * ε < 3 ↔ ε < 1 by simpa using this
    rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    push_cast
    constructor <;> intro <;> linarith
  · rw [penalize_freeWordOrder_apply _ ![4, 0] (by decide) (by decide +kernel)
      (by decide +kernel)]
    simp [Fin.sum_univ_two]

end Table3

end Laws

/-! ### The hypotheses at the free-word-order baseline -/

-- any two dependencies take each pair of directions
example [OrderBot α] [PredOrder α] (hn : Fintype.card α = n) {x : (α × α) × (α × α)} (hx : x ∈ (Digraph.hasse α).arcs ×ˢ (Digraph.hasse α).arcs)
    (hne : x.1 ≠ x.2) (c : HeadDirection × HeadDirection) :
    freeWordOrder α n {σ | directions σ x = c} ≠ 0 := by
  refine freeWordOrder_ne_zero hn (fun p ↦ if p = x.1 then c.1 else c.2) fun σ hσ ↦ ?_
  exact Prod.ext ((hσ _ (mem_product.1 hx).1).trans (by simp))
    ((hσ _ (mem_product.1 hx).2).trans (by simp [hne.symm]))

-- a head under a higher head takes each direction together with its two dependents
example [OrderBot α] [PredOrder α] (hn : Fintype.card α = n) {h m d₁ d₂ : α}
    (h₀ : h ⋖ m) (h₁ : m ⋖ d₁) (h₂ : m ⋖ d₂) (a b : HeadDirection) :
    freeWordOrder α n (triple h m d₁ d₂ ⁻¹' {(a, b, b)}) ≠ 0 := by
  have hm : m ≠ h := h₀.ne'
  refine freeWordOrder_ne_zero hn (fun p ↦ if p.1 = h then a else b) fun σ hσ ↦ ?_
  exact Prod.ext ((hσ (h, m) (by simpa)).trans (by simp))
    (Prod.ext ((hσ (m, d₁) (by simpa)).trans (by simp [hm]))
      ((hσ (m, d₂) (by simpa)).trans (by simp [hm])))

-- a law concentrated on one order is not mirror-invariant: the identity order of the chain has no
-- head-final pair and two head-initial ones, against `measure_dlm_card_pairsIn`
example : Measure.dirac ex6a
      {σ | #(pairsIn σ (Digraph.hasse chain).consecutiveArcs .headFinal) = 0} = 1 ∧
    Measure.dirac ex6a
      {σ | #(pairsIn σ (Digraph.hasse chain).consecutiveArcs .headInitial) = 0} = 0 := by
  refine ⟨Measure.dirac_apply_of_mem (by decide), ?_⟩
  rw [Measure.dirac_apply, Set.indicator_of_notMem (by decide)]

/-! ### Nested ordering, §2.2 -/

-- p. 404: dependents of distinct sizes arranged at random grow outward from a head-initial head,
-- the nested order, with probability `1 / k!`: 16.67% for three, 4.17% for four
theorem uniformOn_strictMono {α : Type*} [Fintype α] [DecidableEq α] {ℓ : α → ℕ}
    (hℓ : Function.Injective ℓ) :
    uniformOn .univ {a : Arrangement α (Fintype.card α) | StrictMono (ℓ ∘ a.symm)} =
      ((Fintype.card α)! : ℝ≥0∞)⁻¹ := by
  set e := Fintype.equivFin α
  set f : Fin (Fintype.card α) → ℕ := ℓ ∘ e.symm
  have hf : Function.Injective f := hℓ.comp e.symm.injective
  have hs : {a : Arrangement α (Fintype.card α) | StrictMono (ℓ ∘ a.symm)} =
      {e.trans (Tuple.sort f).symm} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have hπ : a.symm.trans e = Tuple.sort f := by
        refine Tuple.eq_sort_iff.2 ⟨?_, fun i j _ hfij ↦ (hf hfij).le⟩
        simpa [f, Function.comp_def] using h.monotone
      rw [← hπ]
      ext x
      simp
    · rintro rfl
      simpa [f, Function.comp_def] using (Tuple.monotone_sort f).strictMono_of_injective
        (hf.comp (Tuple.sort f).injective)
  rw [uniformOn_univ, hs, Measure.count_singleton, Fintype.card_equiv e, one_div]

end JingBlasiBickel2022
