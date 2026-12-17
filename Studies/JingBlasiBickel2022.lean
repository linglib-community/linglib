module

public import Linglib.Data.UD.DepRel
public import Linglib.Syntax.DependencyGrammar.Catena
public import Linglib.Syntax.WordOrder.ArcLength
public import Linglib.Syntax.DependencyGrammar.Stemma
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

* A sentence is a linearization `σ` of a tree `G`, the graph `G.comap σ.symm`: catenae and their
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
open Stemma (node leaf)
open scoped ENNReal Nat

local instance {α : Type*} {k : ℕ} : MeasurableSpace (Arrangement α k) := ⊤

local instance {α : Type*} {k : ℕ} : DiscreteMeasurableSpace (Arrangement α k) := ⟨fun _ ↦ trivial⟩

variable {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]

/-! ### Two-dependency catenae, §2.2 -/

/-- The parallel two-dependency catenae of `G`: two arcs out of one head, each pair counted once,
with the first dependent at the lower position of `G`. -/
def parallel (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  {x ∈ G.arcs ×ˢ G.arcs | x.1.1 = x.2.1 ∧ x.1.2 < x.2.2}

section Catena

variable {a b c : Fin n}

private theorem exists_symmGen_adj (hcat : G.IsCatena {a, b, c}) (hab : a ≠ b) {v : Fin n}
    (hv : v ∈ ({a, b, c} : Finset (Fin n))) :
    ∃ w ∈ ({a, b, c} : Finset (Fin n)), w ≠ v ∧ SymmGen G.Adj v w := by
  have : Nontrivial ↥(↑({a, b, c} : Finset (Fin n)) : Set (Fin n)) :=
    ⟨⟨⟨a, by simp⟩, ⟨b, by simp⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
  obtain ⟨⟨w, hw⟩, h⟩ := SimpleGraph.Preconnected.exists_adj_of_nontrivial
    (SimpleGraph.Connected.preconnected hcat) ⟨v, by simpa using hv⟩
  rw [SimpleGraph.comap_adj, Function.Embedding.subtype_apply,
    Function.Embedding.subtype_apply] at h
  obtain ⟨hne, hl⟩ : v ≠ w ∧ SymmGen G.Adj v w := h
  exact ⟨w, by simpa using hw, fun e ↦ hne e.symm, hl⟩

private theorem exists_of_symmGen_adj (hg : G.IsBranching) {m x y : Fin n} (hx : SymmGen G.Adj m x)
    (hy : SymmGen G.Adj m y) (hxy : x ≠ y) :
    ∃ z ∈ G.consecutiveArcs ∪ parallel G,
      ({z.1.1, z.1.2, z.2.1, z.2.2} : Finset (Fin n)) = {m, x, y} := by
  simp only [Digraph.consecutiveArcs, parallel, mem_union, mem_filter, mem_product,
    Digraph.mem_arcs]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨((m, x), (m, y)), Or.inr ⟨⟨hx, hy⟩, rfl, h⟩, by ext; simp; tauto⟩
    · exact ⟨((m, y), (m, x)), Or.inr ⟨⟨hy, hx⟩, rfl, h⟩, by ext; simp; tauto⟩
  · exact ⟨((y, m), (m, x)), Or.inl ⟨⟨hy, hx⟩, rfl⟩, by ext; simp; tauto⟩
  · exact ⟨((x, m), (m, y)), Or.inl ⟨⟨hx, hy⟩, rfl⟩, by ext; simp; tauto⟩
  · exact absurd (hg.leftUnique_adj hx hy) hxy

private theorem symmGen_adj_or (hcat : G.IsCatena {a, b, c}) (hab : a ≠ b) :
    SymmGen G.Adj a b ∨ SymmGen G.Adj a c := by
  obtain ⟨t, ht, hta, h⟩ := exists_symmGen_adj hcat hab (v := a) (by simp)
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  exacts [absurd rfl hta, .inl h, .inr h]

-- §2.2: the catenae of three words are the hierarchical and the parallel ones
theorem isCatena_triple_iff (hg : G.IsBranching) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.IsCatena {a, b, c} ↔ ∃ x ∈ G.consecutiveArcs ∪ parallel G,
      ({x.1.1, x.1.2, x.2.1, x.2.2} : Finset (Fin n)) = {a, b, c} := by
  constructor
  · intro hcat
    rcases symmGen_adj_or hcat hab with h₁ | h₂
    · by_cases h₂ : SymmGen G.Adj a c
      · exact exists_of_symmGen_adj hg h₁ h₂ hbc
      · have hc : SymmGen G.Adj c a ∨ SymmGen G.Adj c b :=
          symmGen_adj_or
            (by rwa [show ({c, a, b} : Finset (Fin n)) = {a, b, c} by ext; simp; tauto]) hac.symm
        obtain ⟨z, hz, e⟩ :=
          exists_of_symmGen_adj hg h₁.symm (hc.resolve_left fun h ↦ h₂ h.symm).symm hac
        exact ⟨z, hz, e.trans (by ext; simp; tauto)⟩
    · by_cases h₁ : SymmGen G.Adj a b
      · exact exists_of_symmGen_adj hg h₁ h₂ hbc
      · have hb : SymmGen G.Adj b a ∨ SymmGen G.Adj b c :=
          symmGen_adj_or (by rwa [insert_comm]) hab.symm
        obtain ⟨z, hz, e⟩ :=
          exists_of_symmGen_adj hg h₂.symm (hb.resolve_left fun h ↦ h₁ h.symm).symm hab
        exact ⟨z, hz, e.trans (by ext; simp; tauto)⟩
  · rintro ⟨x, hx, e⟩
    rw [← e, Digraph.IsCatena]
    simp only [Digraph.consecutiveArcs, parallel, mem_union, mem_filter, mem_product,
    Digraph.mem_arcs] at hx
    rcases hx with ⟨⟨h₁, h₂⟩, h⟩ | ⟨⟨h₁, h₂⟩, h, -⟩
    all_goals
      have e : (↑({x.1.1, x.1.2, x.2.1, x.2.2} : Finset (Fin n)) : Set (Fin n)) =
          ↑({x.1.1, x.1.2} : Finset (Fin n)) ∪ ↑({x.2.1, x.2.2} : Finset (Fin n)) := by
        ext; simp; tauto
      rw [e]
      exact SimpleGraph.induce_union_connected
        (SimpleGraph.Connected.preconnected
          (Digraph.isCatena_pair G h₁ (hg.ne_of_adj h₁)))
        (SimpleGraph.Connected.preconnected
          (Digraph.isCatena_pair G h₂ (hg.ne_of_adj h₂)))
        ⟨x.2.1, by simp [h]⟩

end Catena

/-! ### Harmony, head-finality, length and the DLM score -/

section Measures

variable (σ : Arrangement (Fin n) n) (C : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
  (x : (Fin n × Fin n) × (Fin n × Fin n))

/-- The directions in `σ` of the two arcs of a catena. -/
def directions : HeadDirection × HeadDirection :=
  (σ.pattern x.1, σ.pattern x.2)

/-- A catena is harmonic in `σ` when its two arcs have one direction. -/
def IsHarmonic : Prop := (directions σ x).1 = (directions σ x).2

instance : Decidable (IsHarmonic σ x) := inferInstanceAs (Decidable (_ = _))

/-- The head–dependent pairs of the catenae `C`. -/
def pairs : Finset (Fin n × Fin n) := C.image Prod.fst ∪ C.image Prod.snd

/-- The catenae of `C` that are harmonic in `σ`. -/
def harmonic : Finset ((Fin n × Fin n) × (Fin n × Fin n)) := {y ∈ C | IsHarmonic σ y}

/-- The pairs of `C` with direction `d` in `σ`. -/
def pairsIn (d : HeadDirection) : Finset (Fin n × Fin n) :=
  {p ∈ pairs C | σ.headDirection p.1 p.2 = d}

/-- The summed length in `σ` of the pairs of `C`. -/
def length : ℕ := ∑ p ∈ pairs C, Nat.dist (σ p.1) (σ p.2)

/-- §2.4: the DLM score of `σ` against the baseline law `ν`, the probability of a baseline
linearization in which the pairs of `C` are strictly longer. -/
noncomputable def dlm (ν : Measure (Arrangement (Fin n) n)) : ℝ≥0∞ :=
  ν {τ | length σ C < length τ C}

variable {σ C x}

private theorem ne_of_mem_arcs (hg : G.IsBranching) {p : Fin n × Fin n} (hp : p ∈ G.arcs) :
    p.1 ≠ p.2 := hg.ne_of_adj (Digraph.mem_arcs.1 hp)

theorem directions_mirror (hg : G.IsBranching) (hx : x ∈ G.arcs ×ˢ G.arcs) :
    directions σ.mirror x = (directions σ x).map .swap .swap := by
  have hx := mem_product.1 hx
  simp [directions, Arrangement.headDirection_mirror (ne_of_mem_arcs hg hx.1),
    Arrangement.headDirection_mirror (ne_of_mem_arcs hg hx.2)]

private theorem mem_arcs_of_mem_pairs (hC : C ⊆ G.arcs ×ˢ G.arcs) {p : Fin n × Fin n}
    (hp : p ∈ pairs C) : p ∈ G.arcs := by
  simp only [pairs, mem_union, mem_image] at hp
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  exacts [(mem_product.1 (hC hx)).1, (mem_product.1 (hC hx)).2]

-- mirroring keeps the harmonic catenae
theorem harmonic_mirror (hg : G.IsBranching) (hC : C ⊆ G.arcs ×ˢ G.arcs) :
    harmonic σ.mirror C = harmonic σ C :=
  filter_congr fun _ hy ↦ by
    rw [IsHarmonic, IsHarmonic, directions_mirror hg (hC hy)]
    exact HeadDirection.swap_injective.eq_iff

-- mirroring exchanges the head-final and the head-initial pairs
theorem pairsIn_mirror (hg : G.IsBranching) (hC : C ⊆ G.arcs ×ˢ G.arcs) (d : HeadDirection) :
    pairsIn σ.mirror C d = pairsIn σ C d.swap :=
  filter_congr fun p hp ↦ by
    rw [Arrangement.headDirection_mirror (ne_of_mem_arcs hg (mem_arcs_of_mem_pairs hC hp)),
      HeadDirection.swap_eq_iff_eq_swap]

@[simp] theorem length_mirror : length σ.mirror C = length σ C :=
  sum_congr rfl fun p _ ↦ by simp only [Arrangement.mirror_apply, Fin.dist_rev_rev]

-- mirroring keeps the DLM score against any baseline
@[simp] theorem dlm_mirror (ν : Measure (Arrangement (Fin n) n)) :
    dlm σ.mirror C ν = dlm σ C ν := by
  simp only [dlm, length_mirror]

-- a longer linearization has no higher score
theorem dlm_anti {τ : Arrangement (Fin n) n} (h : length σ C ≤ length τ C)
    (ν : Measure (Arrangement (Fin n) n)) : dlm τ C ν ≤ dlm σ C ν :=
  measure_mono fun _ hρ ↦ h.trans_lt hρ

-- §2.4: the score is the same against a mirrored baseline
theorem dlm_map_mirror (ν : Measure (Arrangement (Fin n) n)) :
    dlm σ C (ν.map Arrangement.mirror) = dlm σ C ν := by
  rw [dlm, dlm, Measure.map_apply .of_discrete .of_discrete]
  congr 1
  ext τ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, length_mirror]

-- on catenae covering every arc, the length is the total dependency length
theorem length_eq_totalLength (hC : pairs C = G.arcs) : length σ C =
    (G.comap σ.symm).totalLength := by
  rw [Digraph.totalLength_comap_symm_eq_sum, length, hC]
  simp only [Digraph.arcs, Digraph.outNeighborFinset, sum_filter, Fintype.sum_prod_type]

end Measures

/-! ### Figures 1 and 2a, §§2.1–2.4 -/

/-- §2.1: verbs, nouns, adjectives and adverbs, the categories whose dependencies are
measured. -/
def IsLexical (w : Word) : Prop :=
  w.cat = .VERB ∨ w.cat = .NOUN ∨ w.cat = .ADJ ∨ w.cat = .ADV

instance : DecidablePred IsLexical := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The dependencies of `G` between lexical words, every word kept in place. -/
def lexical (words : Fin n → Word) (G : Digraph (Fin n)) : Digraph (Fin n) where
  Adj v w := IsLexical (words v) ∧ IsLexical (words w) ∧ G.Adj v w

instance (words : Fin n → Word) (G : Digraph (Fin n)) [DecidableRel G.Adj] :
    DecidableRel (lexical words G).Adj :=
  fun v w ↦ inferInstanceAs (Decidable (IsLexical (words v) ∧ IsLexical (words w) ∧ G.Adj v w))

/-- Figure 1: *We certainly fit into certain parts of the article*. -/
def fig1Stemma : Stemma UD.DepRel Word :=
  node ⟨"fit", .VERB, .of⟩
    [(.nsubj, leaf ⟨"We", .PRON, .of⟩), (.advmod, leaf ⟨"certainly", .ADV, .of⟩)]
    [(.obl, node ⟨"parts", .NOUN, .of⟩
      [(.case, leaf ⟨"into", .ADP, .of⟩), (.amod, leaf ⟨"certain", .ADJ, .of⟩)]
      [(.nmod, node ⟨"article", .NOUN, .of⟩
        [(.case, leaf ⟨"of", .ADP, .of⟩), (.det, leaf ⟨"the", .DET, .of⟩)] [])])]

/-- The dependency graph of Figure 1. -/
abbrev fig1 : Digraph (Fin 9) := fig1Stemma.toGraph.unlabelled

/-- The dependencies of Figure 1 between lexical words. -/
abbrev fig1Lexical : Digraph (Fin 9) := lexical fig1Stemma.word fig1

-- Table 2: in Figure 1 the two catenae.consecutiveArcs, one of them harmonic, have three pairs of
-- summed length 7, one of them head-final, and the two parallel catenae, neither harmonic, have
-- four pairs of summed length 8, two of them head-final.
theorem table2 :
    (#fig1Lexical.consecutiveArcs, #(harmonic (Equiv.refl _) fig1Lexical.consecutiveArcs),
        #(pairs fig1Lexical.consecutiveArcs), length (Equiv.refl _) fig1Lexical.consecutiveArcs,
        #(pairsIn (Equiv.refl _) fig1Lexical.consecutiveArcs .headFinal)) = (2, 1, 3, 7, 1) ∧
      (#(parallel fig1Lexical), #(harmonic (Equiv.refl _) (parallel fig1Lexical)),
        #(pairs (parallel fig1Lexical)), length (Equiv.refl _) (parallel fig1Lexical),
        #(pairsIn (Equiv.refl _) (parallel fig1Lexical) .headFinal)) = (2, 0, 4, 8, 2) := by
  decide

/-- Figure 2a: *We fit certainly into certain of the article parts*, a linearization of the tree
of Figure 1 drawn by a baseline. -/
def fig2a : Arrangement (Fin 9) 9 :=
  ⟨![0, 2, 1, 3, 4, 8, 5, 6, 7], ![0, 2, 1, 3, 4, 6, 7, 8, 5], by decide, by decide⟩

-- §2.4: the baseline sample is projective and its hierarchical catenae are 12 words long
theorem length_fig2a :
    (fig1.comap fig2a.symm).IsProjective ∧
      length fig2a fig1Lexical.consecutiveArcs = 12 := by
  decide

/-! ### The four orders of a chain, (6) -/

/-- The chain of (6): `A` heads `B`, which heads `C`. -/
abbrev chain : Digraph (Fin 3) :=
  DependencyGraph.unlabelled <| Stemma.toGraph (L := Unit) (W := Unit) <|
    node () [] [((), node () [] [((), leaf ())])]

/-- (6c): the order `A C B`, initial over final; (6a) is the identity, (6b) its mirror image and
(6d) the mirror image of (6c). -/
def ex6c : Arrangement (Fin 3) 3 := Equiv.swap 1 2

-- (6): the harmonic orders of the chain have length 2 and the disharmonic ones length 3; (6d),
-- the mirror image of (6c), has its length, and is final over initial where (6c) is initial over
-- final.
theorem ex6 :
    (chain.comap (Equiv.refl (Fin 3)).symm).totalLength = 2 ∧
      (chain.comap (Arrangement.mirror (Equiv.refl (Fin 3))).symm).totalLength = 2 ∧
      (chain.comap ex6c.symm).totalLength = 3 ∧
        (chain.comap ex6c.mirror.symm).totalLength = 3 ∧
      directions ex6c.mirror ((0, 1), (1, 2)) = (.headFinal, .headInitial) ∧
      directions ex6c ((0, 1), (1, 2)) = (.headInitial, .headFinal) := by
  have h₁ : (chain.comap (Equiv.refl (Fin 3)).symm).totalLength = 2 := by decide
  have h₂ : (chain.comap ex6c.symm).totalLength = 3 := by decide
  refine ⟨h₁, ?_, h₂, ?_, by decide, by decide⟩
  · rw [Digraph.totalLength_comap_mirror_symm, h₁]
  · rw [Digraph.totalLength_comap_mirror_symm, h₂]

-- (6) lists the projective orders of the chain, one for each pair of directions
theorem projective_chain :
    {σ : Arrangement (Fin 3) 3 | (chain.comap σ.symm).IsProjective} =
        ↑({.refl _, Arrangement.mirror (Equiv.refl (Fin 3)), ex6c, ex6c.mirror} :
          Finset (Arrangement (Fin 3) 3)) ∧
      Set.BijOn (directions · ((0, 1), (1, 2))) {σ | (chain.comap σ.symm).IsProjective}
        .univ := by
  have e : {σ : Arrangement (Fin 3) 3 | (chain.comap σ.symm).IsProjective} =
      ↑({.refl _, Arrangement.mirror (Equiv.refl (Fin 3)), ex6c, ex6c.mirror} :
        Finset (Arrangement (Fin 3) 3)) := by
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
    · exact ⟨.refl _, by simp, by decide⟩
    · exact ⟨ex6c, by simp, by decide⟩
    · exact ⟨ex6c.mirror, by simp, by decide⟩
    · exact ⟨Arrangement.mirror (Equiv.refl (Fin 3)), by simp, by decide⟩

/-! ### Mirror-invariant laws -/

section Laws

variable {μ ν κ : Measure (Arrangement (Fin n) n)} {f : ℕ → ℝ≥0∞}
  {C D : Finset ((Fin n × Fin n) × (Fin n × Fin n))} {x : (Fin n × Fin n) × (Fin n × Fin n)}
  {ε : ℝ≥0∞}

theorem measurePreserving_mirror (hμ : ∀ σ, μ {σ} = f (G.comap σ.symm).totalLength) :
    MeasurePreserving Arrangement.mirror μ μ := by
  refine ⟨.of_discrete, Measure.ext_iff_singleton.2 fun σ ↦ ?_⟩
  have : Arrangement.mirror ⁻¹' {σ} = {σ.mirror} := by
    ext τ
    exact Arrangement.mirror_involutive.eq_iff
  rw [Measure.map_apply .of_discrete .of_discrete, this, hμ, hμ,
    Digraph.totalLength_comap_mirror_symm]

private theorem measure_preimage_mirror (hμ : MeasurePreserving Arrangement.mirror μ μ)
    (s : Set (Arrangement (Fin n) n)) : μ (Arrangement.mirror ⁻¹' s) = μ s :=
  hμ.measure_preimage (MeasurableSet.of_discrete (s := s)).nullMeasurableSet

-- Under a law of linearizations invariant under mirroring, the DLM score has one distribution
-- at `k` head-final pairs and at `k` head-initial pairs, so no such law makes the score fall with
-- head-finality. Every law weighting dependency length alone is one
-- (`measurePreserving_mirror`).
theorem measure_dlm_card_pairsIn (hμ : MeasurePreserving Arrangement.mirror μ μ)
    (hg : G.IsBranching) (hC : C ⊆ G.arcs ×ˢ G.arcs) (S : Set ℝ≥0∞) (k : ℕ) :
    μ {σ | dlm σ C κ ∈ S ∧ #(pairsIn σ C .headFinal) = k} =
      μ {σ | dlm σ C κ ∈ S ∧ #(pairsIn σ C .headInitial) = k} := by
  rw [← measure_preimage_mirror hμ]
  simp only [Set.preimage_ofPred_eq, dlm_mirror, pairsIn_mirror hg hC,
    HeadDirection.swap_headFinal]

-- p. 412: reversing the directions of two dependencies preserves their probability
theorem measure_directions_swap (hμ : MeasurePreserving Arrangement.mirror μ μ)
    (hg : G.IsBranching) (hx : x ∈ G.arcs ×ˢ G.arcs) (top bottom : HeadDirection) :
    μ {σ | directions σ x = (top.swap, bottom.swap)} = μ {σ | directions σ x = (top, bottom)} := by
  rw [← measure_preimage_mirror hμ]
  simp only [Set.preimage_ofPred_eq, directions_mirror hg hx]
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

private theorem cond_lt_cond_iff {s t A : Set (Arrangement (Fin n) n)} (hs₀ : μ s ≠ 0)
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
noncomputable def proportionalOrder (G : Digraph (Fin n))
    (q : Fin n × Fin n → Measure HeadDirection) : Measure (Arrangement (Fin n) n) :=
  linearize G ∘ₘ Measure.pi q

/-- §2.3: the free-word-order baseline, in which every dependency is head-initial or head-final
with equal probability. -/
noncomputable def freeWordOrder (G : Digraph (Fin n)) : Measure (Arrangement (Fin n) n) :=
  proportionalOrder G fun _ ↦ uniformOn .univ

omit [DecidableRel G.Adj] in
theorem isProbabilityMeasure_proportionalOrder (hG : G.IsBranching)
    (q : Fin n × Fin n → Measure HeadDirection) [∀ p, IsProbabilityMeasure (q p)] :
    IsProbabilityMeasure (proportionalOrder G q) :=
  have := isMarkovKernel_linearize (Fintype.card_fin n) hG
  inferInstanceAs (IsProbabilityMeasure (linearize G ∘ₘ Measure.pi q))

omit [DecidableRel G.Adj] in
theorem isProbabilityMeasure_freeWordOrder (hG : G.IsBranching) :
    IsProbabilityMeasure (freeWordOrder G) := isProbabilityMeasure_proportionalOrder hG _

omit [DecidableRel G.Adj] in
theorem measurePreserving_mirror_freeWordOrder (hG : G.IsBranching) :
    MeasurePreserving Arrangement.mirror (freeWordOrder G) (freeWordOrder G) :=
  measurePreserving_mirror_linearize hG measurePreserving_swap_fairDirections

-- every assignment of directions to the dependencies is equally likely
theorem freeWordOrder_agree (hG : G.IsBranching) (d : DirectionPattern (Fin n)) :
    freeWordOrder G {σ | ∀ p ∈ G.arcs, σ.pattern p = d p} = 2⁻¹ ^ #G.arcs := by
  simp only [Digraph.mem_arcs]
  exact (linearize_comp_agree (Fintype.card_fin n) hG _ d).trans (fairDirections_agree d)

theorem freeWordOrder_ne_zero (hG : G.IsBranching) (d : DirectionPattern (Fin n))
    {s : Set (Arrangement (Fin n) n)} (hs : {σ | ∀ p ∈ G.arcs, σ.pattern p = d p} ⊆ s) :
    freeWordOrder G s ≠ 0 := fun h ↦
  pow_ne_zero _ (by simp) ((freeWordOrder_agree hG d).symm.trans (measure_mono_null hs h))

/-! ### A penalty on final over initial, (6) -/

/-- The law `ν` with every final-over-initial catena of `C` downweighted by the factor `ε`. -/
noncomputable def penalize (ν : Measure (Arrangement (Fin n) n))
    (C : Finset ((Fin n × Fin n) × (Fin n × Fin n))) (ε : ℝ≥0∞) :
    Measure (Arrangement (Fin n) n) :=
  ν.withDensity fun σ ↦ ε ^ #(σ.pattern.finalOverInitial C)

theorem penalize_apply {s : Set (Arrangement (Fin n) n)} {k : ℕ}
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
theorem cond_penalize {s : Set (Arrangement (Fin n) n)} {k : ℕ}
    (h : ∀ σ ∈ s, #(σ.pattern.finalOverInitial C) = k) (h₀ : ε ^ k ≠ 0) (h₁ : ε ^ k ≠ ⊤) :
    (penalize ν C ε)[|s] = ν[|s] := by
  ext t -
  rw [cond_apply .of_discrete, cond_apply .of_discrete, penalize_apply h,
    penalize_apply (s := s ∩ t) fun σ hσ ↦ h σ hσ.1, ← ENNReal.div_eq_inv_mul,
    ← ENNReal.div_eq_inv_mul, ENNReal.mul_div_mul_left _ _ h₀ h₁]

private theorem finalOverInitial_eq_filter_headFinal (σ : Arrangement (Fin n) n) :
    σ.pattern.finalOverInitial C =
      {y ∈ C | y.1 ∈ pairsIn σ C .headFinal ∧ y.2 ∉ pairsIn σ C .headFinal} := by
  refine filter_congr fun y hy ↦ ?_
  have h₁ : y.1 ∈ pairs C := mem_union_left _ (mem_image_of_mem _ hy)
  have h₂ : y.2 ∈ pairs C := mem_union_right _ (mem_image_of_mem _ hy)
  simp [pairsIn, h₁, h₂]

private theorem finalOverInitial_eq_filter_headInitial (σ : Arrangement (Fin n) n) :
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
    (penalize ν G.consecutiveArcs (ε ^ 2)).withDensity
        (fun σ ↦ ε ^ ∑ p ∈ G.arcs with σ.pattern p = .headFinal, #(G.inNeighborFinset p.1)) =
      (ν.withDensity fun σ ↦ ε ^ #(σ.pattern.disharmonic G.consecutiveArcs)).withDensity
        fun σ ↦ ε ^ ∑ p ∈ G.arcs with σ.pattern p = .headFinal, #(G.outNeighborFinset p.2) := by
  rw [penalize, ← withDensity_mul _ .of_discrete .of_discrete,
    ← withDensity_mul _ .of_discrete .of_discrete]
  congr 1
  ext σ
  simp only [Pi.mul_apply, ← pow_mul, ← pow_add, σ.pattern.two_mul_card_finalOverInitial_add_sum G]

/-- Given which dependencies of a sentence are head-final, the DLM score has the same
distribution as when the same ones are head-initial and the rest head-final. The penalty can
relate the score to head-finality only by changing which patterns of directions are frequent. -/
theorem cond_dlm_pairsIn (hν : MeasurePreserving Arrangement.mirror ν ν) (hg : G.IsBranching)
    (hD : D ⊆ G.arcs ×ˢ G.arcs) (h₀ : ε ≠ 0) (h₁ : ε ≠ ⊤) (S : Set ℝ≥0∞)
    (P : Finset (Fin n × Fin n)) :
    (penalize ν D ε)[{σ | dlm σ C κ ∈ S} | {σ | pairsIn σ D .headFinal = P}] =
      (penalize ν D ε)[{σ | dlm σ C κ ∈ S} | {σ | pairsIn σ D .headInitial = P}] := by
  rw [cond_penalize (k := #{y ∈ D | y.1 ∈ P ∧ y.2 ∉ P}) ?_ (pow_ne_zero _ h₀)
      (ENNReal.pow_ne_top h₁),
    cond_penalize (k := #{y ∈ D | y.1 ∉ P ∧ y.2 ∈ P}) ?_ (pow_ne_zero _ h₀)
      (ENNReal.pow_ne_top h₁),
    cond_apply .of_discrete, cond_apply .of_discrete, ← measure_preimage_mirror hν,
    ← measure_preimage_mirror hν (_ ∩ _)]
  · simp only [Set.preimage_inter, Set.preimage_ofPred_eq, dlm_mirror, pairsIn_mirror hg hD,
      HeadDirection.swap_headFinal]
  · rintro σ rfl
    rw [finalOverInitial_eq_filter_headInitial]
  · rintro σ rfl
    rw [finalOverInitial_eq_filter_headFinal]

-- Under the penalty a sentence is as likely to have all its dependencies head-final with a
-- given DLM score as to have them all head-initial with that score.
theorem penalize_dlm_pairsIn_eq_pairs (hν : MeasurePreserving Arrangement.mirror ν ν)
    (hg : G.IsBranching) (hD : D ⊆ G.arcs ×ˢ G.arcs) (S : Set ℝ≥0∞) :
    penalize ν D ε {σ | dlm σ C κ ∈ S ∧ pairsIn σ D .headFinal = pairs D} =
      penalize ν D ε {σ | dlm σ C κ ∈ S ∧ pairsIn σ D .headInitial = pairs D} := by
  rw [penalize_apply (k := 0) ?_, penalize_apply (k := 0) ?_, ← measure_preimage_mirror hν]
  · simp only [Set.preimage_ofPred_eq, dlm_mirror, pairsIn_mirror hg hD,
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
    {σ : Arrangement (Fin n) n | (directions σ x).2 = d} ∩ {σ | IsHarmonic σ x} =
      {σ | directions σ x = (d, d)} := by
  ext σ; simp only [IsHarmonic, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.ext_iff]; grind

private theorem sdiff_isHarmonic (d : HeadDirection) :
    {σ : Arrangement (Fin n) n | (directions σ x).2 = d} \ {σ | IsHarmonic σ x} =
      {σ | directions σ x = (d.swap, d)} := by
  ext σ
  rcases h : directions σ x with ⟨_ | _, _ | _⟩ <;> cases d <;> simp [IsHarmonic, h]

-- Fig. 6: under a mirror-invariant law with final over initial downweighted by `ε`, the lower of
-- two dependencies is less often harmonic with the upper one when head-final than when head-
-- initial exactly if the penalty is proper.
theorem cond_isHarmonic_penalize_lt_iff [IsFiniteMeasure ν]
    (hν : MeasurePreserving Arrangement.mirror ν ν) (hg : G.IsBranching)
    (hx : x ∈ G.arcs ×ˢ G.arcs) (hε : ε ≠ ⊤)
    (hII : ν {σ | directions σ x = (.headInitial, .headInitial)} ≠ 0)
    (hFI : ν {σ | directions σ x = (.headFinal, .headInitial)} ≠ 0) :
    (penalize ν {x} ε)[{σ | IsHarmonic σ x} | {σ | (directions σ x).2 = .headFinal}] <
        (penalize ν {x} ε)[{σ | IsHarmonic σ x} | {σ | (directions σ x).2 = .headInitial}] ↔
      ε < 1 := by
  have := isFiniteMeasure_penalize (ν := ν) (C := {x}) hε
  have hFF := measure_directions_swap hν hg hx .headInitial .headInitial
  have hIF := measure_directions_swap hν hg hx .headFinal .headInitial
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
    have h₀ := measure_mono_null (inter_isHarmonic .headFinal ▸ Set.inter_subset_left) h
    rwa [penalize_singleton_apply, ite_eq_right (by decide), one_mul] at h₀

-- a penalty on directions can be put on the directions before they are linearized
theorem penalize_linearize (π : Measure (DirectionPattern (Fin n))) (ε : ℝ≥0∞) :
    penalize (linearize G ∘ₘ π) G.consecutiveArcs ε =
      linearize G ∘ₘ π.withDensity fun d ↦ ε ^ #(d.finalOverInitial G.consecutiveArcs) := by
  refine linearize_comp_withDensity π
    (f := fun d ↦ ε ^ #(d.finalOverInitial G.consecutiveArcs)) fun d d' h ↦
      congrArg (ε ^ #·) (filter_congr fun y hy ↦ ?_)
  obtain ⟨h₁, h₂⟩ := mem_product.1 (G.consecutiveArcs_subset hy)
  rw [h _ (Digraph.mem_arcs.1 h₁), h _ (Digraph.mem_arcs.1 h₂)]

private theorem penalize_proportionalOrder_directions (hG : G.IsBranching)
    (q : Fin n × Fin n → Measure HeadDirection) [∀ p, IsProbabilityMeasure (q p)]
    (hx : x ∈ G.consecutiveArcs) (s t : HeadDirection) :
    penalize (proportionalOrder G q) G.consecutiveArcs ε {σ | directions σ x = (s, t)} =
      ∑ d : DirectionPattern (Fin n) with d x.1 = s ∧ d x.2 = t,
        (∏ p, q p {d p}) * ε ^ #(d.finalOverInitial G.consecutiveArcs) := by
  obtain ⟨hx₁, hx₂⟩ := mem_product.1 (G.consecutiveArcs_subset hx)
  have e : {σ : Arrangement (Fin n) n | directions σ x = (s, t)} = Arrangement.pattern ⁻¹'
      ↑({d | d x.1 = s ∧ d x.2 = t} : Finset (DirectionPattern (Fin n))) := by
    ext σ; simp [directions, -Arrangement.pattern_apply]
  rw [proportionalOrder, penalize_linearize, e,
    linearize_comp_preimage_pattern (Fintype.card_fin n) hG, ← sum_measure_singleton]
  · refine sum_congr rfl fun d _ ↦ ?_
    rw [withDensity_apply _ .of_discrete, lintegral_singleton, Measure.pi_singleton, mul_comm]
  · intro d d' h
    simp [h _ (Digraph.mem_arcs.1 hx₁), h _ (Digraph.mem_arcs.1 hx₂)]

/-- Fig. 6 for a whole sentence: when no dependency is head-final more often than head-initial
and each final-over-initial pair is downweighted by `ε < 1`, at every hierarchical catena the lower
dependency is less often harmonic when head-final than when head-initial. -/
theorem cond_isHarmonic_penalize_proportionalOrder_lt (hG : G.IsBranching)
    (q : Fin n × Fin n → Measure HeadDirection) [∀ p, IsProbabilityMeasure (q p)]
    (hq₀ : ∀ p, q p {.headFinal} ≠ 0) (hq : ∀ p, q p {.headFinal} ≤ q p {.headInitial})
    (hx : x ∈ G.consecutiveArcs) (hε : ε < 1) :
    (penalize (proportionalOrder G q) G.consecutiveArcs ε)[{σ | IsHarmonic σ x} |
        {σ | (directions σ x).2 = .headFinal}] <
      (penalize (proportionalOrder G q) G.consecutiveArcs ε)[{σ | IsHarmonic σ x} |
        {σ | (directions σ x).2 = .headInitial}] := by
  have := isProbabilityMeasure_proportionalOrder hG q
  have := isFiniteMeasure_penalize (ν := proportionalOrder G q) (C := G.consecutiveArcs) hε.ne_top
  have hq₁ : ∀ p s, q p {s} ≠ 0 := fun p s ↦ by
    cases s
    exacts [fun h ↦ hq₀ p (le_zero_iff.1 (h ▸ hq p)), hq₀ p]
  rw [cond_lt_cond_iff ?_ (measure_ne_top _ _) (measure_ne_top _ _), inter_isHarmonic,
    inter_isHarmonic, sdiff_isHarmonic, sdiff_isHarmonic]
  · simp only [penalize_proportionalOrder_directions hG q hx, HeadDirection.swap_headInitial,
      HeadDirection.swap_headFinal]
    lift ε to NNReal using hε.ne_top
    obtain ⟨g, hg⟩ : ∃ g : Fin n × Fin n → HeadDirection → NNReal, ∀ p s, q p {s} = g p s :=
      ⟨fun p s ↦ (q p {s}).toNNReal, fun p s ↦ (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm⟩
    simp only [hg] at hq hq₁ ⊢
    have h := DirectionPattern.sum_weight_mul_sum_weight_lt (R := ℝ) (x := x)
      (v := fun s t ↦ if s = .headFinal ∧ t = .headInitial then (ε : ℝ) else 1)
      (g := fun p s ↦ (g p s : ℝ)) hG
      (by simp) (by simp) (by simp) (by simpa [FinalOverFinalEffect] using hε) (by simpa using hε)
      (fun p s ↦ NNReal.coe_pos.2 (pos_iff_ne_zero.2 (ENNReal.coe_ne_zero.1 (hq₁ p s))))
      (fun p ↦ NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 (hq p))) hx
    simp only [DirectionPattern.weight_ite] at h
    exact_mod_cast h
  · intro h
    have h₀ := measure_mono_null (inter_isHarmonic .headFinal ▸ Set.inter_subset_left) h
    rw [penalize_proportionalOrder_directions hG q hx, sum_eq_zero_iff] at h₀
    have h₁ := h₀ (fun _ ↦ .headFinal) (by simp)
    have e : DirectionPattern.finalOverInitial (fun _ ↦ .headFinal) G.consecutiveArcs = ∅ :=
      filter_eq_empty_iff.2 fun _ _ h ↦ by simp at h
    rw [e, card_empty, pow_zero, mul_one, prod_eq_zero_iff] at h₁
    obtain ⟨p, -, hp⟩ := h₁
    exact hq₀ p hp

-- for a sentence with one hierarchical catena the proportion of head-final order in its upper
-- dependency decides: a strongly head-final one reverses the asymmetry under a proper penalty
theorem cond_isHarmonic_penalize_proportionalOrder_lt_iff (hG : G.IsBranching)
    (q : Fin n × Fin n → Measure HeadDirection) [∀ p, IsProbabilityMeasure (q p)]
    (hq : ∀ p s, q p {s} ≠ 0) (hx : G.consecutiveArcs = {x}) (hε : ε ≠ ⊤) :
    (penalize (proportionalOrder G q) G.consecutiveArcs ε)[{σ | IsHarmonic σ x} |
        {σ | (directions σ x).2 = .headFinal}] <
      (penalize (proportionalOrder G q) G.consecutiveArcs ε)[{σ | IsHarmonic σ x} |
        {σ | (directions σ x).2 = .headInitial}] ↔
      ε * q x.1 {.headFinal} ^ 2 < q x.1 {.headInitial} ^ 2 := by
  have := isProbabilityMeasure_proportionalOrder hG q
  have := isFiniteMeasure_penalize (ν := proportionalOrder G q) (C := G.consecutiveArcs) hε
  have hx' : x ∈ G.consecutiveArcs := hx ▸ mem_singleton_self x
  have hne : x.1 ≠ x.2 := fun h ↦ by
    obtain ⟨h₁, h₂⟩ := mem_filter.1 hx'
    exact hG.ne_of_adj (Digraph.mem_arcs.1 (mem_product.1 h₁).1) (h ▸ h₂.symm)
  have hsum : ∀ s t, ∑ d : DirectionPattern (Fin n) with d x.1 = s ∧ d x.2 = t,
      ∏ p, q p {d p} = q x.1 {s} * q x.2 {t} := fun s t ↦ by
    have e : (↑({d | d x.1 = s ∧ d x.2 = t} : Finset (DirectionPattern (Fin n))) :
        Set (DirectionPattern (Fin n))) =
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
  have hval : ∀ s t, penalize (proportionalOrder G q) G.consecutiveArcs ε
      {σ | directions σ x = (s, t)} =
        q x.1 {s} * q x.2 {t} * if s = .headFinal ∧ t = .headInitial then ε else 1 := fun s t ↦ by
    rw [penalize_proportionalOrder_directions hG q hx', ← hsum, sum_mul]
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
    have h₀ := measure_mono_null (inter_isHarmonic .headFinal ▸ Set.inter_subset_left) h
    rw [hval] at h₀
    simp [hq] at h₀

/-! ### Final over final as harmony -/

/-- A penalty on final over initial turns the proportional baseline into one with other
proportions and a penalty on disharmony. The odds of head-final order are lowered by a factor for
each dependent of the dependent and raised by one for each head of the head. -/
theorem exists_penalize_proportionalOrder_eq (q : Fin n × Fin n → Measure HeadDirection)
    [∀ p, IsProbabilityMeasure (q p)] {δ : ℝ≥0∞} (h₀ : δ ≠ 0) (hδ : δ ≠ ⊤) :
    ∃ q' : Fin n × Fin n → Measure HeadDirection, (∀ p, IsProbabilityMeasure (q' p)) ∧
      (∀ p ∈ G.arcs, q' p {.headFinal} * q p {.headInitial} * δ ^ #(G.inNeighborFinset p.1) =
        q p {.headFinal} * q' p {.headInitial} * δ ^ #(G.outNeighborFinset p.2)) ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ penalize (proportionalOrder G q) G.consecutiveArcs (δ ^ 2) =
        c • (proportionalOrder G q').withDensity
          fun σ ↦ δ ^ #(σ.pattern.disharmonic G.consecutiveArcs) := by
  let f : Fin n × Fin n → HeadDirection → ℝ≥0∞ := fun p s ↦
    if p ∈ G.arcs ∧ s = .headFinal then
      δ ^ #(G.outNeighborFinset p.2) * (δ ^ #(G.inNeighborFinset p.1))⁻¹ else 1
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
  let Z : Fin n × Fin n → ℝ≥0∞ := fun p ↦ (q p).withDensity (f p) .univ
  have hZ₀ : ∀ p, Z p ≠ 0 := fun p h ↦ by
    have := (withDensity_apply_eq_zero' (μ := q p) (f := f p) (s := .univ) .of_discrete).1 h
    simp [hf₀] at this
  have hZ : ∀ p, Z p ≠ ⊤ := fun p ↦ by
    simp only [Z, withDensity_apply _ MeasurableSet.of_discrete, Measure.restrict_univ,
      lintegral_fintype]
    exact ENNReal.sum_ne_top.2 fun s _ ↦ ENNReal.mul_ne_top (hf p s) (measure_ne_top _ _)
  let q' : Fin n × Fin n → Measure HeadDirection := fun p ↦ (Z p)⁻¹ • (q p).withDensity (f p)
  have hq' : ∀ p s, q' p {s} = (Z p)⁻¹ * (f p s * q p {s}) := fun p s ↦ by
    rw [smul_apply, smul_eq_mul, withDensity_apply _ .of_discrete, lintegral_singleton]
  have hP : ∀ p, IsProbabilityMeasure (q' p) := fun p ↦
    ⟨ENNReal.inv_mul_cancel (hZ₀ p) (hZ p)⟩
  refine ⟨q', hP, fun p hp ↦ ?_, ∏ p, Z p, prod_ne_zero_iff.2 fun p _ ↦ hZ₀ p,
    ENNReal.prod_ne_top fun p _ ↦ hZ p, ?_⟩
  · have : (δ ^ #(G.inNeighborFinset p.1))⁻¹ * δ ^ #(G.inNeighborFinset p.1) = 1 :=
      ENNReal.inv_mul_cancel (pow_ne_zero _ h₀) (ENNReal.pow_ne_top hδ)
    simp only [hq', f, hp, true_and, ite_true, reduceCtorEq, and_false, ite_false, one_mul]
    calc _ = (Z p)⁻¹ * q p {.headFinal} * q p {.headInitial} * δ ^ #(G.outNeighborFinset p.2) *
        ((δ ^ #(G.inNeighborFinset p.1))⁻¹ * δ ^ #(G.inNeighborFinset p.1)) := by ring
      _ = _ := by rw [this]; ring
  · have hdis : (proportionalOrder G q').withDensity
        (fun σ ↦ δ ^ #(σ.pattern.disharmonic G.consecutiveArcs)) = linearize G ∘ₘ
          (Measure.pi q').withDensity fun d : DirectionPattern (Fin n) ↦
            δ ^ #(d.disharmonic G.consecutiveArcs) := by
      refine linearize_comp_withDensity _
        (f := fun d ↦ δ ^ #(d.disharmonic G.consecutiveArcs)) fun d d' h ↦
          congrArg (δ ^ #·) (filter_congr fun y hy ↦ ?_)
      obtain ⟨h₁, h₂⟩ := mem_product.1 (G.consecutiveArcs_subset hy)
      rw [h _ (Digraph.mem_arcs.1 h₁), h _ (Digraph.mem_arcs.1 h₂)]
    rw [hdis, proportionalOrder, penalize_linearize, ← Measure.comp_smul]
    refine congrArg (linearize G ∘ₘ ·) (Measure.ext_of_singleton fun d ↦ ?_)
    have hid : (δ ^ 2) ^ #(d.finalOverInitial G.consecutiveArcs) =
        δ ^ #(d.disharmonic G.consecutiveArcs) * ∏ p, f p (d p) := by
      have h := congrArg (δ ^ ·) (d.two_mul_card_finalOverInitial_add_sum G)
      simp only [pow_add, pow_mul, ← prod_pow_eq_pow_sum] at h
      have e : ∏ p, f p (d p) =
          (∏ p ∈ G.arcs with d p = .headFinal, δ ^ #(G.outNeighborFinset p.2)) *
          (∏ p ∈ G.arcs with d p = .headFinal, δ ^ #(G.inNeighborFinset p.1))⁻¹ := by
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
    calc _ = ((∏ p, Z p) * ∏ p, (Z p)⁻¹) * (δ ^ #(d.disharmonic G.consecutiveArcs) *
        (∏ p, f p (d p)) * ∏ p, q p {d p}) := by rw [hc, one_mul]
      _ = _ := by ring

-- the penalized law shows a final-over-final effect exactly when the penalty is proper
theorem finalOverFinalEffect_penalize_iff [IsFiniteMeasure ν]
    (hν : MeasurePreserving Arrangement.mirror ν ν) (hg : G.IsBranching)
    (hx : x ∈ G.arcs ×ˢ G.arcs)
    (hFI : ν {σ | directions σ x = (.headFinal, .headInitial)} ≠ 0) :
    FinalOverFinalEffect
        (fun top bottom ↦ penalize ν {x} ε {σ | directions σ x = (top, bottom)}) ↔ ε < 1 := by
  have hIF := measure_directions_swap hν hg hx .headFinal .headInitial
  simp only [HeadDirection.swap_headInitial, HeadDirection.swap_headFinal] at hIF
  simp only [FinalOverFinalEffect, penalize_singleton_apply, hIF, Prod.mk.injEq, reduceCtorEq,
    and_self, ↓reduceIte]
  exact ENNReal.mul_lt_mul_iff_left hFI (measure_ne_top _ _)

-- the penalized law prefers harmony exactly when the unpenalized law does
theorem prefersHarmony_penalize_iff (hν : MeasurePreserving Arrangement.mirror ν ν)
    (hg : G.IsBranching) (hx : x ∈ G.arcs ×ˢ G.arcs) (hε : ε ≤ 1) :
    PrefersHarmony (fun top bottom ↦ penalize ν {x} ε {σ | directions σ x = (top, bottom)}) ↔
      PrefersHarmony (fun top bottom ↦ ν {σ | directions σ x = (top, bottom)}) := by
  have hs := measure_directions_swap hν hg hx
  refine ⟨fun h ↦ (prefersHarmony_iff_of_swap hs).2 ?_, fun h top bottom d hne ↦ ?_⟩
  · simpa [penalize_singleton_apply] using h .headInitial .headFinal .headInitial (by decide)
  · replace h := h top bottom d hne
    have hd : (d, d) ≠ (.headFinal, .headInitial) := by cases d <;> decide
    simp only [penalize_singleton_apply, ite_eq_right hd, one_mul]
    split_ifs
    exacts [(mul_le_of_le_one_left' hε).trans_lt h, by rwa [one_mul]]

/-! ### Parallel catenae under a head, Table 3 and Fig. 5 -/

section Parallel

variable {h m d₁ d₂ : Fin n}

/-- The hierarchical catenae of a head `h` over a head `m` with the two dependents `d₁` and
`d₂`. -/
def overPair (h m d₁ d₂ : Fin n) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  {((h, m), (m, d₁)), ((h, m), (m, d₂))}

/-- The directions in `σ` of `h` over `m`, `m` over `d₁` and `m` over `d₂`. -/
def triple (h m d₁ d₂ : Fin n) (σ : Arrangement (Fin n) n) :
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
  have e : ∀ c, {σ | (triple h m d₁ d₂ σ).2 = c} =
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
  have e₁ : ∀ d, {σ | (triple h m d₁ d₂ σ).1 = d} ∩
      {σ | (triple h m d₁ d₂ σ).2.1 = (triple h m d₁ d₂ σ).2.2} =
      triple h m d₁ d₂ ⁻¹' (({(d, .headInitial, .headInitial), (d, .headFinal, .headFinal)} :
        Finset (HeadDirection × HeadDirection × HeadDirection)) : Set _) := fun d ↦ by
    ext σ
    rcases hc : triple h m d₁ d₂ σ with ⟨a, _ | _, _ | _⟩ <;> simp [hc]
  have e₂ : ∀ d, {σ | (triple h m d₁ d₂ σ).1 = d} \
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

/-- The projective orders with the directions of `σ`. -/
private def fellows (G : Digraph (Fin n)) [DecidableRel G.Adj] (σ : Arrangement (Fin n) n) :
    Finset (Arrangement (Fin n) n) :=
  {τ | (∀ p ∈ G.arcs, τ.pattern p = σ.pattern p) ∧ (G.comap τ.symm).IsProjective}

private theorem freeWordOrder_singleton (σ : Arrangement (Fin n) n) :
    freeWordOrder G {σ} =
      if (G.comap σ.symm).IsProjective then 2⁻¹ ^ #G.arcs * (#(fellows G σ) : ℝ≥0∞)⁻¹ else 0 := by
  split_ifs with h
  · have e : (linearizations G σ.pattern : Set (Arrangement (Fin n) n)) = ↑(fellows G σ) := by
      ext τ; simp [linearizations, fellows]
    have h' := linearize_comp_singleton (fairDirections (Fin n)) h
    rw [fairDirections_agree, e, Measure.count_apply_finset, mul_comm] at h'
    exact h'
  · exact linearize_comp_singleton_eq_zero _ h

-- the weight of a set of orders is a polynomial in the penalty, when at most two orders have the
-- same directions
private theorem penalize_freeWordOrder_apply (s : Finset (Arrangement (Fin n) n)) {m : ℕ}
    (c : Fin m → ℕ) (hm : #C < m)
    (h₂ : ∀ σ ∈ s, (G.comap σ.symm).IsProjective → #(fellows G σ) ∣ 2)
    (hc : ∀ k : Fin m, ∑ σ ∈ s with #(σ.pattern.finalOverInitial C) = k,
      (if (G.comap σ.symm).IsProjective then 2 / #(fellows G σ) else 0) = c k) :
    penalize (freeWordOrder G) C ε ↑s = 2⁻¹ ^ #G.arcs * 2⁻¹ * ∑ k, c k * ε ^ (k : ℕ) := by
  rw [← sum_measure_singleton]
  have hσ : ∀ σ ∈ s, penalize (freeWordOrder G) C ε {σ} = 2⁻¹ ^ #G.arcs * 2⁻¹ *
      (((if (G.comap σ.symm).IsProjective then 2 / #(fellows G σ) else 0 : ℕ) : ℝ≥0∞) *
        ε ^ #(σ.pattern.finalOverInitial C)) := fun σ hσ ↦ by
    rw [penalize_apply (k := #(σ.pattern.finalOverInitial C)) (by simp), freeWordOrder_singleton]
    split_ifs with h
    · have hf : (#(fellows G σ) : ℝ≥0∞)⁻¹ = 2⁻¹ * ((2 / #(fellows G σ) : ℕ) : ℝ≥0∞) := by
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
    (if (G.comap σ.symm).IsProjective then 2 / #(fellows G σ) else 0) : ℕ) : ℝ≥0∞) * ε ^ k)]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  rw [Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.1 hσ).2]

private theorem cond_finset_lt_iff [IsFiniteMeasure μ] (s t : Finset (Arrangement (Fin n) n))
    (p : Arrangement (Fin n) n → Prop) [DecidablePred p] (hs : μ ↑s ≠ 0) :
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
abbrev adverbs : Digraph (Fin 4) := .ofArcs [(0, 1), (1, 2), (1, 3)]

/-- Table 3: a noun over two adjectives, the first modified by an adverb. -/
abbrev adjectives : Digraph (Fin 4) := .ofArcs [(0, 1), (0, 2), (1, 3)]

-- the projective orders of the tree: two of the upper verb with the lower, six of the lower verb
-- with its adverbs
example : Nat.card {σ : Arrangement (Fin 4) 4 // (adverbs.comap σ.symm).IsProjective} = 12 := by
  rw [card_projective_of_isArborescence (r := 0) (Fintype.card_fin 4) (by decide)]
  decide

/-- Table 3, adverbs: in free word order an order with two head-final dependencies is the shorter
one, of length 4 and not 6, less often than an order with one exactly if the penalty is proper. -/
theorem cond_length_adverbs_lt_iff (hε : ε ≠ ⊤) :
    (penalize (freeWordOrder adverbs) adverbs.consecutiveArcs ε)[
        {σ | length σ adverbs.consecutiveArcs = 4} |
          {σ | #(pairsIn σ adverbs.consecutiveArcs .headFinal) = 2}] <
      (penalize (freeWordOrder adverbs) adverbs.consecutiveArcs ε)[
        {σ | length σ adverbs.consecutiveArcs = 4} |
          {σ | #(pairsIn σ adverbs.consecutiveArcs .headFinal) = 1}] ↔ ε < 1 := by
  have := isProbabilityMeasure_freeWordOrder (G := adverbs) (by decide)
  have := isFiniteMeasure_penalize (ν := freeWordOrder adverbs) (C := adverbs.consecutiveArcs) hε
  simp only [← coe_filter_univ]
  rw [coe_filter_univ (fun σ ↦ length σ adverbs.consecutiveArcs = 4), cond_finset_lt_iff,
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
    (penalize (freeWordOrder adjectives) adjectives.consecutiveArcs ε)[
        {σ | length σ (parallel adjectives) = 3} |
          {σ | #(pairsIn σ (parallel adjectives) .headFinal) = 0}] <
      (penalize (freeWordOrder adjectives) adjectives.consecutiveArcs ε)[
        {σ | length σ (parallel adjectives) = 3} |
          {σ | #(pairsIn σ (parallel adjectives) .headFinal) = 2}] ↔ ε < 1 := by
  have := isProbabilityMeasure_freeWordOrder (G := adjectives) (by decide)
  have := isFiniteMeasure_penalize (ν := freeWordOrder adjectives)
    (C := adjectives.consecutiveArcs) hε
  simp only [← coe_filter_univ]
  rw [coe_filter_univ (fun σ ↦ length σ (parallel adjectives) = 3), cond_finset_lt_iff,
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
example (hG : G.IsBranching) {x : (Fin n × Fin n) × (Fin n × Fin n)} (hx : x ∈ G.arcs ×ˢ G.arcs)
    (hne : x.1 ≠ x.2) (c : HeadDirection × HeadDirection) :
    freeWordOrder G {σ | directions σ x = c} ≠ 0 := by
  refine freeWordOrder_ne_zero hG (fun p ↦ if p = x.1 then c.1 else c.2) fun σ hσ ↦ ?_
  exact Prod.ext ((hσ _ (mem_product.1 hx).1).trans (by simp))
    ((hσ _ (mem_product.1 hx).2).trans (by simp [hne.symm]))

-- a head under a higher head takes each direction together with its two dependents
example (hG : G.IsBranching) {h m d₁ d₂ : Fin n} (h₀ : G.Adj h m) (h₁ : G.Adj m d₁)
    (h₂ : G.Adj m d₂) (a b : HeadDirection) :
    freeWordOrder G (triple h m d₁ d₂ ⁻¹' {(a, b, b)}) ≠ 0 := by
  have hm : m ≠ h := (hG.ne_of_adj h₀).symm
  refine freeWordOrder_ne_zero hG (fun p ↦ if p.1 = h then a else b) fun σ hσ ↦ ?_
  exact Prod.ext ((hσ (h, m) (by simpa)).trans (by simp))
    (Prod.ext ((hσ (m, d₁) (by simpa)).trans (by simp [hm]))
      ((hσ (m, d₂) (by simpa)).trans (by simp [hm])))

-- a law concentrated on one order is not mirror-invariant: the identity order of the chain has no
-- head-final pair and two head-initial ones, against `measure_dlm_card_pairsIn`
example : Measure.dirac (Equiv.refl (Fin 3))
      {σ | #(pairsIn σ chain.consecutiveArcs .headFinal) = 0} = 1 ∧
    Measure.dirac (Equiv.refl (Fin 3))
      {σ | #(pairsIn σ chain.consecutiveArcs .headInitial) = 0} = 0 := by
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
