module

public import Studies.Haspelmath1997
public import Linglib.Core.Combinatorics.SimpleGraph.GreedySupport
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.ProdSigma

/-!
# Regier, Khetarpal & Majid (2013): Inferring semantic maps

A *semantic map* is a graph on grammatical functions in which the functions of each form of each
language are connected. The semantic map inference problem takes the sets of functions as given and
asks for a semantic map with as few lines as possible, that is, for a support of the family of sets
whose number of edges is least.

For the combinations of indefinite functions in Haspelmath's sample of forty languages, Haspelmath's
own map has ten lines, and on the combinations alone one of them can be dropped, as Croft and Poole
observe. Eight of the ten lines cannot be dropped, and the other two, from irrealis non-specific to
question and to conditional, can each be dropped but not both. The two maps this leaves are exactly
the smallest maps there are. The combinations do not choose between them, since each that has
irrealis non-specific has either both question and conditional or neither, and no map is contained
in every other.

The paper infers a map by a greedy procedure due to Angluin, Aspnes, and Reyzin. It starts from no
lines and adds, one at a time, the line that joins separate parts of as many markers as possible,
until every marker is connected. The map it returns fits the markers and has at most
`1 + 1/2 + ⋯ + 1/n` times as many lines as the smallest, where no two functions share more than `n`
markers. From Haspelmath's database the paper obtains his map without the line from irrealis
non-specific to conditional, and the attested combinations give the same map here. That line and the
one to question join the same combinations, so with another order of the lines the procedure leaves
out the other.

The paper also infers a map of 71 spatial scenes from the terms of nine languages, on which all but
one of the English terms are connected. Many of its connected regions seem implausible as meanings,
such as long chains of scenes, and the paper concludes that connectedness appears to be too loose a
constraint on categories. This part is not formalized.

## Implementation notes

The paper runs the procedure on the 140 categories of the forty languages, in a file that Haspelmath
supplied. The input here is his table of attested combinations, which lists each of 37 combinations
once. The maps that fit, and the smallest of them, depend only on which combinations occur. What the
procedure returns also depends on how often each does: with three copies of the combination of
conditional, indirect negation, and comparative it returns a map of ten lines, one of them not on
Haspelmath's map.

The paper maximizes the sum, over the markers, of one less the number of components. The sum used
here has the number of functions of each marker in place of one, which adds a constant. The paper
leaves ties to the order in which lines are considered. Here the first line in the order of a list
of the functions is taken.

The paper says that the procedure comes nearly as close to the smallest map as is possible, and
gives no figure. [angluin-aspnes-reyzin-2010] prove a bound that grows as the logarithm of the
number of markers. The sum `1 + 1/2 + ⋯ + 1/n` is the factor in their proof, where `n` is the number
of markers that the first line joins, and they take it from [wolsey-1982].

[haspelmath-1997]'s map rests on languages outside the sample as well, so that a line the
combinations do not require may be required by those.

## References

* [regier-khetarpal-majid-2013]
* [haspelmath-1997]
* [croft-poole-2008]
* [angluin-aspnes-reyzin-2010]
* [wolsey-1982]
-/

@[expose] public section

namespace RegierKhetarpalMajid2013

open Indefinite HaspelmathFunction Haspelmath1997 SimpleGraph

variable {G : SimpleGraph HaspelmathFunction}

theorem question_mem_iff_conditional_mem : ∀ c ∈ attestedCombinations, irrealis ∈ c.2 →
    (question ∈ c.2 ↔ conditional ∈ c.2) := by
  decide

/-! ### The lines a semantic map must have -/

/-- `Links S` says that the lines `S` link each function of an attested combination to another
function of the combination, if it has one. -/
def Links (S : Finset (Sym2 HaspelmathFunction)) : Prop :=
  ∀ s ∈ attestedCombinations.map (·.2), ∀ f ∈ s, (s.erase f).Nonempty → ∃ g ∈ s.erase f, s(f, g) ∈ S

instance : DecidablePred Links := fun S ↦
  inferInstanceAs (Decidable (∀ s ∈ attestedCombinations.map (·.2), ∀ f ∈ s, (s.erase f).Nonempty →
    ∃ g ∈ s.erase f, s(f, g) ∈ S))

theorem exists_adj_of_mem (hG : G.IsSupport attestedRegions) {s : Finset HaspelmathFunction}
    {f : HaspelmathFunction} (hs : s ∈ attestedCombinations.map (·.2)) (hf : f ∈ s)
    (hs' : (s.erase f).Nonempty) : ∃ g ∈ s.erase f, G.Adj f g := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
  obtain ⟨g, hg⟩ := hs'
  obtain ⟨d, hd, hfd⟩ := exists_adj_mem_of_induce_preconnected (hG _ ⟨c, hc, rfl⟩).preconnected
    ⟨f, hf, g, Finset.mem_of_mem_erase hg, (Finset.ne_of_mem_erase hg).symm⟩ hf
  exact ⟨d, Finset.mem_erase.2 ⟨hfd.ne', hd⟩, hfd⟩

theorem links_of_isSupport {S : Finset (Sym2 HaspelmathFunction)}
    (hS : (fromEdgeSet ↑S).IsSupport attestedRegions) : Links S := fun _ hs _ hf hs' ↦
  let ⟨g, hg, hfg⟩ := exists_adj_of_mem hS hs hf hs'
  ⟨g, hg, ((fromEdgeSet_adj _).1 hfg).1⟩

theorem deleteEdges_implicationalMap (e : Sym2 HaspelmathFunction) :
    implicationalMap.deleteEdges {e} = fromEdgeSet ↑(mapEdges.erase e) := by
  simp

theorem isSupport_deleteEdges_iff {e : Sym2 HaspelmathFunction} (he : e ∈ mapEdges) :
    (implicationalMap.deleteEdges {e}).IsSupport attestedRegions ↔
      e = s(irrealis, question) ∨ e = s(irrealis, conditional) := by
  rw [deleteEdges_implicationalMap]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have key : ∀ e ∈ mapEdges, Links (mapEdges.erase e) →
        e = s(irrealis, question) ∨ e = s(irrealis, conditional) := by decide +kernel
    exact key e he (links_of_isSupport h)
  · rintro (rfl | rfl) <;>
      simp only [isSupport_attestedRegions_iff, connected_iff_exists_forall_reachable] <;>
      decide +kernel

/-! ### The smallest semantic maps -/

/-- The four lines that a combination of two functions forces, and a line from each of the functions
of three combinations of three. -/
def lines (a b c d e f : HaspelmathFunction) : Finset (Sym2 HaspelmathFunction) :=
  {s(specificKnown, specificUnknown), s(specificUnknown, irrealis), s(indirectNeg, directNeg),
    s(comparative, freeChoice), s(irrealis, a), s(question, b), s(conditional, c),
    s(question, d), s(conditional, e), s(comparative, f)}

theorem exists_subset_edgeSet (hG : G.IsSupport attestedRegions) :
    ∃ S : Finset (Sym2 HaspelmathFunction), ↑S ⊆ G.edgeSet ∧ 9 ≤ S.card ∧ (S.card = 9 → Links S →
      S = mapEdges.erase s(irrealis, question) ∨ S = mapEdges.erase s(irrealis, conditional)) := by
  have h (s f) := exists_adj_of_mem hG (s := s) (f := f)
  have pair {f g} (hfg : f ≠ g) (hs : {f, g} ∈ attestedCombinations.map (·.2)) : G.Adj f g :=
    let ⟨c, hc, hs⟩ := List.mem_map.1 hs
    hG.adj hfg ⟨c, hc, by simp [hs]⟩
  have h₁₂ : G.Adj specificKnown specificUnknown := pair (by decide) (by decide)
  have h₂₃ : G.Adj specificUnknown irrealis := pair (by decide) (by decide)
  have h₆₇ : G.Adj indirectNeg directNeg := pair (by decide) (by decide)
  have h₈₉ : G.Adj comparative freeChoice := pair (by decide) (by decide)
  obtain ⟨a, ha, ha'⟩ := h (region [3, 4, 5]) irrealis (by decide) (by decide) (by decide)
  obtain ⟨b, hb, hb'⟩ := h (region [3, 4, 5]) question (by decide) (by decide) (by decide)
  obtain ⟨c, hc, hc'⟩ := h (region [3, 4, 5]) conditional (by decide) (by decide) (by decide)
  obtain ⟨d, hd, hd'⟩ := h (region [4, 6, 7]) question (by decide) (by decide) (by decide)
  obtain ⟨e, he, he'⟩ := h (region [5, 8, 9]) conditional (by decide) (by decide) (by decide)
  obtain ⟨f, hf, hf'⟩ := h (region [6, 7, 8]) comparative (by decide) (by decide) (by decide)
  have key : ∀ a ∈ (region [3, 4, 5]).erase irrealis, ∀ b ∈ (region [3, 4, 5]).erase question,
      ∀ c ∈ (region [3, 4, 5]).erase conditional, ∀ d ∈ (region [4, 6, 7]).erase question,
      ∀ e ∈ (region [5, 8, 9]).erase conditional, ∀ f ∈ (region [6, 7, 8]).erase comparative,
      9 ≤ (lines a b c d e f).card ∧ ((lines a b c d e f).card = 9 → Links (lines a b c d e f) →
        lines a b c d e f = mapEdges.erase s(irrealis, question) ∨
          lines a b c d e f = mapEdges.erase s(irrealis, conditional)) := by
    decide +kernel
  exact ⟨lines a b c d e f, by simp [lines, Set.insert_subset_iff, *], key a ha b hb c hc d hd e he
    f hf⟩

theorem nine_le_ncard_edgeSet (hG : G.IsSupport attestedRegions) : 9 ≤ G.edgeSet.ncard :=
  let ⟨S, hS, hS', _⟩ := exists_subset_edgeSet hG
  hS'.trans (Set.ncard_coe_finset S ▸ Set.ncard_le_ncard hS)

theorem ncard_edgeSet_deleteEdges {e : Sym2 HaspelmathFunction} (he : e ∈ mapEdges) :
    (implicationalMap.deleteEdges {e}).edgeSet.ncard = 9 := by
  have hdiag : ∀ x ∈ mapEdges, ¬ x.IsDiag := by decide
  have : (implicationalMap.deleteEdges {e}).edgeSet = ↑(mapEdges.erase e) := by
    rw [deleteEdges_implicationalMap, edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    exact fun x hx ↦ hdiag x (Finset.mem_of_mem_erase hx)
  rw [this, Set.ncard_coe_finset, Finset.card_erase_of_mem he]
  rfl

/-- The smallest semantic maps on which every attested combination is connected are the map of
[haspelmath-1997] without the line from irrealis non-specific to question and the same map without
the line from irrealis non-specific to conditional. -/
theorem minimalFor_isSupport_iff :
    MinimalFor (·.IsSupport attestedRegions) (·.edgeSet.ncard) G ↔
      G = implicationalMap.deleteEdges {s(irrealis, question)} ∨
        G = implicationalMap.deleteEdges {s(irrealis, conditional)} := by
  refine ⟨fun ⟨hG, hmin⟩ ↦ ?_, ?_⟩
  · have hq : s(irrealis, question) ∈ mapEdges := by decide
    have hle : G.edgeSet.ncard ≤ 9 := (hmin ((isSupport_deleteEdges_iff hq).2 (.inl rfl))
      ((ncard_edgeSet_deleteEdges hq).trans_le (nine_le_ncard_edgeSet hG))).trans_eq
        (ncard_edgeSet_deleteEdges hq)
    obtain ⟨S, hS, hS', h⟩ := exists_subset_edgeSet hG
    have hSG : (S : Set (Sym2 HaspelmathFunction)) = G.edgeSet :=
      Set.eq_of_subset_of_ncard_le hS (hle.trans (Set.ncard_coe_finset S ▸ hS'))
    have hS9 : S.card = 9 := le_antisymm (by rwa [← Set.ncard_coe_finset, hSG]) hS'
    obtain rfl : fromEdgeSet (S : Set (Sym2 HaspelmathFunction)) = G := by
      rw [hSG, fromEdgeSet_edgeSet]
    simp only [deleteEdges_implicationalMap]
    exact (h hS9 (links_of_isSupport hG)).imp (fun h ↦ by rw [h]) fun h ↦ by rw [h]
  · rintro (rfl | rfl)
    all_goals exact ⟨(isSupport_deleteEdges_iff (by decide)).2 (by simp), fun H hH _ ↦
      (ncard_edgeSet_deleteEdges (by decide)).trans_le (nine_le_ncard_edgeSet hH)⟩

/-- No semantic map on which every attested combination is connected has its lines in all the
others. -/
theorem not_exists_isLeast_isSupport :
    ¬ ∃ G : SimpleGraph HaspelmathFunction, IsLeast {G | G.IsSupport attestedRegions} G := by
  intro h
  obtain ⟨g, hg, h⟩ := exists_adj_of_mem (exists_isLeast_isSupport_iff.1 h)
    (s := region [3, 4, 5]) (f := irrealis) (by decide) (by decide) (by decide)
  obtain ⟨c, hc, h⟩ : {irrealis, g} ∈ attestedRegions := by
    simpa using ((fromEdgeSet_adj _).1 h).1
  have key : ∀ g ∈ (region [3, 4, 5]).erase irrealis, ∀ c ∈ attestedCombinations,
      c.2 ≠ {irrealis, g} := by decide +kernel
  exact key g hg c hc (by exact_mod_cast h)

/-! ### The inference procedure

A marker is kept as the list of the components of the subgraph it induces, so that the procedure
can be run. -/

section Procedure

variable {V : Type*} {G : SimpleGraph V} {a b : V} [DecidableEq V]

/-- `e` joins two different classes of a partition, given as the list of its classes. -/
def separates (p : List (List V)) (e : V × V) : Bool :=
  p.any (e.1 ∈ ·) && p.any (e.2 ∈ ·) && !p.any fun c ↦ e.1 ∈ c && e.2 ∈ c

/-- The partition in which the classes of the two ends of `e` are one. -/
def merge (e : V × V) (p : List (List V)) : List (List V) :=
  if separates p e then
    (p.filter fun c ↦ e.1 ∈ c || e.2 ∈ c).flatten :: p.filter fun c ↦ !(e.1 ∈ c || e.2 ∈ c)
  else p

/-- At most `n` steps of the procedure, on the lines `l` and the components `P` of each marker. -/
def greedyEdgesAux (l : List (V × V)) : ℕ → List (List (List V)) → List (V × V)
  | 0, _ => []
  | n + 1, P => match l.argmax fun e ↦ P.countP (separates · e) with
    | none => []
    | some e => if P.countP (separates · e) = 0 then [] else
        e :: greedyEdgesAux l n (P.map (merge e))

/-- The lines the procedure adds to the graph with no lines, in order. At each step it adds the
line that joins two components of the most markers, and of several such lines the first in the order
of `l`. It stops when no line joins two components of a marker. -/
def greedyEdges (l : List V) (A : List (Finset V)) : List (V × V) :=
  greedyEdgesAux (l ×ˢ l) (A.map Finset.card).sum
    (A.map fun s ↦ (l.filter (· ∈ s)).map ([·]))

/-- `p` lists the components of the subgraph of `G` that `s` induces. -/
def IsClasses (G : SimpleGraph V) (s : Finset V) (p : List (List V)) : Prop :=
  ∀ u v, (∃ c ∈ p, u ∈ c ∧ v ∈ c) ↔ G.ReachableIn s u v

theorem IsClasses.separates_iff {s : Finset V} {p : List (List V)} (h : IsClasses G s p)
    (e : V × V) : separates p e ↔ e.1 ∈ s ∧ e.2 ∈ s ∧ ¬ G.ReachableIn s e.1 e.2 := by
  have h1 (u : V) : (∃ c ∈ p, u ∈ c) ↔ u ∈ s := by
    simpa [reachableIn_self] using h u u
  have h2 := h e.1 e.2
  rw [← h1, ← h1, ← h2]
  simp [separates, and_assoc]

theorem IsClasses.merge {s : Finset V} {p : List (List V)} (h : IsClasses G s p) (e : V × V) :
    IsClasses (G ⊔ edge e.1 e.2) s (merge e p) := by
  intro u v
  unfold RegierKhetarpalMajid2013.merge
  split_ifs with hs
  · obtain ⟨ha, hb, hr⟩ := (h.separates_iff e).1 hs
    rw [reachableIn_sup_edge_iff (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)]
    have hh (x y) : G.ReachableIn s x y ↔ ∃ c ∈ p, x ∈ c ∧ y ∈ c := (h x y).symm
    simp only [hh, List.mem_cons, List.mem_filter, exists_eq_or_imp, List.mem_flatten,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    have ht {x y z} : (∃ c ∈ p, x ∈ c ∧ y ∈ c) → (∃ c ∈ p, y ∈ c ∧ z ∈ c) →
        ∃ c ∈ p, x ∈ c ∧ z ∈ c := fun h₁ h₂ ↦ (h _ _).2 (((h _ _).1 h₁).trans ((h _ _).1 h₂))
    constructor
    · rintro (⟨⟨c, ⟨hc, hc'⟩, hu⟩, d, ⟨hd, hd'⟩, hv⟩ | ⟨c, ⟨hc, -⟩, huv⟩)
      · rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd'
        · exact .inl (ht ⟨c, hc, hu, hc'⟩ ⟨d, hd, hd', hv⟩)
        · exact .inr (.inl ⟨⟨c, hc, hu, hc'⟩, d, hd, hd', hv⟩)
        · exact .inr (.inr ⟨⟨c, hc, hu, hc'⟩, d, hd, hd', hv⟩)
        · exact .inl (ht ⟨c, hc, hu, hc'⟩ ⟨d, hd, hd', hv⟩)
      · exact .inl ⟨c, hc, huv⟩
    · rintro (⟨c, hc, hu, hv⟩ | ⟨⟨c, hc, hu, h1⟩, d, hd, h2, hv⟩ | ⟨⟨c, hc, hu, h1⟩, d, hd, h2, hv⟩)
      · by_cases hc' : e.1 ∈ c ∨ e.2 ∈ c
        · exact .inl ⟨⟨c, ⟨hc, hc'⟩, hu⟩, c, ⟨hc, hc'⟩, hv⟩
        · exact .inr ⟨c, ⟨hc, not_or.1 hc'⟩, hu, hv⟩
      · exact .inl ⟨⟨c, ⟨hc, .inl h1⟩, hu⟩, d, ⟨hd, .inr h2⟩, hv⟩
      · exact .inl ⟨⟨c, ⟨hc, .inr h1⟩, hu⟩, d, ⟨hd, .inl h2⟩, hv⟩
  · rw [h u v]
    by_cases hab : e.1 ∈ (s : Set V) ∧ e.2 ∈ (s : Set V)
    · have hr : G.ReachableIn s e.1 e.2 := by
        by_contra hr; exact hs ((h.separates_iff e).2 ⟨hab.1, hab.2, hr⟩)
      rw [reachableIn_sup_edge_iff hab.1 hab.2]
      exact ⟨.inl, fun h' ↦ h'.elim id (·.elim (fun h' ↦ (h'.1.trans hr).trans h'.2)
        fun h' ↦ (h'.1.trans hr.symm).trans h'.2)⟩
    · simp only [ReachableIn, induce_sup_edge_of_not_mem hab]

open Classical in
theorem countP_separates {A : List (Finset V)} {P : List (List (List V))}
    (h : List.Forall₂ (IsClasses G) A P) (e : V × V) : P.countP (separates · e) =
      A.countP fun s : Finset V ↦ e.1 ∈ s ∧ e.2 ∈ s ∧ ¬ G.ReachableIn s e.1 e.2 := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.countP_cons, ih, h.separates_iff, decide_eq_true_eq]

theorem totalRank_insert_eq {A : List (Finset V)} {P : List (List (List V))} {E : Finset (Sym2 V)}
    (h : List.Forall₂ (IsClasses (fromEdgeSet (E : Set (Sym2 V)))) A P) (e : V × V) :
    totalRank A (insert s(e.1, e.2) E) = totalRank A E + P.countP (separates · e) := by
  classical
  rw [totalRank_insert, countP_separates h]

theorem isGreedy_greedyEdgesAux {A : List (Finset V)} {l : List (V × V)} (hl : ∀ e, e ∈ l) :
    ∀ (n : ℕ) (P : List (List (List V))) (E : Finset (Sym2 V)),
      List.Forall₂ (IsClasses (fromEdgeSet (E : Set (Sym2 V)))) A P →
      Finset.IsGreedy (totalRank A) E ((greedyEdgesAux l n P).map fun e ↦ s(e.1, e.2))
  | 0, _, _, _ => trivial
  | n + 1, P, E, h => by
    unfold greedyEdgesAux
    split
    · trivial
    · rename_i e he
      split_ifs with h0
      · trivial
      refine ⟨by rw [totalRank_insert_eq h]; omega, Sym2.ind fun a b ↦ ?_,
        isGreedy_greedyEdgesAux hl n _ _ ?_⟩
      · rw [fromEdgeSet_insert_mk, List.forall₂_map_right_iff]
        exact h.imp fun _ _ h ↦ h.merge e
      · refine (totalRank_insert_eq h (a, b)).trans_le (.trans ?_ (totalRank_insert_eq h e).ge)
        exact Nat.add_le_add_left (List.le_of_mem_argmax (hl (a, b)) he) _

theorem totalRank_insert_greedyEdgesAux_le {A : List (Finset V)} {l : List (V × V)}
    (hl : ∀ e, e ∈ l) (a b : V) :
    ∀ (n : ℕ) (P : List (List (List V))) (E : Finset (Sym2 V)),
      List.Forall₂ (IsClasses (fromEdgeSet (E : Set (Sym2 V)))) A P →
      (A.map Finset.card).sum ≤ totalRank A E + n →
      letI E' := E ∪ ((greedyEdgesAux l n P).map fun e ↦ s(e.1, e.2)).toFinset
      totalRank A (insert s(a, b) E') ≤ totalRank A E'
  | 0, P, E, h, hn => by
    simpa [greedyEdgesAux] using (totalRank_le_sum_card A _).trans hn
  | n + 1, P, E, h, hn => by
    unfold greedyEdgesAux
    split
    · rename_i he
      exact absurd (List.argmax_eq_none.1 he ▸ hl (a, b)) List.not_mem_nil
    · rename_i e he
      split_ifs with h0
      · have : totalRank A (insert s(a, b) E) = _ := totalRank_insert_eq h (a, b)
        have := h0 ▸ List.le_of_mem_argmax (hl (a, b)) he
        simp only [List.map_nil, List.toFinset_nil, Finset.union_empty]
        omega
      · have ih := totalRank_insert_greedyEdgesAux_le hl a b n (P.map (merge e))
          (insert s(e.1, e.2) E)
          (by rw [fromEdgeSet_insert_mk, List.forall₂_map_right_iff]
              exact h.imp fun _ _ h ↦ h.merge e)
          (by rw [totalRank_insert_eq h]; omega)
        rwa [List.map_cons, List.toFinset_cons, Finset.union_insert, ← Finset.insert_union]

theorem forall₂_isClasses_bot {l : List V} (hl : ∀ v, v ∈ l) (A : List (Finset V)) :
    List.Forall₂ (IsClasses (fromEdgeSet (↑(∅ : Finset (Sym2 V)) : Set (Sym2 V)))) A
      (A.map fun s ↦ (l.filter (· ∈ s)).map ([·])) := by
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro s _ u v
  have : (⊥ : SimpleGraph V).induce (s : Set V) = ⊥ := by ext; simp
  simp only [ReachableIn, Finset.coe_empty, fromEdgeSet_empty, this, reachable_bot]
  simp [hl]
  aesop

/-- The semantic map the procedure returns for the markers `A`, where `l` lists the functions. -/
def inferredMap (l : List V) (A : List (Finset V)) : SimpleGraph V :=
  fromEdgeSet (((greedyEdges l A).map fun e ↦ s(e.1, e.2)).toFinset : Set (Sym2 V))

variable {l : List V} {A : List (Finset V)}

/-- Every marker is connected on the map the procedure returns. -/
theorem isSupport_inferredMap (hl : ∀ v, v ∈ l) (hA : ∀ s ∈ A, s.Nonempty) :
    (inferredMap l A).IsSupport ((↑) '' {s | s ∈ A}) :=
  isSupport_of_totalRank_insert_le hA fun a b ↦ by
    simpa [greedyEdges] using totalRank_insert_greedyEdgesAux_le
      (fun e ↦ List.mem_product.2 ⟨hl e.1, hl e.2⟩) a b _ _ _ (forall₂_isClasses_bot hl A)
      (Nat.le_add_left _ _)

theorem inferredMap_adj (hl : ∀ v, v ∈ l) (hA : ∀ s ∈ A, s.Nonempty)
    (h : ∀ H : SimpleGraph V, H.IsSupport ((↑) '' {s | s ∈ A}) → H.Adj a b) :
    (inferredMap l A).Adj a b :=
  h _ (isSupport_inferredMap hl hA)

/-- The map the procedure returns has at most `1 + 1/2 + ⋯ + 1/n` times as many lines as any
semantic map for the markers, where no two functions share more than `n` markers. -/
theorem ncard_edgeSet_inferredMap_le [Finite V] (hl : ∀ v, v ∈ l) {H : SimpleGraph V}
    (hH : H.IsSupport ((↑) '' {s | s ∈ A})) {n : ℕ}
    (hn : ∀ a b, a ≠ b → A.countP (fun s ↦ a ∈ s ∧ b ∈ s) ≤ n) :
    ((inferredMap l A).edgeSet.ncard : ℚ) ≤ H.edgeSet.ncard * harmonic n := by
  refine le_trans (Nat.cast_le.2 ?_) <| length_le_ncard_edgeSet_mul_harmonic
    (l := (greedyEdges l A).map fun e ↦ s(e.1, e.2))
    (isGreedy_greedyEdgesAux (fun e ↦ List.mem_product.2 ⟨hl e.1, hl e.2⟩) _ _ _
      (forall₂_isClasses_bot hl A)) hH hn
  calc (inferredMap l A).edgeSet.ncard
      ≤ (((greedyEdges l A).map fun e ↦ s(e.1, e.2)).toFinset : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard (by simp [inferredMap]) (Finset.finite_toSet _)
    _ ≤ _ := by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le _

end Procedure

/-! ### The procedure on the attested combinations -/

/-- The functions in the order of their numbers on the map. -/
def functions : List HaspelmathFunction :=
  [specificKnown, specificUnknown, irrealis, question, conditional, indirectNeg, directNeg,
    comparative, freeChoice]

/-- With the functions taken in the order of their numbers, the procedure returns the map of
[haspelmath-1997] without the line from irrealis non-specific to conditional. -/
theorem inferredMap_functions : inferredMap functions (attestedCombinations.map (·.2)) =
    implicationalMap.deleteEdges {s(irrealis, conditional)} := by
  rw [deleteEdges_implicationalMap, inferredMap]
  congr 2
  decide +kernel

theorem inferredMap_functions_reverse :
    inferredMap functions.reverse (attestedCombinations.map (·.2)) =
      implicationalMap.deleteEdges {s(irrealis, question)} := by
  rw [deleteEdges_implicationalMap, inferredMap]
  congr 2
  decide +kernel

-- repeating a combination changes what the procedure returns, though not which maps fit
theorem inferredMap_append_replicate :
    inferredMap functions (attestedCombinations.map (·.2) ++ .replicate 2 (region [5, 6, 8])) =
      fromEdgeSet ↑(insert s(conditional, indirectNeg)
        (mapEdges.erase s(irrealis, conditional))) := by
  rw [inferredMap]
  congr 2
  decide +kernel

theorem minimalFor_inferredMap_functions :
    MinimalFor (·.IsSupport attestedRegions) (·.edgeSet.ncard)
      (inferredMap functions (attestedCombinations.map (·.2))) :=
  minimalFor_isSupport_iff.2 (.inr inferredMap_functions)

end RegierKhetarpalMajid2013
