module

public import Studies.Haspelmath1997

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

## Implementation notes

The sets of functions are those of the table of attested combinations, which lists each combination
once, and not the forty languages' series one by one; a support depends only on the sets. The
algorithm of [regier-khetarpal-majid-2013] is a greedy approximation, which adds lines one at a
time. It is not formalized: the statements here are about the maps it approximates. The map it
returns for the sample is the one without the line from irrealis non-specific to conditional.

[haspelmath-1997]'s map rests on languages outside the sample as well, so that a line the
combinations do not require may be required by those.

## References

* [regier-khetarpal-majid-2013]
* [haspelmath-1997]
* [croft-poole-2008]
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

/-- The lines of the map that can be dropped are those from irrealis non-specific to question and to
conditional. -/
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

end RegierKhetarpalMajid2013
