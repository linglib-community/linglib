module

public import Linglib.Core.Combinatorics.SimpleGraph.Support
public import Linglib.Core.Order.OrdConnected
public import Linglib.Syntax.Case.Function
public import Studies.Blake1994
public import Linglib.Languages.Japanese.Case
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Haspelmath (2003): Semantic maps of dative and instrumental functions

A *semantic map* is a graph whose vertices are the functions of grammatical morphemes, or *grams*,
drawn so that each gram of each language covers a contiguous area, a set of functions that induces a
connected subgraph. Haspelmath gives one map of the functions datives typically have and another of
the instrumental and its neighbours.

A map predicts by the lines it lacks. Purpose is linked to direction only, so a contiguous area with
purpose and another function has direction. English *to* is a contiguous area on each of the three
orders of purpose, direction, and recipient, French *à* on two, and German *zu* on two, and the map
has the one order on which all three are. Its two lines are in every map on which *à* and *zu* are
contiguous areas, since each line is the pair of functions one of them has. The passive agent is
linked to the instrumental, the cause, and the source only, so a contiguous area with the passive
agent and another function has one of them.

## Implementation notes

Both maps are graphs on the functions of cases and adpositions, and a function on no line of a map
is an isolated vertex of it. A map tells apart only what some language tells apart, so `area` takes
the general form of each function: direction is motion to a goal in any configuration. The source of
the instrumental map covers the giver of *a pension from the government* with the place of
*aus Paris*.

The chapter's universal for a chain of three functions, that a gram with the outer two has the
middle one, is formalized where the map has no other way round: for purpose behind direction and for
direction behind recipient. Both maps have a circle, and on each a gram of the chapter has two
functions of the circle without one between them.

The areas are the closed curves of the figures. An implicational hierarchy is the stronger statement
that a pattern reaches back to the start of a chain, the lower sets among the areas of a linear map.

A language file states functions of a case and is silent on the rest, and a set of functions that is
not a contiguous area may be part of one. The theorems on the Latin dative and *ni* therefore state
what every contiguous area containing the stated functions contains.

## TODO

The grams of the figures are stated here as drawn. Of the language files' own cases and adpositions
only the Latin dative and Japanese *ni* list the functions of these maps from a grammar; the English
prepositions of the figures do not yet.

## References

* [haspelmath-2003]
* [blake-1994]
* [greenough-kittredge-howard-dooge-1903]
* [pinkster-2015]
* [pinkster-2021]
* [tsujimura-2014]
-/

@[expose] public section

namespace Haspelmath2003

open SimpleGraph Case.Function

/-! ### The map of typical dative functions -/

/-- The direction of motion, a goal with its configuration left open. -/
abbrev direction : Case.Function := .spatial none .goal

/-- The source, with its configuration left open. -/
abbrev source : Case.Function := .spatial none .source

/-- The recipient. -/
abbrev recipient : Case.Function := .argument .R

/-- The functions on the lines `E` of a map among the functions `fs` of a case or adposition, each
in its general form. -/
def area (E : Finset (Sym2 Case.Function)) (fs : Finset Case.Function) : Finset Case.Function :=
  {f ∈ fs.image general | ∃ e ∈ E, f ∈ e}

/-- The eight lines of the map of typical dative functions (Fig. 8.1). -/
def dativeEdges : Finset (Sym2 Case.Function) :=
  {s(direction, recipient), s(direction, purpose), s(recipient, experiencer),
    s(recipient, predicativePossessor), s(predicativePossessor, externalPossessor),
    s(externalPossessor, beneficiary), s(recipient, beneficiary), s(beneficiary, judicantis)}

/-- The map of typical dative functions (Fig. 8.1).

```
            predicative possessor —— external possessor
                     |                     |
direction ——— recipient ——————————— beneficiary ——— judicantis
    |                |
 purpose        experiencer
```
-/
abbrev dativeMap : SimpleGraph Case.Function := .fromEdgeSet ↑dativeEdges

/-- English *to* (Fig. 8.1). -/
def englishTo : Finset Case.Function := {experiencer, recipient, direction, purpose}

/-- French *à* (Figs. 8.2, 8.5), which is not used for purpose but may be used for predicative
possession. -/
def frenchÀ : Finset Case.Function := {predicativePossessor, experiencer, recipient, direction}

/-- The French dative clitics (Fig. 8.5), which do not express direction or predicative
possession but have the benefactive and external-possessor senses. -/
def frenchDative : Finset Case.Function :=
  {externalPossessor, experiencer, beneficiary, recipient}

/-- German *zu*, which expresses purpose and direction but not recipient (p. 217). -/
def germanZu : Finset Case.Function := {purpose, direction}

/-- English *to*, French *à*, the French dative clitics, and German *zu* each cover a contiguous
area of the map of dative functions. -/
theorem isSupport_dativeMap :
    dativeMap.IsSupport ((↑) '' {g | g ∈ [englishTo, frenchÀ, frenchDative, germanZu]}) :=
  Set.forall_mem_image.2 (List.forall_iff_forall_mem.1 (by decide +kernel))

/-! ### The map of instrumental and related functions -/

/-- The ten lines of the map of instrumental and related functions (Fig. 8.12). -/
def instrumentalEdges : Finset (Sym2 Case.Function) :=
  {s(recipient, beneficiary), s(beneficiary, cause), s(recipient, coAgent),
    s(coAgent, comitative), s(conjunctive, comitative), s(comitative, instrumental),
    s(instrumental, passiveAgent), s(passiveAgent, cause), s(passiveAgent, source),
    s(cause, source)}

/-- The map of instrumental and related functions (Fig. 8.12).

```
               recipient ——— beneficiary ——————————— cause
                   |                                /     \
               co-agent                            /       \
                   |                              /         \
conjunctive —— comitative —— instrumental —— passive agent —— source
```
-/
abbrev instrumentalMap : SimpleGraph Case.Function := .fromEdgeSet ↑instrumentalEdges

/-- English *with* (Fig. 8.13). -/
def englishWith : Finset Case.Function := {coAgent, comitative, instrumental}

/-- French *par* (Fig. 8.13). -/
def frenchPar : Finset Case.Function := {passiveAgent, cause}

/-- German *aus* (Fig. 8.13). -/
def germanAus : Finset Case.Function := {cause, source}

/-- German *von* (Fig. 8.13). -/
def germanVon : Finset Case.Function := {passiveAgent, source}

/-- Seychelles Creole *ek* (Fig. 8.14), every function of the map but beneficiary. -/
def seychellesEk : Finset Case.Function :=
  {recipient, coAgent, conjunctive, comitative, instrumental, passiveAgent, cause, source}

/-- Russian *s* 'with' (Fig. 8.15). -/
def russianS : Finset Case.Function := {conjunctive, coAgent, comitative}

/-- The Russian instrumental case (Fig. 8.15). -/
def russianInstrumental : Finset Case.Function := {instrumental, passiveAgent}

/-- English *with*, French *par*, German *aus* and *von*, Seychelles Creole *ek*, Russian *s*, and
the Russian instrumental each cover a contiguous area of the map of instrumental functions. -/
theorem isSupport_instrumentalMap :
    instrumentalMap.IsSupport ((↑) '' {g | g ∈ [englishWith, frenchPar, germanAus, germanVon,
      seychellesEk, russianS, russianInstrumental]}) :=
  Set.forall_mem_image.2 (List.forall_iff_forall_mem.1 (by decide +kernel))

/-- What the two maps share is one line, from recipient to beneficiary. -/
theorem dativeMap_inf_instrumentalMap :
    dativeMap ⊓ instrumentalMap = edge recipient beneficiary := by
  rw [← fromEdgeSet_inter, ← Finset.coe_inter, show dativeEdges ∩ instrumentalEdges =
    {s(recipient, beneficiary)} by decide +kernel, Finset.coe_singleton, edge]

/-! ### What the maps predict -/

section Predictions

variable {t : Set Case.Function} {f : Case.Function}

/-- A gram with purpose and another function has direction: with no line from purpose to
recipient, no gram expresses the two without direction (p. 218). -/
theorem direction_mem_of_purpose_mem (h : (dativeMap.induce t).Connected) (ht : t.Nontrivial)
    (hp : purpose ∈ t) : direction ∈ t :=
  mem_of_induce_preconnected_of_forall_adj_eq h.preconnected ht hp (by decide)

-- p. 233, the chain of direction, recipient, and predicative possessor
theorem recipient_mem_of_direction_mem (h : (dativeMap.induce t).Connected) (hd : direction ∈ t)
    (hf : f ∈ t) (hne : f ≠ direction) (hne' : f ≠ purpose) : recipient ∈ t := by
  simpa using inter_nonempty_of_induce_preconnected h.preconnected (t := {direction, purpose})
    (c := {recipient}) hd (by simp) hf (by simp [hne, hne']) (by decide)

/-- English *to* alone fits each of the three orders of purpose, direction, and recipient. -/
theorem englishTo_connected : ∀ G ∈ [edge purpose direction ⊔ edge direction recipient,
      edge direction purpose ⊔ edge purpose recipient,
      edge direction recipient ⊔ edge recipient purpose],
    (G.induce ↑(englishTo ∩ {purpose, direction, recipient})).Connected := by
  have key {a b c : Case.Function} (hab : a ≠ b) (hbc : b ≠ c)
      (h : englishTo ∩ {purpose, direction, recipient} = {a, b, c}) :
      ((edge a b ⊔ edge b c).induce
        ↑(englishTo ∩ {purpose, direction, recipient})).Connected := by
    rw [h, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    exact induce_triple_connected_of_adj (by simp [edge_adj, hab]) (by simp [edge_adj, hbc])
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨key (by decide) (by decide) (by decide), key (by decide) (by decide) (by decide),
    key (by decide) (by decide) (by decide)⟩

/-- Among purpose, direction, and recipient, *zu* has purpose and direction and *à* has direction
and recipient. The chain with direction in the middle is the least map on which both are contiguous
areas: every such map has its two lines. -/
theorem isLeast_purpose_direction_recipient :
    IsLeast {G : SimpleGraph Case.Function | G.IsSupport
      {↑germanZu, ↑(frenchÀ ∩ {purpose, direction, recipient})}}
      (edge purpose direction ⊔ edge direction recipient) := by
  have hà : frenchÀ ∩ {purpose, direction, recipient} = {direction, recipient} := by decide
  simpa [hà, germanZu] using isLeast_isSupport_edge_sup_edge (a := purpose) (b := direction)
    (c := recipient) (by decide) (by decide)

-- (4), p. 217: the other two orders of the three functions, and the map
theorem arrangement :
    ¬ edge purpose direction ⊔ edge direction recipient ≤
        edge direction purpose ⊔ edge purpose recipient ∧
      ¬ edge purpose direction ⊔ edge direction recipient ≤
        edge direction recipient ⊔ edge recipient purpose ∧
      edge purpose direction ⊔ edge direction recipient ≤ dativeMap := by
  simp [dativeEdges]

-- With a line added from recipient to purpose, any two of purpose, direction, and recipient are
-- a contiguous area, so the map excludes no gram (Fig. 8.4).
theorem vacuous : ∀ a ∈ [purpose, direction, recipient], ∀ b ∈ [purpose, direction, recipient],
    a ≠ b → ((edge purpose direction ⊔ edge direction recipient ⊔ edge recipient purpose).induce
      {a, b}).Connected := by
  intro a ha b hb hab
  rw [induce_pair_connected_iff hab]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all [edge_adj]

end Predictions

/-! ### Circles

Each map has a circle, recipient, predicative possessor, external possessor, and beneficiary on
the first and recipient, beneficiary, cause, passive agent, instrumental, comitative, and co-agent
on the second, and a gram can cover two functions of a circle the other way round: the French
dative clitics have recipient and external possessor without predicative possessor, and *ek* has
recipient and cause without beneficiary. -/

theorem around :
    (recipient ∈ frenchDative ∧ .externalPossessor ∈ frenchDative ∧
        .predicativePossessor ∉ frenchDative) ∧
      recipient ∈ seychellesEk ∧ .cause ∈ seychellesEk ∧ .beneficiary ∉ seychellesEk := by
  decide

/-! ### Two cases of the language files

The chapter places no Latin or Japanese gram on its maps. In the prose of the grammar the Latin
dative has every function of the first map but direction, which is left to the poets. Its use
for purpose is confined to gerund and gerundive clauses and is not frequent; a contiguous area
with it has direction, and without it the functions stated are the recipient with the five
functions linked to it or to beneficiary. The Japanese dative particle *ni* marks the goal and
the recipient, which the first map joins. Both datives mark the recipient and the passive agent,
which the second map joins only through other functions. -/

section Languages

variable {t : Set Case.Function}

-- The passive agent is linked to the instrumental, the cause, and the source only (Fig. 8.12).
theorem instrumental_or_cause_or_source_mem_of_passiveAgent_mem
    (h : (instrumentalMap.induce t).Connected) (ht : t.Nontrivial) (hp : passiveAgent ∈ t) :
    instrumental ∈ t ∨ cause ∈ t ∨ source ∈ t := by
  obtain ⟨b, hb, hab⟩ := exists_adj_mem_of_induce_preconnected h.preconnected ht hp
  have key : ∀ b, instrumentalMap.Adj passiveAgent b →
      b = instrumental ∨ b = cause ∨ b = source := by decide
  rcases key b hab with rfl | rfl | rfl <;> simp [hb]

-- The functions stated for the Latin dative are those of the map but direction; every contiguous
-- area containing them has direction, and without purpose they are a contiguous area.
theorem latin_dative :
    area dativeEdges (Latin.Case.functions .dat) =
        (area dativeEdges Finset.univ).erase direction ∧
      (∀ t : Set Case.Function, (dativeMap.induce t).Connected →
        ↑(area dativeEdges (Latin.Case.functions .dat)) ⊆ t → direction ∈ t) ∧
      (dativeMap.induce
        ↑((area dativeEdges (Latin.Case.functions .dat)).erase .purpose)).Connected := by
  have h : area dativeEdges (Latin.Case.functions .dat) =
      (area dativeEdges Finset.univ).erase direction := by decide +kernel
  refine ⟨h, fun t hc ht ↦ ?_, ?_⟩
  · rw [h] at ht
    exact direction_mem_of_purpose_mem hc
      ⟨purpose, ht (by decide), recipient, ht (by decide), by decide⟩ (ht (by decide))
  · rw [h]; decide

-- The functions stated for *ni* on the map of dative functions are direction and recipient.
theorem japanese_ni :
    area dativeEdges (Japanese.Case.functions .dat) = {direction, recipient} ∧
      (dativeMap.induce ↑(area dativeEdges (Japanese.Case.functions .dat))).Connected := by
  decide

/-- The Latin dative and Japanese *ni* are stated to mark the recipient and the passive agent
and none of the instrumental, the cause, and the source, one of which every contiguous area with
the two has. -/
theorem dative_passiveAgent :
    ∀ fs ∈ [area instrumentalEdges (Latin.Case.functions .dat),
        area instrumentalEdges (Japanese.Case.functions .dat)],
      (recipient ∈ fs ∧ passiveAgent ∈ fs) ∧
        (instrumental ∉ fs ∧ cause ∉ fs ∧ source ∉ fs) ∧
        ∀ t : Set Case.Function, (instrumentalMap.induce t).Connected → ↑fs ⊆ t →
          instrumental ∈ t ∨ cause ∈ t ∨ source ∈ t := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨?_, by decide, ?_⟩, ?_, by decide, ?_⟩
  all_goals first
    | decide
    | exact fun t hc ht ↦ instrumental_or_cause_or_source_mem_of_passiveAgent_mem hc
        ⟨recipient, ht (by decide), passiveAgent, ht (by decide), by decide⟩ (ht (by decide))

end Languages

/-! ### Hierarchies

An implicational hierarchy differs from a map in that one item predicts all items up to the
beginning of the hierarchy, not just a contiguous part of it (p. 238). [blake-1994]'s case
hierarchy is one: a case system conforms to it exactly when the positions it fills are none or a
contiguous area of the chain of positions that contains the first, the nominative. -/

open Blake1994 in
theorem conforms_iff_connected {inv : Finset Case} :
    Conforms inv ↔ positions inv = ∅ ∨
      ((hasse Position).induce ↑(positions inv)).Connected ∧ Position.nom ∈ positions inv := by
  rcases (positions inv).eq_empty_or_nonempty with h | h
  · simp [Conforms, h, isLowerSet_empty]
  · rw [Conforms, isLowerSet_iff_ordConnected_and_bot_mem (Finset.coe_nonempty.2 h),
      induce_hasse_connected_iff_of_linearOrder]
    simp [h, h.ne_empty]

end Haspelmath2003
