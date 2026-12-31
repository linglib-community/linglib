module

public import Linglib.Core.Combinatorics.SimpleGraph.Support
public import Linglib.Core.Order.OrdConnected
public import Linglib.Data.Wordlist.Haspelmath2003
public import Linglib.Syntax.Case.Function
public import Studies.Blake1994
public import Linglib.Languages.English.Adpositions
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

The data record the functions the chapter gives a gram, in an example, in the text, or inside a
boundary of a figure, and separately those the text denies it. Where a boundary leaves out a
function the text does not mention, as that of *ek* leaves out the beneficiary, the function counts
as not recorded. A semantic map is refuted when no choice on the functions not recorded makes every
gram a contiguous area. An implicational hierarchy is the stronger statement that a pattern reaches
back to the start of a chain, the lower sets among the areas of a linear map.

A language file states functions of a case and is silent on the rest, and a set of functions that is
not a contiguous area may be part of one. The theorems on the Latin dative and *ni* therefore state
what every contiguous area containing the stated functions contains.

## TODO

The French, German, Russian, and Seychelles Creole grams of the chapter have no functions in the
language files to compare with.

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

/-! ### The semantic map of typical dative functions -/

/-- The direction of motion, a goal with its configuration left open. -/
abbrev direction : Case.Function := .spatial none .goal

/-- The source, with its configuration left open. -/
abbrev source : Case.Function := .spatial none .source

/-- The recipient. -/
abbrev recipient : Case.Function := .argument .R

/-- The functions on the lines `E` of a semantic map among the functions `fs` of a case or
adposition, each in its general form. -/
def area (E : Finset (Sym2 Case.Function)) (fs : Finset Case.Function) : Finset Case.Function :=
  {f ∈ fs.image general | ∃ e ∈ E, f ∈ e}

/-- The eight lines of the semantic map of typical dative functions (Fig. 8.1). -/
def dativeEdges : Finset (Sym2 Case.Function) :=
  {s(direction, recipient), s(direction, purpose), s(recipient, experiencer),
    s(recipient, predicativePossessor), s(predicativePossessor, externalPossessor),
    s(externalPossessor, beneficiary), s(recipient, beneficiary), s(beneficiary, judicantis)}

/-- The semantic map of typical dative functions (Fig. 8.1).

```
            predicative possessor —— external possessor
                     |                     |
direction ——— recipient ——————————— beneficiary ——— judicantis
    |                |
 purpose        experiencer
```
-/
abbrev dativeMap : SimpleGraph Case.Function := .fromEdgeSet ↑dativeEdges

/-! ### The semantic map of instrumental and related functions -/

/-- The ten lines of the semantic map of instrumental and related functions (Fig. 8.12). -/
def instrumentalEdges : Finset (Sym2 Case.Function) :=
  {s(recipient, beneficiary), s(beneficiary, cause), s(recipient, coAgent),
    s(coAgent, comitative), s(conjunctive, comitative), s(comitative, instrumental),
    s(instrumental, passiveAgent), s(passiveAgent, cause), s(passiveAgent, source),
    s(cause, source)}

/-- The semantic map of instrumental and related functions (Fig. 8.12).

```
               recipient ——— beneficiary ——————————— cause
                   |                                /     \
               co-agent                            /       \
                   |                              /         \
conjunctive —— comitative —— instrumental —— passive agent —— source
```
-/
abbrev instrumentalMap : SimpleGraph Case.Function := .fromEdgeSet ↑instrumentalEdges

/-! ### The grams of the chapter

The data list, for each gram, the functions the chapter gives it and the functions the text denies
it. On any other function the chapter is silent. -/

/-- The function a cell of the data stands for. -/
def Wordlist.Cell.function : Wordlist.Cell → Case.Function
  | .direction => Haspelmath2003.direction
  | .recipient => Haspelmath2003.recipient
  | .purpose => Case.Function.purpose
  | .experiencer => Case.Function.experiencer
  | .predicative_possessor => Case.Function.predicativePossessor
  | .external_possessor => Case.Function.externalPossessor
  | .beneficiary => Case.Function.beneficiary
  | .judicantis => Case.Function.judicantis
  | .co_agent => Case.Function.coAgent
  | .comitative => Case.Function.comitative
  | .conjunctive => Case.Function.conjunctive
  | .instrumental => Case.Function.instrumental
  | .passive_agent => Case.Function.passiveAgent
  | .cause => Case.Function.cause
  | .source => Haspelmath2003.source

namespace Wordlist.Lexeme

variable (l : Wordlist.Lexeme)

/-- The functions the chapter gives the gram, in the text or by the boundary of a figure. -/
def covers : Finset Case.Function :=
  (Finset.univ.filter (l.forms · ≠ [])).image Cell.function

/-- The functions the text denies the gram. -/
def excludes : Finset Case.Function :=
  (Finset.univ.filter (l.marked · ≠ [])).image Cell.function

/-- The sets of functions the gram may have by what the chapter says: those with every function it
gives the gram and none it denies it. -/
def candidates : Set (Set Case.Function) := Set.Icc ↑l.covers (↑l.excludes)ᶜ

theorem disjoint_covers_excludes : Disjoint l.covers l.excludes := by
  revert l; decide +kernel

theorem covers_mem_candidates : (l.covers : Set Case.Function) ∈ l.candidates :=
  ⟨le_rfl, Set.subset_compl_iff_disjoint_right.2 (mod_cast l.disjoint_covers_excludes)⟩

variable {l}

/-- Among functions each of which the chapter gives or denies the gram, only one set is left. -/
theorem image_inter_candidates {F : Finset Case.Function} (hF : F ⊆ l.covers ∪ l.excludes) :
    (· ∩ (F : Set Case.Function)) '' l.candidates = {↑(l.covers ∩ F)} := by
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨⟨_, l.covers_mem_candidates, by simp⟩, ?_⟩
  rintro _ ⟨t, ⟨hc, he⟩, rfl⟩
  ext f
  simp only [Set.mem_inter_iff, Finset.coe_inter, Finset.mem_coe]
  refine and_congr_left fun hf ↦ ⟨fun ht ↦ ?_, fun h ↦ hc h⟩
  exact (Finset.mem_union.1 (hF hf)).resolve_right (he ht)

end Wordlist.Lexeme

open Wordlist (Lexeme)

/-- The grams discussed with the semantic map of typical dative functions; the others are discussed
with the map of instrumental and related functions. -/
def dativeGrams : Finset Lexeme := {.eng_to, .fra_a, .fra_dative, .deu_zu, .deu_dative}

/-- The functions the chapter gives a gram are a contiguous area of the semantic map it is discussed
with. -/
theorem isSupport_covers :
    dativeMap.IsSupport ((fun l : Lexeme ↦ ↑l.covers) '' ↑dativeGrams) ∧
      instrumentalMap.IsSupport ((fun l : Lexeme ↦ ↑l.covers) '' ↑dativeGramsᶜ) := by
  refine ⟨Set.forall_mem_image.2 ?_, Set.forall_mem_image.2 ?_⟩ <;> simp only [Finset.mem_coe] <;>
    decide +kernel

-- so neither semantic map is refuted, whatever the functions on which the chapter is silent
theorem isPartialSupport_candidates :
    dativeMap.IsPartialSupport (Lexeme.candidates '' ↑dativeGrams) ∧
      instrumentalMap.IsPartialSupport (Lexeme.candidates '' ↑dativeGramsᶜ) :=
  isSupport_covers.imp
    (fun h ↦ Set.forall_mem_image.2 fun l hl ↦
      ⟨_, l.covers_mem_candidates, h _ (Set.mem_image_of_mem _ hl)⟩)
    (fun h ↦ Set.forall_mem_image.2 fun l hl ↦
      ⟨_, l.covers_mem_candidates, h _ (Set.mem_image_of_mem _ hl)⟩)

/-- What the two semantic maps share is one line, from recipient to beneficiary. -/
theorem dativeMap_inf_instrumentalMap :
    dativeMap ⊓ instrumentalMap = edge recipient beneficiary := by
  rw [← fromEdgeSet_inter, ← Finset.coe_inter, show dativeEdges ∩ instrumentalEdges =
    {s(recipient, beneficiary)} by decide +kernel, Finset.coe_singleton, edge]

/-! ### What the semantic maps predict -/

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
theorem to_connected : ∀ G ∈ [edge purpose direction ⊔ edge direction recipient,
      edge direction purpose ⊔ edge purpose recipient,
      edge direction recipient ⊔ edge recipient purpose],
    (G.induce ↑(Lexeme.eng_to.covers ∩ {purpose, direction, recipient})).Connected := by
  have key {a b c : Case.Function} (hab : a ≠ b) (hbc : b ≠ c)
      (h : Lexeme.eng_to.covers ∩ {purpose, direction, recipient} = {a, b, c}) :
      ((edge a b ⊔ edge b c).induce
        ↑(Lexeme.eng_to.covers ∩ {purpose, direction, recipient})).Connected := by
    rw [h, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    exact induce_triple_connected_of_adj (by simp [edge_adj, hab]) (by simp [edge_adj, hbc])
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨key (by decide) (by decide) (by decide), key (by decide) (by decide) (by decide),
    key (by decide) (by decide) (by decide)⟩

/-- What the chapter says of *zu* and *à* among purpose, direction, and recipient. -/
def zuÀ : Set (Set (Set Case.Function)) :=
  (fun l : Lexeme ↦ (· ∩ ↑({purpose, direction, recipient} : Finset Case.Function)) ''
    l.candidates) '' {.deu_zu, .fra_a}

/-- Among purpose, direction, and recipient, *zu* has purpose and direction but not recipient, and
*à* has direction and recipient but not purpose. The chain with direction in the middle is the least
semantic map this leaves possible: every other one has its two lines. -/
theorem isLeast_purpose_direction_recipient :
    IsLeast {G : SimpleGraph Case.Function | G.IsPartialSupport zuÀ}
      (edge purpose direction ⊔ edge direction recipient) := by
  have h : zuÀ = (fun s ↦ {s}) '' {{purpose, direction}, {direction, recipient}} := by
    rw [zuÀ, Set.image_pair, Set.image_pair, Lexeme.image_inter_candidates (by decide +kernel),
      Lexeme.image_inter_candidates (by decide +kernel),
      show Lexeme.deu_zu.covers ∩ {purpose, direction, recipient} = {purpose, direction} by
        decide +kernel,
      show Lexeme.fra_a.covers ∩ {purpose, direction, recipient} = {direction, recipient} by
        decide +kernel]
    simp
  simpa only [h, isPartialSupport_image_singleton] using
    isLeast_isSupport_edge_sup_edge (a := purpose) (b := direction) (c := recipient) (by decide)
      (by decide)

-- (4), p. 217: the other two orders of the three functions, and the map
theorem arrangement :
    ¬ edge purpose direction ⊔ edge direction recipient ≤
        edge direction purpose ⊔ edge purpose recipient ∧
      ¬ edge purpose direction ⊔ edge direction recipient ≤
        edge direction recipient ⊔ edge recipient purpose ∧
      edge purpose direction ⊔ edge direction recipient ≤ dativeMap := by
  simp [dativeEdges]

-- so *zu* and *à* refute the other two orders, which *to* alone does not
theorem not_isPartialSupport_zuÀ :
    ¬ (edge direction purpose ⊔ edge purpose recipient).IsPartialSupport zuÀ ∧
      ¬ (edge direction recipient ⊔ edge recipient purpose).IsPartialSupport zuÀ :=
  ⟨fun h ↦ arrangement.1 (isLeast_purpose_direction_recipient.2 h),
    fun h ↦ arrangement.2.1 (isLeast_purpose_direction_recipient.2 h)⟩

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

Each semantic map has a circle, recipient, predicative possessor, external possessor, and
beneficiary on the first and recipient, beneficiary, cause, passive agent, instrumental, comitative,
and co-agent on the second, and a gram can cover two functions of a circle the other way round: the
French dative clitics have recipient and external possessor without predicative possessor, and *ek*
has recipient and cause without beneficiary. -/

theorem around :
    (recipient ∈ Lexeme.fra_dative.covers ∧ externalPossessor ∈ Lexeme.fra_dative.covers ∧
        predicativePossessor ∈ Lexeme.fra_dative.excludes) ∧
      recipient ∈ Lexeme.crs_ek.covers ∧ cause ∈ Lexeme.crs_ek.covers ∧
        beneficiary ∉ Lexeme.crs_ek.covers := by
  decide +kernel

/-! ### The language files

Of the functions the chapter gives English *to*, *with*, and *for*, the entries of the language file
lack only the purpose of the *to* before a verb and the co-agent, for which the chapter has no
cross-linguistic evidence.

The chapter places no Latin or Japanese gram on its semantic maps. In the prose of the grammar the
Latin dative has every function of the first map but direction, which is left to the poets. Its use
for purpose is confined to gerund and gerundive clauses and is not frequent; a contiguous area
with it has direction, and without it the functions stated are the recipient with the five
functions linked to it or to beneficiary. The Japanese dative particle *ni* marks the goal and
the recipient, which the first map joins. Both datives mark the recipient and the passive agent,
which the second map joins only through other functions. -/

section Languages

variable {t : Set Case.Function}

open English.Adpositions in
/-- On the two semantic maps the language file gives English *to*, *with*, and *for* the functions
the chapter gives them, but for the purpose of *to* and the co-agent of *with*. -/
theorem english_functions :
    area dativeEdges to_.functions = Lexeme.eng_to.covers.erase purpose ∧
      area instrumentalEdges with_.functions = Lexeme.eng_with.covers.erase coAgent ∧
      area instrumentalEdges for_.functions = Lexeme.eng_for.covers := by
  decide +kernel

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

An implicational hierarchy differs from a semantic map in that one item predicts all items up to the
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
