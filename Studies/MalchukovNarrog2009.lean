module

public import Linglib.Languages.Greek.Ancient.Case
public import Studies.Haspelmath2003

/-!
# Malchukov & Narrog (2009): Case polysemy

Malchukov and Narrog survey the semantic maps proposed for case functions and join them in a general
map of the major roles, on which the cases of West Greenlandic and of Imbabura Quechua each cover a
contiguous area. Its upper part, around the agent, and its lower part, around the objects, are
joined by two routes only, so that a case with a function of each part has the material or the
beneficiary. Of thirteen paths of grammaticalization between roles of the map, seven follow a line
and six pass through one role.

Two markers the chapter mentions do not cover a contiguous area, and it explains them by other
factors: the Greek dative by a merger of cases in form, and the Manam preposition *lo* by the
functions of location, which the map leaves out.

Of Haspelmath's map of dative functions they take the chain of goal, recipient, and beneficiary,
which English *to* and the Russian dative divide differently, and the chain is exactly what the
general map shares with that map. With his map of instrumental functions the general map shares two
lines, from recipient to beneficiary and from comitative to instrument. They note that the map may
want a line from beneficiary to purpose, on the evidence of Australian languages whose dative does
not mark the recipient. With that line the two functions are a contiguous area, and on Haspelmath's
map they are not.

## Implementation notes

The general map is a graph on the functions of cases and adpositions, as Haspelmath's two maps are,
so that lines of different maps can be compared. Its goal is the function called direction on the
map of dative functions, and its source is a source in any configuration. The passive agent of the
map of instrumental functions is a function of its own and not the agent of the general map.

The chapter takes a map to state what is probable, since a gram may come to violate it when another
gram replaces it in some of its functions; the theorems here state contiguity on the maps as drawn.
The two case systems are given as the chapter gives them, a simplified picture of selected markers.
The general map has no S, which the chapter does not take for a single role, and leaves out the
experiencer and the spatial functions but goal and source.

The paths are those the chapter lists from Heine and Kuteva. The path from source to agent passes
through the instrument or the possessor on the map, and the chapter also cites work on which the
development from ablative to agentive is direct.

The functions of the Greek dative are those of the language file, which gives the source to the
genitive; the chapter speaks of a syncretism of dative, ablative, and instrumental.

## TODO

The chapter also notes a probable line from experiencer to beneficiary, which nothing here uses.

## References

* [malchukov-narrog-2009]
* [haspelmath-2003]
-/

@[expose] public section

namespace MalchukovNarrog2009

open SimpleGraph Case.Function Haspelmath2003

/-! ### The general map -/

/-- The agent. -/
abbrev agent : Case.Function := .argument .A

/-- The patient. -/
abbrev patient : Case.Function := .argument .P

/-- The theme. -/
abbrev theme : Case.Function := .argument .T

/-- The twelve lines of the general semantic map (Fig. 34.8), which joins the agent, the comitative,
the instrument, the possessor, the source, the material or means, the beneficiary, the theme, the
recipient, the goal, and the patient. -/
def generalEdges : Finset (Sym2 Case.Function) :=
  {s(comitative, instrumental), s(instrumental, agent), s(agent, possessor),
    s(instrumental, source), s(source, possessor), s(instrumental, material), s(material, theme),
    s(theme, patient), s(patient, recipient), s(recipient, direction), s(possessor, beneficiary),
    s(beneficiary, recipient)}

/-- The general semantic map for the major roles (Fig. 34.8).

```
                    agent
                  /       \
comitative —— instrument   possessor
                  |  \   /  |
                  |  source |
               material   beneficiary
                  |         |
                theme     recipient —— goal
                    \     /
                    patient
```
-/
abbrev generalMap : SimpleGraph Case.Function := .fromEdgeSet ↑generalEdges

/-- Selected cases of West Greenlandic (Fig. 34.9): *-up* for the agent and the possessor, *-mit*
for the source, *-mik* for the instrument, the material, and the theme, *-mut* for the beneficiary,
the recipient, and the goal, and the unmarked case for the patient and the recipient. -/
def westGreenlandic : List (Finset Case.Function) :=
  [{agent, possessor}, {source}, {instrumental, material, theme},
    {beneficiary, recipient, direction}, {patient, recipient}]

/-- Selected cases of Imbabura Quechua (Fig. 34.10): the unmarked case for the agent, *-wan* for
the comitative, the instrument, and the material, *manda* for the source, *-paj* for the possessor
and the beneficiary, *-ta* for the theme and the patient, and *-man* for the recipient and the
goal. -/
def imbaburaQuechua : List (Finset Case.Function) :=
  [{agent}, {comitative, instrumental, material}, {source}, {possessor, beneficiary},
    {theme, patient}, {recipient, direction}]

/-- Each case of West Greenlandic and of Imbabura Quechua covers a contiguous area of the general
map. -/
theorem isSupport_generalMap :
    generalMap.IsSupport ((↑) '' {g | g ∈ westGreenlandic ++ imbaburaQuechua}) :=
  Set.forall_mem_image.2 (List.forall_iff_forall_mem.1 (by decide +kernel))

section Routes

variable {t : Set Case.Function}

/-- The upper part of the map, around the agent. -/
def upper : Finset Case.Function := {agent, comitative, instrumental, possessor, source}

/-- The lower part of the map, around the objects. -/
def lower : Finset Case.Function := {theme, patient, recipient, direction}

/-- The roles outside the upper part with a line to it are the material and the beneficiary. -/
theorem adj_upper_iff : ∀ b ∉ upper,
    (∃ a ∈ upper, generalMap.Adj a b) ↔ b ∈ ({material, beneficiary} : Set Case.Function) := by
  decide

/-- A contiguous area with a role of the upper part and a role of the lower part has the material or
the beneficiary (p. 531). -/
theorem material_or_beneficiary_mem (h : (generalMap.induce t).Connected) {a b : Case.Function}
    (ha : a ∈ t) (hau : a ∈ upper) (hb : b ∈ t) (hbl : b ∈ lower) :
    material ∈ t ∨ beneficiary ∈ t := by
  have hdisj : ∀ b ∈ lower, b ∉ upper := by decide
  obtain ⟨x, hx, rfl | rfl⟩ := inter_nonempty_of_induce_preconnected h.preconnected (t := ↑upper)
    ha hau hb (hdisj b hbl) fun a ha b hb hab ↦ (adj_upper_iff b hb).1 ⟨a, ha, hab⟩
  exacts [.inl hx, .inr hx]

-- each of the two routes joins the parts without the other
theorem routes : (generalMap.induce {instrumental, material, theme}).Connected ∧
    (generalMap.induce {possessor, beneficiary, recipient}).Connected := by
  decide

end Routes

/-! ### Paths of grammaticalization -/

section Paths

/-- The paths from one case function to another listed in (4), after Heine and Kuteva, that begin
and end with a role of the map: the ablative begins at the source, the allative at the goal, and the
dative at the recipient, and the ergative ends at the agent. -/
def paths : List (Case.Function × Case.Function) :=
  [(source, agent), (source, material), (source, possessor), (direction, recipient),
    (direction, patient), (direction, beneficiary), (beneficiary, recipient),
    (beneficiary, possessor), (comitative, agent), (comitative, instrumental), (recipient, patient),
    (recipient, possessor), (instrumental, agent)]

/-- The paths that follow a line of the map. -/
theorem filter_adj_paths : paths.filter (fun p ↦ generalMap.Adj p.1 p.2) =
    [(source, possessor), (direction, recipient), (beneficiary, recipient),
      (beneficiary, possessor), (comitative, instrumental), (recipient, patient),
      (instrumental, agent)] := by
  decide +kernel

/-- Each path follows a line of the map or passes through one role between its ends. -/
theorem adj_or_commonNeighbors_nonempty_of_mem_paths : ∀ p ∈ paths,
    generalMap.Adj p.1 p.2 ∨ (generalMap.commonNeighbors p.1 p.2).Nonempty := by
  simp only [Set.Nonempty, mem_commonNeighbors]
  decide +kernel

end Paths

/-! ### Markers the map excludes

The chapter names two markers that do not cover a contiguous area, and gives a reason for each that
lies outside the map. The Greek dative took over the instrument when three cases merged in form, a
syncretism conditioned by phonetic factors. The Manam preposition *lo* is a locative, and its other
functions are extensions of location, which is not on the map. -/

section Excluded

/-- The functions of the Manam preposition *lo* on the map (n. 22), which has location besides. -/
def manamLo : Finset Case.Function := {direction, beneficiary, instrumental, source}

theorem not_connected_manamLo : ¬ (generalMap.induce ↑manamLo).Connected := by
  decide +kernel

/-- The Ancient Greek dative, which marks the recipient and, through a merger of cases, the
instrument, does not cover a contiguous area. -/
theorem not_connected_greek_dative :
    ¬ (generalMap.induce ↑(area generalEdges (Greek.Ancient.Case.functions .dat))).Connected := by
  decide +kernel

-- every contiguous area with the instrument and the recipient has the material or the possessor
theorem material_or_possessor_mem {t : Set Case.Function} (h : (generalMap.induce t).Connected)
    (hi : instrumental ∈ t) (hr : recipient ∈ t) : material ∈ t ∨ possessor ∈ t := by
  obtain ⟨x, hx, rfl | rfl⟩ := inter_nonempty_of_induce_preconnected h.preconnected
    (t := ↑(upper.erase possessor)) (c := {material, possessor})
    hi (by decide) hr (by decide) (by decide)
  exacts [.inl hx, .inr hx]

end Excluded

/-! ### The dative functions -/

section Dative

/-- The Russian dative (Fig. 34.7). -/
def russianDative : Finset Case.Function :=
  {externalPossessor, experiencer, beneficiary, recipient}

/-- Among goal, recipient, and beneficiary, English *to* has goal and recipient and the Russian
dative has recipient and beneficiary. The chain with recipient in the middle is the least semantic
map on which both are contiguous areas (pp. 519–520). -/
theorem isLeast_goal_recipient_beneficiary :
    IsLeast {G : SimpleGraph Case.Function | G.IsSupport
      {↑(Wordlist.Lexeme.eng_to.covers ∩ {direction, recipient, beneficiary}),
        ↑(russianDative ∩ {direction, recipient, beneficiary})}}
      (edge direction recipient ⊔ edge recipient beneficiary) := by
  have hto : Wordlist.Lexeme.eng_to.covers ∩ {direction, recipient, beneficiary} =
      {direction, recipient} := by decide +kernel
  have hdat : russianDative ∩ {direction, recipient, beneficiary} = {recipient, beneficiary} := by
    decide
  simpa [hto, hdat] using isLeast_isSupport_edge_sup_edge (a := direction) (b := recipient)
    (c := beneficiary) (by decide) (by decide)

/-- The chain is what the general map and Haspelmath's map of dative functions share. -/
theorem generalMap_inf_dativeMap :
    generalMap ⊓ dativeMap = edge direction recipient ⊔ edge recipient beneficiary := by
  rw [← fromEdgeSet_inter, ← Finset.coe_inter, show generalEdges ∩ dativeEdges =
    {s(direction, recipient), s(recipient, beneficiary)} by decide +kernel]
  simp [edge, ← fromEdgeSet_union, Set.pair_comm]

/-- What the general map and Haspelmath's map of instrumental functions share is the lines from
recipient to beneficiary and from comitative to instrument. -/
theorem generalMap_inf_instrumentalMap :
    generalMap ⊓ instrumentalMap =
      edge recipient beneficiary ⊔ edge comitative instrumental := by
  rw [← fromEdgeSet_inter, ← Finset.coe_inter, show generalEdges ∩ instrumentalEdges =
    {s(recipient, beneficiary), s(comitative, instrumental)} by decide +kernel]
  simp [edge, ← fromEdgeSet_union, Set.pair_comm]

/-- With the line from beneficiary to purpose that the chapter suggests might be posited (p. 528,
n. 14), a marker of these two functions covers a contiguous area without the recipient, and on
Haspelmath's map it does not. -/
theorem beneficiary_purpose :
    ¬ (dativeMap.induce {beneficiary, purpose}).Connected ∧
      ((dativeMap ⊔ edge beneficiary purpose).induce {beneficiary, purpose}).Connected := by
  simp [induce_pair_connected_iff, edge_adj, dativeEdges]

end Dative

end MalchukovNarrog2009
