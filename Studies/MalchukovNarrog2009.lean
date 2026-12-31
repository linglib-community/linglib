module

public import Linglib.Languages.Greek.Ancient.Case
public import Studies.Haspelmath2003

/-!
# Malchukov & Narrog (2009): Case polysemy

Malchukov and Narrog survey the semantic maps proposed for case functions and join them in a general
map of the major roles, on which the cases of West Greenlandic and of Imbabura Quechua each cover a
contiguous area. Its upper part, around the agent, and its lower part, around the objects, are
joined by two routes only, so that a case with a function of each part has the material or the
beneficiary. Two markers the chapter mentions do not fit the map, and it explains them by other
factors: the Greek dative by a merger of cases in form, and the Manam preposition *lo* by the
functions of location, which the map leaves out. Of Haspelmath's map of
dative functions they take the chain of goal, recipient, and beneficiary, which English *to* and the
Russian dative divide differently, and they note that the map may want a line from beneficiary to
purpose. With that line the functions stated for the Latin dative are a contiguous area. On the map
as Haspelmath draws it every contiguous area containing them includes direction.

## Implementation notes

The chapter takes a map to state what is probable, since a gram may come to violate it when another
gram replaces it in some of its functions; the theorems here state contiguity on the maps as drawn.
The functions of the Greek dative are those of the language file, which gives the source to the
genitive; the chapter speaks of a syncretism of dative, ablative, and instrumental.

The Latin dative's use for purpose is infrequent and confined to gerund and gerundive clauses, and
the dative of an abstract noun that the tradition calls a dative of purpose is for [pinkster-2015] a
use of the dative of the beneficiary. The two case systems are given as the chapter gives them, a
simplified picture of selected markers. The general map has no S, which the chapter does not take
for a single role, and leaves out the experiencer and the spatial functions but goal and source.

## TODO

The chapter also notes a probable line from experiencer to beneficiary, which nothing here uses.

## References

* [malchukov-narrog-2009]
* [haspelmath-2003]
* [greenough-kittredge-howard-dooge-1903]
* [pinkster-2015]
-/

@[expose] public section

namespace MalchukovNarrog2009

open SimpleGraph

/-! ### The general map -/

/-- The roles of the general map (Fig. 34.8): the agent, the comitative, the instrument, the
possessor, the source, the material or means, the beneficiary, the theme, the recipient, the goal,
and the patient. -/
inductive Role where
  | A
  | COM
  | INS
  | POS
  | SO
  | MAT
  | BEN
  | T
  | R
  | G
  | P
  deriving DecidableEq, Fintype, Repr

open Role in
/-- The twelve lines of the general map (Fig. 34.8). -/
def generalEdges : Finset (Sym2 Role) :=
  {s(COM, INS), s(INS, A), s(A, POS), s(INS, SO), s(SO, POS), s(INS, MAT), s(MAT, T), s(T, P),
    s(P, R), s(R, G), s(POS, BEN), s(BEN, R)}

/-- The role a function of a case or adposition belongs to, a goal or a source in any configuration
to the goal or the source. -/
def Role.ofFunction : Case.Function → Option Role
  | .argument .A => some A
  | .argument .P => some P
  | .argument .T => some T
  | .argument .R => some R
  | .comitative => some COM
  | .instrumental => some INS
  | .possessor => some POS
  | .beneficiary => some BEN
  | .spatial _ .source => some SO
  | .spatial _ .goal => some G
  | _ => none

/-- The roles of the map among the functions of a case or adposition. -/
def Role.area (fs : Finset Case.Function) : Finset Role :=
  (fs.image ofFunction).eraseNone

/-- The general map for the major roles (Fig. 34.8).

```
              A
            /   \
COM —— INS       POS
        |  \   /  |
        |   SO    |
       MAT       BEN
        |         |
        T         R —— G
          \     /
             P
```
-/
abbrev generalMap : SimpleGraph Role := .fromEdgeSet ↑generalEdges

section
open Role

/-- Selected cases of West Greenlandic (Fig. 34.9): *-up* for the agent and the possessor, *-mit*
for the source, *-mik* for the instrument, the material, and the theme, *-mut* for the beneficiary,
the recipient, and the goal, and the unmarked case for the patient and the recipient. -/
def westGreenlandic : List (Finset Role) :=
  [{A, POS}, {SO}, {INS, MAT, T}, {BEN, R, G}, {P, R}]

/-- Selected cases of Imbabura Quechua (Fig. 34.10): the unmarked case for the agent, *-wan* for
the comitative, the instrument, and the material, *manda* for the source, *-paj* for the possessor
and the beneficiary, *-ta* for the theme and the patient, and *-man* for the recipient and the
goal. -/
def imbaburaQuechua : List (Finset Role) :=
  [{A}, {COM, INS, MAT}, {SO}, {POS, BEN}, {T, P}, {R, G}]

end

/-- Each case of West Greenlandic and of Imbabura Quechua covers a contiguous area of the general
map. -/
theorem connected_systems :
    ∀ g ∈ westGreenlandic ++ imbaburaQuechua, (generalMap.induce ↑g).Connected := by
  decide +kernel

section Routes

open Role

variable {t : Set Role}

/-- The upper part of the map, around the agent. -/
def upper : Finset Role := {A, COM, INS, POS, SO}

/-- The lower part of the map, around the objects. -/
def lower : Finset Role := {T, P, R, G}

/-- A contiguous area with a role of the upper part and a role of the lower part has the material or
the beneficiary (p. 531). -/
theorem material_or_beneficiary_mem (h : (generalMap.induce t).Connected) {a b : Role}
    (ha : a ∈ t) (hau : a ∈ upper) (hb : b ∈ t) (hbl : b ∈ lower) : MAT ∈ t ∨ BEN ∈ t := by
  have hdisj : ∀ b ∈ lower, b ∉ upper := by decide
  obtain ⟨x, -, y, hy, hx, hyu, hxy⟩ :=
    exists_adj_of_induce_preconnected h.preconnected (t := ↑upper) ha hau hb (hdisj b hbl)
  have key : ∀ x ∈ upper, ∀ y ∉ upper, generalMap.Adj x y → y = MAT ∨ y = BEN := by decide
  rcases key x hx y hyu hxy with rfl | rfl <;> simp [hy]

-- each of the two routes joins the parts without the other
theorem routes : (generalMap.induce {INS, MAT, T}).Connected ∧
    (generalMap.induce {POS, BEN, R}).Connected := by
  decide

end Routes

/-! ### Markers the map excludes

The chapter names two markers that do not cover a contiguous area, and gives a reason for each that
lies outside the map. The Greek dative took over the instrument when three cases merged in form, a
syncretism conditioned by phonetic factors. The Manam preposition *lo* is a locative, and its other
functions are extensions of location, which is not on the map. -/

section Excluded

open Role

/-- The functions of the Manam preposition *lo* on the map (n. 22), which has location besides. -/
def manamLo : Finset Role := {G, BEN, INS, SO}

theorem not_connected_manamLo : ¬ (generalMap.induce ↑manamLo).Connected := by
  decide +kernel

theorem area_greek_dative : area (Greek.Ancient.Case.functions .dat) = {R, INS} := by
  decide

/-- The Ancient Greek dative, which marks the recipient and, through a merger of cases, the
instrument, does not cover a contiguous area. -/
theorem not_connected_greek_dative :
    ¬ (generalMap.induce ↑(area (Greek.Ancient.Case.functions .dat))).Connected := by
  rw [area_greek_dative]; decide

-- every contiguous area with the instrument and the recipient has the material or the possessor
theorem material_or_possessor_mem {t : Set Role} (h : (generalMap.induce t).Connected)
    (hi : INS ∈ t) (hr : R ∈ t) : MAT ∈ t ∨ POS ∈ t := by
  obtain ⟨x, -, y, hy, hx, hyu, hxy⟩ := exists_adj_of_induce_preconnected h.preconnected
    (t := ↑(upper.erase POS)) hi (by decide) hr (by decide)
  have key : ∀ x ∈ upper.erase POS, ∀ y ∉ upper.erase POS, generalMap.Adj x y →
      y = MAT ∨ y = POS := by decide
  rcases key x hx y hyu hxy with rfl | rfl <;> simp [hy]

end Excluded

/-! ### The dative functions -/

section Dative

open Haspelmath2003 Haspelmath2003.DativeFunction

/-- The Russian dative (Fig. 34.7). -/
def russianDative : Finset DativeFunction :=
  {externalPossessor, experiencer, beneficiary, recipient}

/-- Among goal, recipient, and beneficiary, English *to* has goal and recipient and the Russian
dative has recipient and beneficiary. The chain with recipient in the middle is the least map on
which both are contiguous areas (pp. 519–520). -/
theorem isLeast_chain_goal_recipient_beneficiary :
    IsLeast {G : SimpleGraph DativeFunction | G.IsSupport
      {↑(englishTo ∩ {direction, recipient, beneficiary}),
        ↑(russianDative ∩ {direction, recipient, beneficiary})}}
      (chain direction recipient beneficiary) := by
  have hto : englishTo ∩ {direction, recipient, beneficiary} = {direction, recipient} := by decide
  have hdat : russianDative ∩ {direction, recipient, beneficiary} = {recipient, beneficiary} := by
    decide
  simpa [hto, hdat] using isLeast_chain (a := direction) (b := recipient) (c := beneficiary)
    (by decide) (by decide)

theorem chain_le_dativeMap : chain direction recipient beneficiary ≤ dativeMap := by
  simp only [SimpleGraph.le_iff_adj]
  decide

/-- The map of dative functions with the line from beneficiary to purpose that the chapter
suggests might be posited (p. 528, n. 14). -/
abbrev dativeMapWithPurpose : SimpleGraph DativeFunction :=
  .fromEdgeSet ↑(insert s(beneficiary, purpose) dativeEdges)

/-- With a line from beneficiary to purpose the Latin dative, which has purpose without
direction, covers a contiguous area of the map of dative functions. -/
theorem latin_dative_connected :
    (dativeMapWithPurpose.induce ↑(DativeFunction.area (Latin.Case.functions .dat))).Connected := by
  rw [latin_dative.1]; decide

end Dative

end MalchukovNarrog2009
