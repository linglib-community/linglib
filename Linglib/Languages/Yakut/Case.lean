module

public import Linglib.Morphology.Morph.Basic
public import Linglib.Syntax.Case.Function

/-!
# Yakut (Sakha) case

Sakha has eight cases: nominative, accusative, genitive, dative, ablative, instrumental,
comitative and partitive. There is no locative: the dative expresses location, and the old
locative suffix marks the partitive. The genitive is homophonous with the nominative except after a
third-person possessive suffix. How the structural cases are assigned is the subject of
[baker-vinokurova-2010]. The suffixes are [stachowski-menz-1998]'s
(p. 421), who count no genitive and add a comparative in *-TĀγAr*; the comitative is *-LĪn*, after
kinship terms *-nĀn*. The accusative marks definite and specific objects, and a nonspecific
indefinite one has no case suffix.

## Main definitions

* `Yakut.Case`, `Yakut.Case.exponents`: the eight cases, and the suffixes of each.
* `Yakut.Case.label`, `Yakut.Case.functions`: the comparative value each case is named for, and the
  functions it marks.
* `Yakut.marking`: the case of each argument role, the object definite or specific.

## Main results

* `Yakut.isMarker_label_marking`: the cases of the marking are markers of the values they are
  named for.

## Implementation notes

* Suffixes are written in Stachowski and Menz's notation, a capital for a consonant or vowel that
  assimilates to the stem.
* The genitive is recorded with the nominative's empty exponent; its form after a possessive
  suffix is not recorded.
* `Yakut.marking` gives no case to a nonspecific indefinite object, which Baker and Vinokurova take
  to be unmarked for case and not nominative.

## References

* [baker-vinokurova-2010]
* [stachowski-menz-1998]
-/

@[expose] public section

namespace Yakut

/-- The eight cases. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The genitive. -/
  | gen
  /-- The dative. -/
  | dat
  /-- The ablative. -/
  | abl
  /-- The instrumental. -/
  | inst
  /-- The comitative. -/
  | com
  /-- The partitive. -/
  | part
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | gen => .gen
  | dat => .dat
  | abl => .abl
  | inst => .inst
  | com => .com
  | part => .part

/-- The functions a case marks: the dative has taken over the function of the old
locative ([stachowski-menz-1998] p. 421). -/
def Case.functions : Case → Finset _root_.Case.Function
  | dat => {.argument .R, .spatial none .place}
  | c => c.label.functions

theorem Case.label_matches_functions (c : Case) : c.label.Matches c.functions := by
  cases c <;> decide

/-- The suffixes of a case. -/
def Case.exponents : Case → List Morphology.Morph
  | nom | gen => []
  | acc => [.suff "(n)I"]
  | dat => [.suff "GA"]
  | abl => [.suff "(t)tAn"]
  | inst => [.suff "(I)nAn"]
  | com => [.suff "LĪn", .suff "nĀn"]
  | part => [.suff "TA"]

/-- The case of each argument role in a clause whose object is definite or specific. The subject is
nominative ([baker-vinokurova-2010] p. 599), the object accusative (p. 601), and of the objects of
'give' the goal is always dative and the theme accusative (p. 602). -/
def marking : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => .acc
  | .R => .dat

/-- The nominative, the accusative and the dative are markers of the values they are named for. -/
theorem isMarker_label_marking (r : ArgumentRole) :
    (marking r).label.IsMarker marking (marking r) := by
  cases r <;> decide

/-- The arguments a case marks, the theme aside, are those of the marking. -/
theorem argument_mem_functions_iff (c : Case) {r : ArgumentRole} (hr : r ≠ .T) :
    .argument r ∈ c.functions ↔ marking r = c := by
  revert hr
  cases c <;> cases r <;> decide

end Yakut
