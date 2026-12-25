module

public import Linglib.Syntax.Case.Function

/-!
# Mongolian case

Mongolian (Khalkha and Chakhar) has seven cases: nominative, accusative, genitive, dative,
ablative, instrumental and comitative. The inventory has no dedicated locative: the dative
expresses location, as in *Gowi-d* 'in the Gobi' ([gong-2026]), and so do postpositions. The
accusative marks specific objects, and an indefinite nonspecific one goes without it.

## Main definitions

* `Mongolian.Case`: the seven cases.
* `Mongolian.Case.label`, `Mongolian.Case.functions`: the comparative value each case is named for,
  and the functions it marks.
* `Mongolian.marking`: the case of each argument role, the object specific.

## Main results

* `Mongolian.isMarker_label_marking`: the cases of the marking are markers of the values they are
  named for.

## References

* [gong-2022]
* [gong-2026]
* [creissels-2009]
-/

@[expose] public section

namespace Mongolian

/-- The seven cases. -/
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

/-- The functions a case marks: the dative also expresses location, and not the goal of motion,
which has a marker of its own ([creissels-2009]). -/
def Case.functions : Case → Finset _root_.Case.Function
  | dat => {.argument .R, .spatial none .place}
  | c => c.label.functions

theorem Case.label_matches_functions (c : Case) : c.label.Matches c.functions := by
  cases c <;> decide

/-- The case of each argument role in a clause whose object is specific, as in *Bagš Čemeg-d ter
nom-ig ög-sön* 'The teacher gave Čemeg that book' ([gong-2022] p. 57); the subject of an
intransitive verb is nominative too (p. 59). An indefinite nonspecific object is not marked with the
accusative (p. 66), and no case is recorded for it here. -/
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

end Mongolian
