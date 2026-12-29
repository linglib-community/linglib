module

public import Linglib.Syntax.Case.Function

/-!
# Modern Greek case

Standard Modern Greek has four cases: nominative, accusative, genitive, and vocative. The dative
of Ancient Greek (`Greek.Ancient.Case`) is gone, and the indirect object of a ditransitive is a
genitive, beside a prepositional phrase in *se* with the accusative, which is the more usual with a
full noun phrase. Blake counts the system,
vocative aside, as a nominative–accusative–genitive system. The endings that distinguish the four
cases are in `Greek.StandardModern.Declension`.

## Main definitions

* `Greek.StandardModern.Case`: the four cases.
* `Greek.StandardModern.Case.label`, `Greek.StandardModern.Case.functions`: the comparative value
  each case is named for, and the functions it marks.
* `Greek.StandardModern.marking`: the case of each argument role.

## Main results

* `Greek.StandardModern.isMarker_gen_iff`: the genitive is a dative marker.

## References

* [blake-2001]
* [holton-mackridge-philippaki-warburton-spyropoulos-2012]
* [michelioudakis-sitaridou-2010]
* [ralli-2000]
* [sims-2006]
-/

@[expose] public section

namespace Greek.StandardModern

/-- The four cases. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The genitive. -/
  | gen
  /-- The vocative. -/
  | voc
  deriving DecidableEq, Fintype, Repr

namespace Case

/-- The comparative value a case is named for. -/
def label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | gen => .gen
  | voc => .voc

/-- The functions a case marks: the genitive also expresses the indirect object
([michelioudakis-sitaridou-2010] (1a)). -/
def functions : Case → Finset _root_.Case.Function
  | gen => {.possessor, .argument .R}
  | c => c.label.functions

theorem label_matches_functions (c : Case) : c.label.Matches c.functions := by
  cases c <;> decide

end Case

/-- The case of each argument role. The nominative marks the subject
([holton-mackridge-philippaki-warburton-spyropoulos-2012] p. 329) and the accusative the direct
object (p. 248), and where both objects of a verb are noun phrases in different cases, the direct
object is accusative and the indirect object genitive (p. 251). -/
def marking : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => .acc
  | .R => .gen

/-- The genitive, which marks the recipient and not the theme, is a dative marker. -/
theorem isMarker_gen_iff (c : _root_.Case) : c.IsMarker marking .gen ↔ c = .dat := by
  revert c
  decide

/-- The nominative and the accusative are markers of the values they are named for. -/
theorem isMarker_label_marking {r : ArgumentRole} (hr : r ≠ .R) :
    (marking r).label.IsMarker marking (marking r) := by
  revert hr
  cases r <;> decide

/-- The arguments a case marks, the theme aside, are those of the marking. -/
theorem argument_mem_functions_iff (c : Case) {r : ArgumentRole} (hr : r ≠ .T) :
    .argument r ∈ c.functions ↔ marking r = c := by
  revert hr
  cases c <;> cases r <;> decide

end Greek.StandardModern
