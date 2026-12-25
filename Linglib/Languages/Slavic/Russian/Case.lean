module

public import Linglib.Syntax.Case.Function

/-!
# Russian case

This file defines the Russian cases, the six the Slavic languages share. [timberlake-1993] (p. 836)
takes Russian to have "six primary cases and two secondary cases (second genitive and second
locative), the secondary cases being available for a decreasing number of masculines", and finds the
historical vocative moribund. The cases here are the six primary ones; the secondary cases have
forms of their own in some masculines only, and are left out.

## Main definitions

* `Russian.Case`, `Russian.Case.label`: the six cases, and the comparative value each is named for.
* `Russian.marking`: the case of each argument role in an affirmative clause.

## Main results

* `Russian.isMarker_label_marking`: the cases of the marking are markers of the values they are
  named for.

## References

* [timberlake-1993]
* [wade-2020]
-/

@[expose] public section

namespace Russian

/-- The six Russian cases. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The genitive. -/
  | gen
  /-- The dative. -/
  | dat
  /-- The instrumental. -/
  | inst
  /-- The locative. -/
  | loc
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | gen => .gen
  | dat => .dat
  | inst => .inst
  | loc => .loc

/-- The case of each argument role in an affirmative clause. The nominative marks the subject
([wade-2020] §77), the accusative the object of a transitive verb (§79) and the dative the indirect
object, the recipient of *davat'* 'give' among them (§89). Under negation the object is genitive or
accusative (§87). -/
def marking : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => .acc
  | .R => .dat

/-- The nominative, the accusative and the dative are markers of the values they are named for. -/
theorem isMarker_label_marking (r : ArgumentRole) :
    (marking r).label.IsMarker marking (marking r) := by
  cases r <;> decide

end Russian
