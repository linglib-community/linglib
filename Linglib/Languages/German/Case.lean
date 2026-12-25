module

public import Linglib.Syntax.Case.Function

/-!
# German case

This file defines the German cases and the forms of a German case paradigm. German has four
cases, the nominative, the accusative, the genitive and the dative. The noun itself shows
little of them: a regular noun adds *-(e)s* in the genitive singular of the masculine and the
neuter and *-n* in the dative plural, and nothing else. Case is marked chiefly on the determiners
and the adjectives of the noun phrase, together with its gender and number, as Durrell describes
(`German.Determiners`, `German.Adjectives`). Blake gives the system as the four-case stage of his
hierarchy.

## Main definitions

* `German.Case`, `German.Case.label`: the four cases, and the comparative value each is named for.
* `German.Case.forms`: the forms of the four in Durrell's order.
* `German.marking`: the case of each argument role.

## Main results

* `German.isMarker_label_marking`: the cases of the marking are markers of the values they are
  named for.

## Implementation notes

Durrell's order has the accusative beside the nominative. German schools number the genitive
second and the accusative fourth. In Durrell's order the cases that share a form in a declension
are next to each other, and of the other orders this is true only of the reverse
(`Studies/Caha2009.lean`).

## References

* [durrell-2011]
* [blake-1994]
-/

@[expose] public section

namespace German

/-- The four cases, in Durrell's order. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The genitive. -/
  | gen
  /-- The dative. -/
  | dat
  deriving DecidableEq, Fintype, Repr

namespace Case

/-- The comparative value a case is named for. -/
def label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | gen => .gen
  | dat => .dat

/-- `forms nom acc gen dat` assigns each case its form. -/
def forms {α : Type*} (nom acc gen dat : α) : Case → α
  | .nom => nom
  | .acc => acc
  | .gen => gen
  | .dat => dat

end Case

/-- The case of each argument role. The nominative marks the subject ([durrell-2011] §2.1.2) and the
accusative the direct object (§2.2.1), and *geben* 'give' has a nominative subject, an accusative
direct object and a dative indirect object (§18.1.1). -/
def marking : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => .acc
  | .R => .dat

/-- The nominative, the accusative and the dative are markers of the values they are named for. -/
theorem isMarker_label_marking (r : ArgumentRole) :
    (marking r).label.IsMarker marking (marking r) := by
  cases r <;> decide

end German
