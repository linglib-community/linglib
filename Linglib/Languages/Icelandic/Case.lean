module

public import Linglib.Syntax.Case.Function

/-!
# Icelandic case

Icelandic has four cases, the nominative, the accusative, the dative, and the genitive, in the
order of the school paradigms, and its nouns, adjectives, articles, and pronouns inflect for all
four in both numbers, as Thráinsson's overview of the nominal inflection sets out. Subjects
and objects alike bear all four: the verbs of `Icelandic.Verbs` record the case frame of each,
and every case is the case of some subject and of some object
(`Icelandic.Verbs.subject_cases`, `Icelandic.Verbs.object_cases`). Blake gives the system as the
four-case stage of his hierarchy, beside German's (`Studies/Blake1994.lean`).

## Main definitions

* `Icelandic.Case`, `Icelandic.Case.label`: the four cases, and the comparative value each is
  named for.
* `Icelandic.marking`: the case of each argument role under the commonest case frames.

## Main results

* `Icelandic.isMarker_label_marking`: the cases of the marking are markers of the values they are
  named for.

## References

* [thrainsson-2007]
* [blake-1994]
-/

@[expose] public section

namespace Icelandic

/-- The four cases, in the order of the school paradigms. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The dative. -/
  | dat
  /-- The genitive. -/
  | gen
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | dat => .dat
  | gen => .gen

/-- The case of each argument role under the commonest case frames. The subject of an intransitive
verb is nominative ([thrainsson-2007] p. 202), a verb with one object most often has a nominative
subject and an accusative object (p. 171), and by far the most common frame of a verb with two
objects has a nominative subject, a dative recipient, and an accusative theme (p. 173). -/
def marking : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => .acc
  | .R => .dat

/-- The nominative, the accusative, and the dative are markers of the values they are named for. -/
theorem isMarker_label_marking (r : ArgumentRole) :
    (marking r).label.IsMarker marking (marking r) := by
  cases r <;> decide

end Icelandic
