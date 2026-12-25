module

public import Linglib.Languages.Turkish.Case
public import Linglib.Semantics.Reference.Definiteness
public import Linglib.Syntax.Case.Function

/-!
# Turkish object marking

This file defines the differential marking of the Turkish direct object as Göksel and Kerslake
describe it. The accusative suffix *-(y)I* is obligatory on a definite direct object and on a
specific indefinite one, partitives and possessive-marked objects among them, and absent on a
non-specific indefinite, which must then stand immediately before the verb; an indefinite object
elsewhere in the clause takes the suffix. Which kind of specificity the suffix tracks is debated:
Enç takes it to be partitivity, while von Heusinger, Kornfilt and Kizilkaya find the marking
orthogonal to partitivity and tied to scopal specificity. The pattern is the continuum of
definiteness cut at the specific indefinites, with no animacy dimension.

## Main definitions

* `Turkish.ObjectMarking.accusative`: the marked objects, the degrees of definiteness from the
  specific indefinites up
* `Turkish.ObjectMarking.MustBePreverbal`: the degrees of definiteness whose objects, being
  unmarked, stand immediately before the verb
* `Turkish.ObjectMarking.marking`: the case of each argument role, by the definiteness of the object

## Main results

* `Turkish.ObjectMarking.mustBePreverbal_iff`: only a non-specific indefinite is confined to
  the preverbal position
* `Turkish.ObjectMarking.isMarker_label_marking_iff`: the nominative and the accusative are markers
  of the values they are named for only where the object is marked, and the dative always is

## References

* [A. Göksel and C. Kerslake, *Turkish: A Comprehensive Grammar* (2005)][goksel-kerslake-2005]
* [J. Aissen, *Differential Object Marking: Iconicity vs. Economy* (2003)][aissen-2003]
* [K. von Heusinger, J. Kornfilt and S. Kizilkaya, *Differential Object Marking, Partitivity and
  Specificity in Turkish* (2019)][von-heusinger-et-al-2019]
-/

@[expose] public section

namespace Turkish.ObjectMarking

/-- The accusative marks a direct object that is definite or a specific indefinite, whatever its
animacy. -/
def accusative : Set Definiteness := Set.Ici .specific

instance : DecidablePred (· ∈ accusative) := fun d ↦
  inferInstanceAs (Decidable (d ∈ Set.Ici _))

/-- An object must stand immediately before the verb when it is unmarked. -/
def MustBePreverbal (d : Definiteness) : Prop := d ∉ accusative

instance : DecidablePred MustBePreverbal := fun d ↦ inferInstanceAs (Decidable (d ∉ accusative))

/-- Only a non-specific indefinite is confined to the preverbal position. -/
theorem mustBePreverbal_iff (d : Definiteness) : MustBePreverbal d ↔ d = .nonSpecific := by
  cases d <;> decide

/-- The case of each argument role, by the definiteness of the object. The subject of a main clause
is in the form without a case suffix ([goksel-kerslake-2005] p. 116), as is an object the accusative
does not mark (§13.1.2.1), and the recipient is dative, as in *Aysel'e anahtar verdim* 'I've given
Aysel a key' (§14.3.3.3). -/
def marking (d : Definiteness) : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => if d ∈ accusative then .acc else .nom
  | .R => .dat

/-- The nominative and the accusative are markers of the values they are named for where the object
is marked. Over an unmarked object the nominative marks S, A and P alike, and is a marker of no
comparative value; the dative is a dative marker in either clause. -/
theorem isMarker_label_marking_iff (d : Definiteness) (r : ArgumentRole) :
    (marking d r).label.IsMarker (marking d) (marking d r) ↔ d ∈ accusative ∨ r = .R := by
  cases d <;> cases r <;> decide

end Turkish.ObjectMarking
