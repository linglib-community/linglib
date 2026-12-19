module

public import Linglib.Syntax.Reciprocal
public import Linglib.Syntax.Category.Pronoun.Reciprocal

/-!
# Hungarian reciprocals

Hungarian expresses reciprocity with the pronoun *egymás* 'each other', the compound of the
numeral *egy* 'one' and the distributor *más* 'other', which fills the object position and
keeps the verb transitive, *a gyerekek látták egymást* 'the children saw each other'. It is
invariable, one form for every person, whereas the reflexive inflects
(`Hungarian.Pronouns.reflexives`). Its antecedent denotes a plurality but need not be plural in
form: a quantified noun phrase with a singular head, a coordination of singulars with a singular
verb and a singular collective noun antecede it, where a plural reflexive requires a plural
antecedent and a plural verb ([rakosi-2020]). The entry therefore records no number.

A reciprocal verb such as *csókolózik* 'kiss' is intransitive, *János és Mari csókolóztak* 'János
and Mari kissed'. Its suffix *-óz-* is one of the derivational suffixes of argument reduction,
which also form reflexive verbs such as *mosakodik* 'wash oneself' and plain intransitives such
as *érkezik* 'arrive', so the suffix does not by itself mark a verb as reciprocal.

## Main definitions

* `Hungarian.Reciprocals.egymas`, `Hungarian.Reciprocals.ozSuffix`,
  `Hungarian.Reciprocals.markers`: the reciprocal pronoun, the verbal suffix and the marker
  inventory.

## References

* [rakosi-2020]
* [rakosi-2008]
* [rounds-2001]
* [nordlinger-2023]
* [siloni-2008]
-/

@[expose] public section

namespace Hungarian.Reciprocals

open Reciprocal

/-- The reciprocal pronoun *egymás* 'each other', invariable in person, with no number: its
antecedent need not be plural in form ([rakosi-2020]). -/
def egymas : ReciprocalPronoun := { morphs := [.free "egymás"] }

/-- The verbal suffix *-óz-* of the reciprocal verb *csókolózik* 'kiss'. -/
def ozSuffix : Marker := { morphs := [.suff "óz"], strategy := .verbalAffix }

/-- The reciprocal markers. -/
def markers : Finset Marker := {ozSuffix, egymas.toMarker}

end Hungarian.Reciprocals
