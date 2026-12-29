module

public import Linglib.Syntax.Case.Function
public import Linglib.Syntax.Number.Basic

/-!
# Tagalog case markers

Tagalog marks the case of a noun phrase with a proclitic marker rather than on the noun: *ang*
for the subject, *ng* for possessors and for non-subject agents and objects, and *sa* for
obliques, the series Himmelmann labels specifier, possessive, and locative and Kroeger
nominative, genitive, and dative. Personal names take *si*, *ni*, and *kay* instead, with the
plurals *sina*, *nina*, and *kina*, which Schachter and Otanes analyse as the singular markers
with the suffix *-na*, *kay* changing its vowel. *Sina Santos* denotes Santos with associates,
where the common plural *ang mga Santos* denotes several people named Santos. Common nouns
pluralize with the proclitic *mga* after the case marker, which Schachter and Otanes describe as
optional where the context makes the plural clear, as absent with cardinal numerals, with which
it gives an approximative reading instead, and as restricted with mass nouns.

Which argument *ang* marks depends on the focus of the verb. In a basic sentence one argument is the
topic, marked by *ang*; of the others the actor and the object take *ng* and the recipient *sa*. So
no series marks the same arguments in every clause. *Ang* marks the subject of an intransitive verb
and the actor with actor-focus verbs, as a nominative does, and the subject of an intransitive verb
and the object with object-focus verbs, as an absolutive does.

## Main definitions

* `Tagalog.Case` — the three case series, named for their common-noun markers
* `Tagalog.Case.label` — the comparative value of each series under Kroeger's labels
* `Tagalog.Case.personalMarker` — the personal-name marker of each series by number
* `Tagalog.Focus`, `Tagalog.marking` — the focuses of verbs in basic sentences, and the series of
  each argument role with each
* `Tagalog.plural` — the plural proclitic *mga* of common nouns

## Main results

* `Tagalog.isMarker_ang_iff`: *ang* is a nominative, an absolutive, or a dative marker, by the focus
* `Tagalog.isMarker_ng_iff`: *ng* is an accusative marker with actor-focus verbs and an ergative
  marker with the others
* `Tagalog.isMarker_sa_iff`: *sa* is a dative marker where the recipient is not the topic

## Implementation notes

`Tagalog.marking` covers verbs that take an object complement and verbs of giving. A verb such as
*sumalpok* 'strike', whose undergoer is a *sa* phrase with the actor-focus form and the topic with
the directional-focus form, is left out.

## References

* [himmelmann-2005-tagalog]
* [kroeger-1991-thesis]
* [schachter-otanes-1972]
-/

@[expose] public section

namespace Tagalog

/-- The three case series, named for their common-noun markers: *ang* for the subject, *ng* for
possessors and for non-subject agents and objects, and *sa* for obliques. -/
inductive Case where
  /-- The *ang* series. -/
  | ang
  /-- The *ng* series. -/
  | ng
  /-- The *sa* series. -/
  | sa
  deriving DecidableEq, Fintype, Repr

namespace Case

/-- The comparative value of a series under Kroeger's labels, the nominative, the genitive, and
the dative. Himmelmann's labels, specifier, possessive, and locative, would give the *sa* series
the locative. -/
def label : Case → _root_.Case
  | ang => .nom
  | ng => .gen
  | sa => .dat

/-- The personal-name marker of a series: singular *si*, *ni*, and *kay*, plural *sina*, *nina*, and
*kina*. -/
def personalMarker : Case → Number → Option String
  | ang, .singular => some "si"
  | ng, .singular => some "ni"
  | sa, .singular => some "kay"
  | ang, .plural => some "sina"
  | ng, .plural => some "nina"
  | sa, .plural => some "kina"
  | _, _ => none

end Case

/-! ### The arguments of the verb -/

/-- The focuses of a verb in a basic sentence, by the argument it selects as topic
([schachter-otanes-1972] §2.9). -/
inductive Focus where
  /-- The topic is the actor, the normal case with intransitive verbs. -/
  | actor
  /-- The topic is the object. -/
  | object
  /-- The topic is the recipient or another goal of direction. -/
  | directional
  deriving DecidableEq, Fintype, Repr

/-- The series of each argument role, by the focus of a transitive verb. The topic takes *ang*; of
the complements the actor and the object take *ng* and the directional complement *sa*
([schachter-otanes-1972] §2.11). 'Give' has the actor as topic in *Nagbigay ng pera sa pulubi ang
tatay* 'Father gave the beggar some money' (p. 76), the object in *Ibinigay ng titser sa istudyante
ang premyo* 'The teacher gave the student the prize' and the recipient in *Binigyan ng titser ng
premyo ang istudyante* 'The teacher gave the student a prize' (p. 70). The topic of an intransitive
verb is its subject (p. 70). A verb with an object and no recipient has no directional focus. -/
def marking : Focus → ArgumentRole → Option Case
  | _, .S | .actor, .A | .object, .P | .object, .T | .directional, .R => some .ang
  | .directional, .P => none
  | _, .R => some .sa
  | _, _ => some .ng

/-- *Ang* is a nominative marker with actor-focus verbs, an absolutive marker with object-focus
verbs, and a dative marker with directional-focus verbs. -/
theorem isMarker_ang_iff (f : Focus) (c : _root_.Case) :
    c.IsMarker (marking f) (some .ang) ↔
      c = match f with | .actor => .nom | .object => .abs | .directional => .dat := by
  revert f c
  decide

/-- *Ng* is an accusative marker with actor-focus verbs and an ergative marker with the others. -/
theorem isMarker_ng_iff (f : Focus) (c : _root_.Case) :
    c.IsMarker (marking f) (some .ng) ↔ c = if f = .actor then .acc else .erg := by
  revert f c
  decide

/-- *Sa* is a dative marker, except with directional-focus verbs, whose recipient takes *ang*. -/
theorem isMarker_sa_iff (f : Focus) (c : _root_.Case) :
    c.IsMarker (marking f) (some .sa) ↔ c = .dat ∧ f ≠ .directional := by
  revert f c
  decide

/-! ### The plural -/

/-- The plural proclitic *mga* of common nouns. -/
def plural : String := "mga"

end Tagalog
