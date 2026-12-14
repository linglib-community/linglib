module

public import Linglib.Syntax.Voice.Classification

/-!
# Mam voice

Mam derives an antipassive and several passives from a transitive stem, and has no verbal
applicative and no productive causative. In the antipassive, with the suffix *-(a)n*, Set B
cross-references the agent and the patient is an oblique introduced by the relational noun *e*
or is left out, as in *n=chin b'yo-n=i t-i=y ew* 'I was hitting you yesterday'. In a passive,
Set B cross-references the patient, and the agent may be an oblique introduced by the relational
noun *t-u'n*. England calls the null passive and the passive in *-Vt* the general syntactic
passives. The passives in *-j* and *-njtz* imply that the agent has lost or lacks control of the
action, and their oblique is a causer. The passives in *-njtz* and *-b'aj* take an oblique of the
third person only and are reported for the Ixtahuacán variety, and the passive in *-b'aj* requires
a directional.

## Main definitions

* `Mam.transitive`, `antipassive`, `nullPassive`, `vtPassive`, `jPassive`, `njtzPassive`,
  `bajPassive`: the stems of a transitive root as voices.
* `Mam.passives`: the passives.

## Main results

* `Mam.alternationTypes`: the antipassive is an antipassivization and every passive a
  passivization.

## Implementation notes

The antipassive leaves its patient an oblique by default and the passives leave their agent
implicit by default; the oblique patient and the oblique agent are each optional. *V* in *-Vt* is
a vowel, *-et* in San Juan Atitán *kl-et* 'be saved' and *-eet* in Todos Santos *pj-eet* 'be
hit'. The passives differ in the role and the person of their oblique and in whether they require
a directional, none of which participant structure records, so as voices they differ only in
their markers.

## References

* [scott-2023]
* [england-1983]
* [england-2017]
* [elkins-royer-scott-2026]
-/

@[expose] public section

namespace Mam

/-- The transitive stem: the active. -/
def transitive : Voice := Voice.active

/-- *-(a)n*: the antipassive, the patient an oblique or left out ([scott-2023] §2.5.4.1). -/
def antipassive : Voice := Voice.antipassive.marked [.suff "an"]

/-- The null passive, a general syntactic passive ([scott-2023] §2.5.4.2). -/
def nullPassive : Voice := Voice.passive

/-- *-Vt*: the passive in *-Vt*, a general syntactic passive ([scott-2023] §2.5.4.2). -/
def vtPassive : Voice := Voice.passive.marked [.suff "Vt"]

/-- *-j*: the passive implying that the agent has lost control of the action, its oblique a
causer ([scott-2023] §2.5.4.2, [elkins-royer-scott-2026] §5.4.2). -/
def jPassive : Voice := Voice.passive.marked [.suff "j"]

/-- *-njtz*: a passive of the Ixtahuacán variety implying, as *-j* does, that the agent lacks
control of the action, its oblique a causer of the third person ([elkins-royer-scott-2026]
§5.4.2). -/
def njtzPassive : Voice := Voice.passive.marked [.suff "njtz"]

/-- *-b'aj*: a passive of the Ixtahuacán variety that requires a directional and includes motion
in its meaning, its oblique an agent of the third person ([elkins-royer-scott-2026] §5.4.2). -/
def bajPassive : Voice := Voice.passive.marked [.suff "b'aj"]

/-- The passives. -/
def passives : List Voice := [nullPassive, vtPassive, jPassive, njtzPassive, bajPassive]

/-- The antipassive is an antipassivization and every passive a passivization. -/
theorem alternationTypes :
    antipassive.IsAntipassivization ∧ ∀ v ∈ passives, v.IsPassivization := by
  decide

end Mam
