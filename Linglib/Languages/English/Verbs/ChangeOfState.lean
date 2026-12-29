module

public import Linglib.Languages.English.Verbs.Basic
public import Linglib.Languages.English.Adjectives

/-!
# English change-of-state verbs

The English change-of-state verbs here are the physical disturbance verbs of Tham's study, the
further change-of-state verbs of Martin, Rose, and Nichols's, Levin's class of *freeze*, *heat*,
*bend*, *boil*, *rust*, and *increase*, and the degree achievement pairs of Kennedy's, *straighten*,
*flatten*, *open*, *lengthen*, *widen*, *cool*, and *warm*, each with the frames of its causative
and anticausative uses.

## References

* [kennedy-2007]
* [rappaport-hovav-2014]
* [tham-2025]
-/

@[expose] public section

namespace English.Verbs

open ArgumentStructure Aspect Data.VerbClasses

/-! ### Physical disturbance change-of-state verbs ([tham-2025]) -/

/-- *crack* is one of Levin's break verbs (§45.1) and a verb of physical disturbance. [tham-2025]
gives it a closed scale, against the two-point classification of [rappaport-hovav-2014]. It accepts
*completely*, *partially*, and *badly*, and has both telic (*cracked in a minute*) and atelic
(*cracked for two days*) readings. It is not a standard degree achievement, since its variable
telicity does not reduce to the boundedness of its scale. -/
def crack : Verb where
  morphs := [.root "crack"]
  levin := some Levin1993.Index.crack
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2])]
  gradability := some { dimension := .cracking }

/-- *dent* is one of Levin's carve verbs (§21.2) and a verb of physical disturbance. [tham-2025]
gives it a closed scale, compatible with *more dented*, *completely dented*, and *badly dented*. -/
def dent : Verb where
  morphs := [.root "dent"]
  levin := some Levin1993.Index.dent
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]
  gradability := some { dimension := .denting }

/-- *scratch* is one of Levin's cut verbs (§21.1) and a verb of physical disturbance. [tham-2025]
gives it a closed scale, compatible with *more scratched*, *completely scratched*, and *badly
scratched*. Levin also lists it among the wipe verbs (§10.4.1) and the swat verbs (§18.2) on its
manner readings. -/
def scratch : Verb where
  morphs := [.root "scratch"]
  levin := some Levin1993.Index.scratch
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.on)
         (some (.spatial (some .surface) .place)), [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]
  gradability := some { dimension := .scratching }

/-- *shatter* is one of Levin's break verbs (§45.1), but not a verb of physical disturbance. It is
punctual and not gradable, as *shatter in two minutes* (after two minutes, not for their duration),
#*shatter for two minutes* and ??*more shattered* show ([tham-2025] (12)). -/
def shatter : Verb where
  morphs := [.root "shatter"]
  levin := some Levin1993.Index.shatter
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]

/-- *burn* denotes destruction or transformation by fire or heat. It is one of Levin's verbs of
change of state (§45.4). -/
def burn : Verb where
  morphs := [.root "burn"]
  levin := some Levin1993.Index.burn
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2])]

/-- *destroy* is one of Levin's destroy verbs (§44). -/
def destroy : Verb where
  morphs := [.root "destroy"]
  levin := some Levin1993.Index.destroy
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]

/-- *melt* denotes a change of consistency by heat. It is one of Levin's verbs of change of state
(§45.4), a transitive verb that takes a double-object benefactive (*melt me some ice cream*) and an
indefinite implicit object (*the ice cream melted*, *we're melting*). -/
def melt : Verb where
  morphs := [.root "melt"]
  levin := some Levin1993.Index.melt
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.objectDrop {.indef}, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np_np, [0, 3, 1])]

/-! ### Further change-of-state verbs

The causative verbs Martin, Rose, and Nichols survey or test that have no entry elsewhere in
this file. -/

/-- *activate* denotes setting a device or process in operation. Levin does not list it. -/
def activate : Verb where
  morphs := [.root "activate"]
  levin := none
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]


/-- *affect* is one of Levin's amuse verbs (§31.1). -/
def affect : Verb where
  morphs := [.root "affect"]
  levin := some Levin1993.Index.affect
  valency := .ofFrame ArgumentFrame.np

/-- *change* denotes transformation. It is one of Levin's turn verbs (§26.6). -/
def change : Verb where
  morphs := [.root "change"]
  levin := some Levin1993.Index.change
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.into) (some .translative), [0, 1, 2]),
     (⟨some .nominal, [.nominal, .adposition (some Adpositions.from_),
     .adposition (some Adpositions.into) (some .translative)]⟩, [0, 1, 3, 2])]

/-- *damage* denotes partial destruction. Levin does not list it. -/
def damage : Verb where
  morphs := [.root "damage"]
  levin := none
  valency := .ofFrame ArgumentFrame.np


/-- *eliminate* denotes removal. It is one of Levin's murder verbs (§42.1). -/
def eliminate : Verb where
  morphs := [.root "eliminate"]
  levin := some Levin1993.Index.eliminate
  valency := .ofFrame ArgumentFrame.np

/-- *hurt* is one of Levin's hurt verbs (§40.8.3). -/
def hurt : Verb where
  morphs := [.root "hurt"]
  levin := some Levin1993.Index.hurt
  past := "hurt"
  valency := .ofFrame ArgumentFrame.np

/-- *restore* is one of Levin's contribute verbs (§13.2). -/
def restore : Verb where
  morphs := [.root "restore"]
  levin := some Levin1993.Index.restore
  valency := .ofFrame ArgumentFrame.np

/-- *trigger* denotes setting a process off. Levin does not list it. -/
def trigger : Verb where
  morphs := [.root "trigger"]
  levin := none
  valency := .ofFrame ArgumentFrame.np

/-- *bury* denotes covering with earth. Levin's concealment class (§16) does not list it. -/
def bury : Verb where
  morphs := [.root "bury"]
  levin := none
  valency := .ofFrame ArgumentFrame.np


/-- *flood* denotes covering with water, in the alternating sense of Levin's verbs of change of
state (§45.4). Levin also lists it among the fill verbs (§9.8), which do not alternate. -/
def flood : Verb where
  morphs := [.root "flood"]
  levin := some Levin1993.Index.flood
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]

/-- *crash* denotes breaking by violent impact. It is one of Levin's break verbs (§45.1), and is
listed in other classes too. -/
def crash : Verb where
  morphs := [.root "crash"]
  levin := some Levin1993.Index.crash
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]

/-- *ruin* is one of Levin's destroy verbs (§44). -/
def ruin : Verb where
  morphs := [.root "ruin"]
  levin := some Levin1993.Index.ruin
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]

/-- *drop* is one of Levin's calibratable change-of-state verbs (§45.6). -/
def drop : Verb where
  morphs := [.root "drop"]
  levin := some Levin1993.Index.drop
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]

/-- *lift* is one of Levin's verbs of putting with a specified direction (§9.4). -/
def lift : Verb where
  morphs := [.root "lift"]
  levin := some Levin1993.Index.lift
  valency := .ofFrame ArgumentFrame.np

/-- *lock* denotes securing with a lock. Levin lists it only among the tape verbs (§22.4). -/
def lock : Verb where
  morphs := [.root "lock"]
  levin := some Levin1993.Index.lock
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]


/-- *shut* is one of Levin's verbs of change of state (§45.4), zero-related to the adjective. -/
def shut : Verb where
  morphs := [.root "shut"]
  levin := some Levin1993.Index.shut
  past := "shut"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]

/-- *spread* is one of Levin's spray/load verbs (§9.7). -/
def spread : Verb where
  morphs := [.root "spread"]
  levin := some Levin1993.Index.spread
  past := "spread"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 2]),
     (ArgumentFrame.np_spatialPP, [0, 1, 2]),
     (ArgumentFrame.np_pp (some Adpositions.with_), [0, 2, 1])]

/-- *stretch* is one of Levin's verbs of change of state (§45.4). -/
def stretch : Verb where
  morphs := [.root "stretch"]
  levin := some Levin1993.Index.stretch
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2])]

/-- *switch* is a verb of change of state that Levin's lists of such verbs do not include. -/
def switch : Verb where
  morphs := [.root "switch"]
  levin := none
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]


/-- *close* is one of Levin's verbs of change of state (§45.4), zero-related to the adjective, and
one of the crane verbs (§40.3.2; *close one's eyes*). -/
def close : Verb where
  morphs := [.root "close"]
  levin := some Levin1993.Index.close
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]

/-- *dry* is one of Levin's verbs of change of state (§45.4), zero-related to the adjective. -/
def dry : Verb where
  morphs := [.root "dry"]
  levin := some Levin1993.Index.dry
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]
  gradability := Adjectives.dry.gradability

/-- *enhance* denotes improvement in quality. Levin does not list it. -/
def enhance : Verb where
  morphs := [.root "enhance"]
  levin := none
  valency := .ofFrame ArgumentFrame.np

/-- *extend* is one of Levin's exist verbs (§47.1), contribute verbs (§13.2) and verbs of future
having (§13.3). -/
def extend : Verb where
  morphs := [.root "extend"]
  levin := some Levin1993.Index.extend
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]

/-- *lower* is one of Levin's verbs of putting with a specified direction (§9.4). -/
def lower : Verb where
  morphs := [.root "lower"]
  levin := some Levin1993.Index.lower
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]
  gradability := Adjectives.low.gradability

/-- *slow* is one of Levin's verbs of change of state (§45.4), zero-related to the adjective. -/
def slow : Verb where
  morphs := [.root "slow"]
  levin := some Levin1993.Index.slow
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]
  gradability := Adjectives.slow.gradability

/-- *turn* is one of Levin's turn verbs (§26.6), as in *turn the prince into a frog*. -/
def turn : Verb where
  morphs := [.root "turn"]
  levin := some Levin1993.Index.turn
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.into) (some .translative), [0, 1, 2])]

/-- *wake up* is the particle verb of awakening. Levin lists *waken* but not *wake*. -/
def wakeUp : Verb where
  morphs := [.root "wake", .free "up"]
  levin := none
  past := "woke"
  pastPart := "woken"
  valency := .of [(ArgumentFrame.np, [0, 1]), (ArgumentFrame.intransitive, [1])]

/-! ### Change of State (§ 45) -/

/-- *freeze* is one of Levin's verbs of change of state (§45.4). It takes part in the
causative/inchoative alternation. -/
def freeze : Verb where
  morphs := [.root "freeze"]
  levin := some Levin1993.Index.freeze
  past := "froze"
  pastPart := "frozen"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2])]

/-- *heat* is one of Levin's verbs of change of state (§45.4). It takes part in the
causative/inchoative alternation. -/
def heat : Verb where
  morphs := [.root "heat"]
  levin := some Levin1993.Index.heat
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]

/-- *bend* is one of Levin's bend verbs (§45.2) and takes part in the causative/inchoative
alternation. It is a degree achievement on the scale of *bent*, the negative pole of straightness.
That scale has a least degree but no greatest, *slightly bent* against *??perfectly bent*
([kennedy-2007] (63) and p. 37), so the verb is atelic by default. -/
def bend : Verb where
  morphs := [.root "bend"]
  levin := some Levin1993.Index.bend
  past := "bent"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2])]
  gradability := some { dimension := .straightness, polarity := .negative }

/-- *boil* is one of Levin's cooking verbs (§45.3) and takes part in the causative/inchoative
alternation. It is a degree achievement on a closed scale, whose greatest degree is the boiling
point. -/
def boil : Verb where
  morphs := [.root "boil"]
  levin := some Levin1993.Index.boil
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]
  gradability := some { dimension := .boiling }

/-- *rust* is one of Levin's verbs of entity-specific change of state (§45.5) and is only
inchoative. It is a degree achievement on an open scale, which has no greatest degree of rust. -/
def rust : Verb where
  morphs := [.root "rust"]
  levin := some Levin1993.Index.rust
  valency := .ofFrame ArgumentFrame.intransitive
  gradability := some { dimension := .corrosion }

/-- *increase* is a degree achievement on an open scale, with no maximum quantity. Levin lists it
with the other alternating verbs of change of state (45.4), whose transitive takes an agent or an
instrument subject, and with the verbs of calibratable change of state (45.6), which have no
transitive ([levin-1993] pp. 245, 247); its frames are those of the first. -/
def increase : Verb where
  morphs := [.root "increase"]
  levin := some Levin1993.Index.increase
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]
  gradability := some { dimension := .quantity }

/-! ### Degree achievement verb pairs ([kennedy-2007]) -/

/-- *straighten* is a degree achievement on the closed scale of *straight*, and so an accomplishment
(*straightened the wire in 10 seconds*). -/
def straighten : Verb where
  morphs := [.root "straighten"]
  levin := some Levin1993.Index.straighten
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]
  gradability := Adjectives.straight.gradability

/-- *flatten* is a degree achievement on the closed scale of *flat*, and so an accomplishment
(*flattened the dough in 2 minutes*). -/
def flatten : Verb where
  morphs := [.root "flatten"]
  levin := some Levin1993.Index.flatten
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]
  gradability := Adjectives.flat.gradability

/-- *open* is a degree achievement on the closed scale of the adjective *open*, and so an
accomplishment (*opened the door in 3 seconds*). -/
def open_ : Verb where
  morphs := [.root "open"]
  levin := some Levin1993.Index.«open»
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2])]
  gradability := Adjectives.open_.gradability

/-- *lengthen* is a degree achievement on the open scale of *long*, and so an activity (*lengthened
the rope for hours*). -/
def lengthen : Verb where
  morphs := [.root "lengthen"]
  levin := some Levin1993.Index.lengthen
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]
  gradability := Adjectives.long.gradability

/-- *widen* is a degree achievement on the open scale of *wide*, and so an activity (*widened the
road for months*). -/
def widen : Verb where
  morphs := [.root "widen"]
  levin := some Levin1993.Index.widen
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]
  gradability := Adjectives.wide.gradability

/-- *cool* is a degree achievement on the open scale of the adjective *cool*, and so an activity
(*cooled for an hour*). -/
def cool : Verb where
  morphs := [.root "cool"]
  levin := some Levin1993.Index.cool
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]
  gradability := Adjectives.cool.gradability

/-- *warm* is a degree achievement on the open scale of the adjective *warm*, and so an activity
(*warmed for an hour*). -/
def warm : Verb where
  morphs := [.root "warm"]
  levin := some Levin1993.Index.warm
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 2]),
     (ArgumentFrame.np, [2, 1])]
  gradability := Adjectives.warm.gradability

end English.Verbs
