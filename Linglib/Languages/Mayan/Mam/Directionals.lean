module

public import Linglib.Syntax.Category.Verb.Basic

/-!
# Mam directionals

Mam has twelve basic directionals, verbs derived from intransitive verbs of motion that stand
in the verbal complex between Set B and Set A, as in *ma ∅ kub' n-tz'ib'-'n=i kab' n-yol=i*
'I wrote (down) a few words'. A directional combines with a transitive or an intransitive verb,
the two describing a single event. With most transitive verbs a directional is obligatory, and
many intransitive verbs take one optionally. The directionals of spatial orientation, *jaw* 'up',
*kub'* 'down', *el* 'out' and *ok* 'in', also name the cardinal points. Each of them combines with
*xi'* 'go', *tzaj* 'come', *ul* 'arrive here' or *pon* 'arrive there' into a compound
directional, one word with the spatial directional first and both reduced, as *jawx* 'go up' and
*ku'tz* 'come down'.

## Main definitions

* `Mam.Directionals.basic`: the twelve basic directionals.
* `Mam.Directionals.spatial`, `Mam.Directionals.deictic`: the first and the second members of a
  compound directional.

## Implementation notes

A directional is a `Verb` with an intransitive frame, since a directional is also used as a main
verb of motion, and no entailment profile is recorded for its argument. The direction of a
directional's path is recorded where it is one of the three paths, to a place for *come*,
*arrive* and *in*, from a place for *out*, and past a place for *pass*; it is not recorded for
the directionals of going, of vertical orientation, of remaining, of returning and of completion.
Compound directionals are not recorded as entries. The forms and glosses are those of the San
Juan Atitán variety.

## References

* [scott-2023]
-/

@[expose] public section

namespace Mam.Directionals

/-- *xi'* 'go, away from the speaker'. -/
def xi' : Verb where
  morphs := [.root "xi'"]
  valency := .ofFrame ArgumentFrame.intransitive [none]

/-- *tzaj* 'come, towards the speaker'. -/
def tzaj : Verb where
  morphs := [.root "tzaj"]
  valency := .ofFrame ArgumentFrame.intransitive [none]
  direction := some .goal

/-- *ul* 'arrive here', derived from the intransitive verb *uul* 'arrive here'. -/
def ul : Verb where
  morphs := [.root "ul"]
  valency := .ofFrame ArgumentFrame.intransitive [none]
  direction := some .goal

/-- *pon* 'arrive there'. -/
def pon : Verb where
  morphs := [.root "pon"]
  valency := .ofFrame ArgumentFrame.intransitive [none]
  direction := some .goal

/-- *jaw* 'up; to the north'. -/
def jaw : Verb where
  morphs := [.root "jaw"]
  valency := .ofFrame ArgumentFrame.intransitive [none]

/-- *kub'* 'down; to the south'. -/
def kub' : Verb where
  morphs := [.root "kub'"]
  valency := .ofFrame ArgumentFrame.intransitive [none]

/-- *el* 'out; to the west'. -/
def el : Verb where
  morphs := [.root "el"]
  valency := .ofFrame ArgumentFrame.intransitive [none]
  direction := some .source

/-- *ok* 'in; to the east'. -/
def ok : Verb where
  morphs := [.root "ok"]
  valency := .ofFrame ArgumentFrame.intransitive [none]
  direction := some .goal

/-- *kyaj* 'remain'. -/
def kyaj : Verb where
  morphs := [.root "kyaj"]
  valency := .ofFrame ArgumentFrame.intransitive [none]

/-- *aj* 'return'. -/
def aj : Verb where
  morphs := [.root "aj"]
  valency := .ofFrame ArgumentFrame.intransitive [none]

/-- *iky'* 'pass'. -/
def iky' : Verb where
  morphs := [.root "iky'"]
  valency := .ofFrame ArgumentFrame.intransitive [none]
  direction := some .route

/-- *b'aj* 'complete', which names the completion of the event and no direction of motion. -/
def b'aj : Verb where
  morphs := [.root "b'aj"]
  valency := .ofFrame ArgumentFrame.intransitive [none]

/-- The twelve basic directionals ([scott-2023] Table 2.25). -/
def basic : List Verb := [xi', tzaj, ul, pon, jaw, kub', el, ok, kyaj, aj, iky', b'aj]

/-- The directionals of spatial orientation, the first member of a compound directional
([scott-2023] Table 2.26). -/
def spatial : List Verb := [jaw, kub', el, ok]

/-- The directionals of going, coming and arriving, the second member of a compound directional
([scott-2023] Table 2.26). -/
def deictic : List Verb := [xi', tzaj, ul, pon]

theorem basic_nodup : basic.Nodup := by decide

theorem spatial_subset_basic : spatial ⊆ basic := by decide

theorem deictic_subset_basic : deictic ⊆ basic := by decide

end Mam.Directionals
