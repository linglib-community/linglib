/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Aspect.Marker

/-!
# Indonesian aspect markers

The Indonesian verb does not change to indicate tense or aspect. Time is left to context, to a
time adjunct, or to one of the temporal markers of Sneddon's grammar, words within the predicate
indicating that the action has occurred, is occurring or is yet to occur in relation to a point
of reference, the moment of utterance or another event: *Ketika saya sampai di rumahnya Tom sudah
bangun* 'When I arrived at his house Tom had already got up'. The markers of an action in progress are
entered as imperfective. The others are entered with no viewpoint: *sudah* is described as a
perfect and, for its use as 'already' with states, as an iamitive [dahl-walchli-2016], and
*akan*, a future that from a past point of reference is 'was going to', is usually grouped with
the modals in studies of Indonesian grammar, apart from the aspect markers.

Sneddon classes *sempat* 'have the opportunity' with the modals and *belum* 'not yet', which
combines the negator with *sudah*, with the negatives, so neither is entered; the preverbal *lagi* 'in the process of' is a different word
from *lagi* 'again', which follows the predicate.

## References

* [dahl-walchli-2016]
* [sneddon-1996]
-/

@[expose] public section

namespace Indonesian.Aspect

/-- *Sudah* indicates that an action has occurred or that a state has been achieved, *Ali sudah
bangun* 'Ali has woken up' (§2.143). With a state verb it usually refers both to the action that
begins the state and to its continuation, *Dia sudah tidur* 'He has gone to bed, he is asleep',
and with a non-verbal predicate it is translated 'already', *Dia sudah tinggi* 'He is already
tall'. -/
def sudah : Aspect.Marker := { morphs := [.free "sudah"] }

/-- *Telah* has the meaning of *sudah* and is almost entirely confined to writing and very formal
speech, *Dia telah pergi* 'He has gone' (§2.144). -/
def telah : Aspect.Marker := { morphs := [.free "telah"] }

/-- *Sedang* indicates that an action is in progress, *Mereka sedang makan* 'They are eating'
(§2.145). -/
def sedang : Aspect.Marker :=
  { morphs := [.free "sedang"], viewpoint := some .imperfective }

/-- *Lagi* can replace *sedang*, though it is less frequent and not used by all speakers, *Mereka
lagi makan* 'They are eating' (§2.146). -/
def lagi : Aspect.Marker :=
  { morphs := [.free "lagi"], viewpoint := some .imperfective }

/-- *Tengah* can replace *sedang*, though it is less frequent and not used by all speakers,
*Apartment Citraland kini tengah dibangun* 'The Citraland apartments are in the process of being
built' (§2.146). -/
def tengah : Aspect.Marker :=
  { morphs := [.free "tengah"], viewpoint := some .imperfective }

/-- *Masih* indicates that an action is still occurring, *Dia masih makan* 'She is still eating',
and occurs with non-verbal predicates, *Dia masih muda* 'She is still young' (§2.147). -/
def masih : Aspect.Marker := { morphs := [.free "masih"] }

/-- *Akan* indicates a future event or state, *Tugasnya akan berat* 'His task will be heavy'
(§2.148); from a past point of reference it is 'would, was going to', *Dia berjanji akan datang*
'He promised he would come' (§2.152). -/
def akan : Aspect.Marker := { morphs := [.free "akan"] }

/-- *Bakal* indicates an event a considerable time in the future and occurs with verbal
predicates only, *Dia bakal menjadi presiden* 'He will become president' (§2.149). -/
def bakal : Aspect.Marker := { morphs := [.free "bakal"] }

/-- *Baru* indicates that an action or state has just occurred, *Dia baru tiba* 'He has just
arrived' (§2.150). -/
def baru : Aspect.Marker := { morphs := [.free "baru"] }

/-- *Pernah* indicates that an action occurred in the far past, never a recent one, and
corresponds to 'ever' or 'once', *Dia pernah belajar di Paris* 'She once studied in Paris'
(§2.151). -/
def pernah : Aspect.Marker := { morphs := [.free "pernah"] }

/-- The temporal markers, in Sneddon's order of presentation. -/
def markers : List Aspect.Marker :=
  [sudah, telah, sedang, lagi, tengah, masih, akan, bakal, baru, pernah]

end Indonesian.Aspect
