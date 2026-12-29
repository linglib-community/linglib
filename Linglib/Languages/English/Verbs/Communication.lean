module

public import Linglib.Languages.English.Verbs.Basic
public import Linglib.Syntax.Category.Verb.Deranking

/-!
# English communication verbs

The English verbs of communication here are *say*, *tell*, and *claim*, and Levin's
manner-of-speaking class, *whisper*, *shout*, *mumble*, and the rest, with *speak* and *talk*.

## References

* [bruening-2021]
-/

@[expose] public section

namespace English.Verbs

open ArgumentStructure Aspect Data.VerbClasses

/-! ### Communication -/

/-- *say* is a communication verb and is not factive. -/
def say : Verb where
  morphs := [.root "say"]
  levin := some Levin1993.Index.say
  past := "said"
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *tell* is a communication verb with a recipient, also ditransitive (*tell me a story*). The
direct object may be implicit in the double object frame only, a definite (*Tell me*, but not *told
to me*). The PP may be implicit, an indefinite ([bruening-2021]). -/
def tell : Verb where
  morphs := [.root "tell"]
  levin := some Levin1993.Index.tell
  past := "told"
  speechActVerb := true
  valency := .of
    [(ArgumentFrame.finiteClause, [0, 1]),
     (ArgumentFrame.np_np, [0, 2, 1]),
     (ArgumentFrame.np_np.leaveImplicit 1 {.def}, [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.to_) (some (.argument .R)), [0, 1, 2]),
     ((ArgumentFrame.np_pp (some Adpositions.to_)
         (some (.argument .R))).leaveImplicit 1 {.indef},
       [0, 1, 2])]

/-- *claim* is a communication verb whose complement the speaker does not endorse. It takes a finite
clause or an infinitive its subject controls (*claimed to be rich*). -/
def claim : Verb where
  morphs := [.root "claim"]
  levin := some Levin1993.Index.claim
  speechActVerb := true
  valency := .ofFrames [.finiteClause, toInfinitive] (controllers := [none, some 0])

/-! ### Manner of Speaking (Levin 37.3)

Manner-of-speaking verbs specify how something is said. -/

/-- *whisper* is one of Levin's verbs of manner of speaking (§37.3). -/
def whisper : Verb where
  morphs := [.root "whisper"]
  levin := some Levin1993.Index.whisper
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *murmur* is one of Levin's verbs of manner of speaking (§37.3). -/
def murmur : Verb where
  morphs := [.root "murmur"]
  levin := some Levin1993.Index.murmur
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *shout* is one of Levin's verbs of manner of speaking (§37.3). -/
def shout : Verb where
  morphs := [.root "shout"]
  levin := some Levin1993.Index.shout
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *cry* is one of Levin's verbs of manner of speaking (§37.3). -/
def cry : Verb where
  morphs := [.root "cry"]
  levin := some Levin1993.Index.cry
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *scream* is one of Levin's verbs of manner of speaking (§37.3). -/
def scream : Verb where
  morphs := [.root "scream"]
  levin := some Levin1993.Index.scream
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *mumble* is one of Levin's verbs of manner of speaking (§37.3). -/
def mumble : Verb where
  morphs := [.root "mumble"]
  levin := some Levin1993.Index.mumble
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *mutter* is one of Levin's verbs of manner of speaking (§37.3). -/
def mutter : Verb where
  morphs := [.root "mutter"]
  levin := some Levin1993.Index.mutter
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *shriek* is one of Levin's verbs of manner of speaking (§37.3). -/
def shriek : Verb where
  morphs := [.root "shriek"]
  levin := some Levin1993.Index.shriek
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *yell* is one of Levin's verbs of manner of speaking (§37.3). -/
def yell : Verb where
  morphs := [.root "yell"]
  levin := some Levin1993.Index.yell
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *groan* is one of Levin's verbs of manner of speaking (§37.3). -/
def groan : Verb where
  morphs := [.root "groan"]
  levin := some Levin1993.Index.groan
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *grumble* is one of Levin's verbs of manner of speaking (§37.3). -/
def grumble : Verb where
  morphs := [.root "grumble"]
  levin := some Levin1993.Index.grumble
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *hiss* is one of Levin's verbs of manner of speaking (§37.3). -/
def hiss : Verb where
  morphs := [.root "hiss"]
  levin := some Levin1993.Index.hiss
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *sigh* is one of Levin's nonverbal expression verbs (§40.2). -/
def sigh : Verb where
  morphs := [.root "sigh"]
  levin := some Levin1993.Index.sigh
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *whimper* is one of Levin's verbs of manner of speaking (§37.3). -/
def whimper : Verb where
  morphs := [.root "whimper"]
  levin := some Levin1993.Index.whimper
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *snap* is one of Levin's verbs of manner of speaking (§37.3). -/
def snap : Verb where
  morphs := [.root "snap"]
  levin := some Levin1993.Index.snap
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.finiteClause

/-- *speak* is one of Levin's talk verbs (§37.5). -/
def speak : Verb where
  morphs := [.root "speak"]
  levin := some Levin1993.Index.speak
  past := "spoke"
  pastPart := "spoken"
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.intransitive

/-- *talk* is one of Levin's talk verbs (§37.5). -/
def talk : Verb where
  morphs := [.root "talk"]
  levin := some Levin1993.Index.talk
  speechActVerb := true
  valency := .ofFrame ArgumentFrame.intransitive

/-- The entry of *say* has the value the map of [cristofaro-2013] gives English. -/
theorem lookup_wals_say :
    Data.WALS.F128A.allData.lookup "eng" = say.toVerb.utteranceComplement := by
  decide +kernel

end English.Verbs
