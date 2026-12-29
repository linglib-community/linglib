module

public import Linglib.Languages.English.Verbs.Attitude

/-!
# English psychological verbs

The verbs here are the English psychological and agent–patient verbs of Solstad and Bott's study.
They are the agent-experiencer verbs *enjoy*, *like*, *love*, *hate*, and their kin, the
stimulus-experiencer verbs *frighten*, *amuse*, *fascinate*, and the rest, and the agent-patient
verbs of contact and motion, *chase*, *hit*, *push*, *pull*, and their kin.

## References

* [belletti-rizzi-1988]
* [levin-1993]
* [levin-2026]
* [solstad-bott-2024]
-/

@[expose] public section

namespace English.Verbs

open ArgumentStructure Aspect Data.VerbClasses

/-! ### Agent-experiencer verbs ([solstad-bott-2024]) -/

/-! [levin-1993] class 31.2 (admire). Subject = experiencer, object = stimulus.
    NP1 (subject) IC bias. -/

/-- *enjoy* is an agent-experiencer verb, whose subject is the experiencer. -/
def enjoy : Verb where
  morphs := [.root "enjoy"]
  levin := some Levin1993.Index.enjoy
  valency := .ofFrame ArgumentFrame.np

/-- *like* is an agent-experiencer verb, whose subject is the experiencer. -/
def like : Verb where
  morphs := [.root "like"]
  levin := some Levin1993.Index.like
  valency := .ofFrame ArgumentFrame.np

/-- *love* is an agent-experiencer verb, whose subject is the experiencer. -/
def love : Verb where
  morphs := [.root "love"]
  levin := some Levin1993.Index.love
  valency := .ofFrame ArgumentFrame.np

/-- *hate* is an agent-experiencer verb, whose subject is the experiencer. -/
def hate : Verb where
  morphs := [.root "hate"]
  levin := some Levin1993.Index.hate
  valency := .ofFrame ArgumentFrame.np

/-- *admire* is an agent-experiencer verb, whose subject is the experiencer. -/
def admire : Verb where
  morphs := [.root "admire"]
  levin := some Levin1993.Index.admire
  valency := .ofFrame ArgumentFrame.np

/-- *envy* is an agent-experiencer verb, whose subject is the experiencer. It is ditransitive in the
double object frame only (*He envies me the car*), where an implicit goal is definite and an
implicit second object indefinite. -/
def envy : Verb where
  morphs := [.root "envy"]
  levin := some Levin1993.Index.envy
  valency := .ofFrames
    [ArgumentFrame.np,
     ArgumentFrame.np_np,
     ArgumentFrame.np_np.leaveImplicit 1 {.indef},
     ArgumentFrame.np_np.leaveImplicit 0 {.def}]

/-- *respect* is an agent-experiencer verb, whose subject is the experiencer. -/
def respect : Verb where
  morphs := [.root "respect"]
  levin := some Levin1993.Index.respect
  valency := .ofFrame ArgumentFrame.np

/-- *value* is an agent-experiencer verb, whose subject is the experiencer. -/
def value : Verb where
  morphs := [.root "value"]
  levin := some Levin1993.Index.value
  valency := .ofFrame ArgumentFrame.np

/-- *fear* with a noun phrase is a psychological verb of Class I, that of Italian *temere*
([belletti-rizzi-1988]), as in *John fears snakes*. Its subject is the experiencer and its object
the stimulus. -/
def fear_np : Verb where
  morphs := [.root "fear"]
  levin := some Levin1993.Index.fear
  valency := .ofFrame ArgumentFrame.np

/-- *dread* with a noun phrase is a psychological verb of Class I, as in *John dreads exams*. -/
def dread_np : Verb where
  morphs := [.root "dread"]
  levin := some Levin1993.Index.dread
  valency := .ofFrame ArgumentFrame.np

/-! ### Stimulus-experiencer verbs ([solstad-bott-2024]) -/

/-! [levin-1993] class 31.1 (amuse). Subject = stimulus, object = experiencer.
    NP2 (object) IC bias. -/

/-- *frighten* is a stimulus-experiencer verb, whose subject is the stimulus. -/
def frighten : Verb where
  morphs := [.root "frighten"]
  levin := some Levin1993.Index.frighten
  valency := .ofFrame ArgumentFrame.np

/-- *amuse* is a stimulus-experiencer verb, whose subject is the stimulus. -/
def amuse : Verb where
  morphs := [.root "amuse"]
  levin := some Levin1993.Index.amuse
  valency := .ofFrame ArgumentFrame.np

/-- *fascinate* is a stimulus-experiencer verb, whose subject is the stimulus. -/
def fascinate : Verb where
  morphs := [.root "fascinate"]
  levin := some Levin1993.Index.fascinate
  valency := .ofFrame ArgumentFrame.np

/-- *irritate* is a stimulus-experiencer verb, whose subject is the stimulus. -/
def irritate : Verb where
  morphs := [.root "irritate"]
  levin := some Levin1993.Index.irritate
  valency := .ofFrame ArgumentFrame.np

/-- *annoy* is a stimulus-experiencer verb, whose subject is the stimulus. -/
def annoy : Verb where
  morphs := [.root "annoy"]
  levin := some Levin1993.Index.annoy
  valency := .ofFrame ArgumentFrame.np

/-- *bore* is a stimulus-experiencer verb, whose subject is the stimulus. -/
def bore : Verb where
  morphs := [.root "bore"]
  levin := some Levin1993.Index.bore
  valency := .ofFrame ArgumentFrame.np

/-- *charm* is a stimulus-experiencer verb, whose subject is the stimulus. -/
def charm : Verb where
  morphs := [.root "charm"]
  levin := some Levin1993.Index.charm
  valency := .ofFrame ArgumentFrame.np

/-- *impress* is a stimulus-experiencer verb, whose subject is the stimulus. -/
def impress : Verb where
  morphs := [.root "impress"]
  levin := some Levin1993.Index.impress
  valency := .ofFrame ArgumentFrame.np

/-- *concern* is a stative psychological verb of Class II. -/
def concern : Verb where
  morphs := [.root "concern"]
  levin := some Levin1993.Index.concern
  valency := .ofFrame ArgumentFrame.np

/-- *interest* is a stative psychological verb of Class II. -/
def interest : Verb where
  morphs := [.root "interest"]
  levin := some Levin1993.Index.interest
  valency := .ofFrame ArgumentFrame.np

/-- *surprise* is an eventive psychological verb of Class II (Levin §31.1), as in *The news
surprised John*. -/
def surprise : Verb where
  morphs := [.root "surprise"]
  levin := some Levin1993.Index.surprise
  valency := .ofFrame ArgumentFrame.np

/-- *scare* is an eventive psychological verb of Class II (Levin §31.1), as in *The noise scared
John*. -/
def scare : Verb where
  morphs := [.root "scare"]
  levin := some Levin1993.Index.scare
  valency := .ofFrame ArgumentFrame.np

/-- *delight* is an eventive psychological verb of Class II (Levin §31.1), as in *The gift delighted
Mary*. -/
def delight : Verb where
  morphs := [.root "delight"]
  levin := some Levin1993.Index.delight
  valency := .ofFrame ArgumentFrame.np

/-- *embarrass* is an eventive psychological verb of Class II (Levin §31.1), as in *The remark
embarrassed John*. -/
def embarrass : Verb where
  morphs := [.root "embarrass"]
  levin := some Levin1993.Index.embarrass
  valency := .ofFrame ArgumentFrame.np

/-- *upset* is an eventive psychological verb of Class II (Levin §31.1), as in *The news upset
Mary*. -/
def upset_psych : Verb where
  morphs := [.root "upset"]
  levin := some Levin1993.Index.upset
  past := "upset"
  doubling := true
  valency := .ofFrame ArgumentFrame.np

/-- *disgust* is an eventive psychological verb of Class II (Levin §31.1), as in *The smell
disgusted John*. -/
def disgust : Verb where
  morphs := [.root "disgust"]
  levin := some Levin1993.Index.disgust
  valency := .ofFrame ArgumentFrame.np

/-- *shock* is an eventive psychological verb of Class II (Levin §31.1), as in *The revelation
shocked everyone*. -/
def shock : Verb where
  morphs := [.root "shock"]
  levin := some Levin1993.Index.shock
  valency := .ofFrame ArgumentFrame.np

/-- *confuse* is an eventive psychological verb of Class II (Levin §31.1), as in *The instructions
confused John*. -/
def confuse : Verb where
  morphs := [.root "confuse"]
  levin := some Levin1993.Index.confuse
  valency := .ofFrame ArgumentFrame.np

/-- *disappoint* is an eventive psychological verb of Class II (Levin §31.1), as in *The result
disappointed Mary*. -/
def disappoint : Verb where
  morphs := [.root "disappoint"]
  levin := some Levin1993.Index.disappoint
  valency := .ofFrame ArgumentFrame.np

/-- *worry* in its eventive sense is a psychological verb of Class II, as in *The noise worried
John*. -/
def worry_eventive : Verb where
  morphs := [.root "worry"]
  levin := some Levin1993.Index.worry
  valency := .ofFrame ArgumentFrame.np

/-- *worry* in its stative sense is a psychological verb of Class II, as in *The situation worries
John*. -/
def worry_stative : Verb where
  morphs := [.root "worry"]
  levin := some Levin1993.Index.worry
  valency := .ofFrame ArgumentFrame.np

/-- *please* is a stative psychological verb of Class II, as in *The idea pleases John*. It is
related to Italian *piacere*, of Class III. -/
def please_psych : Verb where
  morphs := [.root "please"]
  levin := some Levin1993.Index.please
  valency := .ofFrame ArgumentFrame.np

/-- *trouble* is a stative psychological verb of Class II, as in *The thought troubles John*. -/
def trouble : Verb where
  morphs := [.root "trouble"]
  levin := some Levin1993.Index.trouble
  valency := .ofFrame ArgumentFrame.np

/-- *puzzle* is a stative psychological verb of Class II, as in *The problem puzzles John*. -/
def puzzle : Verb where
  morphs := [.root "puzzle"]
  levin := some Levin1993.Index.puzzle
  valency := .ofFrame ArgumentFrame.np

/-! ### Agent-patient verbs ([solstad-bott-2024]) -/

/-! Agent-patient verbs with full agentive subjects. NP1 IC bias (default).
    "kick" already defined above. -/

/-- *chase* is an agent-patient verb (Levin §51.6). -/
def chase : Verb where
  morphs := [.root "chase"]
  levin := some Levin1993.Index.chase
  valency := .ofFrame ArgumentFrame.np

/-- *hit* is an agent-patient verb (Levin §18.1). -/
def hit : Verb where
  morphs := [.root "hit"]
  levin := some Levin1993.Index.hit
  past := "hit"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.on)
         (some (.spatial (some .surface) .place)), [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]

/-- *push* is an agent-patient verb (Levin §12). -/
def push : Verb where
  morphs := [.root "push"]
  levin := some Levin1993.Index.push
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.pp (some Adpositions.at_)]

/-- *pull* is an agent-patient verb (Levin §12). -/
def pull : Verb where
  morphs := [.root "pull"]
  levin := some Levin1993.Index.pull
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.pp (some Adpositions.at_)]

/-- *shove* is a verb of exerting force (Levin §12; [levin-2026] (31)). -/
def shove : Verb where
  morphs := [.root "shove"]
  levin := some Levin1993.Index.shove
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.pp (some Adpositions.at_)]

/-- *tug* is a verb of exerting force (Levin §12; [levin-2026] (31)). -/
def tug : Verb where
  morphs := [.root "tug"]
  levin := some Levin1993.Index.tug
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.pp (some Adpositions.at_)]

/-- *yank* is a verb of exerting force (Levin §12; [levin-2026] (31)). -/
def yank : Verb where
  morphs := [.root "yank"]
  levin := some Levin1993.Index.yank
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.pp (some Adpositions.at_)]

/-- *jerk* is a verb of exerting force (Levin §12; [levin-2026] (31)). -/
def jerk : Verb where
  morphs := [.root "jerk"]
  levin := some Levin1993.Index.jerk
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.pp (some Adpositions.at_)]

/-- *wrench* is a verb of exerting force for [levin-2026] (31), though not among the members of
Levin's §12. -/
def wrench : Verb where
  morphs := [.root "wrench"]
  levin := some Levin1993.Index.wrench
  valency := .ofFrame ArgumentFrame.np


/-- *fling* is one of Levin's throw verbs (§17.1), and a verb of exerting force for [levin-2026]
(31). Its past is irregular. -/
def fling : Verb where
  morphs := [.root "fling"]
  levin := some Levin1993.Index.fling
  past := "flung"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_np, [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.to_) (some (.argument .R)), [0, 1, 2])]

/-- *slam* is one of Levin's throw verbs (§17.1), and a hitting verb for [levin-2026] (32a). It
doubles its final consonant. -/
def slam : Verb where
  morphs := [.root "slam"]
  levin := some Levin1993.Index.slam
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.to_) (some (.argument .R)), [0, 1, 2]),
     (ArgumentFrame.np_np, [0, 2, 1])]

/-- *punch* is one of Levin's swat verbs (§18.2), and a hitting verb for [levin-2026] (32a). -/
def punch : Verb where
  morphs := [.root "punch"]
  levin := some Levin1993.Index.punch
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.on)
         (some (.spatial (some .surface) .place)), [0, 2, 1])]

/-- *smack* is a verb of surface contact by hitting (Levin §18.1; [levin-2026] (32a)). -/
def smack : Verb where
  morphs := [.root "smack"]
  levin := some Levin1993.Index.smack
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.on)
         (some (.spatial (some .surface) .place)), [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3]),
     (ArgumentFrame.np, [3, 1])]

/-- *thump* is a verb of surface contact by hitting (Levin §18.1; [levin-2026] (32a)). -/
def thump : Verb where
  morphs := [.root "thump"]
  levin := some Levin1993.Index.thump
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.on)
         (some (.spatial (some .surface) .place)), [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]

/-- *bang* is a verb of surface contact by hitting (Levin §18.1; [levin-2026] (32a)). -/
def bang : Verb where
  morphs := [.root "bang"]
  levin := some Levin1993.Index.bang
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.on)
         (some (.spatial (some .surface) .place)), [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]

/-- *thrash* is one of Levin's spank verbs (§18.3), and a hitting verb for [levin-2026] (32a). -/
def thrash : Verb where
  morphs := [.root "thrash"]
  levin := some Levin1993.Index.thrash
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.np_pp (some Adpositions.on)
      (some (.spatial (some .surface) .place))]

/-- *hammer* is one of Levin's hit verbs (§18.1). -/
def hammer : Verb where
  morphs := [.root "hammer"]
  levin := some Levin1993.Index.hammer
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.on)
         (some (.spatial (some .surface) .place)), [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]

/-- *scrape* is a verb of surface contact by wiping (Levin §10.4; [levin-2026] (32b)). It enters the
intransitive *push open* construction in its sense of surface contact, not of removing. -/
def scrape : Verb where
  morphs := [.root "scrape"]
  levin := some Levin1993.Index.scrape
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.objectDrop {.indef}, [0, 1]),
     (ArgumentFrame.np_spatialPP, [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]

/-- *wipe* is one of Levin's wipe verbs (§10.4), of the manner subclass. -/
def wipe : Verb where
  morphs := [.root "wipe"]
  levin := some Levin1993.Index.wipe
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.objectDrop {.indef}, [0, 1]),
     (ArgumentFrame.np_spatialPP, [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]

/-- *carry* is an agent-patient verb (Levin §11.4). -/
def carry : Verb where
  morphs := [.root "carry"]
  levin := some Levin1993.Index.carry
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.to_) (some (.argument .R)), [0, 1, 2]),
     (ArgumentFrame.np_np, [0, 2, 1])]

/-- *drag* is an agent-patient verb (Levin §§11.4, 12). -/
def drag : Verb where
  morphs := [.root "drag"]
  levin := some Levin1993.Index.drag
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.to_) (some (.argument .R)), [0, 1, 2]),
     (ArgumentFrame.np_np, [0, 2, 1])]

/-- *call* is an agent-patient verb of communication. -/
def call : Verb where
  morphs := [.root "call"]
  levin := some Levin1993.Index.call
  valency := .ofFrame ArgumentFrame.np

end English.Verbs
