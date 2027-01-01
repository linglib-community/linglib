module

public import Mathlib.Tactic.DeriveFintype
public import Linglib.Syntax.Category.Verb.Basic
public import Linglib.Morphology.Word.Tense
public import Linglib.Syntax.Voice.Basic
public import Linglib.Data.VerbClasses.Levin1993.Index
public import Linglib.Syntax.Clause.Complementation
public import Linglib.Languages.English.Inflection
public import Linglib.Languages.English.Adpositions
public import Linglib.Languages.English.Verbs.Infinitive
public import Linglib.Semantics.ArgumentStructure.EntailmentProfile.RoleList

/-!
# English verbs

The entry of an English verb gives, besides its argument frames and its aspectual, semantic, and
other lexical properties, the forms a dictionary lists, the past, and past participle of an
irregular verb. In a cell with no listed form the verb is its base with the regular suffix.

A citation form with several entries is a polysemous lexeme, whose entries a tag tells apart. An
entry also names the record of its verb in Levin's catalogue, which lists every class the spelling
belongs to in any sense, so the entry is not thereby assigned to any of them.

The verbs here are plain intransitives, transitives, and ditransitives, such as *sleep*, *kick*, and
*give*, and a few verbs of consumption and creation.

## References

* [levin-1993]
* [bruening-2021]
* [fillmore-1986]
* [levin-hovav-1995]
* [huddleston-pullum-2002]
-/

@[expose] public section

open Morphology

namespace English.Verbs

open ArgumentStructure Aspect Data.VerbClasses

/-! ### Voice -/

/-- The passive of a frame, marked by the auxiliary *be* with the past participle. -/
def passive (fr : ArgumentFrame := .np) : Voice := (Voice.passive fr).marked [.free "be"]

/-! ### The entry type -/

/-- An English verb is the cross-linguistic `Verb` with the forms that the regular suffixes do not
give. An entry that lists none is regular. -/
structure Verb extends _root_.Verb where
  /-- The third person singular present, where it is not the *-s* form, as in *has*. -/
  thirdSg : Option String := none
  /-- The past, where it is not the *-ed* form, as in *ran*. -/
  past : Option String := none
  /-- The past participle, where it is not the past, as in *run* and *shown*. -/
  pastPart : Option String := none
  /-- A base of more than one syllable doubles its final consonant letter before *-ed* and
  *-ing*, as one stressed on its last syllable does, *regretted* against *visited*. -/
  doubling : Bool := false
  /-- The record of the verb's spelling in the [levin-1993] catalogue, or `none` for a verb the
  catalogue does not list. Every entry states it, so a listed verb is not left out by omission;
  it lists the classes of every sense of the spelling and assigns the entry none of them. -/
  levin : Option (Data.VerbClasses.IndexEntry LevinClass)
  deriving BEq

/-- The inflectional cells of an entry. -/
inductive Verb.Cell where
  | base
  | thirdSg
  /-- The plain present, of every subject but the third person singular
  ([huddleston-pullum-2002] ch. 3 §1.1). -/
  | plainPresent
  | past
  | pastParticiple
  | presentParticiple
  deriving DecidableEq, Repr, Fintype

/-- The nonfinite form of a cell, and `none` for the present and past forms, which the grammar calls
primary ([huddleston-pullum-2002] ch. 3 §1.1). -/
def Verb.Cell.nonfinite : Verb.Cell → Option Tense.Form.Nonfinite
  | .thirdSg | .plainPresent | .past => none
  | .base => some .infinitive
  | .pastParticiple => some .pastParticiple
  | .presentParticiple => some .presentParticiple

/-- `v.onRoot listed suffix` is the entry's morphs with the root replaced by the listed form,
or with the suffix on the root where no form is listed. -/
def Verb.onRoot (v : Verb) (listed : Option String) (suffix : Morph) : List Morph :=
  v.morphs.flatMap fun m ↦
    if m.kind = .root then listed.elim [m, suffix] fun f ↦ [.root f] else [m]

/-- The morphs of an entry in each cell. The past participle is the past unless the entry lists
one, and no entry lists a present participle. -/
def Verb.inflect (v : Verb) : Verb.Cell → List Morph
  | .base | .plainPresent => v.morphs
  | .thirdSg => v.onRoot v.thirdSg Inflection.s
  | .past => v.onRoot v.past Inflection.ed
  | .pastParticiple => v.onRoot (v.pastPart <|> v.past) Inflection.ed
  | .presentParticiple => v.onRoot none Inflection.ing

/-- The form an entry realizes in each cell, the spelling of its morphs there. -/
def Verb.realize (v : Verb) (c : Verb.Cell) : String := Inflection.spell (v.inflect c) v.doubling

@[simp] theorem Verb.realize_plainPresent (v : Verb) :
    v.realize .plainPresent = v.realize .base := rfl

theorem Verb.realize_pastParticiple {v : Verb} (h : v.pastPart = none) :
    v.realize .pastParticiple = v.realize .past := by
  simp [realize, inflect, h]

/-! ### Simple -/

/-- *sleep* is an intransitive verb with no presupposition. -/
def sleep : Verb where
  morphs := [.root "sleep"]
  levin := some Levin1993.Index.sleep
  past := "slept"
  valency := .ofFrame ArgumentFrame.intransitive

/-- *sneeze* is an intransitive verb. -/
def sneeze : Verb where
  morphs := [.root "sneeze"]
  levin := some Levin1993.Index.sneeze
  valency := .ofFrame ArgumentFrame.intransitive

/-- *run*, an agentive verb of manner of motion, whose causative takes a directional phrase, *We
ran the mouse through the maze* but not *We ran the mouse* ([levin-hovav-1995] p. 111). -/
def run : Verb where
  morphs := [.root "run"]
  levin := some Levin1993.Index.run
  past := "ran"
  pastPart := "run"
  valency := .of
    [(ArgumentFrame.intransitive, [0]),
     (ArgumentFrame.np_spatialPP, [1, 0, 2]),
     (ArgumentFrame.spatialPP, [0, 2])]
    [some activitySubjectProfile, none, none]
  direction := some .place

/-- *dance* is an intransitive activity verb. -/
def dance : Verb where
  morphs := [.root "dance"]
  levin := some Levin1993.Index.dance
  valency := .ofFrame ArgumentFrame.intransitive

/-- *arrive* is an unaccusative intransitive verb. -/
def arrive : Verb where
  morphs := [.root "arrive"]
  levin := some Levin1993.Index.arrive
  valency := .ofFrame ArgumentFrame.intransitive [some achievementSubjectProfile]
  direction := some .goal

/-- *come*, an unaccusative verb of inherently directed motion like *arrive* (51.1). -/
def come : Verb where
  morphs := [.root "come"]
  levin := some Levin1993.Index.come
  past := "came"
  pastPart := "come"
  valency := .ofFrame ArgumentFrame.intransitive
  direction := some .goal

/-- *go* is one of Levin's verbs of inherently directed motion (§51.1), with a suppletive past. -/
def go : Verb where
  morphs := [.root "go"]
  levin := some Levin1993.Index.go
  past := "went"
  pastPart := "gone"
  valency := .ofFrame ArgumentFrame.intransitive

/-- In *run into the room* the spatial function *into* marks, the goal in the interior, makes a
verb of manner of motion directed, while *run in the house* leaves it as it is, and
so does any path phrase *sleep*, which selects none. -/
example :
    (∀ f ∈ Adpositions.into.functions, ∀ p ∈ f.locative?,
      (run.withPath p).direction = some .goal ∧ sleep.withPath p = sleep.toVerb) ∧
    run.withPath { configuration := some .interior } = run.toVerb := by
  decide

/-- *Dance* says nothing of a path, *run* displaces its subject without a direction, and *arrive*
lexicalizes a goal ([levin-hovav-1995] p. 147). -/
example : dance.direction = none ∧ run.direction = some .place ∧ arrive.direction = some .goal :=
  ⟨rfl, rfl, rfl⟩

/-- *eat* is a transitive verb whose implicit object is indefinite (*Have you eaten?*). -/
def eat : Verb where
  morphs := [.root "eat"]
  levin := some Levin1993.Index.eat
  past := "ate"
  pastPart := "eaten"
  valency := .ofFrames
    [ArgumentFrame.np,
     ArgumentFrame.objectDrop {.indef},
     ArgumentFrame.pp (some Adpositions.at_)]
    [some accomplishmentSubjectProfile, some consumptionObject]

/-- *take*, with the past *took* and the past participle *taken*. -/
def take : Verb where
  morphs := [.root "take"]
  levin := some Levin1993.Index.take
  past := "took"
  pastPart := "taken"

/-- *win*, with the past and past participle *won*. -/
def win : Verb where
  morphs := [.root "win"]
  levin := some Levin1993.Index.win
  past := "won"

/-- *help*, a regular verb. -/
def help : Verb where
  morphs := [.root "help"]
  levin := none

/-- *kick* is a transitive verb. -/
def kick : Verb where
  morphs := [.root "kick"]
  levin := some Levin1993.Index.kick
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.on)
         (some (.spatial (some .surface) .place)), [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]
    [some accomplishmentSubjectProfile, some contactObject, none, none]

/-- The conative *at* of *eat at* marks no value, so *eat* selects no spatial phrase, while the
*on* of *kick him on the shin* locates the contact on a surface. -/
example : ¬ eat.valency.TakesSpatial ∧ kick.valency.TakesSpatial := by decide

/-- *aim* takes an *at*-phrase, or an object with an *at*-phrase. -/
def aim : Verb where
  morphs := [.root "aim"]
  levin := none
  valency := .of
    [(ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.at_), [0, 2, 1])]

/-- *give* is a ditransitive verb that alternates between the double object frame and the
prepositional one. The direct object may be implicit in the prepositional frame only, an indefinite
(*She gives to the Red Cross*). The PP may be implicit, a definite that is pragmatically recoverable
([fillmore-1986]). -/
def give : Verb where
  morphs := [.root "give"]
  levin := some Levin1993.Index.give
  past := "gave"
  pastPart := "given"
  valency := .of
    [(ArgumentFrame.np_np, [0, 1, 2]),
     (ArgumentFrame.np_pp, [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.to_) (some (.argument .R)), [0, 2, 1]),
     ((ArgumentFrame.np_pp (some Adpositions.to_)
         (some (.argument .R))).leaveImplicit 0 {.indef},
       [0, 2, 1]),
     ((ArgumentFrame.np_pp).leaveImplicit 1 {.def}, [0, 2, 1])]

/-- *put* is a locative verb. -/
def put : Verb where
  morphs := [.root "put"]
  levin := some Levin1993.Index.put
  past := "put"
  valency := .ofFrame ArgumentFrame.np_pp

/-- *weigh* is a measure verb that selects for mass or weight. As a measure verb it has no passive
([huddleston-pullum-2002] ch. 16 §10.1.2). -/
def weigh : Verb where
  morphs := [.root "weigh"]
  levin := some Levin1993.Index.weigh
  valency := .ofFrame ArgumentFrame.np

/-- *cover* is a verb of motion or extent that selects for distance. -/
def cover : Verb where
  morphs := [.root "cover"]
  levin := some Levin1993.Index.cover
  valency := .ofFrame ArgumentFrame.np

/-- *measure* is a general verb of measurement. -/
def measure : Verb where
  morphs := [.root "measure"]
  levin := some Levin1993.Index.measure
  valency := .ofFrame ArgumentFrame.np

/-- *buy* is an irregular transitive verb. -/
def buy : Verb where
  morphs := [.root "buy"]
  levin := some Levin1993.Index.buy
  past := "bought"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.for_) (some .beneficiary), [0, 1, 2]),
     (ArgumentFrame.np_np, [0, 2, 1])]
    [some possessionTransfer.subjectProfile, none, none]

/-- *meet* is an irregular transitive verb. -/
def meet : Verb where
  morphs := [.root "meet"]
  levin := some Levin1993.Index.meet
  past := "met"
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.objectDrop {.reciprocal}]

/-- *set* is an irregular verb whose base, past, and past participle coincide. -/
def set_ : Verb where
  morphs := [.root "set"]
  levin := some Levin1993.Index.set
  past := "set"
  valency := .ofFrame ArgumentFrame.np

/-- *clarify* is a regular transitive verb. -/
def clarify : Verb where
  morphs := [.root "clarify"]
  levin := none
  valency := .ofFrame ArgumentFrame.np

/-- *sell* is a verb of change of possession that alternates between the double object frame and the
prepositional one. Its implicit direct object is definite and its implicit goal indefinite. -/
def sell : Verb where
  morphs := [.root "sell"]
  levin := some Levin1993.Index.sell
  past := "sold"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_pp, [0, 1, 2]),
     (ArgumentFrame.np_pp (some Adpositions.to_) (some (.argument .R)), [0, 1, 2]),
     ((ArgumentFrame.np_pp (some Adpositions.to_)
         (some (.argument .R))).leaveImplicit 0 {.def},
       [0, 1, 2]),
     ((ArgumentFrame.np_pp).leaveImplicit 1 {.indef}, [0, 1, 2]),
     (ArgumentFrame.np_np, [0, 2, 1])]
    [some possessionTransfer.subjectProfile, none, none]

/-- *leave* is a transitive verb, also used intransitively with its object dropped. -/
def leave : Verb where
  morphs := [.root "leave"]
  levin := some Levin1993.Index.leave
  past := "left"
  valency := .ofFrame ArgumentFrame.np

/-- *see* is a transitive verb, factive with a finite clause as its complement. -/
def see : Verb where
  morphs := [.root "see"]
  levin := some Levin1993.Index.see
  past := "saw"
  pastPart := "seen"
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.finiteClause]
    [some perception.subjectProfile, none]
  attitude := some (.doxastic .epistemic)
  factivity := some .semi

/-- *smoke*, of smoking tobacco, has an object that may be left out. Levin lists the verb only among
the verbs of entity-specific modes of being, a different sense. -/
def smoke : Verb where
  morphs := [.root "smoke"]
  levin := some Levin1993.Index.smoke
  valency := .ofFrames [ArgumentFrame.np, ArgumentFrame.objectDrop {.indef}]

/-! ### Other -/

/-- *devour* is a transitive verb with no presupposition. -/
def devour : Verb where
  morphs := [.root "devour"]
  levin := some Levin1993.Index.devour
  valency := .ofFrame ArgumentFrame.np

/-- *drink* is one of Levin's eat verbs (§39.1). -/
def drink : Verb where
  morphs := [.root "drink"]
  levin := some Levin1993.Index.drink
  past := "drank"
  pastPart := "drunk"
  valency := .ofFrames
    [ArgumentFrame.np,
     ArgumentFrame.objectDrop {.indef},
     ArgumentFrame.pp (some Adpositions.at_)]

/-- *read* is one of Levin's learn verbs (§14), with *learn* and *study*. It is also listed among
the verbs of transfer of a message (§37.1) and the register verbs (§54.1). -/
def read : Verb where
  morphs := [.root "read"]
  levin := some Levin1993.Index.read
  past := "read"
  valency := .ofFrame ArgumentFrame.np

/-- *build* is a verb of creation with a strictly incremental theme. It is a transitive verb that
productively takes the double object frame (*build us a house*). -/
def build : Verb where
  morphs := [.root "build"]
  levin := some Levin1993.Index.build
  past := "built"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.objectDrop {.indef}, [0, 1]),
     (ArgumentFrame.np_pp (some Adpositions.for_) (some .beneficiary), [0, 1, 2]),
     (ArgumentFrame.np_np, [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.out), [0, 1, 3]),
     (ArgumentFrame.np_pp (some Adpositions.into) (some .translative), [0, 3, 1])]
    [some accomplishmentSubjectProfile, some creationObject, none, none]

/-- *write* is one of Levin's scribble verbs (§25.2), cross-listed with the build verbs, a verb of
creation with a strictly incremental theme. It alternates between the double object frame and the
prepositional one, and uniquely allows an implicit direct object, an indefinite, in both (*She wrote
me*, *She wrote to me*; [bruening-2021]). -/
def write : Verb where
  morphs := [.root "write"]
  levin := some Levin1993.Index.write
  past := "wrote"
  pastPart := "written"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.np_pp, [0, 1, 2]),
     (ArgumentFrame.np_np, [0, 2, 1]),
     (ArgumentFrame.np_np.leaveImplicit 1 {.indef}, [0, 2, 1]),
     ((ArgumentFrame.np_pp).leaveImplicit 0 {.indef}, [0, 1, 2]),
     (ArgumentFrame.objectDrop {.indef}, [0, 1])]

/-- "do", the lexical verb of *She does her best*, a lexeme apart from the auxiliary *do*
([huddleston-pullum-2002] ch. 3 §2). -/
def do_ : Verb where
  morphs := [.root "do"]
  levin := none
  past := "did"
  pastPart := "done"
  valency := .ofFrame ArgumentFrame.np

/-- *sweep* in its default sense denotes motion with sustained contact, and its agentivity
varies. -/
def sweep : Verb where
  morphs := [.root "sweep"]
  levin := some Levin1993.Index.sweep
  past := "swept"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.objectDrop {.indef}, [0, 1]),
     (ArgumentFrame.np_spatialPP, [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]
    [some wipeManner.subjectProfile, none, none]

/-- *sweep* in its instrument sense lexicalizes a broom and is obligatorily agentive. -/
def sweep_instr : Verb where
  morphs := [.root "sweep"]
  levin := some Levin1993.Index.sweep
  past := "swept"
  valency := .of
    [(ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.pp (some Adpositions.at_), [0, 1]),
     (ArgumentFrame.objectDrop {.indef}, [0, 1]),
     (ArgumentFrame.np_spatialPP, [0, 2, 1]),
     (ArgumentFrame.np_pp (some Adpositions.with_) (some .instrumental), [0, 1, 3])]
    [some wipeInstrument.subjectProfile, none, none]
  senseTag := .instrumental

end English.Verbs
