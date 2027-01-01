module

public import Linglib.Morphology.Inflection.Paradigm.Word
public import Linglib.Syntax.Category.Auxiliary.Basic
public import Linglib.Syntax.Category.Verb.AuxiliarySelection
public import Linglib.Syntax.Category.Verb.Basic
public import Linglib.Syntax.Category.Verb.Takes
public import Linglib.Syntax.Category.Complementizer.Basic
public import Linglib.Syntax.Voice.Basic
public import Linglib.Semantics.ArgumentStructure.EntailmentProfile.RoleList

/-!
# Italian verbs

Italian introduces a finite complement clause with *che*, and an infinitival one with *di*, with
*a*, or with no complementizer. Some verbs take both *di* and *a* with a difference in meaning.
*Marco ha convinto Gianni di avere un figlio* 'Marco has convinced Gianni that he has a child'
reports a belief, and *Marco ha convinto Gianni a avere un figlio* 'Marco has convinced Gianni to
have a child' an intention.

The perfect is formed with *avere* 'have' or *essere* 'be'. Transitive verbs take *avere*, and verbs
with a clitic reflexive pronoun take *essere*. An intransitive verb takes *essere* if it expresses a
change of location, state, or condition, or the continuation or existence of a state, as in *Maria è
arrivata* 'Maria has arrived'. It takes *avere* if an activity is in the foreground, as in *Mario ha
tossito* 'Mario has coughed'.

## Main definitions

* `Italian.Verb`: a verb entry with its past participle, where that is irregular.
* `Italian.Verbs.perfectAuxiliary`: the auxiliary of an intransitive verb.
* `Italian.Verbs.reflexiveAuxiliary`: the auxiliary of a verb with a clitic reflexive pronoun.

## Implementation notes

*Volere* 'want' and *sperare* 'hope' take the subjunctive in a finite complement, with the
indicative marginal for some speakers after *volere*. *Intendere* 'intend' takes no finite
complement, and *fare* 'make' embeds a finite clause only as *fare sì che* with the subjunctive.

*Correre* 'run' takes *essere* with a phrase that brings it to an endpoint, *È corso al campo
sportivo in un'ora* 'he ran to the sports ground in an hour'. *Nuotare* 'swim' selects no such
phrase and keeps *avere*.

The mood and complementizer facts of the attitude and causative entries are Grano's and Fusco
and Sgrizzi's. Grano treats *volere* 'want', *sperare* 'hope', and *intendere* 'intend' as desire
predicates, the last with a causative component the other two lack; the entries give all three
the preferential attitude of [anand-hacquard-2013]'s classification and do not record that
difference.

The passive is possible with every transitive verb but a few that denote a relation, *avere*
among them, and with a finite complement clause as object it is nearly always possible
([renzi-1988] ch. I §4.2). A sentence with a restructuring infinitive passivizes the infinitive
and not the governing verb, *Questa parete deve essere ridipinta* and not **è dovuta
ridipingere*, and the modals *volere*, *potere*, *dovere* and *sapere* are restructuring verbs.
The entries state these facts in their docstrings and do not record them.

## References

* [fusco-sgrizzi-2026]
* [grano-2024]
* [anand-hacquard-2013]
* [renzi-1988]
* [palmieri-2024]
* [maiden-robustelli-2007]
* [sorace-2000]
* [levin-hovav-1995]
-/

@[expose] public section

namespace Italian

/-- An Italian verb is a verb entry with its past participle, where that is irregular. -/
structure Verb extends _root_.Verb where
  /-- The masculine singular past participle, where it is not the root of the infinitive with
  *-ato* or *-ito*: that of a verb in *-ere*, which no other form predicts, and of the exceptions
  in *-are* and *-ire*, as *fatto* and *venuto* ([maiden-robustelli-2007] §14.3). -/
  participle : Option String := none

/-- The masculine singular past participle: the listed one, or the root of an infinitive in *-are*
or *-ire* with *-ato* or *-ito*. A verb in *-ere* that lists none has none. -/
def Verb.pastParticiple (v : Verb) : Option String :=
  v.participle.or <|
    match v.form.toList.reverse with
    | 'e' :: 'r' :: 'a' :: r => some (String.ofList (r.reverse ++ "ato".toList))
    | 'e' :: 'r' :: 'i' :: r => some (String.ofList (r.reverse ++ "ito".toList))
    | _ => none

/-- The endings of a past participle, which agrees in gender and number as an adjective in *-o*
does. -/
def participleEndings : Agreement.Paradigm Morphology.Morph :=
  [(.of (number := some .singular) (gender := some .Masc), .suff "o"),
    (.of (number := some .singular) (gender := some .Fem), .suff "a"),
    (.of (number := some .plural) (gender := some .Masc), .suff "i"),
    (.of (number := some .plural) (gender := some .Fem), .suff "e")]

/-- The forms of the past participle in each gender and number: its stem, the masculine singular
without *-o*, with the ending of the cell. -/
def Verb.pastParticiples (v : Verb) : Agreement.Paradigm String :=
  v.pastParticiple.toList.flatMap fun p ↦
    participleEndings.map fun c ↦ (c.1, String.ofList p.toList.dropLast ++ c.2.form)

/-- The tokens of the past participle of a verb, one in each gender and number. -/
def Verb.participleWords (v : Verb) : List Word :=
  v.pastParticiples.words .VERB (.of (verbForm := some .participle) (participle := some .past))

/-- The predicate the entry `v` forms with a path phrase of reading `p`. -/
def Verb.withPath (v : Verb) (p : Locative) : Verb :=
  { v with toVerb := v.toVerb.withPath p }

@[simp] theorem Verb.toVerb_withPath (v : Verb) (p : Locative) :
    (v.withPath p).toVerb = v.toVerb.withPath p := rfl

end Italian

open Verb (PerfectAuxiliary)

namespace Italian.Verbs

open ArgumentStructure

/-! ### Voice -/

/-- The passive of a frame with the auxiliary *essere* and the past participle. -/
def passive (fr : ArgumentFrame := .np) : Voice := (Voice.passive fr).marked [.free "essere"]

/-! ### Clause-typers -/

/-- *che* introduces a finite complement clause, indicative or subjunctive. -/
def che : Complementizer where
  morphs := [.free "che"]
  coding := {.indicative, .subjunctive}
  types := {.declarative}

/-- *di* introduces an infinitival complement. -/
def di : Complementizer where
  morphs := [.free "di"]
  coding := {.infinitive}

/-- *a* introduces an infinitival complement. -/
def a : Complementizer where
  morphs := [.free "a"]
  coding := {.infinitive}

/-! ### Attitude and causative verbs -/

/-- *convincere* 'convince' takes an infinitive with *di*, which reports a belief and allows
subject or object control, so that its controller is left open, and one with *a*, which reports an
intention and allows object control only ([fusco-sgrizzi-2026] (4), [maiden-robustelli-2007]
§17.13). -/
def convincere : Verb where
  morphs := [.root "convincere"]
  valency := .ofFrames
    [ArgumentFrame.infinitival.withObject.markedBy di.toMarker,
     ArgumentFrame.infinitival.withObject.markedBy a.toMarker]
    (controllers := [none, some 1])

/-- *pensare* 'think' takes an infinitive with *di*, 'believe that', or with *a*, 'have in mind',
under subject control ([maiden-robustelli-2007] §17.10, §17.13). -/
def pensare : Verb where
  morphs := [.root "pensare"]
  valency := .ofFrames
    [ArgumentFrame.infinitival.markedBy di.toMarker, ArgumentFrame.infinitival.markedBy a.toMarker]
    (controllers := [some 0, some 0])

/-- *volere* 'want' takes a *che* clause in the subjunctive, the indicative being marginal for
some speakers, and a bare infinitive under subject control ([maiden-robustelli-2007] §17.9), with
which it is a modal verb and does not itself take the passive form ([renzi-1988] ch. I §4.2.3). -/
def volere : Verb where
  morphs := [.root "volere"]
  valency := .ofFrames [ArgumentFrame.subjunctiveClause, ArgumentFrame.infinitival.bare]
    (controllers := [none, some 0])
  attitude := some (.preferential .positive)

/-- *sperare* 'hope' takes a *che* clause in the subjunctive, the indicative being marginal for
some speakers, and an infinitive with *di* under subject control ([maiden-robustelli-2007]
§17.10). -/
def sperare : Verb where
  morphs := [.root "sperare"]
  valency := .ofFrames
    [ArgumentFrame.subjunctiveClause, ArgumentFrame.infinitival.markedBy di.toMarker]
    (controllers := [none, some 0])
  attitude := some (.preferential .positive)

/-- *intendere* 'intend' takes a bare infinitive under subject control and no finite complement,
in either mood; the periphrasis *avere intenzione di* takes the infinitive with *di*. -/
def intendere : Verb where
  morphs := [.root "intendere"]
  valency := .ofFrame ArgumentFrame.infinitival.bare (controller := some 0)
  attitude := some (.preferential .positive)

/-- The causative *fare* 'make' takes a bare infinitive under object control, and a finite clause
only as *fare sì che* with the subjunctive, never the indicative. The passive of the causative
construction is always possible, *Questi libri erano fatti leggere a tutti* ([renzi-1988] ch. I
§4.2.3). -/
def fare : Verb where
  morphs := [.root "fare"]
  valency := .of
    [(ArgumentFrame.infinitival.withObject.bare, [0, 2, 1]),
     (ArgumentFrame.subjunctiveClause, [0, 1])]
    (controllers := [some 2])
  participle := "fatto"

/-! ### Transitive verbs with a lexical reciprocal use -/

/-- *abbracciare* 'hug' is transitive and has a lexical reciprocal use. -/
def abbracciare : Verb where
  morphs := [.root "abbracciare"]
  valency := .ofFrame ArgumentFrame.np

/-- *baciare* 'kiss' is transitive and has a lexical reciprocal use. -/
def baciare : Verb where
  morphs := [.root "baciare"]
  valency := .ofFrame ArgumentFrame.np

/-- *coccolare* 'cuddle' is transitive and has a lexical reciprocal use. -/
def coccolare : Verb where
  morphs := [.root "coccolare"]
  valency := .ofFrame ArgumentFrame.np

/-- *conoscere* 'know (of)' is transitive and has a lexical reciprocal use. -/
def conoscere : Verb where
  morphs := [.root "conoscere"]
  valency := .ofFrame ArgumentFrame.np

/-- *consultare* 'consult, confer' is transitive and has a lexical reciprocal use. -/
def consultare : Verb where
  morphs := [.root "consultare"]
  valency := .ofFrame ArgumentFrame.np

/-- *frequentare* 'date' is transitive and has a lexical reciprocal use. -/
def frequentare : Verb where
  morphs := [.root "frequentare"]
  valency := .ofFrame ArgumentFrame.np

/-- *incontrare* 'meet' is transitive and has a lexical reciprocal use. -/
def incontrare : Verb where
  morphs := [.root "incontrare"]
  valency := .ofFrame ArgumentFrame.np

/-- *incrociare* 'cross, run into' is transitive and has a lexical reciprocal use. -/
def incrociare : Verb where
  morphs := [.root "incrociare"]
  valency := .ofFrame ArgumentFrame.np

/-- *lasciare* 'leave, break up with' is transitive and has a lexical reciprocal use. -/
def lasciare : Verb where
  morphs := [.root "lasciare"]
  valency := .ofFrame ArgumentFrame.np

/-- *sposare* 'marry' is transitive and has a lexical reciprocal use. -/
def sposare : Verb where
  morphs := [.root "sposare"]
  valency := .ofFrame ArgumentFrame.np

/-- *trovare* 'find, meet' is transitive and has a lexical reciprocal use. -/
def trovare : Verb where
  morphs := [.root "trovare"]
  valency := .ofFrame ArgumentFrame.np

/-- *vedere* 'see, meet' is transitive and has a lexical reciprocal use. -/
def vedere : Verb where
  morphs := [.root "vedere"]
  valency := .ofFrame ArgumentFrame.np

/-! ### The auxiliaries of the perfect -/

/-- *avere* 'have', the auxiliary of the perfect of transitive verbs and of intransitive verbs
of activity. As a transitive verb it denotes a relation and has no passive ([renzi-1988] ch. I
§4.2.1). -/
def avere : Verb where
  morphs := [.root "avere"]
  valency := .ofFrame ArgumentFrame.np
  perfectAuxiliaries := {.have}

/-- *essere* 'be', the auxiliary of the perfect of verbs of change and of state and of verbs
with a clitic reflexive pronoun. -/
def essere : Verb where
  morphs := [.root "essere"]
  valency := .ofFrame ArgumentFrame.intransitive [some {.independentExistence}]
  perfectAuxiliaries := {.be}

/-- The verb that forms the perfect with each auxiliary. -/
def auxiliary : PerfectAuxiliary → Verb
  | .have => avere
  | .be => essere

/-- The present indicative of the auxiliaries, *sono* and *ho* in the first person singular
([maiden-robustelli-2007]). -/
def auxiliaryPresent : _root_.Verb.PerfectAuxiliary → Agreement.Paradigm String
  | .be => Agreement.Features.personNumberCells.zip
    ["sono", "sei", "è", "siamo", "siete", "sono"]
  | .have => Agreement.Features.personNumberCells.zip
    ["ho", "hai", "ha", "abbiamo", "avete", "hanno"]

/-- The present conditional of the auxiliaries, *sarei* and *avrei* in the first person singular
([maiden-robustelli-2007]). -/
def auxiliaryConditional : _root_.Verb.PerfectAuxiliary → Agreement.Paradigm String
  | .be => Agreement.Features.personNumberCells.zip
    ["sarei", "saresti", "sarebbe", "saremmo", "sareste", "sarebbero"]
  | .have => Agreement.Features.personNumberCells.zip
    ["avrei", "avresti", "avrebbe", "avremmo", "avreste", "avrebbero"]

/-- The perfect with *essere* or *avere*: the auxiliary in the present indicative or the present
conditional determines the past participle, and has the infinitive of the analytic infinitive,
*avere* or *essere* with the past participle ([maiden-robustelli-2007] §17.22). -/
def perfect (a : _root_.Verb.PerfectAuxiliary) : Auxiliary.Construction where
  finite := [(.finite .present (some .Ind), auxiliaryPresent a),
    (.finite .present (some .Cnd), auxiliaryConditional a)]
  others := [⟨(auxiliary a).form, .of (verbForm := some .infinitive)⟩]
  determines := .pastParticiple

/-- A verb formed with a clitic reflexive pronoun takes *essere*, in its reflexive, reciprocal,
indefinite personal, and passive uses ([maiden-robustelli-2007] §14.20). -/
def reflexiveAuxiliary : PerfectAuxiliary := .be

/-! ### Transitive verbs and verbs with a prepositional object -/

/-- *lavare* 'wash' is transitive. -/
def lavare : Verb where
  morphs := [.root "lavare"]
  valency := .ofFrame ArgumentFrame.np
  perfectAuxiliaries := {.have}

/-- *mangiare* 'eat' is transitive. -/
def mangiare : Verb where
  morphs := [.root "mangiare"]
  valency := .ofFrame ArgumentFrame.np
  perfectAuxiliaries := {.have}

/-- *rispondere* 'answer', an activity whose subject controls it, with the person answered in
a phrase with *a*. -/
def rispondere : Verb where
  morphs := [.root "rispondere"]
  valency := .ofFrame ArgumentFrame.intransitive [some activitySubjectProfile]
  perfectAuxiliaries := {.have}

/-! ### Monadic verbs

The monadic verbs of [sorace-2000]'s Italian examples, with the auxiliaries of their perfect,
both for the verbs [maiden-robustelli-2007] §14.20 lists as taking either. -/

/-- *venire* 'come', a verb of change of location. -/
def venire : Verb where
  morphs := [.root "venire"]
  participle := "venuto"
  valency := .ofFrame ArgumentFrame.intransitive
  perfectAuxiliaries := {.be}
  direction := some .goal

/-- *arrivare* 'arrive', a verb of change of location. -/
def arrivare : Verb where
  morphs := [.root "arrivare"]
  valency := .ofFrame ArgumentFrame.intransitive
  perfectAuxiliaries := {.be}
  direction := some .goal

/-- *cadere* 'fall', a verb of change with a direction ([levin-hovav-1995] p. 147). -/
def cadere : Verb where
  morphs := [.root "cadere"]
  participle := "caduto"
  valency := .ofFrame ArgumentFrame.intransitive
  perfectAuxiliaries := {.be}
  direction := some .goal

/-- *salire* 'go up', a change along a scale of height. -/
def salire : Verb where
  morphs := [.root "salire"]
  valency := .ofFrame ArgumentFrame.intransitive
  perfectAuxiliaries := {.be}
  gradability := some { dimension := .height }

/-- *marcire* 'go off, rot', a verb of change of state. -/
def marcire : Verb where
  morphs := [.root "marcire"]
  valency := .ofFrame ArgumentFrame.intransitive [some {.changeOfState, .causallyAffected}]
  perfectAuxiliaries := {.be}

/-- *fiorire* 'bloom', a verb of change of state. -/
def fiorire : Verb where
  morphs := [.root "fiorire"]
  valency := .ofFrame ArgumentFrame.intransitive [some {.changeOfState, .causallyAffected}]
  perfectAuxiliaries := {.be}

/-- *rimanere* 'remain', the persistence of a state. -/
def rimanere : Verb where
  morphs := [.root "rimanere"]
  participle := "rimasto"
  valency := .ofFrame ArgumentFrame.intransitive
  perfectAuxiliaries := {.be}
  phasal := some .continuation

/-- *durare* 'last', which takes *essere* for the permanence of a state and *avere* where the
duration is in the foreground. -/
def durare : Verb where
  morphs := [.root "durare"]
  valency := .ofFrame ArgumentFrame.intransitive [some {.independentExistence}]
  perfectAuxiliaries := {.be, .have}

/-- *esistere* 'exist', existence in a state. -/
def esistere : Verb where
  morphs := [.root "esistere"]
  participle := "esistito"
  valency := .ofFrame ArgumentFrame.intransitive [some {.independentExistence}]
  perfectAuxiliaries := {.be}

/-- *bastare* 'be enough', existence in a state. -/
def bastare : Verb where
  morphs := [.root "bastare"]
  valency := .ofFrame ArgumentFrame.intransitive [some {.independentExistence}]
  perfectAuxiliaries := {.be}

/-- *sembrare* 'seem', a state predicated of the subject. -/
def sembrare : Verb where
  morphs := [.root "sembrare"]
  valency := .ofFrame ArgumentFrame.intransitive [some ∅]
  perfectAuxiliaries := {.be}

/-- *appartenere* 'belong', which takes *essere* for a state, *L'anello era appartenuto alla regina
Vittoria*, and *avere* where the subject controls it, *Non ho mai appartenuto al PCI*. -/
def appartenere : Verb where
  morphs := [.root "appartenere"]
  participle := "appartenuto"
  valency := .ofFrame ArgumentFrame.intransitive [some {.independentExistence}]
  perfectAuxiliaries := {.be, .have}

/-- *lavorare* 'work', an activity whose subject controls it. -/
def lavorare : Verb where
  morphs := [.root "lavorare"]
  valency := .ofFrame ArgumentFrame.intransitive [some activitySubjectProfile]
  perfectAuxiliaries := {.have}

/-- *chiacchierare* 'chat', an activity whose subject controls it. -/
def chiacchierare : Verb where
  morphs := [.root "chiacchierare"]
  valency := .ofFrame ArgumentFrame.intransitive [some activitySubjectProfile]
  perfectAuxiliaries := {.have}

/-- *correre* 'run', a verb of manner of motion that selects a directional phrase. -/
def correre : Verb where
  morphs := [.root "correre"]
  participle := "corso"
  valency := .ofFrames [ArgumentFrame.intransitive, ArgumentFrame.spatialPP]
  perfectAuxiliaries := {.be, .have}
  direction := some .place

/-- *saltare* 'jump', a verb of manner of motion that selects a directional phrase. -/
def saltare : Verb where
  morphs := [.root "saltare"]
  valency := .ofFrames [ArgumentFrame.intransitive, ArgumentFrame.spatialPP]
  perfectAuxiliaries := {.be, .have}
  direction := some .place

/-- *nuotare* 'swim', a verb of manner of motion that selects no directional phrase. -/
def nuotare : Verb where
  morphs := [.root "nuotare"]
  valency := .ofFrame ArgumentFrame.intransitive
  perfectAuxiliaries := {.have}
  direction := some .place

/-- *tossire* 'cough', an activity whose subject does not control it. -/
def tossire : Verb where
  morphs := [.root "tossire"]
  valency := .ofFrame ArgumentFrame.intransitive
  perfectAuxiliaries := {.have}

/-- *squillare* 'ring', an activity whose subject does not control it. -/
def squillare : Verb where
  morphs := [.root "squillare"]
  valency := .ofFrame ArgumentFrame.intransitive
  perfectAuxiliaries := {.have}

/-- `allVerbs` lists the entries. -/
def allVerbs : List Verb :=
  [convincere, pensare, volere, sperare, intendere, fare,
   abbracciare, baciare, coccolare, conoscere, consultare, frequentare, incontrare, incrociare,
   lasciare, sposare, trovare, vedere,
   avere, essere, lavare, mangiare, rispondere,
   venire, arrivare, cadere, salire, marcire, fiorire, rimanere, durare, esistere, bastare,
   sembrare, appartenere, lavorare, chiacchierare, correre, saltare, nuotare, tossire, squillare]

/-! ### The perfect auxiliary -/

/-- The auxiliary of the perfect of `v` on the frame `fr` without a clitic reflexive pronoun, with
a path phrase `p` if there is one ([maiden-robustelli-2007] §14.20), is *avere* for a transitive
verb. For an intransitive one it is
*essere* when the verb expresses a change of location, the continuation of a state, or a change
along a scale, when the entry records a subject that neither acts volitionally nor causes, as the
subject of a change of state or of a state is, and when a phrase the verb selects brings it to an
endpoint; and *avere* otherwise, where an activity is in the foreground. -/
def perfectAuxiliary (v : Verb) (fr : ArgumentFrame)
    (p : Option Locative := none) : PerfectAuxiliary :=
  if fr.HasNominal then .have
  else if (∃ d ∈ v.direction, d ≠ .place) ∨ v.phasal = some .continuation ∨
      v.gradability.isSome ∨
      (∃ θ ∈ v.slotProfile? .external, .volition ∉ θ ∧ .causation ∉ θ) ∨
      v.valency.TakesSpatial ∧ ∃ r ∈ p, r.mode.IsBounded then .be
  else .have

theorem perfectAuxiliary_mem : ∀ v ∈ allVerbs, v.perfectAuxiliaries.Nonempty →
    perfectAuxiliary v (v.valency.frames.headD .intransitive) ∈ v.perfectAuxiliaries := by
  decide

/-- *Correre* takes *essere* with a phrase that brings it to an endpoint and *avere* with *verso*
'towards', while *nuotare* keeps *avere* (§14.20). -/
example :
    perfectAuxiliary correre .intransitive (some { mode := .directional .cofinal }) = .be ∧
    perfectAuxiliary correre .intransitive (some { mode := .directional .approximative }) = .have ∧
    perfectAuxiliary nuotare .intransitive (some { mode := .directional .cofinal }) = .have := by
  decide

example : venire.participleWords.map (·.form) = ["venuto", "venuta", "venuti", "venute"] := by
  decide

example : (perfect .be).words.filterMap
    (fun w ↦ if w.form = "sono" then some (w.features .person, w.features .number) else none) =
      [(some .first, some .singular), (some .third, some .plural)] := by
  decide

example : convincere.valency.typers [che, di, a] = [di, a] ∧
    sperare.valency.typers [che, di, a] = [che, di] ∧
    volere.valency.typers [che, di, a] = [che] ∧ intendere.valency.typers [che, di, a] = [] := by
  decide

example : fare.pastParticiple = some "fatto" := rfl

end Italian.Verbs
