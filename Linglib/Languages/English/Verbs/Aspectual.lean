module

public import Linglib.Languages.English.Verbs.Basic

/-!
# English aspectual verbs

The English aspectual verbs *stop*, *quit*, *start*, *begin*, *continue*, and *keep* take a
complement denoting the event whose phase they assert and presuppose the adjacent phase.

## References

* [levin-1993]
-/

@[expose] public section

namespace English.Verbs

open ArgumentStructure Aspect Data.VerbClasses

/-! ### Change of State -/

/-- *stop* is a phasal verb of cessation, presupposing that the activity was going on. -/
def stop : Verb where
  morphs := [.root "stop"]
  levin := some Levin1993.Index.stop
  valency := .of
    [(ArgumentFrame.gerund, [0, 1]),
     (ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1])]
    (controllers := [some 0])
  phasal := some .cessation

/-- *quit* is a phasal verb of cessation. -/
def quit : Verb where
  morphs := [.root "quit"]
  levin := some Levin1993.Index.quit
  past := "quit"
  valency := .of
    [(ArgumentFrame.gerund, [0, 1]),
     (ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1])]
    (controllers := [some 0])
  phasal := some .cessation

/-- *start* is a phasal verb of inception, presupposing that the activity was not going on. -/
def start : Verb where
  morphs := [.root "start"]
  levin := some Levin1993.Index.start
  valency := .of
    [(ArgumentFrame.gerund, [0, 1]),
     (ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1])]
    (controllers := [some 0])
  phasal := some .inception

/-- *begin* is a phasal verb of inception, raising into its subject before an infinitive (*the
bridge began to tremble*). -/
def begin_ : Verb where
  morphs := [.root "begin"]
  levin := some Levin1993.Index.begin
  past := "began"
  pastPart := "begun"
  doubling := true
  valency := .ofLinks
    [(ArgumentFrame.gerund, [some 0, some 1]),
     (ArgumentFrame.np, [some 0, some 1]),
     (ArgumentFrame.intransitive, [some 1]),
     (toInfinitive, [none, some 1])]
    (controls := [some .external, none, none, some .external])
  phasal := some .inception

/-- *continue* is a phasal verb of continuation, presupposing that the activity was going on. -/
def continue_ : Verb where
  morphs := [.root "continue"]
  levin := some Levin1993.Index.«continue»
  valency := .of
    [(ArgumentFrame.gerund, [0, 1]),
     (ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1])]
    (controllers := [some 0])
  phasal := some .continuation

/-- *keep* is a phasal verb of continuation. -/
def keep : Verb where
  morphs := [.root "keep"]
  levin := some Levin1993.Index.keep
  past := "kept"
  valency := .of
    [(ArgumentFrame.gerund, [0, 1]),
     (ArgumentFrame.np, [0, 1]),
     (ArgumentFrame.intransitive, [1])]
    (controllers := [some 0])
  phasal := some .continuation

end English.Verbs
