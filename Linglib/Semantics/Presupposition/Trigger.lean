module

public import Mathlib.Init

/-!
# Presupposition triggers

A presupposition trigger is an expression whose sentences are true or false only where some
proposition, its presupposition, holds. This file defines the classifications of triggers that
lexical entries record. Abusch divides triggers into hard ones, whose presupposition resists
suspension, and soft ones, whose presupposition a context can suspend. Karttunen divides the
factive predicates into true factives and semi-factives.

## Main definitions

* `Presupposition.Hardness`: hard and soft triggers.
* `Presupposition.Factivity`: true factives and semi-factives.

## Implementation notes

The entry of a clause-embedding predicate records its factivity class where a source gives one,
and nothing otherwise: there is no class for a non-factive, so an entry without a class is not
counted as one. Whether a predicate is a trigger is derived, not recorded. What a predicate does
with the presuppositions of its complement is not recorded on its entry. It follows from the
predicate's semantics: a factive, an aspectual or an implicative passes them on unchanged, and an
attitude verb makes its report presuppose that the holder believes them, as Karttunen and Heim
argue.

## References

* [abusch-2002]
* [abusch-2010]
* [karttunen-1971b]
* [karttunen-1974-presupposition]
* [heim-1992]
-/

@[expose] public section

namespace Presupposition

/-- Whether a presupposition trigger is hard or soft, in the classification of [abusch-2002] and
[abusch-2010]. The presupposition of a hard trigger, *too*, *also*, *again* or a cleft, resists
suspension, and that of a soft trigger, *stop*, *know* or *win*, is suspended in a context that
leaves it open. -/
inductive Hardness where
  /-- A trigger whose presupposition a context that leaves it open does not suspend. -/
  | hard
  /-- A trigger whose presupposition can be suspended in context. -/
  | soft
  deriving DecidableEq, Repr

/-- The factivity class of a predicate ([karttunen-1971b]). -/
inductive Factivity where
  /-- A true factive such as *regret* or *forget*, whose complement follows even from the
  possibility of the sentence. -/
  | full
  /-- A semi-factive such as *realize* or *discover*, whose complement follows from the sentence
  and its negation only. -/
  | semi
  deriving DecidableEq, Repr

end Presupposition
