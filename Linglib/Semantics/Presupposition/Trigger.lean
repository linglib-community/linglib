/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Init

/-!
# Presupposition triggers

This file defines two classifications of presupposition triggers. A trigger is hard or soft
according to whether a context can suspend its presupposition, and a factive predicate is a true
factive or a semi-factive.

## Main definitions

* `Hardness`: hard and soft triggers.
* `Factivity`: true factives and semi-factives.

## Implementation notes

There is no class for non-factive predicates. A lexical entry carries an `Option Factivity`, and
`none` means that no class is recorded.

## References

* [abusch-2002]
* [abusch-2010]
* [karttunen-1971b]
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
