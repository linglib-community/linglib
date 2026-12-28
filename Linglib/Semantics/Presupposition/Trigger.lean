/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Init

/-!
# Presupposition triggers

We define two classifications of presupposition triggers. A trigger is *hard* or *soft* according
to whether a context can suspend its presupposition, and a factive predicate is a *true factive* or
a *semi-factive*.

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

/-- A presupposition trigger is hard or soft ([abusch-2002], [abusch-2010]). -/
inductive Hardness where
  /-- A hard trigger, such as *too*, *again* or a cleft, keeps its presupposition in a context that
  leaves it open. -/
  | hard
  /-- The presupposition of a soft trigger, such as *stop*, *know* or *win*, can be suspended in
  context. -/
  | soft
  deriving DecidableEq, Repr

/-- A factive predicate is a true factive or a semi-factive ([karttunen-1971b]). -/
inductive Factivity where
  /-- The complement of a true factive, such as *regret* or *forget*, follows even from the
  possibility of the sentence. -/
  | full
  /-- The complement of a semi-factive, such as *realize* or *discover*, follows only from the
  sentence and its negation. -/
  | semi
  deriving DecidableEq, Repr

end Presupposition
