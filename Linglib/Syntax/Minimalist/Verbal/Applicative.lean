/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Init

/-!
# Applicative heads

This file defines the applicative heads, which introduce applied arguments such as benefactives,
recipients and affected datives. Pylkkänen distinguishes a high applicative, relating the applied
argument to the event, from a low one, relating it to the theme as its recipient or its source, and
Cuervo adds a low applicative of static possession.

## Main definitions

* `Minimalist.Appl.LowRelation`: the relations a low applicative establishes.
* `Minimalist.Appl.Head`: the high and low applicative heads.

## References

* [pylkkanen-2008]
* [cuervo-2003]
-/

@[expose] public section

namespace Minimalist.Appl

/-! ### Applicative heads -/

/-- The relation a low applicative establishes between the applied argument and the theme: a
transfer to a recipient or from a source, or static possession. -/
inductive LowRelation where
  | recipient
  | source
  | possessor
  deriving DecidableEq, Repr

/-- An applicative head is high, relating the applied argument to the eventuality its complement
describes, or low, relating it to the theme. -/
inductive Head where
  | high
  | low (relation : LowRelation)
  deriving DecidableEq, Repr

end Minimalist.Appl
