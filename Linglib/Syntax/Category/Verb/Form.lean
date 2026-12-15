/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Tactic.DeriveFintype

/-!
# Verb forms

A verb form is finite, or one of the nonfinite forms: the infinitive, the participle, a verbal
adjective, and the converb, a verbal adverb. Which forms carry tense differs between languages. Of
the six forms of an English lexical verb, [huddleston-pullum-2002] class the preterite and the two
present tense forms as primary and the plain form, the gerund-participle and the past participle as
secondary. A Bulgarian verb form is specified for tense exactly when it is indicative or a
participle [stump-2001]. A participle is present or past, as the names of the two English
participles have it, and its kind is stated apart from its verb form.

## Main definitions

* `VerbForm`: the finite form and the nonfinite forms of a verb.
* `Participle`: the kinds of participle, present and past.

## Implementation notes

The kind of a participle is a value of its own rather than a refinement of the verb form, so that
a gloss marking a participle without its kind, as the Leipzig label `PTCP` does, states the verb
form and nothing more. The participle in *-ing* is the present participle of the traditional
grammars and the gerund-participle of [huddleston-pullum-2002], who merge it with the gerund.

## References

* [huddleston-pullum-2002]
* [stump-2001]
-/

@[expose] public section

/-- The forms of a verb by finiteness. -/
inductive VerbForm where
  | finite
  | infinitive
  | participle
  | converb
  deriving DecidableEq, Repr, Inhabited, Fintype

/-- The kinds of participle. -/
inductive Participle where
  | present
  | past
  deriving DecidableEq, Repr, Inhabited, Fintype
