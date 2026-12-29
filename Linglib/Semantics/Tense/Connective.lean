module

public import Linglib.Syntax.Category.Verb.Tense

/-!
# Temporal connectives

A *temporal connective* is a subordinator or preposition that locates the time of its host clause
relative to the time of its complement, such as *before*, *after*, *when*, *while*, *until*, and
*since*. Its lexical entry records the relation that the word lexicalizes, and the tense that its
complement takes where the word fixes one, as Japanese *mae* 'before' takes a non-past complement
under a past.

## Main definitions

* `Tense.Connective`: the lexical entry of a temporal connective.
* `Tense.Connective.Relation`: the nine relations that a connective can lexicalize.

## Implementation notes

There is one relation for each connective that Heinämäki gives an account of. An entry carries no
truth conditions, since what *before* means is contested, from the quantificational relations of
Anscombe to the reference points of Heinämäki, the branching-time analysis of Beaver and Condoravdi,
and the scalar one of Rett.

Whether an *until* word is punctual or durative, the distinction of Karttunen's two *until*s, is
contested as well, since Iatridou and Zeijlstra derive both uses from one *until*.

## References

* [heinamaki-1974]
* [karttunen-1974]
* [iatridou-zeijlstra-2021]
* [anscombe-1964]
* [beaver-condoravdi-2003]
* [rett-2020a]
-/

@[expose] public section

namespace Tense

/-- The temporal relations a connective can lexicalize, the connectives of [heinamaki-1974]. -/
inductive Connective.Relation where
  /-- The host begins, or an accomplishment ends, before the complement begins. -/
  | before
  /-- Some part of the host follows the complement. -/
  | after
  /-- The host begins immediately after the complement. -/
  | asSoonAs
  /-- The host and the complement overlap or, when neither takes time, the host follows. -/
  | when_
  /-- The host holds at every time when the complement does. -/
  | whenever
  /-- The host and a complement that takes time overlap. -/
  | while_
  /-- The host holds throughout a complement that takes time. -/
  | asLongAs
  /-- The host holds up to the complement. -/
  | until_
  /-- The host holds, or has held, in the period from the complement to the present. -/
  | since
  deriving DecidableEq, Repr

/-- A temporal connective is a subordinator or preposition relating the time of its host clause to
that of its complement. -/
structure Connective where
  /-- The surface form. -/
  form : String
  /-- The relation the connective lexicalizes. -/
  relation : Connective.Relation
  /-- The grammatical tense of the complement, where the connective fixes one. -/
  tense : Option Tense := none

end Tense
