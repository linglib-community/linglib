/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Person.Valued
public import Linglib.Syntax.Category.Pronoun.ProForm

/-!
# Demonstrative pronouns

A *demonstrative pronoun* is a proform with deictic content, the person feature value of the
referents in whose vicinity it locates its referent. English *this* is [+speaker] and *that*
[−speaker]. Catalan *aquest* is [+participant] and *aquell* [−participant]. Latin *hic*, *iste*, and
*ille* are [+speaker], [+addressee], and [−participant]. French *celui*, which enters no deictic
opposition without a locative, has no deictic content.

As a proform a demonstrative has a general term and its word classes. English *this* is a determiner
in *this book* and a pronoun alone, and *here*, *then*, and *thus* have the place, time, and manner
categories. Where the forms differ, as Japanese *kono* before a noun and *kore* alone do, each is a
demonstrative of one word class.

## Main definitions

* `DemonstrativePronoun`: the lexical entry of a demonstrative.

## Implementation notes

* A degree of distance, as the medial term of a distance-oriented system has, is not recorded.
* German *der*, *die*, and *das*, traditionally called demonstrative pronouns, encode no deixis on
  Patel-Grosz and Grosz's analysis and are personal pronouns here.
* That *this* is a determiner before a noun and a pronoun alone follows Bhat.

## References

* [harbour-2016]
* [terenghi-2023]
* [patel-grosz-grosz-2017]
* [bhat-2004]
* [tsujimura-2014]
-/

@[expose] public section

/-- A demonstrative pronoun is a `ProForm` with its deictic content, the person feature value of
the referents in whose vicinity it locates its referent. -/
@[ext]
structure DemonstrativePronoun extends ProForm where
  /-- The deictic content, none for a form that enters no deictic contrast. -/
  deixis : Option Person.ValuedFeature

instance : DecidableEq DemonstrativePronoun :=
  fun _ _ ↦ decidable_of_iff _ DemonstrativePronoun.ext_iff.symm
