/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Tactic.DeriveFintype

/-!
# Case

The comparative case values are the labels under which the case systems of different languages are
compared. The cases of a language are its own categories and are not these values: a language file
defines them as an inductive type and matches them to the comparative values.

## Implementation notes

A language file's type `L.Case` is matched to the values by `L.Case.label`, the value its
traditional name corresponds to, and, where the grammar lists more than the name, by
`L.Case.functions`, the functions the case marks ([haspelmath-2010], [blake-2001]). Two cases with
one label may differ in their functions, so a comparison of languages goes by the functions. The
functions a value is itself named for are `Case.functions`. Where the grammar gives its forms,
`L.Case.exponents` lists the morphs that mark a case, allomorphs, and register variants among them.
The type is for a language whose forms or functions are given; a claim about which values a
language has states the set of values, as those of `Studies/Blake1994.lean` do.

A language has a case when some word distinguishes it by form, and the other words may realize it
with the form of another case ([corbett-2008]), so a language file with paradigms proves that they
separate its cases. The hierarchies the literature places on the values are each stated where they
are used, as Blake's in `Studies/Blake1994.lean`.

The values take no side on what a case is in a grammar, on which accounts differ. Structural case
has been taken to be an unvalued tense feature of the noun phrase ([pesetsky-torrego-2007]), the
cases of Russian to be the categories N, D, V, and P ([pesetsky-2013]), and different cases to be
different amounts of syntactic structure ([caha-2009]). Such an account can still use the values as
labels. `CaseRule` serves the accounts on which case is a feature that a rule gives a value.

## References

* [blake-1994]
* [blake-2001]
* [caha-2009]
* [corbett-2008]
* [haspelmath-2010]
* [pesetsky-2013]
* [pesetsky-torrego-2007]
-/

@[expose] public section

/-- The comparative case values. -/
inductive Case where
  /-- Nominative: citation/subject case. -/
  | nom
  /-- Accusative: direct object. -/
  | acc
  /-- Genitive: possessor, nominal dependent. -/
  | gen
  /-- Dative: indirect object, recipient. -/
  | dat
  /-- Instrumental: means, instrument. -/
  | inst
  /-- Locative: static location (general). -/
  | loc
  /-- Vocative: the form of address, which marks no relation of its noun phrase to a head. -/
  | voc
  /-- Ablative: source, motion from (general). -/
  | abl
  /-- Ergative: transitive subject in ergative alignment. -/
  | erg
  /-- Absolutive: intransitive subject / transitive object in ergative
      alignment. -/
  | abs
  /-- Oblique: the non-nominative case of a system of direct and oblique cases, the form the
      adpositions govern, Blake's label for a second case of many functions ([blake-2001]
      p. 156). -/
  | obl
  /-- Partitive: partial affectedness, indeterminate quantity
      (Finnic). -/
  | part
  /-- Essive: temporary state, capacity ("as an X"). -/
  | ess
  /-- Translative: change of state ("into an X"). -/
  | transl
  /-- Comitative: accompaniment ("with X"). -/
  | com
  /-- Adessive: at/near (exterior static). -/
  | ade
  /-- Inessive: in (interior static). -/
  | ine
  /-- Illative: into (interior goal). -/
  | ill
  /-- Elative: out of (interior source). -/
  | ela
  /-- Allative: goal, motion to (general). -/
  | all
  /-- Sublative: onto (surface goal; Hungarian). -/
  | sub
  /-- Superessive: on (surface static; Hungarian). -/
  | sup
  /-- Delative: off of (surface source; Hungarian). -/
  | del
  /-- Terminative: up to a limit ("as far as X"). -/
  | ter
  /-- Temporal: at a time. -/
  | tem
  /-- Causative/causal: because of X. -/
  | caus
  /-- Benefactive: for the benefit of X. -/
  | ben
  /-- Perlative: path, motion through. -/
  | perl
  /-- Abessive/privative: without X. -/
  | abess
  /-- Purposive: the purpose of an action ("for X"). -/
  | purp
  /-- Comparative: the standard of comparison ("than X"). -/
  | cmpr
  deriving DecidableEq, Repr, Inhabited, Fintype
