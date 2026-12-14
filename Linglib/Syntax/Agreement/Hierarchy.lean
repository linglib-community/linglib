/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# The Agreement Hierarchy

A controller such as Russian *vrač* 'doctor' denoting a woman, or British English *committee*,
admits two agreements: syntactic agreement follows the feature value the controller is
assigned, semantic agreement its meaning. [corbett-1979] ranges the targets of agreement in
four positions, the attributive modifier, the predicate, the relative pronoun and the personal
pronoun, and claims that the likelihood of semantic agreement never decreases from one to the
next. A record of that likelihood maps each position to a degree, or to `none` where it records
nothing, and the claim is that it is monotone where it records a value: for a record `f` and any
default `d`, `MonotoneOn (fun i ↦ (f i).getD d) {i | (f i).isSome}`.

## Main definitions

* `Agreement.Position`: the four positions of the hierarchy, a chain from the attributive.
* `Agreement.Kind`: syntactic or semantic agreement, the syntactic the lesser.

## Implementation notes

* The attributive is the least position, the order in which [corbett-1991] prints the
  hierarchy; [corbett-2006] prints the same ranking with `>`, for decreasing canonicity. With
  the attributive least, the claim of the hierarchy is monotonicity.
* A record keeps `none` at a position where agreement does not apply or there are no data, since
  a value there would be a datum the source does not give. The hierarchy's claim reads the
  record with a default on the positions it records, as mathlib reads `Polynomial.degree` with
  `Polynomial.natDegree`; the default is never compared, and every result of mathlib's
  `MonotoneOn` (composition along the positions, restriction to fewer of them) applies without
  a predicate of the hierarchy's own. A record with a value everywhere is a total map, and its
  claim is `Monotone`.
* The degrees of likelihood are any order, since a source may grade them in a few degrees of
  preference or as the proportion of speakers choosing semantic agreement.

## References

* [corbett-1979]
* [corbett-1983]
* [corbett-1991]
* [corbett-2006]
-/

@[expose] public section

namespace Agreement

/-- A position of the Agreement Hierarchy ([corbett-1979]). -/
inductive Position where
  /-- The attributive modifier (French *un bon livre*). -/
  | attributive
  /-- The predicate, a finite verb or a predicate adjective (Russian *kniga interesna*). -/
  | predicate
  /-- The relative pronoun (German *der ~ die ~ das*). -/
  | relativePronoun
  /-- The personal pronoun (English *he ~ she ~ it*). -/
  | personalPronoun
  deriving DecidableEq, Repr, Inhabited, Fintype

/-- The Agreement Hierarchy as a chain:
`attributive < predicate < relativePronoun < personalPronoun`. -/
instance : LinearOrder Position := LinearOrder.lift' Position.ctorIdx (by decide)

/-- Whether an agreement form follows the feature value the controller is assigned or the
controller's meaning. -/
inductive Kind where
  | syntactic
  | semantic
  deriving DecidableEq, Repr, Fintype

/-- Syntactic agreement lies below semantic agreement, so that a map to agreements is
monotone when it never trades semantic agreement for syntactic. -/
instance : LinearOrder Kind := LinearOrder.lift' Kind.ctorIdx (by decide)

end Agreement
