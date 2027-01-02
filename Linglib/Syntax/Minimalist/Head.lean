/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.Workspace.Merge

/-!
# The head of a syntactic object

When two syntactic objects merge, at most one of them projects. A projection relation `P` says
which: `P x y` holds when `x` projects over `y`, and it is asymmetric. The accounts of labeling
differ in this relation, and each gives the objects it covers a head. A leaf heads itself, and a
Merge is headed by the head of the daughter that projects, so an object is headed by one of its
leaves or by none.

## Main definitions

* `Minimalist.headLeaf`: the item that heads an object under a projection relation.
* `Minimalist.IsRaising`: heads under which the target of raising projects.

## Main results

* `Minimalist.IsRaising.eq_of_mul_mul`: where one of two merged objects raises, the other heads the
  result.

## Implementation notes

* The head is partial, with values in `Option`: the Merge of two objects neither of which projects
  is exocentric and has no head.
* The head here is an item, the same wherever the object occurs. The head function of Marcolli,
  Chomsky, and Berwick, which sends the vertices of one tree to its leaves, is
  `PhraseStructure.IsHeadFunction`, and `PlanarSyntacticObject/Head.lean` gives the one that a
  projection relation induces.
* In the object formed by raising, the raised term keeps its lower occurrence, where Marcolli,
  Chomsky, and Berwick put a cancelled copy. This is Internal Merge with the residue
  `Minimalist.Residue.copy` of `Workspace/Cut.lean`. The remnant, what is left under deletion, has
  neither.
* Merge is commutative, so the head of a Merge cannot depend on an order of its daughters. The
  asymmetry of `P` is what makes the head well defined, and it leaves the Merge of an object with
  itself without a head.
* A projection relation is on objects. An account that reads the head daughter off the object a pair
  of sisters lies in, as labeling by minimal search does, gives a head function on the positions of
  a planar object and no relation of this kind.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

open SyntacticObject

variable {α : Type*} {h : SyntacticObject α → Option α}

/-- A head function is raising when Internal Merge of a term `x` of `T` gives an object headed by
the head of the remnant of `T`: it does wherever removing `x` does not change the head of `T`, and
wherever both the object formed and the remnant have heads ([marcolli-chomsky-berwick-2025],
Definition 1.15.1). -/
structure IsRaising (h : SyntacticObject α → Option α) : Prop where
  /-- A term whose removal does not change the head raises to an object with that head. -/
  eq_of_eq : ∀ {x T R : SyntacticObject α}, IsCut .deletion {x} T R → (h T).isSome → h T = h R →
    h (x * T) = h R
  /-- An object formed by raising has no head other than the head of the remnant. -/
  eq_of_isSome : ∀ {x T R : SyntacticObject α}, IsCut .deletion {x} T R → (h (x * T)).isSome →
    (h R).isSome → h (x * T) = h R

/-- Where one of two merged objects raises out of their Merge, a head of the result is the head of
the other. -/
theorem IsRaising.eq_of_mul_mul (hh : IsRaising h) {x y : SyntacticObject α}
    (hxy : (h (x * (x * y))).isSome) (hy : (h y).isSome) : h (x * (x * y)) = h y :=
  hh.eq_of_isSome (isCut_deletion_mul x y) hxy hy

/-! ### The head a projection relation gives -/

section Projection

variable (P : SyntacticObject α → SyntacticObject α → Prop) [DecidableRel P]
  [Std.Asymm P]

/-- The leaf that heads an object, where `P x y` says that `x` projects over `y`: a leaf heads
itself, and a Merge is headed by the head of the daughter that projects. -/
def headLeaf : SyntacticObject α → Option α :=
  FreeCommMagma.elim some (fun l r a b ↦ if P l r then a else if P r l then b else none)
    fun l r a b ↦ by
      by_cases h : P l r
      · simp [h, Std.Asymm.asymm _ _ h]
      · simp [h]

@[simp] theorem headLeaf_of (x : α) : headLeaf P (FreeCommMagma.of x) = some x := rfl

theorem headLeaf_mul (l r : SyntacticObject α) :
    headLeaf P (l * r) = if P l r then headLeaf P l else if P r l then headLeaf P r else none :=
  FreeCommMagma.elim_mul _ _ _ l r

/-- No object merged with itself has a head. -/
@[simp] theorem headLeaf_mul_self (x : SyntacticObject α) : headLeaf P (x * x) = none := by
  have hx : ¬ P x x := fun h ↦ Std.Asymm.asymm x x h h
  simp [headLeaf_mul, hx]

end Projection

end Minimalist
