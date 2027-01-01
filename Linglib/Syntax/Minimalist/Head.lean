/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.SyntacticObject.Term

/-!
# Head functions

A *head function* gives the item that heads a syntactic object, where the object has a head.
Following Marcolli, Chomsky, and Berwick, a function `h` from syntactic objects to items is a head
function if an item is the only head its own leaf can have and the head of a Merge is the head of
one of the two objects merged. An object then contains the leaf of its head.

When two syntactic objects merge, at most one of them projects. A projection relation `P` says
which: `P x y` holds when `x` projects over `y`, and it is asymmetric. The accounts of labeling
differ in this relation, and each gives a head function. A leaf heads itself, and a Merge is headed
by the head of the daughter that projects, so an object is headed by one of its leaves or by none.

## Main definitions

* `Minimalist.IsHeadFunction`: a head function on syntactic objects.
* `Minimalist.IsRaising`: a head function under which the target of raising projects.
* `Minimalist.headLeaf`: the leaf that heads an object under a projection relation.

## Main results

* `Minimalist.IsHeadFunction.leaf_le`: an object contains the leaf of its head.
* `Minimalist.IsRaising.eq_of_mul_mul`: where one of two merged objects raises, the other heads the
  result.
* `Minimalist.isHeadFunction_headLeaf`: the head a projection relation gives is a head function.

## Implementation notes

* A head function is partial, with values in `Option`: the Merge of two objects neither of which
  projects is exocentric and has no head, and an item that does not label has none either.
* A head function here is a function of the object, the same wherever the object occurs.
* In the object Internal Merge forms, the raised term keeps its lower occurrence, where Marcolli,
  Chomsky, and Berwick put a cancelled copy. The remnant has neither.
* Merge is commutative, so the head of a Merge cannot depend on an order of its daughters. The
  asymmetry of `P` is what makes the head well defined, and it leaves the Merge of an object with
  itself without a head.
* A projection relation is on objects. An account that reads the head daughter off the object a pair
  of sisters lies in, as labeling by minimal search does, gives head daughters at the positions of a
  planar object and no relation of this kind.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

open SyntacticObject

variable {α : Type*} {h : SyntacticObject α → Option α} {s : SyntacticObject α} {a : α}

/-- A head function on syntactic objects: an item is the only head of its leaf, and the head of a
Merge is the head of a daughter, the characterization of heads in
[marcolli-chomsky-berwick-2025], Lemma 1.13.7. -/
structure IsHeadFunction (h : SyntacticObject α → Option α) : Prop where
  /-- An item is the only head its leaf can have. -/
  eq_of_mem_leaf : ∀ {a b : α}, b ∈ h (leaf a) → b = a
  /-- The head of a Merge is the head of a daughter. -/
  mem_or_mem : ∀ {x y : SyntacticObject α} {a : α}, a ∈ h (x * y) → a ∈ h x ∨ a ∈ h y

namespace IsHeadFunction

/-- An object contains the leaf of its head. -/
theorem leaf_le (hh : IsHeadFunction h) (hs : a ∈ h s) : leaf a ≤ s := by
  induction s using FreeCommMagma.inductionOn with
  | of b =>
    obtain rfl := hh.eq_of_mem_leaf hs
    exact le_rfl
  | mul l r ihl ihr =>
    exact le_mul_iff.2 (.inr ((hh.mem_or_mem hs).imp ihl ihr))

end IsHeadFunction

/-- A head function is raising when Internal Merge of a term `x` of `T` gives an object headed by
the head of the remnant of `T`: it does wherever removing `x` does not change the head of `T`, and
wherever both the object formed and the remnant have heads ([marcolli-chomsky-berwick-2025],
Definition 1.15.1). -/
structure IsRaising (h : SyntacticObject α → Option α) : Prop where
  /-- A term whose removal does not change the head raises to an object with that head. -/
  eq_of_eq : ∀ {x T R : SyntacticObject α}, IsRemnant x T R → (h T).isSome → h T = h R →
    h (x * T) = h R
  /-- An object formed by raising has no head other than the head of the remnant. -/
  eq_of_isSome : ∀ {x T R : SyntacticObject α}, IsRemnant x T R → (h (x * T)).isSome →
    (h R).isSome → h (x * T) = h R

/-- Where one of two merged objects raises out of their Merge, a head of the result is the head of
the other. -/
theorem IsRaising.eq_of_mul_mul (hh : IsRaising h) {x y : SyntacticObject α}
    (hxy : (h (x * (x * y))).isSome) (hy : (h y).isSome) : h (x * (x * y)) = h y :=
  hh.eq_of_isSome (.sister y) hxy hy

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

/-- The head a projection relation gives is a head function. -/
theorem isHeadFunction_headLeaf : IsHeadFunction (headLeaf P) where
  eq_of_mem_leaf h := by simpa [eq_comm] using h
  mem_or_mem {x y a} h := by
    rw [headLeaf_mul] at h
    split_ifs at h
    · exact .inl h
    · exact .inr h
    · cases h

end Projection

end Minimalist
