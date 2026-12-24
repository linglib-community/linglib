/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Tree.Basic
public import Linglib.Syntax.Skeleton

/-!
# The bare structure of a constituency tree

A constituency tree gives interpretation its words in their constituency and order, the indices
of its moved phrases, and which of its nodes are islands. A terminal is a leaf, a trace a leaf
that is its index, a binder the index over its body, a non-branching node its daughter, and a
binary node a plain node or, at a category that is an island, an island.

## References

* [bumford-charlow-2026]
* [heim-kratzer-1998]
-/

@[expose] public section

namespace PhraseStructure.Tree

open Interpreter

variable {C L : Type}

/-- The bare structure of a tree, with the categories `island` holds of as islands: its leaves are
words and trace indices, and it has none if a phrase has no daughter or more than two. -/
def skeleton (t : Tree C L) (island : C → Bool := fun _ ↦ false) :
    Option (Skeleton Node (L ⊕ ℕ)) :=
  match t with
  | .terminal _ w => some (.word w)
  | .trace n _ => some (.tr n)
  | .bind n _ body => (body.skeleton island).map (.binder n)
  | .phrase _ _ (t :: []) => t.skeleton island
  | .phrase c _ (t₁ :: t₂ :: []) => do
    let s₁ ← t₁.skeleton island
    let s₂ ← t₂.skeleton island
    pure (.binary (if island c then .island else .branch) s₁ s₂)
  | _ => none

variable {island : C → Bool} {c : C} {k : PhraseKind} {t₁ t₂ : Tree C L}
  {s : Skeleton Node (L ⊕ ℕ)}

/-- The bare structure of a binary phrase is the binary node over those of its daughters. -/
theorem skeleton_phrase_binary_eq_some_iff :
    (phrase c k [t₁, t₂]).skeleton island = some s ↔
      ∃ s₁ s₂, t₁.skeleton island = some s₁ ∧ t₂.skeleton island = some s₂ ∧
        .binary (if island c then .island else .branch) s₁ s₂ = s := by
  rw [skeleton]
  cases t₁.skeleton island <;> cases t₂.skeleton island <;> simp

end PhraseStructure.Tree
