/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Tree.Basic
public import Linglib.Syntax.ConstituentStructure

/-!
# The constituent structure of a phrase structure tree

Forgetting the categories of a phrase structure tree leaves its words and how they are grouped, the
indices of its moved phrases, and which of its nodes are islands. A terminal is a leaf, a trace a
leaf that is its index, a binder the index over its body, a non-branching node its daughter, and a
binary node a plain node or, at a category that is an island, an island.

## References

* [bumford-charlow-2026]
* [heim-kratzer-1998]
-/

@[expose] public section

namespace PhraseStructure.Tree

open Interpreter

variable {C L : Type}

/-- The constituent structure of a tree, with the categories `island` holds of as islands: its
leaves are words and trace indices, and it has none if a phrase has no daughter or more than
two. -/
def toConstituentStructure? (t : Tree C L) (island : C → Bool := fun _ ↦ false) :
    Option (ConstituentStructure Node (L ⊕ ℕ)) :=
  match t with
  | .terminal _ w => some (.word w)
  | .trace n _ => some (.tr n)
  | .bind n _ body => (body.toConstituentStructure? island).map (.binder n)
  | .phrase _ _ (t :: []) => t.toConstituentStructure? island
  | .phrase c _ (t₁ :: t₂ :: []) => do
    let s₁ ← t₁.toConstituentStructure? island
    let s₂ ← t₂.toConstituentStructure? island
    pure (.binary (if island c then .island else .branch) s₁ s₂)
  | _ => none

variable {island : C → Bool} {c : C} {k : PhraseKind} {t₁ t₂ : Tree C L}
  {s : ConstituentStructure Node (L ⊕ ℕ)}

/-- The constituent structure of a binary phrase is the binary node over those of its daughters. -/
theorem toConstituentStructure?_phrase_binary_eq_some_iff :
    (phrase c k [t₁, t₂]).toConstituentStructure? island = some s ↔
      ∃ s₁ s₂, t₁.toConstituentStructure? island = some s₁ ∧
        t₂.toConstituentStructure? island = some s₂ ∧
        .binary (if island c then .island else .branch) s₁ s₂ = s := by
  rw [toConstituentStructure?]
  cases t₁.toConstituentStructure? island <;> cases t₂.toConstituentStructure? island <;> simp

end PhraseStructure.Tree
