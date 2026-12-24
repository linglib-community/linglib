/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# Bare structures

A bare structure is what a syntactic object hands to interpretation: its terminals in their
constituency and order, with a label at each node. A syntactic theory says what the bare
structure of its objects is, and an interpreter reads meanings off it, so that neither needs
the other's definitions.

## Main definitions

* `Interpreter.Skeleton`: a bare structure over node labels and leaves.
* `Interpreter.Node`: the labels a constituency tree gives its nodes, a plain node, an island,
  or the index of a moved phrase.
* `Interpreter.Skeleton.word`, `Interpreter.Skeleton.tr`, `Interpreter.Skeleton.bin`,
  `Interpreter.Skeleton.binder`: the bare structures over words and trace indices.

## References

* [bumford-charlow-2026]
* [heim-kratzer-1998]
-/

@[expose] public section

universe v w

namespace Interpreter

/-- A bare structure over node labels `N` and leaves `L`: what a type-driven interpreter asks of
the syntax. -/
inductive Skeleton (N : Type v) (L : Type w) : Type (max v w)
  /-- A leaf. -/
  | leaf (x : L) : Skeleton N L
  /-- A unary node. -/
  | unary (n : N) (s : Skeleton N L) : Skeleton N L
  /-- A binary node. -/
  | binary (n : N) (s₁ s₂ : Skeleton N L) : Skeleton N L

/-- What the semantics reads off a node of the syntax: a plain branching node, an island, or the
index a moved phrase leaves. -/
inductive Node where
  /-- A plain node. -/
  | branch
  /-- An island for continuations. -/
  | island
  /-- The index `n` of a moved phrase. -/
  | index (n : ℕ)
  deriving DecidableEq, Repr

namespace Skeleton

/-! ### Structures over words and traces -/

variable {L : Type w}

/-- `word w` is the word `w`. -/
@[match_pattern] abbrev word (w : L) : Skeleton Node (L ⊕ ℕ) := .leaf (.inl w)

/-- `tr n` is the trace of index `n`. -/
@[match_pattern] abbrev tr (n : ℕ) : Skeleton Node (L ⊕ ℕ) := .leaf (.inr n)

/-- `bin s₁ s₂` is the plain binary node over `s₁` and `s₂`. -/
@[match_pattern] abbrev bin (s₁ s₂ : Skeleton Node (L ⊕ ℕ)) : Skeleton Node (L ⊕ ℕ) :=
  .binary .branch s₁ s₂

/-- `binder n s` is the binder of index `n` over `s`. -/
@[match_pattern] abbrev binder (n : ℕ) (s : Skeleton Node (L ⊕ ℕ)) : Skeleton Node (L ⊕ ℕ) :=
  .unary (.index n) s

end Skeleton

end Interpreter

/-! ### Bracket notation

`tree%` writes a structure in brackets: `[x y]` is the binary node over `x` and `y`, `[λ n x]` the
binder of index `n` over `x`, a bare identifier `w` the word `.w`, `⟨e⟩` the word `e`, and `(t)` the
structure `t`, such as a trace `(.tr n)`. It expands to `.word`, `.bin` and `.binder`, so the
expected type says whether it is a bare structure or a constituency tree without categories. -/

/-- The syntax of `tree%`. -/
declare_syntax_cat phraseTree

syntax ident : phraseTree
syntax "⟨" term "⟩" : phraseTree
syntax "(" term ")" : phraseTree
syntax "[" phraseTree phraseTree "]" : phraseTree
syntax "[" "λ" num phraseTree "]" : phraseTree

/-- A structure in bracket notation. -/
syntax "tree%" phraseTree : term

macro_rules
  | `(tree% $w:ident) => `(.word (.$w:ident))
  | `(tree% ⟨$e⟩) => `(.word $e)
  | `(tree% ($t)) => `($t)
  | `(tree% [$x $y]) => `(.bin (tree% $x) (tree% $y))
  | `(tree% [λ $n $x]) => `(.binder $n (tree% $x))
