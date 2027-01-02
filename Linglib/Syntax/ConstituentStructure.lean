/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# Constituent structures

The constituent structure of an expression is its words and how they are grouped: a leaf, or a node
over one constituent or two. It has no syntactic categories, and the label of a node says only what
interpretation reads there, that it is an island or the index of a moved phrase. A syntactic theory
says which constituent structures its objects have, and an interpreter reads meanings off them, so
that neither needs the other's definitions.

## Main definitions

* `ConstituentStructure`: a constituent structure over node labels and leaves.
* `Interpreter.Node`: the labels a constituency tree gives its nodes, a plain node, an island,
  or the index of a moved phrase.
* `ConstituentStructure.word`, `ConstituentStructure.tr`, `ConstituentStructure.bin`,
  `ConstituentStructure.binder`: the constituent structures over words and trace indices.

## References

* [bumford-charlow-2026]
* [heim-kratzer-1998]
-/

@[expose] public section

universe v w

/-- A constituent structure over node labels `N` and leaves `L` is a leaf, or a labelled node over
one constituent or two. -/
inductive ConstituentStructure (N : Type v) (L : Type w) : Type (max v w)
  /-- A leaf. -/
  | leaf (x : L) : ConstituentStructure N L
  /-- A unary node. -/
  | unary (n : N) (s : ConstituentStructure N L) : ConstituentStructure N L
  /-- A binary node. -/
  | binary (n : N) (s₁ s₂ : ConstituentStructure N L) : ConstituentStructure N L

/-- What the semantics reads off a node of the syntax: a plain branching node, an island, or the
index a moved phrase leaves. -/
inductive Interpreter.Node (ι : Type := ℕ) where
  /-- A plain node. -/
  | branch
  /-- An island for continuations. -/
  | island
  /-- The index `n` of a moved phrase. -/
  | index (n : ι)
  deriving DecidableEq, Repr

namespace ConstituentStructure

open Interpreter

/-! ### Structures over words and traces -/

variable {L : Type w} {ι : Type}

/-- `word w` is the word `w`. -/
@[match_pattern] abbrev word (w : L) : ConstituentStructure (Node ι) (L ⊕ ι) := .leaf (.inl w)

/-- `tr n` is the trace of index `n`. -/
@[match_pattern] abbrev tr (n : ι) : ConstituentStructure (Node ι) (L ⊕ ι) := .leaf (.inr n)

/-- `bin s₁ s₂` is the plain binary node over `s₁` and `s₂`. -/
@[match_pattern] abbrev bin (s₁ s₂ : ConstituentStructure (Node ι) (L ⊕ ι)) :
    ConstituentStructure (Node ι) (L ⊕ ι) :=
  .binary .branch s₁ s₂

/-- `binder n s` is the binder of index `n` over `s`. -/
@[match_pattern] abbrev binder (n : ι) (s : ConstituentStructure (Node ι) (L ⊕ ι)) :
    ConstituentStructure (Node ι) (L ⊕ ι) :=
  .unary (.index n) s

end ConstituentStructure

/-! ### Bracket notation

`tree%` writes a structure in brackets: `[x y]` is the binary node over `x` and `y`, `[λ n x]` the
binder of the numeral `n` over `x`, `[λ (i) x]` the binder of any index `i`, a bare identifier `w`
the word `.w`, `⟨e⟩` the word `e`, and `(t)` the structure `t`, such as a trace `(.tr n)`. It
expands to `.word`, `.bin`, and `.binder`, so the expected type says whether it is a constituent
structure or a constituency tree without categories. -/

/-- The syntax of `tree%`. -/
declare_syntax_cat phraseTree

syntax ident : phraseTree
syntax "⟨" term "⟩" : phraseTree
syntax "(" term ")" : phraseTree
syntax "[" phraseTree phraseTree "]" : phraseTree
syntax "[" "λ" num phraseTree "]" : phraseTree
syntax "[" "λ" "(" term ")" phraseTree "]" : phraseTree

/-- A structure in bracket notation. -/
syntax "tree%" phraseTree : term

macro_rules
  | `(tree% $w:ident) => `(.word (.$w:ident))
  | `(tree% ⟨$e⟩) => `(.word $e)
  | `(tree% ($t)) => `($t)
  | `(tree% [$x $y]) => `(.bin (tree% $x) (tree% $y))
  | `(tree% [λ $n:num $x]) => `(.binder $n (tree% $x))
  | `(tree% [λ ($n) $x]) => `(.binder $n (tree% $x))
