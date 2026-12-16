/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Nat.Notation
public import Linglib.Syntax.Minimalist.Category

/-!
# Lexical items

The leaves of syntactic objects are drawn from `SO₀`, the lexical items and syntactic features. A
lexical item is a category with its phonological form, and a token of it is the item with the index
that tells its tokens apart. Syntactic features are elements of `SO₀` beside the items. The
syntactic objects of a derivation have tokens for leaves.

## Main definitions

* `Minimalist.LexicalItem`, `Minimalist.LexicalItem.Token`

## References

* [marcolli-chomsky-berwick-2025], §1.1 (Definition 1.1.1)
-/

@[expose] public section

namespace Minimalist

/-- A lexical item is a category with a phonological form, empty for a silent item. -/
structure LexicalItem where
  /-- The category. -/
  cat : Cat
  /-- The phonological form, empty for a silent item. -/
  phonForm : String
  deriving Repr, DecidableEq

/-- A token of a lexical item. Syntactic objects are compared as values, so two occurrences of
one item, the two *the*s of a transitive clause, are different leaves only through their tokens;
the index tells apart the tokens of one item, and tokens of different items differ anyway. -/
structure LexicalItem.Token where
  /-- The lexical item. -/
  item : LexicalItem
  /-- The index among the tokens of `item`. -/
  id : ℕ
  deriving Repr, DecidableEq

end Minimalist
