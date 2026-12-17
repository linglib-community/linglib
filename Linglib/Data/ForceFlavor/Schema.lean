module

public import Mathlib.Tactic.DeriveFintype

/-!
# The dataset of force-flavor combinations

The Cross-linguistic Dataset of Force-Flavor Combinations in Modal Elements records, for modal
expressions of 24 languages, which combinations of a modal force and a modal flavor each can
express. Its judgments come from translation in context: a speaker translated an English modal
sentence so as to suit a context that fixes a force and a flavor, and was sometimes asked whether
another expression would do. An [expression](##Data.ForceFlavor.Expression) carries its
[judgments](##Data.ForceFlavor.Judgments) in positive and in negative contexts. The generated
modules beside this one hold the expressions of one language each.

## Implementation notes

* Most combinations of the dataset are undetermined, marked `?`: no speaker produced the
  expression for them and none was asked. They are left out of both lists of a `Judgments`, so
  that a combination in neither list is one without evidence, not one the expression lacks.
* The dataset has a row for each inflected form of some expressions. A combination is accepted
  when it is accepted of some form, and rejected when it is rejected of some form, so that a few
  combinations are both.
* Each language was elicited from one speaker.

## References

* [uegaki-etal-2025]
-/

@[expose] public section

namespace Data.ForceFlavor

/-- The `force` column. In negative contexts `strong` is non-necessity and `weak` impossibility. -/
inductive Force where
  | strong
  | weakNecessity
  | weak
  deriving DecidableEq, Repr, Fintype

/-- The `flavor` column. -/
inductive Flavor where
  | epistemic
  | deontic
  | teleological
  | circumstantial
  | bouletic
  deriving DecidableEq, Repr, Fintype

/-- The judgments of an expression in contexts of one polarity, by the `can_express` column. A
combination in neither list is undetermined. -/
structure Judgments where
  /-- The combinations the expression can express, marked `1`. -/
  accepted : List (Force × Flavor) := []
  /-- The combinations the expression cannot express, marked `0`. -/
  rejected : List (Force × Flavor) := []
  deriving DecidableEq, Repr

/-- An expression of the dataset, a modal word, affix or construction. -/
structure Expression where
  /-- The `expression` column, the transcription. -/
  form : String
  /-- The judgments in positive contexts, of necessity, weak necessity and possibility. -/
  positive : Judgments := {}
  /-- The judgments in negative contexts, of non-necessity and impossibility. -/
  negative : Judgments := {}
  deriving DecidableEq, Repr

end Data.ForceFlavor
