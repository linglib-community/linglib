/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Word.Basic
public import Linglib.Syntax.Agreement.Features

/-!
# φ-agreement between word tokens

Six of a token's features are agreement features: person, clusivity, number, gender, case, and
definiteness. A word bears the agreement features among its features, and two words agree in
φ-features when these do: compatibility and not identity of values, since controller and target
each contribute partial information, and a clash of values is a failure of unification. The
relation is not transitive, since an unspecified dimension agrees with every value, and it does
not compare case, so a pronoun agrees with an antecedent of another case.

## References

* [corbett-2006]
* [shieber-1986]
-/

@[expose] public section

/-- The agreement features among a token's features, the restriction to the six of them. -/
def Word.Features.agreement (f : Word.Features) : Agreement.Features
  | .person => f .person
  | .clusivity => f .clusivity
  | .number => f .number
  | .gender => f .gender
  | .case => f .case
  | .definiteness => f .definiteness

/-- The features that are `c` in the agreement features and `f` in the others: those of a form in
the cell `c` of a paradigm whose forms share `f`. -/
def Word.Features.withAgreement (f : Word.Features) (c : Agreement.Features) : Word.Features
  | .person => c .person
  | .clusivity => c .clusivity
  | .number => c .number
  | .gender => c .gender
  | .case => c .case
  | .definiteness => c .definiteness
  | t => f t

@[simp] theorem Word.Features.agreement_withAgreement (f : Word.Features)
    (c : Agreement.Features) : (f.withAgreement c).agreement = c := by
  funext t; cases t <;> rfl

/-- The agreement features of a word, those among its features. -/
def Word.agreement (w : Word) : Agreement.Features := Word.Features.agreement w.features

/-- Agreement between words is not transitive: underspecified *they* agrees with both *she* and
*he*, which disagree. -/
theorem Word.not_isTrans_phiCompat :
    ¬ IsTrans Word fun v w ↦ v.agreement.PhiCompat w.agreement := fun ⟨h⟩ ↦
  absurd
    (h ⟨"she", .PRON, Word.Features.of (person := some .third) (number := some .singular)
          (gender := some .Fem)⟩
       ⟨"they", .PRON, Word.Features.of (person := some .third)⟩
       ⟨"he", .PRON, Word.Features.of (person := some .third) (number := some .singular)
          (gender := some .Masc)⟩
       (by decide) (by decide))
    (by decide)

/-- Case is not a φ-feature: nominative *she* agrees with accusative *her*, which can be its
antecedent. -/
example : (⟨"she", .PRON, Word.Features.of (person := some .third) (number := some .singular)
      (gender := some .Fem) (case := some .nom)⟩ : Word).agreement.PhiCompat
    (⟨"her", .PRON, Word.Features.of (person := some .third) (number := some .singular)
      (gender := some .Fem) (case := some .acc)⟩ : Word).agreement := by
  decide

/-- Reflexivity is not an agreement feature: a reflexive-marked token agrees with an unmarked
one. -/
example : (⟨"sich", .PRON, Word.Features.of (reflex := some ())⟩ : Word).agreement.PhiCompat
    (⟨"Kind", .NOUN, .of⟩ : Word).agreement := by
  decide
