/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Prosody.Domination
public import Linglib.Phonology.OptimalityTheory.Alignment

/-!
# Match constraints

Selkirk's *Match constraints* relate the constituents of a syntactic representation to those of a
prosodic one. Match(α, π) requires that the left and right edges of each constituent of the
syntactic category α be the left and right edges of a constituent of the prosodic category π, and
Match(π, α) requires the converse. A constituent structure over a string is the family of spans its
constituents cover, so a syntactic input enters as the spans of its constituents of a category and a
prosodic candidate as the spans of its nodes at a level. Match(α, π) counts the α-spans that are the
span of no π-node and Match(π, α) the π-nodes whose span is no α-span. They are MAX and DEP on the
relation of sharing both edges, where alignment at one edge is MAX or DEP on the relation of sharing
that edge.

Match(α, π) is satisfied if and only if every α-span is the span of a π-node. A candidate that
satisfies it for a family in which one span properly contains another has a π-node dominating a
π-node, so a layered candidate cannot satisfy both it and Nonrecursivity at π. The constraints thus
carry the recursion of syntactic phrases into prosodic structure.

## Main definitions

* `Prosody.syntaxProsodyMatch`, `Prosody.prosodySyntaxMatch`: the constraints Match(α, π) and
  Match(π, α).

## Main results

* `Prosody.syntaxProsodyMatch_eq_zero_iff`: when Match(α, π) is satisfied.
* `Prosody.nonrecursivity_ne_zero_of_syntaxProsodyMatch_eq_zero`: a layered candidate that satisfies
  it for nested spans violates Nonrecursivity.

## Implementation notes

The syntactic family is a list of spans, not a tree, so the constraints read any syntactic
representation, a phrase-structure tree or a morphological word, once the spans of its constituents
are given in the terminals of the candidate. A span is a `NonemptyInterval ℕ` of cuts of the
frontier, as `RoseTree.spans` gives them, so that a constituent within another is `≤`. The list
keeps multiplicity, so a φ recursively over a φ of the same span is counted twice.

The constraints are assessed categorically, one violation for a constituent with no constituent of
the same span, as [elfner-2012] states Match Phrase. [ito-mester-2019] replace them by MAX and DEP
on a correspondence between syntactic and prosodic constituents that a constituent satisfies by
having a correspondent of any span, and leave the coincidence of edges to alignment; those are
`Correspondence.maxViol` and `Correspondence.depViol` of a correspondence the candidate carries, and
are not the constraints of this file.

## References

* [selkirk-2011]
* [elfner-2012]
* [ito-mester-2019]
-/

@[expose] public section

namespace Prosody

open OptimalityTheory

variable {α : List (NonemptyInterval ℕ)} {π : Level}
  {t : Tree}

/-- **Match(α, π)** ([selkirk-2011]): one violation for each span of the syntactic family `α`
that is the span of no `π`-node. -/
def syntaxProsodyMatch (α : List (NonemptyInterval ℕ)) (π : Level) :
    Constraint (Tree) :=
  fun t ↦ (Correspondence.ofSpans (edgesCoincide .left .left ⊓ edgesCoincide .right .right) α.get
    (levelSpans π t).get).maxViol

/-- **Match(π, α)** ([selkirk-2011]): one violation for each `π`-node whose span is the span of no
constituent of the syntactic family `α`. -/
def prosodySyntaxMatch (π : Level) (α : List (NonemptyInterval ℕ)) :
    Constraint (Tree) :=
  fun t ↦ (Correspondence.ofSpans (edgesCoincide .left .left ⊓ edgesCoincide .right .right) α.get
    (levelSpans π t).get).depViol

theorem syntaxProsodyMatch_eq_zero_iff :
    syntaxProsodyMatch α π t = 0 ↔ ∀ x ∈ α, x ∈ levelSpans π t := by
  simp only [syntaxProsodyMatch, Correspondence.maxViol_ofRel_get_eq_zero_iff,
    relation_mem_edgesCoincide_inf, exists_eq_right']

theorem prosodySyntaxMatch_eq_zero_iff :
    prosodySyntaxMatch π α t = 0 ↔ ∀ x ∈ levelSpans π t, x ∈ α := by
  simp only [prosodySyntaxMatch, Correspondence.depViol, Correspondence.inv_ofRel,
    Correspondence.maxViol_ofRel_get_eq_zero_iff, relation_mem_edgesCoincide_inf, exists_eq_right]

/-- **Match carries nesting into recursion**: a candidate satisfying Match(α, π) for a family in
which one span properly contains another has a `π`-node dominating a `π`-node. -/
theorem not_noLevelRecursion_of_syntaxProsodyMatch_eq_zero {x y : NonemptyInterval ℕ}
    (h : syntaxProsodyMatch α π t = 0) (hx : x ∈ α) (hy : y ∈ α) (hxy : x < y) :
    ¬NoLevelRecursion π t := fun hn ↦
  hn.not_lt_of_mem_levelSpans (syntaxProsodyMatch_eq_zero_iff.1 h x hx)
    (syntaxProsodyMatch_eq_zero_iff.1 h y hy) hxy

/-- A layered candidate satisfying Match(α, π) for a family in which one span properly contains
another violates Nonrecursivity at `π`. -/
theorem nonrecursivity_ne_zero_of_syntaxProsodyMatch_eq_zero {x y : NonemptyInterval ℕ}
    (hl : layeredness t = 0) (h : syntaxProsodyMatch α π t = 0) (hx : x ∈ α) (hy : y ∈ α)
    (hxy : x < y) : nonrecursivity π t ≠ 0 := fun hn ↦
  not_noLevelRecursion_of_syntaxProsodyMatch_eq_zero h hx hy hxy ((noLevelRecursion_iff hl).2 hn)

-- A coordination of three words whose last two form a phrase: the φ over a φ matches both
-- phrases, the flat φ leaves the inner phrase unmatched, and the φ over the first two words is
-- the span of no phrase.
example : syntaxProsodyMatch [⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩] .ph
    (Tree.ph [.om [.σ], .ph [.om [.σ], .om [.σ]]]) = 0 := by
  decide
example : syntaxProsodyMatch [⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩] .ph
    (Tree.ph [.om [.σ], .om [.σ], .om [.σ]]) = 1 := by
  decide
example : prosodySyntaxMatch .ph [⟨(0, 3), by decide⟩, ⟨(1, 3), by decide⟩]
    (Tree.ph [.ph [.om [.σ], .om [.σ]], .om [.σ]]) = 1 := by
  decide

end Prosody
