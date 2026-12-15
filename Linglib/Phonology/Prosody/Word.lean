module

public import Linglib.Phonology.Prosody.Domination

/-!
# Prosodic words (ω)

A prosodic word ω is a node of the prosodic tree, well formed when it dominates only feet, prosodic
words and stray syllables, the Layeredness of [selkirk-1996]. A stray syllable and an ω over an ω
(the extended prosodic word of [ito-mester-2009]) are admitted, since Exhaustivity and
Nonrecursivity are violable; a word that satisfies Nonrecursivity has only feet and syllables as
daughters.

## Main definitions

* `Prosody.IsWord`: the well-formed prosodic words.

## Main results

* `Prosody.IsWord.isFoot_or_syl_of_mem_children`: the daughters of a word without recursion.

## Implementation notes

The Optimality-theoretic studies score candidate trees that `IsWord` rules out, so theorems take
`IsWord` as a hypothesis on the tree and there is no subtype of words. `IsWord` does not require
a foot: [dolatian-2020] reports languages with ω directly over σ, and candidates often leave
foot structure out.

## References

* [selkirk-1996]
* [ito-mester-2009]
* [dolatian-2020]
-/

@[expose] public section

namespace Prosody

/-- A well-formed prosodic word is a well-formed constituent rooted in an ω-node. -/
abbrev IsWord : Tree → Prop := IsConstituent .om

/-- The daughters of a word that satisfies Nonrecursivity at ω are feet and stray syllables. -/
theorem IsWord.isFoot_or_syl_of_mem_children {t c : Tree} (hw : IsWord t)
    (hn : nonrecursivity .om t = 0) (hc : c ∈ t.children) :
    IsFoot c ∨ (c.value = .syl ∧ c.children = []) := by
  have h : c.value = .ft ∨ c.value = .syl := by
    have hle := hw.level_le_of_mem_children hc
    have hne := nonrecursivity_eq_zero_iff.1 hn t (.refl t) hw.level_eq c hc
    revert hle hne; generalize c.value = k; revert k; decide
  exact h.imp (fun h ↦ ⟨h, (hw.of_mem_children hc).licensed⟩)
    fun h ↦ ⟨h, (hw.of_mem_children hc).children_eq_nil_iff.2 h⟩

/-! ### Worked examples -/

-- A foot, the word over it, and a word over a stray syllable and a word.
private def exFoot : Tree := .ft [.σ, .σ]
private def flatW : Tree := .om [exFoot]
private def recursiveW : Tree := .om [.σ, .om [exFoot]]

example : IsWord flatW ∧ IsWord recursiveW := by decide
example : ¬ IsWord (.om [.ph [.σ]]) := by decide
example : ¬ IsWord (.om []) := by decide

-- The recursive word is one violation of Nonrecursivity and two of No-Recursion, which counts
-- the syllables parsed again.
example : nonrecursivity .om recursiveW = 1 ∧ noRec recursiveW = 2 ∧ noRec flatW = 0 := by decide

-- The two differ where recursion passes through a foot, which Layeredness excludes.
example : nonrecursivity .om (Tree.om [.ft [.om [.σ]]]) = 0 ∧
    noRec (Tree.om [.ft [.om [.σ]]]) = 1 := by decide

-- The outer ω is the maximal projection and the inner one the minimal; a flat word is both.
example : recursiveW.vertices.filter (⟨·⟩ ∈ maximalProjections .om recursiveW) = [[]] := by
  decide
example : recursiveW.vertices.filter (⟨·⟩ ∈ minimalProjections .om recursiveW) = [[1]] := by
  decide
example : flatW.vertices.filter (⟨·⟩ ∈ maximalProjections .om flatW) = [[]] := by decide
example : flatW.vertices.filter (⟨·⟩ ∈ minimalProjections .om flatW) = [[]] := by decide

end Prosody
