/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Prosody.Word

/-!
# Phonological and intonational phrases

A *phonological phrase* φ and an *intonational phrase* ι are nodes of the prosodic tree, well formed
if rooted at their level and layered. Layeredness leaves open two departures from strict layering. A
syllable immediately under a φ, a free clitic, violates Exhaustivity at φ. A φ under a φ, the
phrasing that Match Theory gives to nested syntactic phrases, violates Nonrecursivity.

## Main definitions

* `Prosody.IsPhrase`: the well-formed phonological phrases.
* `Prosody.IsUtterance`: the well-formed intonational phrases.

## Main results

* `Prosody.IsPhrase.isWord_of_mem_children`: a phonological phrase with neither departure is a
  sequence of prosodic words.
* `Prosody.IsUtterance.isPhrase_of_mem_children`: an intonational phrase with neither is a sequence
  of phonological phrases.

## References

* [selkirk-1996]
* [selkirk-2011]
-/

@[expose] public section

namespace Prosody

variable {t c : Tree}

/-- A well-formed phonological phrase is a licensed tree rooted in a φ-node: a φ over nodes of
level at most φ. -/
abbrev IsPhrase : Tree → Prop := IsConstituent .ph

/-- A well-formed intonational phrase, or utterance, is a licensed tree rooted in an ι-node. -/
abbrev IsUtterance : Tree → Prop := IsConstituent .iota

/-- The daughters of a phonological phrase that satisfies Exhaustivity and Nonrecursivity at φ
are prosodic words. -/
theorem IsPhrase.isWord_of_mem_children (h : IsPhrase t) (he : exhaustivity .ph t = 0)
    (hn : nonrecursivity .ph t = 0) (hc : c ∈ t.children) : IsWord c :=
  ⟨(h.level_covBy_of_mem_children he hn hc).unique_left Level.om_covBy_ph,
    (h.of_mem_children hc).2⟩

/-- The daughters of an intonational phrase that satisfies Exhaustivity and Nonrecursivity at ι
are phonological phrases. -/
theorem IsUtterance.isPhrase_of_mem_children (h : IsUtterance t) (he : exhaustivity .iota t = 0)
    (hn : nonrecursivity .iota t = 0) (hc : c ∈ t.children) : IsPhrase c :=
  ⟨(h.level_covBy_of_mem_children he hn hc).unique_left Level.ph_covBy_iota,
    (h.of_mem_children hc).2⟩

end Prosody
