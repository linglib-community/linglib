/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.PHOIBLE.Inventories.Karaja
public import Linglib.Phonology.Segmental.PHOIBLE

/-!
# Karajá vowels

Karajá, a Macro-Jê language of central Brazil, has twelve oral and four nasal vowels. The oral
vowels but /a/ and /ə/ pair for tongue root, /i ɨ̘ u e o/ [+ATR] against /ɪ ɨ ʊ ɛ ɔ/ [−ATR].

The feature values come from the PHOIBLE chart, which codes the tongue-root contrast by [tense], so
a vowel is the segment of its chart entry's tongue-root reading. The consonants are not represented.

## Main definitions

* `Karaja.Phonology.vowel`: the segment of a vowel's chart entry, with [tense] read as [ATR].
* `Karaja.Phonology.i`, `Karaja.Phonology.«ɪ»`, and the like: the vowels, and
  `Karaja.Phonology.vowels` the set of them.

## Main results

* `Karaja.Phonology.entries_subset_kpj`: the chart entries of the vowels but /ã/ are in PHOIBLE's
  Karajá inventory.

## Implementation notes

The vowels and their classification are those of the charts of [burness-mcmullin-nevins-2024],
after Ribeiro's description. The central vowels of the PHOIBLE chart are back there, and /ɨ/ is
[−ATR], where its chart entry is [+tense]. The vowel written /ə/ is [+ATR] and is the /ɘ/ of
PHOIBLE's inventory, which has no /ã/.

## References

* [burness-mcmullin-nevins-2024]
* [moran-mccloy-2019]
-/

@[expose] public section

open Phonology Data.PHOIBLE

namespace Karaja.Phonology

/-- A vowel is the segment of its chart entry's tongue-root reading, with its departure. -/
def vowel (m : FeatureMatrix) (departure : Segment := ⊥) : Segment :=
  .ofChart m.tenseAsATR departure

/-- The high front unrounded vowel /i/. -/
def i : Segment := vowel .«i»

/-- The advanced high back unrounded vowel /ɨ̘/. -/
def «ɨ̘» : Segment := vowel .«ɨ̘» [+back]

/-- The high back rounded vowel /u/. -/
def u : Segment := vowel .«u»

/-- The unadvanced high front unrounded vowel /ɪ/. -/
def «ɪ» : Segment := vowel .«ɪ»

/-- The unadvanced high back unrounded vowel /ɨ/. -/
def «ɨ» : Segment := vowel .«ɨ» [−atr, +back]

/-- The unadvanced high back rounded vowel /ʊ/. -/
def «ʊ» : Segment := vowel .«ʊ»

/-- The mid front unrounded vowel /e/. -/
def e : Segment := vowel .«e»

/-- The mid back unrounded vowel /ə/, PHOIBLE's /ɘ/. -/
def «ə» : Segment := vowel .«ɘ» [+back]

/-- The mid back rounded vowel /o/. -/
def o : Segment := vowel .«o»

/-- The unadvanced mid front unrounded vowel /ɛ/. -/
def «ɛ» : Segment := vowel .«ɛ»

/-- The unadvanced mid back rounded vowel /ɔ/. -/
def «ɔ» : Segment := vowel .«ɔ»

/-- The low back unrounded vowel /a/. -/
def a : Segment := vowel .«a» [+back]

/-- The nasal high front unrounded vowel /ĩ/. -/
def «ĩ» : Segment := vowel .«ĩ»

/-- The nasal mid back rounded vowel /õ/. -/
def «õ» : Segment := vowel .«õ»

/-- The nasal mid back unrounded vowel /ə̃/. -/
def «ə̃» : Segment := vowel .«ə̃» [+back]

/-- The nasal low back unrounded vowel /ã/. -/
def «ã» : Segment := vowel .«ã» [+back]

/-- The oral and the nasal vowels, pairwise distinct. -/
def vowels : Finset Segment :=
  ⟨↑[i, «ɨ̘», u, «ɪ», «ɨ», «ʊ», e, «ə», o, «ɛ», «ɔ», a, «ĩ», «õ», «ə̃», «ã»], by decide⟩

/-- The chart entries of the vowels but /ã/ are in PHOIBLE's Karajá inventory. -/
theorem entries_subset_kpj :
    ∀ m ∈ ([.«i», .«ɨ̘», .«u», .«ɪ», .«ɨ», .«ʊ», .«e», .«ɘ», .«o», .«ɛ», .«ɔ», .«a», .«ĩ»,
      .«õ», .«ə̃»] : List FeatureMatrix), m ∈ Inventories.Karaja.kpj.featureMatrices := by
  simp only [Inventory.mem_featureMatrices]
  decide

/-- The oral vowels but /a/ and /ə/ pair, an unadvanced vowel made [+ATR] being its counterpart. -/
theorem setFeature_atr :
    ∀ p ∈ [(«ɪ», i), («ɨ», «ɨ̘»), («ʊ», u), («ɛ», e), («ɔ», o)],
      p.1.setFeature .atr true = p.2 := by
  decide

end Karaja.Phonology
