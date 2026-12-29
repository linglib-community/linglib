/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.PHOIBLE.Inventories.Navaho
public import Linglib.Phonology.Segmental.PHOIBLE

/-!
# Navajo sibilants

Navajo has two series of sibilants, the alveolars /s z dz ts tsʼ/ and the postalveolars
/ʃ ʒ dʒ tʃ tʃʼ/, which differ in [anterior]. The other consonants and the vowels are not
represented.

## Main definitions

* `Navajo.Phonology.sibilant`: the segment of a sibilant's chart entry without [distributed].
* `Navajo.Phonology.s`, `Navajo.Phonology.esh`, and the like: the sibilants, and
  `Navajo.Phonology.sibilants` the set of them.

## Main results

* `Navajo.Phonology.subset_nav`: the sibilants are in PHOIBLE's Navajo inventory.
* `Navajo.Phonology.eqOn_anterior_compl`: an alveolar differs from its postalveolar in [anterior]
  alone.

## Implementation notes

The affricates are named as descriptions of the language transcribe them. Where those have
/dz ts tsʼ/, PHOIBLE's inventory has the plain, aspirated, and ejective /ts tsʰ tsʼ/, whose chart
entries are used, so `dz` and `dezh` are voiceless. The two series of the chart also differ in
[distributed], which is redundant given [anterior] and is left out.

## References

* [hansson-2010]
* [sapir-hoijer-1967]
* [mcdonough-1991]
* [moran-mccloy-2019]
-/

@[expose] public section

open Phonology Data.PHOIBLE

namespace Navajo.Phonology

/-- A sibilant is its chart entry's segment without [distributed]. -/
def sibilant (m : FeatureMatrix) : Segment := .ofChart m ⊥ {.distributed}ᶜ

/-- The voiceless alveolar fricative /s/. -/
def s : Segment := sibilant .«s»

/-- The voiced alveolar fricative /z/. -/
def z : Segment := sibilant .«z»

/-- The voiceless postalveolar fricative /ʃ/. -/
def esh : Segment := sibilant .«ʃ»

/-- The voiced postalveolar fricative /ʒ/. -/
def ezh : Segment := sibilant .«ʒ»

/-- The plain alveolar affricate /dz/, [ts]. -/
def dz : Segment := sibilant .«ts»

/-- The aspirated alveolar affricate /ts/, [tsʰ]. -/
def ts : Segment := sibilant .«tsʰ»

/-- The ejective alveolar affricate /tsʼ/. -/
def ts' : Segment := sibilant .«tsʼ»

/-- The plain postalveolar affricate /dʒ/, [tʃ]. -/
def dezh : Segment := sibilant .«t̠ʃ»

/-- The aspirated postalveolar affricate /tʃ/, [tʃʰ]. -/
def tesh : Segment := sibilant .«t̠ʃʰ»

/-- The ejective postalveolar affricate /tʃʼ/. -/
def tesh' : Segment := sibilant .«t̠ʃʼ»

/-- The sibilants, pairwise distinct. -/
def sibilants : Finset Segment :=
  ⟨↑[s, z, dz, ts, ts', esh, ezh, dezh, tesh, tesh'], by decide⟩

/-- The sibilants are segments of PHOIBLE's Navajo inventory. -/
theorem subset_nav : sibilants ⊆ Inventories.Navaho.nav.featureMatrices.image sibilant :=
  Inventory.subset_image_featureMatrices_iff.2 (by decide)

/-- An alveolar differs from its postalveolar in [anterior] alone. -/
theorem eqOn_anterior_compl :
    ∀ p ∈ [(s, esh), (z, ezh), (dz, dezh), (ts, tesh), (ts', tesh')], ∀ f ≠ .anterior,
      p.1 f = p.2 f := by
  decide

end Navajo.Phonology
