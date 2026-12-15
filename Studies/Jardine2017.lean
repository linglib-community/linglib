/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Jardine2017
public import Linglib.Data.Languages
public import Linglib.Phonology.Autosegmental.Factors
public import Linglib.Phonology.Autosegmental.Merge
public import Linglib.Phonology.Autosegmental.TwoTier
public import Linglib.Phonology.Tone.Basic

/-!
# Jardine (2017): The local nature of tone-association patterns

A tone-association pattern is local when a finite set of connected graphs defines it: a word
belongs to the pattern when its autosegmental representation contains none of them. Jardine gives
such grammars for the directional patterns of Mende and Hausa, the two-edged pattern of the
Northern Karanga non-assertive, the quality-sensitive spreading of Kukuya, and the culminative
pattern of Hirosaki Japanese, none with a graph of more than six nodes.

A word is a string of toned units, each with a melody of its own, and its representation is the
concatenation of their primitives between boundaries, where adjacent units of like tone share one
tone. The five grammars admit the words the paper gives for each language and exclude the patterns
it stars. The exclusion is of containment, under which distinct nodes have distinct images: a
graph whose spread tone may fall on one syllable twice occurs in attested words as well.

## Implementation notes

* A boundary is a label of its own on either tier, as the paper's `#` is.
* The tones of a word are those its transcription marks, so that *àmê* 'rain' is low-falling.
* The grammars follow the paper's prose where a drawing leaves a choice. The Hausa graphs for
  spreading are of a tone that is not initial, the second Kukuya graph is of a high tone that is
  not initial, and the first Karanga graph for the position of a low tone links it to the final
  syllable of a word of three or more.

## TODO

The Karanga grammar admits exactly the words H, HL, HLH, HHLH and HHHL⁺H, and the Hirosaki
grammar exactly L\*(HL\*|F). Both are checked by enumeration up to seven units and not proved for
every length. Nor is the mirror image relating the Mende and Hausa grammars.

## References

* [jardine-2017]
* [jardine-heinz-2015]
-/

@[expose] public section

open Autosegmental FirstOrder.Language Order

namespace Jardine2017

open Examples Tone

/-- The labels of the paper's representations: a tone or a boundary above, a tone-bearing unit or
a boundary below. -/
abbrev Label : Tier → Type := TwoTier (Option TRN) (Option Unit)

/-! ### Representations of words -/

/-- The melody of a syllable tone, contours being sequences of level tones. -/
def melody : SyllableTone → List TRN
  | .high => [TRN.H]
  | .low => [TRN.L]
  | .falling => [TRN.H, TRN.L]
  | .rising => [TRN.L, TRN.H]
  | .risingFalling => [TRN.L, TRN.H, TRN.L]

/-- A boundary on both tiers, with no line. -/
def boundary : AR.WithMerge .upper Label :=
  .toMerge (AR.ofLines [none] [none] ∅)

/-- The representation of a string of syllable tones, the concatenation of their primitives
between boundaries. -/
def realize (w : List SyllableTone) : AR Label :=
  (boundary * (w.map fun t ↦ .toMerge (AR.primitive ((melody t).map some) (some ()))).prod *
    boundary).ofMerge

/-! ### Grammars -/

/-- The representations that contain none of the graphs of a grammar. -/
def licit (B : List (Graph Label 6)) : Set (AR Label) :=
  lowerPolar ((language Label).Omits AR.Model 6) {f | ∃ G ∈ B, G.factor = f}

theorem isExtent_licit (B : List (Graph Label 6)) :
    IsExtent ((language Label).Omits AR.Model 6) (licit B) :=
  isExtent_lowerPolar

theorem mem_licit_iff {B : List (Graph Label 6)} {X : AR Label} :
    X ∈ licit B ↔ ∀ G ∈ B, ¬ (language Label).IsContained (Fin G.factor.n) X.Model := by
  simp [licit, mem_lowerPolar_iff, Omits]

instance (B : List (Graph Label 6)) (X : AR Label) : Decidable (X ∈ licit B) :=
  decidable_of_iff' _ mem_licit_iff

/-- A node with a high tone. -/
abbrev H : Σ t, Label t := ⟨.upper, some TRN.H⟩

/-- A node with a low tone. -/
abbrev L : Σ t, Label t := ⟨.upper, some TRN.L⟩

/-- A tone-bearing unit. -/
abbrev σ : Σ t, Label t := ⟨.lower, some ()⟩

/-- A boundary of the melody. -/
abbrev melodyEdge : Σ t, Label t := ⟨.upper, none⟩

/-- A boundary of the string of units. -/
abbrev unitEdge : Σ t, Label t := ⟨.lower, none⟩

/-- (17): the tone `t` is linked to two units and `u` follows it. -/
def nonfinalSpread (t u : Σ t, Label t) : Graph Label 6 :=
  { n := 4, label := ![t, u, σ, σ], arcs := [(0, 1)], lines := [(0, 2), (0, 3)] }

/-- The tone `t` is linked to two units and `u` precedes it. -/
def noninitialSpread (t u : Σ t, Label t) : Graph Label 6 :=
  { n := 4, label := ![t, u, σ, σ], arcs := [(1, 0)], lines := [(0, 2), (0, 3)] }

/-- (19): a unit with two tones, in either order, is followed by another. -/
def nonfinalContour : Graph Label 6 :=
  { n := 4, label := ![H, L, σ, σ], arcs := [(2, 3)], lines := [(0, 2), (1, 2)] }

/-- A unit with two tones, in either order, is preceded by another. -/
def noninitialContour : Graph Label 6 :=
  { n := 4, label := ![H, L, σ, σ], arcs := [(3, 2)], lines := [(0, 2), (1, 2)] }

/-- (21): multiple association is at the right edge. -/
def mende : List (Graph Label 6) :=
  [nonfinalSpread H L, nonfinalSpread L H, nonfinalContour]

/-- (22): multiple association is at the left edge. -/
def hausa : List (Graph Label 6) :=
  [noninitialSpread H L, noninitialSpread L H, noninitialContour]

/-- (24), (25), (28): the constraints on the melody, on association and on the position of the low
tone. -/
def karanga : List (Graph Label 6) :=
  [{ n := 2, label := ![melodyEdge, L], arcs := [(0, 1)], lines := [] },
   { n := 3, label := ![L, H, L], arcs := [(0, 1), (1, 2)], lines := [] },
   { n := 3, label := ![H, L, σ], arcs := [], lines := [(0, 2), (1, 2)] },
   nonfinalSpread H melodyEdge,
   { n := 5, label := ![H, σ, σ, σ, σ], arcs := [], lines := [(0, 1), (0, 2), (0, 3), (0, 4)] },
   { n := 5, label := ![L, σ, σ, σ, unitEdge], arcs := [(1, 2), (2, 3), (3, 4)],
     lines := [(0, 3)] },
   { n := 5, label := ![L, unitEdge, σ, σ, σ], arcs := [(1, 2), (2, 3)],
     lines := [(0, 3), (0, 4)] },
   { n := 6, label := ![L, unitEdge, σ, σ, σ, σ], arcs := [(1, 2), (2, 3), (3, 4)],
     lines := [(0, 4), (0, 5)] }]

/-- (33): a high tone spreads only as the one tone of its word, a low tone spreads into no contour,
and contours are final. -/
def kukuya : List (Graph Label 6) :=
  [nonfinalSpread H L, noninitialSpread H L,
   { n := 4, label := ![L, H, σ, σ], arcs := [], lines := [(0, 2), (0, 3), (1, 3)] },
   nonfinalContour]

/-- (35), (37a), (38): the melody has exactly one high tone, which does not spread, and a contour
is a final fall. -/
def hirosaki : List (Graph Label 6) :=
  [{ n := 3, label := ![melodyEdge, L, melodyEdge], arcs := [(0, 1), (1, 2)], lines := [] },
   { n := 3, label := ![H, L, H], arcs := [(0, 1), (1, 2)], lines := [] },
   { n := 3, label := ![H, σ, σ], arcs := [], lines := [(0, 1), (0, 2)] },
   { n := 3, label := ![L, H, σ], arcs := [(0, 1)], lines := [(0, 2), (1, 2)] },
   nonfinalContour]

/-! ### The patterns -/

/-- The grammar of each language. -/
def grammar? (x : Word) : Option (List (Graph Label 6)) :=
  x.datum.byLanguage [(.mendeSierraLeone, mende), (.hausa, hausa), (.shona, karanga),
    (.tekeKukuya, kukuya), (.tsugaru, hirosaki)]

theorem isSome_grammar? (x : Word) : (grammar? x).isSome := by
  revert x
  decide +kernel

/-- Each grammar admits the words the paper gives for its language and excludes the patterns the
paper stars. -/
theorem mem_licit_iff_acceptable (x : Word) :
    ∀ B ∈ grammar? x, realize x.tones ∈ licit B ↔ x.datum.judgment = .acceptable := by
  revert x
  decide +kernel

/-- Three units with the melody HL are HLL in Mende and HHL in Hausa, and neither grammar admits
the other's. -/
theorem mende_hausa_disagree :
    (realize [.high, .low, .low] ∈ licit mende ∧ realize [.high, .low, .low] ∉ licit hausa) ∧
      realize [.high, .high, .low] ∉ licit mende ∧
        realize [.high, .high, .low] ∈ licit hausa := by
  decide +kernel

/-! ### Containment and occurrence -/

/-- The first graph of the Mende grammar occurs in *ngílà* 'dog', an attested word that does not
contain it: a homomorphism takes both its units to the first syllable. -/
theorem occurs_not_isContained :
    (nonfinalSpread H L).factor.Occurs (realize Word.mende_ngila.tones).Model ∧
      ¬ (language Label).IsContained (Fin (nonfinalSpread H L).factor.n)
        (realize Word.mende_ngila.tones).Model := by
  refine ⟨(Graph.occurs_factor_iff _).2 ⟨![1, 2, 1, 1], ?_⟩, by decide +kernel⟩
  constructor <;> decide +kernel

end Jardine2017
