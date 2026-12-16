module

public import Linglib.Phonology.OptimalityTheory.Constraint.Defs
public import Linglib.Phonology.Segmental.Defs

/-!
# Syllabified forms

A syllabification divides a string of segments into syllables. We record it on the string itself,
by marking each segment for whether it begins a syllable, so that [.ku.a.] marks its first and
third segments and [.kua.] its first alone. A syllable has no onset when the segment that begins it
is its nucleus, and the constraint ONSET counts such syllables.

## Main definitions

* `Prosody.SyllabifiedSegment`: a segment with whether it begins a syllable.
* `Prosody.onset`: the constraint against syllables without an onset.

## Implementation notes

A syllabified form is a list of marked segments and not a list of `Prosody.Syllable`, which records
morae and so decides the length of a vowel and the weight of a coda. Being a list over the
segments, it takes the constraints on strings as they are.

## References

* [A. Prince and P. Smolensky, *Optimality Theory: Constraint Interaction in Generative Grammar*
  (1993)][prince-smolensky-1993]
-/

@[expose] public section

namespace Prosody

open Phonology (Segment)
open OptimalityTheory (Constraint)

/-- A segment of a syllabified form, with whether it begins a syllable. -/
structure SyllabifiedSegment where
  /-- The segment. -/
  segment : Segment
  /-- Whether the segment begins a syllable. -/
  isInitial : Bool
  deriving DecidableEq

/-- ONSET counts the syllables that begin with their nucleus. -/
def onset : Constraint (List SyllabifiedSegment) :=
  fun w ↦ w.countP fun x ↦ x.isInitial ∧ x.segment.IsSyllabic

variable (x : SyllabifiedSegment) (w w' : List SyllabifiedSegment)

@[simp] theorem onset_nil : onset [] = 0 := rfl

@[simp] theorem onset_cons :
    onset (x :: w) = onset w + if x.isInitial ∧ x.segment.IsSyllabic then 1 else 0 := by
  simp [onset, List.countP_cons]

@[simp] theorem onset_append : onset (w ++ w') = onset w + onset w' := List.countP_append

end Prosody
