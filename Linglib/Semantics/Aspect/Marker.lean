module

public import Linglib.Morphology.Morph.Basic
public import Linglib.Semantics.Aspect.Viewpoint.Defs

/-!
# Aspect markers

A language's grammatical aspect morphemes are entered as aspect markers: the exponent as morphs,
its spelling in a native script, and the viewpoint it marks where descriptions of the language
agree on one. A marker that one description calls a perfective and another a perfect, or a
perfect and another a word for 'already', is entered with no viewpoint.

## Main definitions

* `Aspect.Marker`: a grammatical aspect marker, with the viewpoint it marks if that is settled.

## References

* [klein-1994]
* [smith-1997]
-/

@[expose] public section

namespace Aspect

/-- A grammatical aspect marker is its exponent with its spelling in a native script and the
viewpoint it marks, if descriptions agree on one. -/
structure Marker where
  /-- The exponent, in surface order, a romanization where the language has a native script. -/
  morphs : List Morphology.Morph
  /-- The spelling in the native script. -/
  script : Option String := none
  /-- The viewpoint the marker marks, absent where descriptions of the language differ. -/
  viewpoint : Option ViewpointType := none
  deriving DecidableEq, Repr

end Aspect
