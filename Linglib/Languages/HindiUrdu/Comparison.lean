module

public import Linglib.Syntax.Comparative
public import Linglib.Languages.HindiUrdu.Adpositions

/-!
# Hindi-Urdu comparison

Hindi-Urdu compares with *X Y se (zyaadaa) Adj hai*. The postposition *se* 'from' marks the
standard, a locational comparative in the atlas, and the free degree word *zyaadaa* 'more' is
optional: Kachru's comparatives are without it (p. 66), and Haspelmath has *kisii bhii laRke se
zyaadaa tez* 'faster than any boy' (p. 285). The superlative is the comparative with a universal
standard, *sab se* 'than all' (Kachru p. 66).

## References

* [haspelmath-1997]
* [kachru-2006]
* [stassen-2013]
-/

@[expose] public section

namespace HindiUrdu.Comparison

open Comparative

/-- The *se*-comparative, whose standard takes the postposition *se* in its ablative use. -/
def se : Comparative :=
  { standardMarker := Adpositions.se.morphs
  , standard := .adverbial (some (.spatial none .source))
  , degreeMarkers := [.free "zyaadaa"] }

theorem function?_standard_mem_functions :
    ∀ f ∈ se.standard.function?, f ∈ Adpositions.se.functions := by
  decide

end HindiUrdu.Comparison
