module

public import Linglib.Syntax.Comparative
public import Linglib.Languages.Japanese.Adpositions

/-!
# Japanese comparison

Japanese marks the standard of comparison with the postposition *yori* 'than' and leaves the
predicate without degree marking: *Taroo-wa Hanako-yori zutto haya-ku ki-ta* 'Taro came a lot
earlier than Hanako'. The marker of the standard is fixed by the construction. It is the *yori*
that marks a source elsewhere (`Japanese.Adpositions.yori`), and `Studies/Stassen1985.lean` reads
the construction as Stassen's separative type. The superlative is formed with the adverb *itiban*
'most', *itiban haya-ku* 'the fastest'.

## References

* [tsujimura-2014]
* [stassen-1985]
-/

@[expose] public section

namespace Japanese.Comparison

open Comparative

/-- The *yori*-comparative marks the standard with the postposition *yori* in the ablative and has
no degree morphology. -/
def yori : Comparative :=
  { standardMarker := Adpositions.yori.morphs
  , standard := .adverbial (some (.spatial none .source)) }

theorem function?_standard_mem_functions :
    ∀ f ∈ yori.standard.function?, f ∈ Adpositions.yori.functions := by
  decide

end Japanese.Comparison
