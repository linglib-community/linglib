module

public import Linglib.Semantics.Aspect.Marker

/-!
# Mandarin aspect markers

Mandarin has no tense inflection, and temporal interpretation rests largely on a small set of
aspect particles. The verbal suffix *le* is commonly described as the perfective marker and
*guò* as the experiential marker, which [smith-1997] classes as a second perfective and
[comrie-1976] as an experiential perfect, so it is entered with no viewpoint; the preverbal *zài*
marks the progressive and the suffix *zhe* is the other imperfective of [smith-1997]. *Nézha chuī le chángdí* 'Nezha played the flute' typically refers to a specific,
likely recent event, while *Nézha chuī guò chángdí* 'Nezha has played the flute before' reports
that such an experience exists. The negative counterpart of *le* is the negator *méi-yǒu*,
entered in `Languages/Mandarin/Negation.lean`. The description and examples follow
[zhao-2025], who also documents the use of *le* and *guò* in comparatives; that the two uses
share one meaning is the dissertation's analysis and lives in `Studies/Zhao2025.lean`.

## References

* [comrie-1976]
* [smith-1997]
* [zhao-2025]
-/

@[expose] public section

namespace Mandarin.Aspect

/-- The perfective suffix *le* 了: *Nézha mǎi le yī-píng cù* 'Nezha bought a bottle of
vinegar'. -/
def le : Aspect.Marker :=
  { morphs := [.suff "le"], script := some "了", viewpoint := some .perfective }

/-- The experiential suffix *guò* 过: *Nézha chuī guò chángdí* 'Nezha has played the flute
before'. -/
def guo : Aspect.Marker := { morphs := [.suff "guò"], script := some "过" }

/-- The progressive *zài* 在: *Nézha zài chàng gē* 'Nezha is singing'. -/
def zai : Aspect.Marker :=
  { morphs := [.free "zài"], script := some "在", viewpoint := some .imperfective }

/-- The imperfective suffix *zhe* 着. -/
def zhe : Aspect.Marker :=
  { morphs := [.suff "zhe"], script := some "着", viewpoint := some .imperfective }

/-- The aspect particles. -/
def markers : List Aspect.Marker := [le, guo, zai, zhe]

end Mandarin.Aspect
