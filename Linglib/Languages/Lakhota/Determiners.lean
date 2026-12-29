module

public import Linglib.Syntax.Category.Determiner.Basic

/-!
# Lakhota determiner inventory

Lakhota (Siouan) has two overt definite articles. The general *kiŋ* has both situational and
anaphoric uses, and *k'uŋ* 'the above-mentioned' is restricted to previously mentioned referents and
is far rarer (Latrouite and Van Valin). Ingham has *ki* "for new or previously mentioned items
without distinction" and *k'uŋ* as an infrequent switch back to an earlier topic, which endorses
Curl's topic-marking account, or as an emphatic marker of 'enforced reality' (§15.1). Because *kiŋ*
covers anaphora it has the uses of both strengths. A weak and a strong article follow only under
Schwarz's tentative construal of the pair (§4.2.1), which Ingham, for whom the element is basically
a topic marker, and O'Gorman, who appeals to accessibility, also dispute. Covarying (donkey) uses
are unreported for either article. The singular specific (realis) indefinite article is *waŋ*,
opposed to non-specific *waŋži* (Rood and Taylor, Table 3; Latrouite and Van Valin, Table 1; Ingham
§15.1.4). The non-specific, negative, and plural series are not entered here.

## References

* [latrouite-van-valin-2014]
* [ingham-2003]
* [ingham-2003b], §14–§15
* [curl-1999]
* [ogorman-2011]
* [schwarz-2013], §4.2.1
* [rood-taylor-1996]
-/

@[expose] public section

namespace Lakhota.Determiners

/-- The Lakhota determiners are the general definite *kiŋ*, which also bridges to a part of an
antecedent, as from a lake to its shore ([schwarz-2013]), the anaphoric-only definite *k'uŋ*, and
the specific indefinite *waŋ*. -/
def inventory : Determiner.Inventory :=
  [ .article { form := "kiŋ", definiteness := {.definite}, exponent := .dedicatedMorpheme,
               uses := {.immediateSituation, .largerSituation, .anaphoric,
                 .bridging .partWhole} },
    .article { form := "k'uŋ", definiteness := {.definite}, exponent := .dedicatedMorpheme,
               uses := {.anaphoric} },
    .article { form := "waŋ", definiteness := {.nonSpecific, .specific},
               exponent := .dedicatedMorpheme,
               numberRestriction := some .singular } ]

end Lakhota.Determiners
