module

public import Linglib.Data.ForceFlavor.Dutch
public import Linglib.Semantics.Modality.Dataset

/-!
# Dutch modals

The modal verbs and adverbs of Dutch that a speaker offered in the Cross-linguistic Dataset of
Force-Flavor Combinations. *moeten* expresses necessity of every flavor. *hoeven*, a negative
polarity item, was offered for necessity only under negation, for every flavor but the bouletic.

## Implementation notes

* A meaning holds the pairs that one speaker offered or accepted in translation. A pair it lacks
  was mostly not asked about, so its absence is no evidence that the modal cannot express it.
* Glosses follow Broekhuis and Corver.
* Verbs are cited by the infinitive, as the dataset's forms *zal*, *mag*, and *wil* are finite.
* *hoeven* has the meaning it has under negation, as `ModalItem` takes the meanings of an item
  confined to non-affirmative contexts. It is also `Dutch.PolarityItems.hoeven`.
* The combinations of *zullen* and *mogen* with another modal or with *wel*, and the expressions
  other than *hoeven* offered only under negation, are not entered.

## References

* [uegaki-etal-2025]
* [broekhuis-corver-2026e]
* [broekhuis-corver-2026f]
-/

@[expose] public section

namespace Dutch.Modals

open Data.ForceFlavor

/-! ### Verbs -/

/-- *zullen* 'will'. -/
def zullen : ModalItem := { ModalItem.ofExpression Dutch.«zal» with form := "zullen" }

/-- *moeten* 'must, have to'. -/
def moeten : ModalItem := { ModalItem.ofExpression Dutch.«moet/moeten» with form := "moeten" }

/-- *kunnen* 'can'. -/
def kunnen : ModalItem := { ModalItem.ofExpression Dutch.«kan/kunnen» with form := "kunnen" }

/-- *mogen* 'may, be allowed to'. -/
def mogen : ModalItem := { ModalItem.ofExpression Dutch.«mag» with form := "mogen" }

/-- *willen* 'want to'. -/
def willen : ModalItem := { ModalItem.ofExpression Dutch.«wil» with form := "willen" }

/-- *hoeven* 'need', confined to non-affirmative contexts. -/
def hoeven : ModalItem :=
  { form := "hoeven", meaning := Dutch.«hoeft».negative.meaning }

/-! ### Adverbs -/

/-- *waarschijnlijk* 'probably'. -/
def waarschijnlijk : ModalItem := .ofExpression Dutch.«waarschijnlijk»

/-- *misschien* 'maybe'. -/
def misschien : ModalItem := .ofExpression Dutch.«misschien»

/-- The modals. -/
def modals : List ModalItem := [
  zullen, moeten, kunnen, mogen, willen, hoeven, waarschijnlijk, misschien]

end Dutch.Modals
