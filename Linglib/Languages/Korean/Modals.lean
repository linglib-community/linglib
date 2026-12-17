module

public import Linglib.Data.ForceFlavor.Korean
public import Linglib.Semantics.Modality.Dataset

/-!
# Korean modals

The modal suffixes and constructions of Korean that a speaker offered in the Cross-linguistic
Dataset of Force-Flavor Combinations. Necessity is expressed by *-ya* with *ha-* or *toy-* and
permission by *-to toy-*, so that *toy-* is in both and the connective tells them apart.

## Implementation notes

* A meaning holds the pairs that one speaker offered or accepted in translation. A pair it lacks
  was mostly not asked about, so its absence is no evidence that the modal cannot express it.
* The dataset's combination of *-ya* with *-keyss-*, its double negative *an -myeon an-toy-* 'it
  will not do not to', and the expressions offered only in negative contexts are not entered.
* The literal meanings of the constructions with *toy-* and *swu* follow Chung and Sohn.
* Forms are in the dataset's romanization. Inferential *-na-po* is also an evidential,
  `Korean.Evidentiality.napo`, where *-keyss* is taken as modal.

## References

* [uegaki-etal-2025]
* [chung-2019]
* [sohn-1994]
-/

@[expose] public section

namespace Korean.Modals

open Data.ForceFlavor

/-- *-na-po-* 'it seems'. -/
def napo : ModalItem := .ofExpression Korean.«-napo-»

/-- *-keyss-*, conjectural. -/
def keyss : ModalItem := .ofExpression Korean.«-keyss-»

/-- *-ya ha-* 'must, have to'. -/
def yaHa : ModalItem := .ofExpression Korean.«-ya + ha-»

/-- *-ya toy-* 'must'. -/
def yaToy : ModalItem := .ofExpression Korean.«-ya + toy-»

/-- *-ko siph-* 'want to'. -/
def koSiph : ModalItem := .ofExpression Korean.«-ko + siph-»

/-- *-ul ke-* 'will probably', the noun *kes* with the copula. -/
def ke : ModalItem := .ofExpression Korean.«ke-»

/-- *-ul they-*, the noun *the* with the copula. -/
def they : ModalItem := .ofExpression Korean.«they-»

/-- *-nun kes-i coh-* 'it would be good to'. -/
def kesICoh : ModalItem := .ofExpression Korean.«kes.i-coh-»

/-- *-ci(-to) molu-* 'might', literally 'not know whether'. -/
def ciMolu : ModalItem := .ofExpression Korean.«ci(-to) molun-»

/-- *-ul swu(-to) iss-* 'can, may', literally 'there is a way'. -/
def swuIss : ModalItem := .ofExpression Korean.«swu(-to) iss-»

/-- *-to toy-* 'may', literally 'even if, it is good'. -/
def toToy : ModalItem := .ofExpression Korean.«-to + toy-»

/-- The modals. -/
def modals : List ModalItem := [
  napo, keyss, yaHa, yaToy, koSiph, ke, they, kesICoh, ciMolu, swuIss, toToy]

end Korean.Modals
