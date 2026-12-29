module

public import Linglib.Data.ForceFlavor.Japanese
public import Linglib.Semantics.Modality.Dataset

/-!
# Japanese modals

The modal expressions of Japanese that a speaker offered in the Cross-linguistic Dataset of
Force-Flavor Combinations. Most are constructions and not words: *-nakereba naranai*, literally 'if
not, it will not do', for necessity, and *-te mo ii*, 'even if, it is good', for permission.

## Implementation notes

* A meaning holds the pairs that one speaker offered or accepted in translation. A pair it lacks
  was mostly not asked about, so its absence is no evidence that the modal cannot express it.
* The expressions offered only in negative contexts are not entered.
* Forms are in the dataset's romanization. *koto-ga deki* and *koto-ga dekiru* are separate
  expressions there and one modal here, the verb *dekiru* with a clause in *koto*; its meaning is
  what was accepted of either.
* Glosses follow Kaiser, Ichikawa, Kobayashi, and Yamamoto, and Narrog.
* *darō* is also a clause-typing particle, `Japanese.Particles.daroo`.

## References

* [uegaki-etal-2025]
* [kaiser-ichikawa-kobayashi-yamamoto-2013]
* [narrog-2009a]
-/

@[expose] public section

namespace Japanese.Modals

open Data.ForceFlavor

/-- *hazu* 'should, must', a noun with the copula. -/
def hazu : ModalItem := .ofExpression Japanese.«hazu»

/-- *ni chigai nai* 'must be, no doubt', literally 'there is no mistake'. -/
def niChigaiNai : ModalItem := .ofExpression Japanese.«ni chigai nai»

/-- *-(a)nakereba naranai* 'must', a negative conditional with 'will not do'. -/
def nakerebaNaranai : ModalItem := .ofExpression Japanese.«(a)nakerebanaranai»

/-- *-(a)nakya*, a contracted negative conditional. -/
def anakya : ModalItem := .ofExpression Japanese.«ana-kya»

/-- *darō* 'probably'. -/
def daroo : ModalItem := .ofExpression Japanese.«daroo»

/-- *hō ga ii* 'had better'. -/
def houGaIi : ModalItem := .ofExpression Japanese.«hou-ga ii»

/-- *beki* 'should'. -/
def beki : ModalItem := .ofExpression Japanese.«beki»

/-- *kamoshirenai* 'might'. -/
def kamoshirenai : ModalItem := .ofExpression Japanese.«kamoshirenai»

/-- *-te mo ii* 'may'. -/
def temoIi : ModalItem := .ofExpression Japanese.«temo ii»

/-- *koto ga dekiru* 'be able to'. -/
def kotoGaDekiru : ModalItem :=
  { form := "koto-ga dekiru",
    meaning := (ModalItem.ofExpression Japanese.«koto-ga deki»).meaning ∪
      (ModalItem.ofExpression Japanese.«koto-ga dekiru»).meaning }

/-- *-(rar)e* 'can', the potential suffix. -/
def e : ModalItem := .ofExpression Japanese.«e»

/-- The modals. -/
def modals : List ModalItem := [
  hazu, niChigaiNai, nakerebaNaranai, anakya, daroo, houGaIi, beki, kamoshirenai, temoIi,
  kotoGaDekiru, e]

end Japanese.Modals
