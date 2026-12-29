module

public import Linglib.Data.ForceFlavor.Hebrew
public import Linglib.Semantics.Modality.Dataset

/-!
# Hebrew modals

The modal expressions of Modern Hebrew that a speaker offered in the Cross-linguistic Dataset of
Force-Flavor Combinations: the necessity modals *khayav*, *tzarikh*, and *batuakh*, the weak
necessity modals *amoora*, *kedai*, and *ratsuy*, and the possibility modals *yakhol*, *oolay*,
*yitakhen*, and *mesugal*. *khayav* and *yakhol* express every flavor but the bouletic, and the
others fewer.

## Implementation notes

* A meaning holds the pairs that one speaker offered or accepted in translation. A pair it lacks
  was mostly not asked about, so its absence is no evidence that the modal cannot express it.
* Forms are in the dataset's romanization. *amoora* is feminine, and *tzarikh* stands for the
  feminine *tzrikha* too. *asur* 'forbidden', offered only for impossibility, is not entered.
* Glosses follow Glinert, who lists *tzarikh* among the expressions of certainty too, 'must be',
  where the dataset leaves its epistemic meanings undetermined.

## References

* [uegaki-etal-2025]
* [glinert-1989]
-/

@[expose] public section

namespace Hebrew.Modals

open Data.ForceFlavor

/-- *khayav* 'must, have to'. -/
def khayav : ModalItem := .ofExpression Hebrew.«khayav»

/-- *tzarikh* 'must, need'. -/
def tzarikh : ModalItem := .ofExpression Hebrew.«tzarikh»

/-- *batuakh* 'certain, certainly', an adjective that also serves as a sentence adverb. -/
def batuakh : ModalItem := .ofExpression Hebrew.«batuakh»

/-- *amoora* 'supposed to', the feminine. -/
def amoora : ModalItem := .ofExpression Hebrew.«amoora»

/-- *kedai* 'worthwhile', elicited with a finite complement. -/
def kedai : ModalItem := .ofExpression Hebrew.«kedai»

/-- *ratsuy* 'desirable', elicited with a finite complement. -/
def ratsuy : ModalItem := .ofExpression Hebrew.«ratsuy»

/-- *yakhol* 'can, may'. -/
def yakhol : ModalItem := .ofExpression Hebrew.«yakhol»

/-- *oolay* 'maybe'. -/
def oolay : ModalItem := .ofExpression Hebrew.«oolay»

/-- *yitakhen* 'it is possible', with a finite complement. -/
def yitakhen : ModalItem := .ofExpression Hebrew.«yitakhen»

/-- *mesugal* 'capable', elicited in the plural *mesugalim*. -/
def mesugal : ModalItem := { ModalItem.ofExpression Hebrew.«mesugalim» with form := "mesugal" }

/-- The modals. -/
def modals : List ModalItem := [
  khayav, tzarikh, batuakh, amoora, kedai, ratsuy, yakhol, oolay, yitakhen, mesugal]

end Hebrew.Modals
