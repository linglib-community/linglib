module

public import Linglib.Data.ForceFlavor.Turkish
public import Linglib.Semantics.Modality.Dataset

/-!
# Turkish modals

The modal suffixes and predicates of Turkish that a speaker offered in the Cross-linguistic Dataset
of Force-Flavor Combinations: the obligative *-mAlI*, the possibility suffix *-(y)Abil*, the suffix
*-DIr*, and the predicates *gerek*, *lazım*, *şart*, and *mümkün*, which take a nominalized clause.

## Implementation notes

* A meaning holds the pairs that one speaker offered or accepted in translation. A pair it lacks
  was mostly not asked about, so its absence is no evidence that the modal cannot express it.
* Suffixes are cited with capitals for the segments that harmonize. *-mAlI* and *-(y)Abil* are the
  exponents `mali` and `abil` of `Turkish.Morphotactics`.
* *-mAlI-DIr*, *belki* 'maybe' with *-mAlI*, and the paraphrase *iyi olur* 'it would be good' are
  not entered, nor is *-(y)AmA-*, the negative of *-(y)Abil*.
* Glosses follow Göksel and Kerslake.

## References

* [uegaki-etal-2025]
* [goksel-kerslake-2005]
-/

@[expose] public section

namespace Turkish.Modals

open Data.ForceFlavor

/-! ### Suffixes -/

/-- *-mAlI* 'must, should'. -/
def mali : ModalItem := { ModalItem.ofExpression Turkish.«-malı-» with form := "-mAlI" }

/-- *-(y)Abil* 'can, may'. -/
def abil : ModalItem := { ModalItem.ofExpression Turkish.«-abil // -ebil» with form := "-(y)Abil" }

/-- *-DIr*, of assumptions, 'presumably'. -/
def dir : ModalItem := { ModalItem.ofExpression Turkish.«-dır» with form := "-DIr" }

/-! ### Predicates -/

/-- *gerek* 'necessary'. -/
def gerek : ModalItem := .ofExpression Turkish.«gerek»

/-- *lazım* 'necessary'. -/
def lazim : ModalItem := .ofExpression Turkish.«lazım»

/-- *şart* 'essential', a stronger obligation than *gerek* or *lazım*. -/
def sart : ModalItem := .ofExpression Turkish.«şart»

/-- *mümkün* 'possible'. -/
def mumkun : ModalItem := .ofExpression Turkish.«mümkün»

/-- The modals. -/
def modals : List ModalItem := [
  mali, abil, dir, gerek, lazim, sart, mumkun]

end Turkish.Modals
