module

public import Linglib.Data.ForceFlavor.Mandarin
public import Linglib.Semantics.Modality.Dataset

/-!
# Mandarin modals

The modal auxiliaries and adverbs of Mandarin that a speaker offered in the Cross-linguistic Dataset
of Force-Flavor Combinations. The two divide by flavor: every adverb is epistemic, and of the
auxiliaries only *kěnéng* and *yīnggāi* were offered for epistemic modality.

## Implementation notes

* A meaning holds the pairs that one speaker offered or accepted in translation. A pair it lacks
  was mostly not asked about, so its absence is no evidence that the modal cannot express it.
* Combinations of two entered modals are in the dataset and not entered here:
  *yīdìng yào*, *yīdìng děi*, *bìxū yào*, and *yīnggāi yào*. The dataset files under *yīnggāi yào*
  two examples of teleological weak necessity that have *yīnggāi* alone, so that the meaning of
  *yīnggāi* here lacks a pair that the speaker offered.
* Forms are in pinyin with the tones of the single syllables, before sandhi, as in Ross et al.
  The dataset omits tones, and the characters are those of the speaker's questionnaire.

## References

* [uegaki-etal-2025]
* [ross-etal-2024]
-/

@[expose] public section

namespace Mandarin.Modals

open Data.ForceFlavor

/-! ### Auxiliaries -/

/-- *bìxū* 必须 'must'. -/
def bixu : ModalItem := { ModalItem.ofExpression Mandarin.«bixu» with form := "bìxū" }

/-- *yào* 要 'must, want'. -/
def yao : ModalItem := { ModalItem.ofExpression Mandarin.«yao» with form := "yào" }

/-- *děi* 得 'have to', colloquial. -/
def dei : ModalItem := { ModalItem.ofExpression Mandarin.«dei» with form := "děi" }

/-- *bùdébù* 不得不 'have to', literally 'cannot not'. -/
def budebu : ModalItem := { ModalItem.ofExpression Mandarin.«budebu» with form := "bùdébù" }

/-- *yīnggāi* 应该 'should'. -/
def yinggai : ModalItem := { ModalItem.ofExpression Mandarin.«yinggai» with form := "yīnggāi" }

/-- *kěyǐ* 可以 'can, may'. -/
def keyi : ModalItem := { ModalItem.ofExpression Mandarin.«keyi» with form := "kěyǐ" }

/-- *néng* 能 'can'. -/
def neng : ModalItem := { ModalItem.ofExpression Mandarin.«neng» with form := "néng" }

/-- *kěnéng* 可能 'may, possibly'. -/
def keneng : ModalItem := { ModalItem.ofExpression Mandarin.«keneng» with form := "kěnéng" }

/-! ### Adverbs -/

/-- *yīdìng* 一定 'certainly'. -/
def yiding : ModalItem := { ModalItem.ofExpression Mandarin.«yiding» with form := "yīdìng" }

/-- *bìrán* 必然 'necessarily'. -/
def biran : ModalItem := { ModalItem.ofExpression Mandarin.«biran» with form := "bìrán" }

/-- *juéduì* 绝对 'absolutely'. -/
def juedui : ModalItem := { ModalItem.ofExpression Mandarin.«juedui» with form := "juéduì" }

/-- *dàgài* 大概 'probably'. -/
def dagai : ModalItem := { ModalItem.ofExpression Mandarin.«dagai» with form := "dàgài" }

/-- *yěxǔ* 也许 'perhaps'. -/
def yexu : ModalItem := { ModalItem.ofExpression Mandarin.«yexu» with form := "yěxǔ" }

/-- The modals. -/
def modals : List ModalItem := [
  bixu, yao, dei, budebu, yinggai, keyi, neng, keneng, yiding, biran, juedui, dagai, yexu]

-- the adverbs are epistemic, and no auxiliary but *kěnéng* and *yīnggāi* is
example : ∀ m ∈ modals,
    m.Epistemic ↔ m ∈ [yinggai, keneng, yiding, biran, juedui, dagai, yexu] := by
  decide

end Mandarin.Modals
