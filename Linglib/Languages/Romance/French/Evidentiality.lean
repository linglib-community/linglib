module

public import Linglib.Languages.Romance.French.Conjugation
public import Linglib.Semantics.Evidentiality.Basic

/-!
# French evidentiality

French has no evidentials proper, but its conditional and its future have evidential extensions.
The conditional in a statement marks information as taken from another source that the speaker does
not vouch for, a use frequent in newspaper reports. In a yes–no question it marks a conjecture. The
future marks one too, though rarely today. The main meanings of the two tenses are others, for the
conditional future in the past, hypothesis, and counterfactual, which makes these uses evidentiality
strategies in Aikhenvald's sense. Mélac and Bres argue that the uses belong to the meaning of the
two tenses. The evidential readings of the *passé composé* and the imperfect, they find, come from
the context, and the strategies here leave those out.

## Implementation notes

The strategies are cited by their third person singular, read off `French.Conjugation`. Mélac and
Bres call the conjectural uses inferential without separating inference from assumption, so they
cover both. The restriction of one use of the conditional to questions is not represented.

## References

* [aikhenvald-2004]
* [melac-bres-2025]
-/

@[expose] public section

namespace French.Evidentiality

open Evidential

/-- French has no evidentials proper. -/
def evidentials : List Evidential := []

/-- The conditional of a statement in its reportative use, as *aurait* in newspaper reports. -/
def reportativeConditional : Evidential :=
  { morphs := (Conjugation.conditionalEndings.realize (.personNumber .third .singular)).getD [],
    covers := {.hearsay, .quotative} }

/-- The conditional of a yes–no question in its conjectural use. -/
def conjecturalConditional : Evidential :=
  { reportativeConditional with covers := {.inference, .assumption} }

/-- The future in its conjectural use. -/
def conjecturalFuture : Evidential :=
  { morphs := (Conjugation.futureEndings.realize (.personNumber .third .singular)).getD [],
    covers := {.inference, .assumption} }

/-- The evidentiality strategies. -/
def strategies : List Evidential :=
  [reportativeConditional, conjecturalConditional, conjecturalFuture]

/-- The conditional is a reportative strategy and a conjectural one. -/
theorem isReportative_and_isInferential_conditional :
    reportativeConditional.IsReportative ∧ conjecturalConditional.IsInferential ∧
      reportativeConditional.morphs = conjecturalConditional.morphs := by
  decide +kernel

end French.Evidentiality
