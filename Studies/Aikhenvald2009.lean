module

public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.DeriveFintype
public import Linglib.Data.Examples.Aikhenvald2009
public import Linglib.Data.Examples.Gloss
public import Studies.Aikhenvald2008

/-!
# Aikhenvald (2009): The Semantics of Clause Linking in Manambu

Manambu links clauses chiefly by chaining medial clauses before a final clause, and the chapter
sorts the language's devices by Dixon's semantic types of clause linking, six types with sixteen
kinds (`Linking`). `linkings` gives each
marker of medial clauses the kinds it marks: temporal succession for *-taka* and *-kǝb*, relative
time for *-ta:y*, relative time, same-event addition, or real manner for *-n*, cause for *-lǝk*,
an unlikely condition for *-ga:y*, and relative time, cause, or real condition for the completives
*-ku* and *-k*. The completives are thus polysemous over time, cause, and condition, and each of
the three has a dedicated device: the completive verb *napa-*, which with a completive marker
leaves only the reading 'after' (`completiveLinkings`), the causal *-lǝk*, and *-ga:y*
(`polysemy_resolved`). Medial clauses mark every temporal kind (`temporal_marked`) and never
unordered addition (`unorderedAddition_not_marked`).

## Implementation notes

*-ta:y-kǝb*, which the chapter's summary table omits, is given the linking of *-kǝb*, whose
same-subject form it is. The conditional reading of a completive clause arises when the focal
clause is in the future, which is not modelled: a completive clause is predicted to allow all
three readings, and only the readings an example is given are compared. The marker of each
medial clause is read off the row, which marks the clause's predicate and names its marker. The
examples of the 2008 grammar are those of its chapter on medial clauses.

## References

* [aikhenvald-2009]
* [aikhenvald-2008]
* [dixon-2009]
-/

@[expose] public section

namespace Aikhenvald2009

open Manambu MedialMarker

/-! ### Dixon's kinds of clause linking

In most kinds one clause is the focal clause, the central activity or state, and the other a
supporting clause that sets out its temporal milieu, a condition, or a presupposition for it. -/

/-- The six semantic types of clause linking. -/
inductive LinkingType where
  | temporal
  | consequence
  | possibleConsequence
  | addition
  | alternatives
  | manner
  deriving DecidableEq, Repr, Fintype

/-- The kinds of clause linking, the semantic relations in which a supporting clause stands to
its focal clause. -/
inductive Linking where
  /-- Temporal succession: one event and then the other. -/
  | succession
  /-- Relative time: the time of one event located by the other, as with 'after', 'before',
  'when', 'since', 'until', and 'while'. -/
  | relativeTime
  /-- The supporting clause is a condition on the focal clause. -/
  | conditional
  /-- The supporting clause gives the reason for the focal clause. -/
  | cause
  /-- The focal clause is a natural consequence of the supporting clause. -/
  | result
  /-- The focal clause is done so that the event of the other will come about. -/
  | purpose
  /-- The supporting clause is a consequence to be guarded against, as with 'lest' and
  'in case'. -/
  | possibleConsequence
  /-- Two pieces of information are added, in no order. -/
  | unorderedAddition
  /-- The clauses describe two aspects of one event. -/
  | sameEventAddition
  /-- The second clause elaborates on the first. -/
  | elaboration
  /-- The focal clause holds against what the supporting clause would lead one to expect, as
  with 'but' and 'although'. -/
  | contrast
  /-- The clauses are alternatives, as with 'or'. -/
  | disjunction
  /-- One alternative is rejected for the other, as with 'instead of'. -/
  | rejection
  /-- One alternative is preferred to the other, as with 'rather than'. -/
  | suggestion
  /-- The supporting clause says how the event of the focal clause is done. -/
  | realManner
  /-- The supporting clause says how the event of the focal clause appears to be done, as with
  'as if'. -/
  | hypotheticalManner
  deriving DecidableEq, Repr, Fintype

/-- The type of a kind of linking. -/
def Linking.type : Linking → LinkingType
  | .succession | .relativeTime | .conditional => .temporal
  | .cause | .result | .purpose => .consequence
  | .possibleConsequence => .possibleConsequence
  | .unorderedAddition | .sameEventAddition | .elaboration | .contrast => .addition
  | .disjunction | .rejection | .suggestion => .alternatives
  | .realManner | .hypotheticalManner => .manner

/-! ### The markers of medial clauses -/

/-- The kinds of clause linking a marker of medial clauses marks. -/
def linkings : MedialMarker → Finset Linking
  | ku | k => {.relativeTime, .cause, .conditional}
  | tay => {.relativeTime}
  | taka | keb | taykeb => {.succession}
  | lek => {.cause}
  | gay => {.conditional}
  | n => {.relativeTime, .sameEventAddition, .realManner}

/-- The kinds of linking a medial clause marks when *napa-* carries its marker, the succession or
relative time of the marker. -/
def completiveLinkings (m : MedialMarker) : Finset Linking :=
  linkings m ∩ {.succession, .relativeTime}

/-- Medial clauses mark every kind of temporal linking. -/
theorem temporal_marked {l : Linking} (h : l.type = .temporal) : ∃ m, l ∈ linkings m := by
  decide +revert

theorem unorderedAddition_not_marked (m : MedialMarker) : .unorderedAddition ∉ linkings m := by
  decide +revert

/-- Each kind of linking a completive marks has a device that marks it alone: *napa-* for relative
time, *-lǝk* for cause and *-ga:y* for condition. -/
theorem polysemy_resolved {m : MedialMarker} (hm : m = ku ∨ m = k) :
    linkings m = completiveLinkings m ∪ linkings lek ∪ linkings gay ∧
      completiveLinkings m = {.relativeTime} ∧ linkings lek = {.cause} ∧
      linkings gay = {.conditional} := by
  rcases hm with rfl | rfl <;> decide

theorem completiveLinkings_nonempty {m : MedialMarker} (h : m.WithCompletive) :
    (completiveLinkings m).Nonempty := by
  decide +revert

/-! ### The readings of completive clauses -/

/-- The row has the completive verb *napa-*. -/
def WithNapa (e : Datum) : Prop := ∃ w ∈ e.glossedWords, "COMPL.VB".toList ∈ w.glosses

instance : DecidablePred WithNapa := fun _ ↦ inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- The kinds of linking a completive clause of the row is predicted to mark. -/
def predicted (e : Datum) (m : MedialMarker) : Finset Linking :=
  if WithNapa e then completiveLinkings m else linkings m

/-- The kind of linking of a reading of the chapter's examples. -/
def linking : Examples.Reading → Linking
  | .after => .relativeTime
  | .because => .cause
  | .condition => .conditional

/-- The kind of linking of a reading of the grammar's examples. -/
def linking₂₀₀₈ : Aikhenvald2008.Examples.Reading → Linking
  | .after => .relativeTime
  | .because => .cause

/-- The language file entry of a marker that a row names. -/
def Examples.Lexeme.entry : Examples.Lexeme → MedialMarker
  | .ku => MedialMarker.ku
  | .k => MedialMarker.k

/-- The markers of a row's medial clauses, in order. -/
def markers (x : Examples.Example) : List MedialMarker := (x.lexemes .medial).map (·.entry)

-- the last word of each marked predicate ends in the morphs of its marker
theorem morphs_suffix : ∀ x : Examples.Example, ∀ s ∈ x.datum.spans, ∀ l ∈ Examples.lexeme? s,
    ∃ w ∈ (s.words x.datum).getLast?, l.entry.morphs.map (·.form.toList) <:+ w.morphs := by
  decide

/-- A completive clause has the readings 'after', 'because', and 'if' the chapter gives it, and
with *napa-* only 'after': (10), (11), (12). -/
theorem readings : ∀ x : Examples.Example, ∀ m ∈ markers x, ∀ r, ∀ j ∈ x.reading r,
    (j = .acceptable ↔ linking r ∈ predicted x.datum m) := by
  decide

/-- So do the grammar's completive clauses, (18.17) and (18.53). -/
theorem readings₂₀₀₈ : ∀ x : Aikhenvald2008.Examples.Example, ∀ m ∈ Aikhenvald2008.markers x,
    ∀ r, ∀ j ∈ x.reading r, (j = .acceptable ↔ linking₂₀₀₈ r ∈ predicted x.datum m) := by
  decide

end Aikhenvald2009
