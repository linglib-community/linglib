/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Cumming2026
public import Linglib.Data.Examples.Readers
public import Linglib.Languages.Korean.Evidentiality
public import Linglib.Languages.Slavic.Bulgarian.Evidentiality
public import Linglib.Semantics.Evidentiality.Temporal.Frame

/-!
# Cumming (2026): Tense and Evidence

A speaker with good reason to expect that Alma will enjoy her meal can say *Alma will enjoy the
meal* before it, but on the same grounds cannot say *Alma enjoyed the meal* after it. Cumming
answers this puzzle of Ninan's by giving the nonfuture tenses of English an evidential constraint
that is no part of their truth conditions: the speaker's evidence must be downstream of the event.
The support comes from languages with evidentials. Under Korean *-te* and *-ney* and Bulgarian
*-l* the evidential fixes when the evidence was acquired relative to speech, and the tense under it
fixes when the event was relative to the evidence, his evidential perspective. When the event was
relative to speech, the utterance perspective, follows from the two.

This file states each tense, alone or under an evidential, as a constraint on an evidential frame.
It derives the utterance perspectives of the Korean and the Bulgarian forms, shows that the
nonfuture forms of all three languages require downstream evidence while the futures under an
evidential and the *will* of a past or a present event exclude it, and checks the judgments of the
paper on the order of the three times in its scenarios.

## Main results

* `Cumming2026.derived_te`, `derived_ney`, `derived_l`: the utterance perspectives.
* `Cumming2026.downstream_of_holds`, `not_downstream_of_holds`: the forms that require downstream
  evidence and those that exclude it.
* `Cumming2026.holds_will_iff`: what the frames cannot show about the future *will*.
* `Cumming2026.judgedFelicitous_iff`: a sentence is felicitous exactly when its event is planned or
  the order of its times satisfies the constraint of its form.

## Implementation notes

* The constraints are temporal, as in the frames of `Evidential.Frame`. Cumming's own constraint is
  causal, and he prefers it to Lee's temporal one. No row turns on the difference.
* Cumming leaves open what kind of content the constraint is, beyond its not being truth
  conditional. Here it is a condition on felicity.
* The scenarios of (11c), (12b) and (21a), and when the evidence of (30) and (33a) is acquired, are
  reconstructed, as the comments of the rows say.
* A row records whether its event is planned, which exempts it. The paper calls the class loose and
  leaves its definition open.

## References

* [cumming-2026]
* [ninan-2022]
* [cariani-2021]
* [winans-2016]
* [lee-2011]
* [lee-2013]
* [koev-2017]
-/

@[expose] public section

namespace Cumming2026

open Tense Evidential Evidential.Frame
open Korean.Evidentiality (te ney)
open scoped Denotes

variable {T : Type*} [LinearOrder T] {f : Frame T}

/-! ### The constraints -/

/-- Bulgarian *-l*, whose evidence is acquired by the time of speech (§3). -/
def l : Evidential.Timed :=
  { Bulgarian.Evidentiality.lForm with acquisitionToSpeech := nonfuture }

/-- The English simple past requires downstream evidence for a past event. -/
def simplePast : Constraint := { eventToAcquisition := nonfuture, eventToSpeech := ⟦past⟧ }

/-- The English present progressive requires downstream evidence for a present event. -/
def presentProgressive : Constraint :=
  { eventToAcquisition := nonfuture, eventToSpeech := ⟦present⟧ }

/-- The future *will* places no constraint on the evidence for a future event. -/
def will : Constraint := { eventToSpeech := ⟦future⟧ }

/-- *will have* requires prospective evidence for a past event (§4). -/
def willHave : Constraint := { eventToAcquisition := ⟦future⟧, eventToSpeech := ⟦past⟧ }

/-- *will* of the present, *will now be enjoying*, requires prospective evidence for a present
event (§4). -/
def willNow : Constraint := { eventToAcquisition := ⟦future⟧, eventToSpeech := ⟦present⟧ }

/-! ### The utterance perspective

By `Evidential.Frame.Constraint.mem_derived_iff` the derived cells are exact: a future under *-te*
or *-l* is consistent with an event before, at or after speech (§3). -/

/-- Under *-te* a past or a present tense is about a past event, and a future about any. -/
theorem derived_te : (te.constraint ⟦past⟧).derived = ⟦past⟧ ∧
    (te.constraint ⟦present⟧).derived = ⟦past⟧ ∧ (te.constraint ⟦future⟧).derived = ⊤ := by
  decide

/-- Under *-ney* the event stands to speech as it stands to the evidence. -/
theorem derived_ney (t : PointAlgebra) : (ney.constraint t).derived = t := by
  revert t; decide

/-- Under *-l* a nonfuture tense is about a past or a present event, and a future about any. -/
theorem derived_l : (l.constraint nonfuture).derived = nonfuture ∧
    (l.constraint ⟦future⟧).derived = ⊤ := by
  decide

/-! ### Downstream and prospective evidence -/

/-- The nonfuture forms of the three languages require downstream evidence (§2, §3). -/
theorem downstream_of_holds : ∀ c ∈ [simplePast, presentProgressive, te.constraint ⟦past⟧,
    te.constraint ⟦present⟧, ney.constraint ⟦past⟧, ney.constraint ⟦present⟧,
    l.constraint nonfuture], c.Holds f → f.Downstream :=
  fun c hc ↦ Constraint.downstream_of_holds (by revert c; decide)

/-- The futures under an evidential and the *will* of a past or a present event require prospective
evidence, and so exclude downstream evidence (§4). They do not only lift the constraint of the
nonfuture tenses, as an operator that obviates it would (§5). -/
theorem not_downstream_of_holds : ∀ c ∈ [te.constraint ⟦future⟧, ney.constraint ⟦future⟧,
    l.constraint ⟦future⟧, willHave, willNow], c.Holds f → ¬f.Downstream :=
  fun c hc ↦ Constraint.not_downstream_of_holds (by revert c; decide)

/-- A future that required downstream evidence would be uttered before its evidence was acquired,
so no language should have one (§7). -/
theorem speechTime_lt_acquisitionTime (h : will.Holds f) (hd : f.Downstream) :
    f.speechTime < f.acquisitionTime :=
  ((compare_mem_future _ _).1 h.2.2).trans_le hd

/-- Where the evidence is in hand by speech, times alone do not tell the unconstrained *will* from a
future that requires prospective evidence. Cumming's ground for leaving it unconstrained, a film
that the speaker has already seen (note 9), needs his causal constraint. -/
theorem holds_will_iff (h : f.acquisitionTime ≤ f.speechTime) :
    will.Holds f ↔ ({ will with eventToAcquisition := ⟦future⟧ } : Constraint).Holds f := by
  simp only [will, Constraint.Holds, compare_mem_future, PointAlgebra.mem_top, true_and,
    iff_and_self]
  exact h.trans_lt

/-! ### The judgments -/

/-- The constraint of a form. -/
def Examples.Form.constraint : Examples.Form → Constraint
  | .willFuture => will
  | .simplePast => Cumming2026.simplePast
  | .willHave => Cumming2026.willHave
  | .willNow => Cumming2026.willNow
  | .presentProgressive => Cumming2026.presentProgressive
  | .tePast => te.constraint ⟦past⟧
  | .tePresent => te.constraint ⟦present⟧
  | .teFuture => te.constraint ⟦future⟧
  | .neyPast => ney.constraint ⟦past⟧
  | .neyPresent => ney.constraint ⟦present⟧
  | .neyFuture => ney.constraint ⟦future⟧
  | .lNonfuture => l.constraint nonfuture
  | .lFuture => l.constraint ⟦future⟧

/-- A frame with speech at `0` whose three times have the order of a timeline. -/
def Examples.Timeline.frame : Examples.Timeline → Frame ℤ
  | .evidenceSpeechEvent => { speechTime := 0, eventTime := 1, acquisitionTime := -1 }
  | .evidenceEventSpeech => { speechTime := 0, eventTime := -1, acquisitionTime := -2 }
  | .eventEvidenceSpeech => { speechTime := 0, eventTime := -2, acquisitionTime := -1 }
  | .evidenceEventAtSpeech => { speechTime := 0, eventTime := 0, acquisitionTime := -1 }
  | .evidenceAtEventSpeech => { speechTime := 0, eventTime := -1, acquisitionTime := -1 }
  | .allAtSpeech => { speechTime := 0, eventTime := 0, acquisitionTime := 0 }
  | .eventEvidenceAtSpeech => { speechTime := 0, eventTime := -1, acquisitionTime := 0 }
  | .evidenceAtSpeechEvent => { speechTime := 0, eventTime := 1, acquisitionTime := 0 }

-- every example has a form and a timeline
theorem form_timeline_isSome :
    ∀ x : Examples.Example, x.form.isSome ∧ x.timeline.isSome := by
  decide

/-- A sentence is felicitous exactly when its event is planned (§6) or the order of its times
satisfies the constraint of its form. -/
theorem judgedFelicitous_iff : ∀ x : Examples.Example, ∀ i ∈ x.form, ∀ t ∈ x.timeline,
    (x.datum.JudgedFelicitous ↔ x.scheduled.isSome ∨ i.constraint.Holds t.frame) := by
  decide

/-- Every planned event of the examples violates the constraint of its form. -/
theorem not_holds_of_scheduled : ∀ x : Examples.Example, x.scheduled.isSome →
    ∀ i ∈ x.form, ∀ t ∈ x.timeline, ¬i.constraint.Holds t.frame := by
  decide

end Cumming2026
