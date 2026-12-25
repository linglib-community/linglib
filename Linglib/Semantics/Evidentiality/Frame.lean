module

public import Linglib.Semantics.Evidentiality.Basic
public import Linglib.Semantics.Tense.Defs

/-!
# Evidential frames

An evidential frame locates an assertion by three times: the time of speech, the time of the
event, and the time at which the speaker acquires the evidence for the assertion, the learning
time of Koev's account of the Bulgarian evidential and the acquisition time of Cumming's account
of tense-evidential paradigms. Evidence is downstream of the event when the event precedes or
coincides with its acquisition, so that on linear time the event stands to the acquisition in a
nonfuture position.

A constraint on a frame restricts each of its three relations to a cell of the tense partition:
the event to the acquisition, which Cumming calls the evidential perspective, the acquisition
to speech, and the event to speech, his utterance perspective. The first two compose, so a
constraint that leaves the utterance perspective open may still restrict it, and on dense time
without endpoints the positions of the event relative to speech that a constraint allows are
exactly those of its derived cell (`Evidential.Frame.Constraint.mem_derived_iff`). Downstream
evidence is the constraint whose first cell is the nonfuture.

An evidential that fixes when its evidence was acquired, as Korean *-te* fixes it before speech
and *-ney* at speech, carries the cell of its acquisition relative to speech
(`Evidential.Timed`), and a tense under it fixes the evidential perspective
(`Evidential.Timed.constraint`).

## Main definitions

* `Evidential.Frame`: the speech time, the event time and the acquisition time of an
  assertion.
* `Evidential.Frame.Downstream`: the event is no later than the acquisition of the
  evidence.
* `Evidential.Frame.Constraint`: a cell for each of the frame's three relations, with
  `Constraint.Holds` its satisfaction and `Constraint.derived` the cell of the event relative to
  speech that the three leave.
* `Evidential.Timed`: an evidential together with the cell of its acquisition relative to
  speech.

## Implementation notes

* Downstream evidence is read temporally, the event no later than the acquisition, as in
  Koev's and Lee's accounts and Cumming's tables; Cumming's own constraint is causal.
* Every evidence-based assertion has its evidence in hand by the time of speech, so the
  nonfuture cell of acquisition relative to speech is not lexical content; only an evidential
  that fixes a finer cell is timed.
* The acquisition stands between the event and speech as the point of reference does in a
  `Tense.ReichenbachFrame`, and the two frames compose their relations alike. They are separate
  types, as whether the acquisition is a point of reference is a claim of an analysis.

## TODO

A constraint is a qualitative constraint network in the point algebra on three named times,
and `Constraint.derived` its path consistency at one pair of them. Networks on any number of
times, with their closure, await a consumer.

## References

* [cumming-2026]
* [koev-2017]
* [lee-2013]
* [huijsmans-2025]
-/

@[expose] public section

namespace Evidential

open Tense

open scoped Denotes

/-- An evidential frame consists of the time of speech, the time of the event, and the time at
which the speaker acquires the evidence for the assertion. -/
structure Frame (T : Type*) where
  /-- The time at which the utterance occurs. -/
  speechTime : T
  /-- The time at which the event occurs. -/
  eventTime : T
  /-- The time at which the speaker acquires the evidence for the assertion. -/
  acquisitionTime : T

namespace Frame

variable {T : Type*}

/-- The evidence is downstream of the event when the event precedes or coincides with its
acquisition. -/
def Downstream [LE T] (f : Frame T) : Prop := f.eventTime ≤ f.acquisitionTime

instance [LE T] [DecidableLE T] (f : Frame T) : Decidable f.Downstream :=
  inferInstanceAs (Decidable (f.eventTime ≤ f.acquisitionTime))

theorem downstream_iff [LinearOrder T] (f : Frame T) :
    f.Downstream ↔ compare f.eventTime f.acquisitionTime ∈ nonfuture :=
  (compare_mem_nonfuture _ _).symm

/-- A constraint on an evidential frame restricts each of its three relations to a cell of the
tense partition, `⊤` where it leaves the relation open. -/
structure Constraint where
  /-- The cell of the event relative to the acquisition of the evidence, Cumming's evidential
  perspective. -/
  eventToAcquisition : PointAlgebra := ⊤
  /-- The cell of the acquisition of the evidence relative to speech. -/
  acquisitionToSpeech : PointAlgebra := ⊤
  /-- The cell of the event relative to speech, Cumming's utterance perspective. -/
  eventToSpeech : PointAlgebra := ⊤
  deriving DecidableEq

namespace Constraint

variable [LinearOrder T] {c : Constraint} {f : Frame T}

/-- A frame satisfies a constraint when each of its three relations lies in the constraint's
cell. -/
def Holds (c : Constraint) (f : Frame T) : Prop :=
  compare f.eventTime f.acquisitionTime ∈ c.eventToAcquisition ∧
    compare f.acquisitionTime f.speechTime ∈ c.acquisitionToSpeech ∧
    compare f.eventTime f.speechTime ∈ c.eventToSpeech

instance (c : Constraint) (f : Frame T) : Decidable (c.Holds f) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The cell of the event relative to speech that a constraint leaves: the composition of the
relations of the event to the acquisition and of the acquisition to speech, within the cell the
constraint gives. -/
def derived (c : Constraint) : PointAlgebra :=
  c.acquisitionToSpeech * c.eventToAcquisition ⊓ c.eventToSpeech

theorem compare_mem_derived (h : c.Holds f) : compare f.eventTime f.speechTime ∈ c.derived :=
  PointAlgebra.mem_inf.2 ⟨PointAlgebra.compare_mem_mul h.1 h.2.1, h.2.2⟩

/-- On dense time without endpoints the derived cell is exact: it holds the positions of the event
relative to speech in the frames that satisfy the constraint, and no others. -/
theorem mem_derived_iff [Nonempty T] [DenselyOrdered T] [NoMinOrder T] [NoMaxOrder T]
    {o : Ordering} :
    o ∈ c.derived ↔ ∃ f : Frame T, c.Holds f ∧ compare f.eventTime f.speechTime = o := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h, ho⟩ ↦ ho ▸ compare_mem_derived h⟩
  obtain ⟨hm, hs⟩ := PointAlgebra.mem_inf.1 h
  obtain ⟨e, a, s, h₁, h₂, rfl⟩ := (PointAlgebra.mem_mul_iff_exists T).1 hm
  exact ⟨⟨s, e, a⟩, ⟨h₁, h₂, hs⟩, rfl⟩

theorem downstream_of_holds (hc : c.eventToAcquisition ≤ nonfuture) (h : c.Holds f) :
    f.Downstream :=
  f.downstream_iff.2 (hc h.1)

/-- Prospective evidence, acquired before the event, is not downstream of it. -/
theorem not_downstream_of_holds (hc : c.eventToAcquisition ≤ ⟦future⟧) (h : c.Holds f) :
    ¬f.Downstream :=
  not_le.2 ((compare_mem_future _ _).1 (hc h.1))

end Constraint

end Frame

/-! ### Timed evidentials -/

/-- A timed evidential is an evidential that fixes when its evidence was acquired, by the cell
of the acquisition relative to speech. -/
structure Timed extends Evidential where
  /-- The cell of the acquisition of the evidence relative to speech. -/
  acquisitionToSpeech : PointAlgebra

/-- The constraint of a tense under a timed evidential: the evidential fixes the relation of the
acquisition to speech, and the tense, with the cell `t`, that of the event to the acquisition. -/
def Timed.constraint (e : Timed) (t : PointAlgebra) : Frame.Constraint :=
  { eventToAcquisition := t, acquisitionToSpeech := e.acquisitionToSpeech }

end Evidential
