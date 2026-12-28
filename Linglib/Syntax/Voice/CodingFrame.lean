/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Category.Verb.Diathesis.Basic
public import Linglib.Syntax.Voice.TermRole

/-!
# Coding frames

A *coding frame* gives each potential participant of a verb a status: a nominal term, an
incorporated noun, an implied participant, or absent. The terms are labelled, by their coding or
by their transitivity-related roles. A frame labelled by roles is transitive when it has an A
and a P, and impersonal when it has neither an A nor an S.

## Main definitions

* `CodingFrame.Status`, `CodingFrame`: a participant's status, and a coding frame.
* `CodingFrame.Status.Nuclear`: the participant is a core term.
* `CodingFrame.Transitive`, `CodingFrame.Impersonal`: properties of a frame labelled by roles.
* `ArgumentFrame.statusWith`, `Diathesis.codingFrameWith`: the coding frame of a diathesis whose
  core slots are labelled by a function.
* `Diathesis.codingFrame`: the coding frame of a diathesis, labelled by roles.

## Implementation notes

Creissels's coding frame is the coding a verb imposes on the phrases of its essential
participants. A frame here also gives a status to a participant that is not essential, such as an
applied oblique, and to one outside participant structure, since the types of voice alternation
compare all of them.

## References

* [creissels-2024]
* [levin-1993]
-/

@[expose] public section

namespace CodingFrame


/-- A coding frame expresses a potential participant of its verb as a nominal term, labelled in
`κ` by its role or by its coding, or as an incorporated noun, leaves it implied but unexpressed,
or has it outside participant structure. -/
inductive Status (κ : Type*) where
  | term (x : κ)
  | incorporated
  | implicit
  | absent
  deriving DecidableEq, Repr

namespace Status

variable {κ κ' : Type*}

/-- The status with the label of its term changed by `f`. -/
def map (f : κ → κ') : Status κ → Status κ'
  | term x => term (f x)
  | incorporated => incorporated
  | implicit => implicit
  | absent => absent

@[simp] theorem map_term (f : κ → κ') (x : κ) : (term x).map f = term (f x) := rfl

theorem map_eq_term_iff {f : κ → κ'} {s : Status κ} {y : κ'} :
    s.map f = term y ↔ ∃ x, s = term x ∧ f x = y := by
  cases s <;> simp [map]

@[simp] theorem map_eq_absent_iff {f : κ → κ'} {s : Status κ} : s.map f = absent ↔ s = absent := by
  cases s <;> simp [map]

/-- The label of the nominal term. -/
def role : Status κ → Option κ
  | term r => some r
  | _ => none

/-- A participant is nuclear when it is expressed as a core term. -/
def Nuclear : Status TermRole → Prop
  | term r => r ≠ .X
  | _ => False

instance : DecidablePred Nuclear := fun s ↦ by cases s <;> unfold Nuclear <;> infer_instance

end Status

end CodingFrame

/-- A coding frame of a verb gives each of its potential participants a status, its terms
labelled in `κ`. -/
abbrev CodingFrame (ι κ : Type*) := ι → CodingFrame.Status κ

namespace CodingFrame

variable {ι : Type*} (c : CodingFrame ι TermRole)

/-- A transitive construction has an A term and a P term. -/
def Transitive : Prop := (∃ i, c i = .term .A) ∧ ∃ i, c i = .term .P

/-- An impersonal construction has neither an A term nor an S term. -/
def Impersonal : Prop := ∀ i, c i ≠ .term .A ∧ c i ≠ .term .S

section Fintype

variable [Fintype ι] [DecidableEq ι]

instance : Decidable c.Transitive := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable c.Impersonal := inferInstanceAs (Decidable (∀ _, _))

end Fintype

end CodingFrame

/-- The status a frame gives the participant of slot `s`, where `label` labels the core slots: a
term with its label if `s` is labelled, a term labelled `oblique` if it is expressed otherwise, and
absent if it is an expletive or unfilled. An incorporated noun expresses its participant without a
term ([creissels-2024] §17.2.2). An implicit slot leaves its participant implied, unless it is
understood as the subject itself or as its members; then the subject's term cumulates the two
([creissels-2024] §8.3.3). Levin's understood reflexive and reciprocal objects are therefore
cumulations, not implied participants. -/
def ArgumentFrame.statusWith {κ : Type*} (fr : ArgumentFrame)
    (label : ArgumentFrame.Slot → Option κ) (oblique : κ)
    (s : ArgumentFrame.Slot) : CodingFrame.Status κ :=
  match label s, fr.get? s with
  | some x, _ => .term x
  | none, some .incorporated => .incorporated
  | none, some (.implicit i) =>
      if i = {.reflexive} ∨ i = {.reciprocal} then (label .external).elim .implicit .term
      else .implicit
  | none, some p => if p.IsExpressed then .term oblique else .absent
  | none, none => .absent

/-- The status a frame gives the participant of slot `s`, labelled by transitivity-related role:
that of its argument role if `s` is a core slot, and X if it is an expressed oblique. -/
def ArgumentFrame.status (fr : ArgumentFrame) :
    ArgumentFrame.Slot → CodingFrame.Status TermRole :=
  fr.statusWith (fun s ↦ (fr.argumentRole s).map .ofArgumentRole) .X

/-- The coding frame of a diathesis whose core slots are labelled by `label` gives each participant
the status of its slot, absent where the diathesis leaves it out. -/
def Diathesis.codingFrameWith {κ : Type*} {n : ℕ} (d : Diathesis n)
    (label : ArgumentFrame.Slot → Option κ) (oblique : κ) : CodingFrame (Fin n) κ :=
  fun i ↦ (d.links.get i).elim .absent (d.toArgumentFrame.statusWith label oblique)

/-- The coding frame of a diathesis, its terms labelled by transitivity-related role. -/
def Diathesis.codingFrame {n : ℕ} (d : Diathesis n) : CodingFrame (Fin n) TermRole :=
  d.codingFrameWith (fun s ↦ (d.argumentRole s).map .ofArgumentRole) .X
