/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Category.Verb.ArgumentFrame.Basic

/-!
# Case frames

A case frame of a predicate gives the case of its subject, if it has one, and the cases of its
objects in their unmarked linear order, over the cases of a language: nominative–dative–accusative
for Icelandic *gefa* 'give'. A lone dative may be a subject or an object, and the two are different
case frames, as in the passives Icelandic *Honum var hjálpað* and German *Ihm wurde geholfen*, both
'he was helped'.

Beside an argument frame, a case frame labels the core arguments with their cases, the subject with
its own and each object with that of its place among the core objects.

## Main definitions

* `CaseFrame`: the subject's case, if any, and the objects' cases
* `CaseFrame.cases`: the cases in order, the subject's first
* `CaseFrame.caseAt`: the case of a slot of an argument frame
* `CaseFrame.argumentFrame`: the argument frame whose core arguments bear the cases

## Main results

* `CaseFrame.map_caseAt_argumentFrame`: the core slots of that argument frame bear the cases
  in order

## Implementation notes

A case frame records which cases the arguments bear and nothing of where they come from. Which
cases a verb assigns lexically and which fall out of the configuration is what accounts of case
disagree about, and each study states its own.

`CaseFrame` is not under `Verb` because adjectives and nouns take complements too, as for
`ArgumentFrame`.

## References

* [zaenen-maling-thrainsson-1985]
* [thrainsson-2007]
-/

@[expose] public section

/-- A predicate's case frame is the case of its subject, `none` where it has no subject bearing
case, and the cases of its objects in their unmarked linear order, the cases being those of the
language, `C`. -/
structure CaseFrame (C : Type*) where
  /-- The case of the subject; `none` where no subject bears case. -/
  subject : Option C
  /-- The cases of the objects, in linear order. -/
  objects : List C := []
  deriving DecidableEq, Repr

namespace CaseFrame

open ArgumentFrame (Slot)

variable {C : Type*} (a : CaseFrame C)

/-- The cases in order, the subject's before the objects'. -/
def cases : List C := a.subject.toList ++ a.objects

/-- The case of a slot of the argument frame `fr`, the subject's or that of the slot's place among
the core objects; `none` for a slot that is not a core argument. -/
def caseAt (fr : ArgumentFrame) (s : Slot) : Option C :=
  (fr.coreRank s).bind fun
    | 0 => a.subject
    | i + 1 => a.objects[i]?

/-- The argument frame whose core arguments bear the cases of `a`: a nominal subject if `a` has a
subject, and a nominal complement for each object. -/
def argumentFrame : ArgumentFrame :=
  ⟨a.subject.map fun _ ↦ .nominal, a.objects.map fun _ ↦ .nominal⟩

theorem slots_argumentFrame : a.argumentFrame.slots =
    (a.subject.map fun _ ↦ Slot.external).toList ++
      (List.range a.objects.length).map .complement := by
  simp [ArgumentFrame.slots, argumentFrame, Function.comp_def]

theorem coreSlots_argumentFrame : a.argumentFrame.coreSlots = a.argumentFrame.slots := by
  rw [ArgumentFrame.coreSlots, List.filter_eq_self, slots_argumentFrame]
  intro s hs
  obtain ⟨_ | c, os⟩ := a <;> cases s <;>
    simp_all [ArgumentFrame.get?, argumentFrame, ArgumentFrame.Position.IsNominal,
      ArgumentFrame.Position.kind]

theorem coreObjects_argumentFrame :
    a.argumentFrame.coreObjects = (List.range a.objects.length).map .complement := by
  rw [ArgumentFrame.coreObjects, coreSlots_argumentFrame, slots_argumentFrame]
  obtain ⟨_ | c, os⟩ := a <;> simp [List.filter_eq_self.2]

@[simp] theorem caseAt_argumentFrame_external :
    a.caseAt a.argumentFrame .external = a.subject := by
  rw [caseAt, ArgumentFrame.coreRank, coreSlots_argumentFrame, slots_argumentFrame]
  obtain ⟨_ | c, os⟩ := a <;> simp

@[simp] theorem caseAt_argumentFrame_complement (i : ℕ) :
    a.caseAt a.argumentFrame (.complement i) = a.objects[i]? := by
  rw [caseAt, ArgumentFrame.coreRank, coreObjects_argumentFrame]
  swap; · simp
  by_cases hi : i < a.objects.length
  · have : ((List.range a.objects.length).map Slot.complement).idxOf? (.complement i) = some i :=
      List.idxOf?_eq_some_iff.2 ⟨by simpa using hi, by simp, fun j hj ↦ by simp; omega⟩
    simp [this]
  · have : ((List.range a.objects.length).map Slot.complement).idxOf? (.complement i) = none := by
      simpa using hi
    simp [this, List.getElem?_eq_none (not_lt.1 hi)]

/-- The core slots of `a.argumentFrame` bear the cases of `a` in order. -/
theorem map_caseAt_argumentFrame :
    a.argumentFrame.coreSlots.map (a.caseAt a.argumentFrame) = a.cases.map some := by
  rw [coreSlots_argumentFrame, slots_argumentFrame, List.map_append, List.map_map, cases,
    List.map_append]
  congr 1
  · cases h : a.subject <;> simp [h]
  · exact List.ext_getElem (by simp) (by simp)

end CaseFrame
