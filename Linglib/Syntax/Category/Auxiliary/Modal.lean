/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Evidentiality.Basic
public import Linglib.Semantics.Modality.ModalItem
public import Linglib.Syntax.Category.Auxiliary.Basic

/-!
# Modal auxiliaries

A modal auxiliary is an auxiliary that is also a modal item, expressing force–flavor pairs. It may
also mark the source of information, as German *sollen* reports a rumour; since its main meaning is
modal, that evidential extension makes it an evidentiality strategy.

## Main definitions

* `ModalAuxiliary`: the entry of an auxiliary that is a modal item.
* `ModalAuxiliary.toEvidential`, `ModalAuxiliary.strategies`: the evidential extension of a
  modal auxiliary, and the strategies among a list of them.

## Implementation notes

The evidential extension belongs to the auxiliary rather than to the modal item, since a modal
adverb with an evidential sense is a lexical means, neither an evidential nor a strategy.

## References

* [aikhenvald-2004]
-/

@[expose] public section

/-- A modal auxiliary is an auxiliary that is a modal item, with the force–flavor pairs it
expresses. -/
structure ModalAuxiliary extends Auxiliary.Form, ModalItem where
  /-- The information sources the auxiliary's evidential extension covers, empty when it has
  none. -/
  evidential : Finset Evidential.Parameter := ∅
  deriving DecidableEq

attribute [coe] ModalAuxiliary.toForm

instance : CoeOut ModalAuxiliary Auxiliary.Form := ⟨ModalAuxiliary.toForm⟩

namespace ModalAuxiliary

/-- The evidential extension of a modal auxiliary: its form, with the sources the extension
covers. -/
def toEvidential (m : ModalAuxiliary) : Evidential :=
  { morphs := [.free m.form], covers := m.evidential }

/-- The evidentiality strategies among modal auxiliaries are the extensions of those that have
one. -/
def strategies (ms : List ModalAuxiliary) : List Evidential :=
  (ms.filter (·.evidential.Nonempty)).map toEvidential

end ModalAuxiliary
