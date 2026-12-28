/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs

/-!
# Cells that share a form

A paradigm is syncretic where one form fills several of its cells, as English *are* fills the
second person singular and the plurals. This file defines the finite set of cells that a form
fills, both for a function giving each cell one form and for a table whose cells may have no form
or several. For a function `g` from cells to a semilattice, it defines the infimum of `g` over the
cells that share the form of a given cell. When `g` gives the features of a cell, this infimum is
the features that those cells have in common.

## Main definitions

* `Morphology.formCells`: the cells that a function realizes as a given form.
* `Morphology.formCellsOf`: the cells to which a table gives a given form.
* `Morphology.fibreInf`: the infimum of a function over the cells that share the form of a cell.

## References

* [baerman-2015]
-/

@[expose] public section

namespace Morphology

variable {Cell F : Type*}

/-- The cells that `p` realizes as the form `f`. -/
def formCells [Fintype Cell] [DecidableEq F] (p : Cell → F) (f : F) : Finset Cell :=
  Finset.univ.filter (p · = f)

@[simp] theorem mem_formCells [Fintype Cell] [DecidableEq F] {p : Cell → F} {f : F} {c : Cell} :
    c ∈ formCells p f ↔ p c = f := by
  simp [formCells]

/-- The cells to which the table `p` gives the form `f`. A cell may have no form or several. -/
def formCellsOf [Fintype Cell] [DecidableEq F] (p : Cell → Finset F) (f : F) : Finset Cell :=
  Finset.univ.filter (f ∈ p ·)

@[simp] theorem mem_formCellsOf [Fintype Cell] [DecidableEq F] {p : Cell → Finset F} {f : F}
    {c : Cell} : c ∈ formCellsOf p f ↔ f ∈ p c := by
  simp [formCellsOf]

section FibreInf

variable {α : Type*} [SemilatticeInf α] [Fintype Cell] [DecidableEq F] {p : Cell → F}
  {g : Cell → α} {c d : Cell} {a : α}

/-- The infimum of `g` over the cells that `p` realizes as it does the cell `c`. -/
def fibreInf (p : Cell → F) (g : Cell → α) (c : Cell) : α :=
  (formCells p (p c)).inf' ⟨c, mem_formCells.2 rfl⟩ g

theorem le_fibreInf_iff : a ≤ fibreInf p g c ↔ ∀ d, p d = p c → a ≤ g d := by
  simp [fibreInf]

theorem fibreInf_le : fibreInf p g c ≤ g c := le_fibreInf_iff.1 le_rfl c rfl

theorem fibreInf_congr (h : p c = p d) : fibreInf p g c = fibreInf p g d := by
  simp only [fibreInf, h]

end FibreInf

end Morphology
