/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Morphology.Inflection.Paradigm.Syncretism
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.Setoid.Partition

/-!
# Morphomes

The cells of a paradigm that receive the same form make up a syncretism class, an equivalence
class of the kernel of the function `p : Cell → F` from cells to forms. A morphome is a syncretism
class of more than one cell that is not a natural class. This file defines syncretism classes,
morphomes relative to a predicate `Natural : Set Cell → Prop`, and the natural classes given by a
conjunction of feature values, where a feature is the partition of the cells it induces.

## Main definitions

* `Morphology.syncretismClass`: the cells realized as a given cell is.
* `Morphology.IsMorphome`: a syncretism class of more than one cell that is not natural.
* `Morphology.IsValueConjunction`: the cells that agree with some cell on some of the features.

## Implementation notes

Naturalness is a parameter because it may be a matter of degree, in which case `Natural` is a
threshold on that scale. A morphome is usually required to be systematic as well, recurring under
more than one exponent or allomorph. That requirement is not part of `IsMorphome`, which also
holds of the cells left to an elsewhere form when these are no natural class. The kernel is
symmetric, so it does not record the direction of a syncretism.

## References

* [aronoff-1994]
* [baerman-2015]
* [herce-2023]
-/

@[expose] public section

namespace Morphology

variable {Cell F : Type*}

/-- The syncretism class of the cell `a`, the cells that `p` realizes as it does `a`. -/
def syncretismClass (p : Cell → F) (a : Cell) : Set Cell := {x | p x = p a}

theorem syncretismClass_mem_classes (p : Cell → F) (a : Cell) :
    syncretismClass p a ∈ (Setoid.ker p).classes :=
  Setoid.mem_classes (Setoid.ker p) a

theorem coe_formCells [Fintype Cell] [DecidableEq F] (p : Cell → F) (a : Cell) :
    (formCells p (p a) : Set Cell) = syncretismClass p a := by
  ext c; simp [syncretismClass]

/-- A morphome is a syncretism class of `p` that has more than one cell and is not a `Natural`
class. -/
def IsMorphome (p : Cell → F) (Natural : Set Cell → Prop) (c : Set Cell) : Prop :=
  c ∈ (Setoid.ker p).classes ∧ c.Nontrivial ∧ ¬ Natural c

theorem isMorphome_syncretismClass (p : Cell → F) (Natural : Set Cell → Prop)
    (a : Cell) (hnt : (syncretismClass p a).Nontrivial)
    (hnat : ¬ Natural (syncretismClass p a)) :
    IsMorphome p Natural (syncretismClass p a) :=
  ⟨syncretismClass_mem_classes p a, hnt, hnat⟩

theorem isMorphome_of_formCells [Fintype Cell] [DecidableEq F] (p : Cell → F) (a : Cell)
    (Natural : Set Cell → Prop) {X : Finset Cell} (hX : formCells p (p a) = X)
    (hnt : 1 < X.card) (hnat : ¬ Natural ↑X) : IsMorphome p Natural ↑X := by
  have hX' : (↑X : Set Cell) = syncretismClass p a := by rw [← hX, coe_formCells]
  rw [hX']
  exact isMorphome_syncretismClass p Natural a
    (hX' ▸ Finset.nontrivial_coe.mpr (Finset.one_lt_card_iff_nontrivial.mp hnt)) (hX' ▸ hnat)

/-! ### Value conjunctions -/

variable {ι : Type*}

/-- A set of cells is a value conjunction for the features `feats` when it consists of the cells
that agree with some cell on some of the features. These are the natural classes of
[herce-2023]. -/
def IsValueConjunction (feats : ι → Setoid Cell) (X : Set Cell) : Prop :=
  ∃ (S : Finset ι) (c₀ : Cell), X = {c | ∀ i ∈ S, feats i c c₀}

theorem isValueConjunction_coe_iff [Fintype Cell] [DecidableEq Cell] (feats : ι → Setoid Cell)
    [∀ i, DecidableRel (feats i)] (X : Finset Cell) :
    IsValueConjunction feats ↑X ↔
      ∃ (S : Finset ι) (c₀ : Cell), Finset.univ.filter (fun c ↦ ∀ i ∈ S, feats i c c₀) = X := by
  simp only [IsValueConjunction, ← Finset.coe_inj, Finset.coe_filter, Finset.mem_univ, true_and,
    eq_comm]

end Morphology
