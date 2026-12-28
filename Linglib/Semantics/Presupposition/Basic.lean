/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Logic.Trivalent.Part

/-!
# Presupposition in trivalent semantics

A sentence with a presupposition denotes a trivalent proposition `p : W → Trivalent`, defined where
its presupposition holds. The presupposition of `p` is `Trivalent.dom p`, and the sentence that
presupposes `A` and asserts `B` denotes the conditional event `Trivalent.condEvent A B`. This file
defines the denotations of sentences with definite descriptions and with factive predicates.

A compound sentence need not inherit the presuppositions of its parts.

Examples [heim-1983]: (1); (2); (3)

Negation preserves a presupposition.

Examples [beaver-2001]: E168; E169

## Main definitions

* `presupOfReferent referent scope`: the sentence that asserts `scope` of the partial `referent`.
* `factive att p`: the sentence that presupposes `p` and asserts the attitude `att` toward it.

## References

* [heim-1983]
* [beaver-2001]
* [kiparsky-kiparsky-1970]
-/

@[expose] public section

namespace Presupposition

open Classical Trivalent

variable {W : Type*}

/-! ### Definite descriptions -/

/-- The definite-description combinator, for a partial `referent` at each world and a `scope`
asserted of it, is the scope's value at the referent where there is one and undefined elsewhere.
Every definite denotation instantiates the referent, with the iota operator `iota` over a
restrictor, over the restrictor conjoined with identity to an antecedent, or with Donnellan's
attributive use. -/
noncomputable def presupOfReferent {E : Type*} (referent : W → Part E) (scope : E → W → Prop) :
    W → Trivalent :=
  fun w ↦ Trivalent.ofPart ((referent w).map (scope · w))

section PresupOfReferent

variable {E : Type*} {referent : W → Part E} {scope : E → W → Prop} {w : W}

@[simp] theorem presupOfReferent_eq_undefined_iff :
    presupOfReferent referent scope w = .undefined ↔ ¬ (referent w).Dom := by
  simp [presupOfReferent]

@[simp] theorem presupOfReferent_eq_true_iff :
    presupOfReferent referent scope w = .true ↔ ∃ e ∈ referent w, scope e w := by
  simp only [presupOfReferent, Trivalent.ofPart_eq_true_iff, Part.mem_map_iff, eq_iff_iff]
  exact ⟨fun ⟨_, ⟨e, he, h⟩, ha⟩ ↦ ⟨e, he, h.2 ha⟩, fun ⟨e, he, h⟩ ↦ ⟨_, ⟨e, he, .rfl⟩, h⟩⟩

@[simp] theorem presupOfReferent_eq_false_iff :
    presupOfReferent referent scope w = .false ↔ ∃ e ∈ referent w, ¬ scope e w := by
  simp only [presupOfReferent, Trivalent.ofPart_eq_false_iff, Part.mem_map_iff, eq_iff_iff]
  exact ⟨fun ⟨_, ⟨e, he, h⟩, ha⟩ ↦ ⟨e, he, fun hs ↦ ha (h.1 hs)⟩,
    fun ⟨e, he, h⟩ ↦ ⟨_, ⟨e, he, .rfl⟩, h⟩⟩

/-- Negating the scope of a definite negates the sentence and leaves its presupposition. -/
theorem presupOfReferent_not :
    presupOfReferent referent (fun e w ↦ ¬ scope e w) w = (presupOfReferent referent scope w)ᶜ :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff (by simp) (by simp)

theorem presupOfReferent_of_mem {e : E} (h : e ∈ referent w) :
    presupOfReferent referent scope w = Trivalent.ofProp (scope e w) :=
  Trivalent.eq_of_eq_undefined_iff_of_eq_true_iff
    (by simpa using Part.dom_iff_mem.2 ⟨e, h⟩)
    (by simpa using ⟨fun ⟨_, he', hs⟩ ↦ Part.mem_unique he' h ▸ hs, fun hs ↦ ⟨e, h, hs⟩⟩)

theorem presupOfReferent_of_not_dom (h : ¬ (referent w).Dom) :
    presupOfReferent referent scope w = .undefined :=
  presupOfReferent_eq_undefined_iff.2 h

end PresupOfReferent

/-! ### Factive predicates

A factive predicate, *know* or *regret that p*, presupposes its complement and asserts an attitude
toward it. The attitude is arbitrary, the doxastic box of *know* or the preference of *regret*.
An attitude `att` entails its complement when `att ≤ id`, and the predicate that asserts the
complement beside the attitude is `att ⊓ id`; a factive sentence is true where that predicate is
and false, by `Trivalent.negExt_condEvent`, only where the complement is true besides. -/

/-- The sentence of a factive predicate presupposes the complement `p` and asserts the attitude
`att` toward it ([kiparsky-kiparsky-1970]). -/
noncomputable def factive (att : (W → Prop) → W → Prop) (p : W → Prop) : W → Trivalent :=
  condEvent p (att p)

section Factive

variable {att : (W → Prop) → W → Prop} {p : W → Prop} {w : W}

@[simp] theorem factive_eq_true_iff : factive att p w = .true ↔ p w ∧ att p w := by
  simp [factive]

@[simp] theorem factive_eq_false_iff : factive att p w = .false ↔ p w ∧ ¬ att p w := by
  simp [factive]

@[simp] theorem factive_eq_undefined_iff : factive att p w = .undefined ↔ ¬ p w := by
  simp [factive]

/-- A factive sentence is true where the predicate that asserts its complement holds. -/
theorem posExt_factive (att : (W → Prop) → W → Prop) (p : W → Prop) :
    posExt (factive att p) = {w | (att ⊓ id) p w} := by
  ext w
  simp [and_comm]

end Factive

end Presupposition
