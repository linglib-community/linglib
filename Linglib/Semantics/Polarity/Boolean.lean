/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Negation.Strength.Hom

/-!
# Contexts from the Boolean operations

Clausal negation is the complement, a positive assertion is the identity, and a *without*-phrase
is a relative complement. Negation has every strength, the *without*-phrase is anti-additive and no
stronger, and the identity has no strength.

## References

* [zwarts-1998]
-/

public section

namespace Negation

/-- A *without*-phrase is anti-additive in its predicate and no stronger. -/
theorem hasStrength_sdiff_iff {s : Strength} :
    (∀ (ι : Type) (A : Set ι), HasStrength (A \ ·) s) ↔ s ≤ .antiAdditive :=
  Sigma.forall.symm.trans <| forall_hasStrength_iff_le_antiAdditive
    (f := fun p V ↦ p.2 \ V) (g := fun p : Σ ι : Type, Set ι ↦ (p.2 ⊓ ·))
    (fun _ ↦ funext fun _ ↦ sdiff_eq) (fun _ _ _ ↦ inf_inf_distrib_left _ _ _)
    ⟨⟨Unit, ∅⟩, fun h ↦ Set.empty_ne_univ (by simpa using h ∅)⟩

theorem not_monotone_sdiff {ι : Type*} {A : Set ι} (h : A.Nonempty) : ¬ Monotone (A \ ·) :=
  fun hm ↦ h.elim fun _ ha ↦ (hm (Set.empty_subset Set.univ) ⟨ha, id⟩).2 trivial

theorem not_monotone_compl {α : Type*} [BooleanAlgebra α] [Nontrivial α] :
    ¬ Monotone (compl : α → α) := fun h ↦ by
  simpa using h (bot_le (a := (⊤ : α)))

/-- The identity, a positive assertion, is not monotone decreasing. -/
theorem not_hasStrength_id {α : Type*} [BooleanAlgebra α] [Nontrivial α] :
    ¬ HasStrength (id : α → α) .monotoneDecreasing := fun h ↦
  top_ne_bot (le_bot_iff.1 (h (bot_le (a := ⊤))))

end Negation
