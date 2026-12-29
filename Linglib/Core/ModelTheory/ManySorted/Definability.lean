module

public import Linglib.Core.ModelTheory.ManySorted.LogicalRelation
import Mathlib.Tactic.Choose

/-!
# Term-definable functions of many-sorted structures

A function of the values of sorted variables is term-definable in a structure when it is the value
of a term. If the functions of one structure are term-definable in another over the same domains,
then so is every function that is term-definable in the first. A term-definable function takes
related values of the variables to related values, for every logical relation on the structure, so
a function that some logical relation fails to respect is not term-definable.

## Main definitions

* `ManySorted.Language.Structure.TermDefinable`: a function is the value of a term.

## Main results

* `ManySorted.Language.Structure.TermDefinable.trans`: term-definability is transitive.
* `ManySorted.Language.Structure.TermDefinable.liftRel`: a term-definable function respects every
  logical relation.

## Implementation notes

The definition follows `Set.TermDefinable` in `Mathlib/ModelTheory/Definability.lean`, without
parameters from the domains. The value of a term may have any shape here, where a term of mathlib
has a value in the one domain.
-/

@[expose] public section

universe u v w x

namespace ManySorted.Language.Structure

variable {S : Type u} {L L' : Language.{u, v} S} {α : S → Type w} {D : S → Type x}
  {M : L.Structure D} {τ : Signature S} {f : (∀ s, α s → D s) → τ.Interpret D}

/-- A function of the values of sorted variables is term-definable in a structure when it is given
by a term. -/
def TermDefinable (M : L.Structure D) (f : (∀ s, α s → D s) → τ.Interpret D) : Prop :=
  ∃ φ : L.Term α τ, f = fun ρ ↦ φ.realize M (ρ _)

/-- If `f` is term-definable in `M`, and every function of `M` is term-definable in `M'`, then `f`
is term-definable in `M'`. -/
theorem TermDefinable.trans {M' : L'.Structure D} (h₁ : M.TermDefinable f)
    (h₂ : ∀ {σ : Signature S} {t : S} (g : L.Functions σ t),
      M'.TermDefinable fun ρ : ∀ s, σ.Place s → D s ↦ g.term.realize M (ρ _)) :
    M'.TermDefinable f := by
  obtain ⟨φ, rfl⟩ := h₁
  choose c hc using @h₂
  exact ⟨φ.substFunc c, funext fun ρ ↦ (Term.realize_substFunc (fun g args ↦
    (congrFun (hc g) fun _ p ↦ p.val args).symm.trans (Term.realize_function_term M g args))
    (ρ _) φ).symm⟩

/-- A term-definable function takes related values of the variables to related values, for every
logical relation on the structure. -/
theorem TermDefinable.liftRel (h : M.TermDefinable f) {R : ∀ s, D s → D s → Prop}
    (hR : M.IsLogicalRel M R) {ρ ρ' : ∀ s, α s → D s} (hρ : ∀ s a, R s (ρ s a) (ρ' s a)) :
    τ.LiftRel R (f ρ) (f ρ') := by
  obtain ⟨φ, rfl⟩ := h
  exact hR.realize (fun a ↦ hρ _ a) φ

end ManySorted.Language.Structure
