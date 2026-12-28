/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Propositional.Trivalent
public import Linglib.Semantics.Presupposition.Basic
public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Presuppositions in context

A context set `C` admits a trivalent proposition `p` when `p` is defined throughout it, that is,
when `C ⊆ Trivalent.dom p`. We define the local context in which the second argument of a
connective is evaluated, and show that a context admits a sentence built by a filtering connective
when it admits the first argument and the local context admits the second.

## Main definitions

* `Connective.localContext C A`: the local context of the second argument of a connective in the
  context `C`, where `A` is the content of the first.

## Main results

* `subset_dom_middleKleene_iff`: admittance of the Middle Kleene connectives.
* `inter_dom_subset_posExt_iff`: `C` restricted to the domain of `p` entails `p` if and only if `p`
  is false nowhere in `C`.

## References

* [stalnaker-1974]
* [karttunen-1974-presupposition]
* [peters-1979]
* [doron-wehbe-2022]
* [spector-2025]
-/

@[expose] public section

namespace Presupposition

open Trivalent

variable {W : Type*}

open Propositional (Connective)

/-- The local context of a connective's second argument in the context `C`, where `A` is the
first argument's content. It is `C` updated with `A` for a conjunction or a conditional, and with
the negation of `A` for a disjunction. -/
def _root_.Propositional.Connective.localContext (C A : Set W) : Connective → Set W
  | .conj => C ∩ A
  | .cond => C ∩ A
  | .disj => C ∩ Aᶜ

open Propositional.Connective

variable {C : Set W} {p q : W → Trivalent}

/-- A context admits a Middle Kleene compound if and only if it admits the first argument and the
local context admits the second. -/
theorem subset_dom_middleKleene_iff (c : Connective) :
    C ⊆ Trivalent.dom (fun w ↦ c.table .middleKleene (p w) (q w)) ↔
      C ⊆ Trivalent.dom p ∧ c.localContext C (Trivalent.posExt p) ⊆ Trivalent.dom q := by
  simp only [Set.subset_def, ← forall_and, Trivalent.mem_dom]
  refine forall_congr' fun w ↦ ?_
  cases c <;> cases hp : p w <;> cases hq : q w <;>
    simp [localContext, Connectives.middleKleene, hp]

/-! ### Informativity after accommodation

Accommodating the presupposition of a sentence restricts the context to where the sentence is
defined. Doron and Wehbe's constraint asks that the sentence still be informative there. -/

/-- With the presupposition of `p` accommodated, the context entails `p` exactly when `p` is
false nowhere in it. [doron-wehbe-2022]'s Post-Accommodation Informativity asks of a felicitous
utterance that it not be entailed in this way, that `(C ∩ negExt p).Nonempty`
([spector-2025], (3) and (4)). -/
theorem inter_dom_subset_posExt_iff :
    C ∩ Trivalent.dom p ⊆ Trivalent.posExt p ↔ Disjoint C (Trivalent.negExt p) := by
  simp only [Set.subset_def, Set.disjoint_left, Set.mem_inter_iff, Trivalent.mem_dom,
    Trivalent.mem_posExt, Trivalent.mem_negExt, and_imp]
  exact forall₂_congr fun w _ ↦ by cases p w <;> decide

end Presupposition
