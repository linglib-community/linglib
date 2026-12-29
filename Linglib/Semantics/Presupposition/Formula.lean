/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Propositional.Trivalent
public import Linglib.Logic.Trivalent.Proposition

/-!
# Formulas of the propositional fragment

Theories of presupposition projection are compared on a propositional language with presupposition
triggers. A formula is built from atoms and triggers by negation and the binary connectives. The
trigger `trigger p p'` presupposes `p` and asserts `p'`, and its classical meaning is the
conjunction of the two.

A formula has a classical meaning, a set of worlds, and a trivalent meaning under given
three-valued connectives. The *filtering* connectives are the Middle Kleene ones. Where the
trivalent meaning under the Weak, Middle or Strong Kleene connectives is defined, it agrees with the
classical one. When every trigger is accommodated where it stands, the two agree everywhere.

## Main definitions

* `Formula`: the formulas built from atoms and triggers.
* `Formula.valuation`, `Formula.truth`: the classical meaning of the letters and of a formula.
* `Formula.eval`: the trivalent meaning under given connectives.
* `Formula.strongKleene`, `Formula.middleKleene`, `Formula.weakKleene`: the Strong, Middle and
  Weak Kleene evaluations.
* `Formula.accommodate`: the formula with every trigger replaced by the conjunction of its
  presupposition and its assertion.

## Main results

* `Formula.eval_kLE_ofProp`: the trivalent meaning is at most as informative as the classical one,
  under connectives at most as informative as the Strong Kleene ones.
* `Formula.middleKleene_accommodate`: with every trigger accommodated, the filtering evaluation is
  the classical meaning.

## Implementation notes

The language is the propositional fragment of the language L of Schlenker's Appendix C, which is
also the language of Kalomoiros's System 1. Schlenker's Expressivity (C.3), that every proposition
is denoted by an atom, is not built in, and the theories that need it quantify over propositions.
The conditional is material, and its Strong Kleene clause is defined from negation and disjunction.

## References

* [schlenker-2009]
* [kalomoiros-2023]
* [heim-1983]
* [peters-1979]
-/

@[expose] public section

namespace Presupposition

variable {Atom W : Type*}

open Propositional (Connective)

/-! ### Formulas -/

/-- A formula of the propositional fragment of L ([schlenker-2009], C.1) is a propositional formula
whose sentence letters are atoms and triggers, where a trigger is a pair of atoms. -/
abbrev Formula (Atom : Type*) := Propositional.Formula Empty Connective (Atom ⊕ Atom × Atom)

namespace Formula

/-- An atom. -/
@[match_pattern] abbrev atom (p : Atom) : Formula Atom := Propositional.Formula.atom (.inl p)

/-- The trigger that presupposes `presup` and asserts `assert`. -/
@[match_pattern] abbrev trigger (presup assert : Atom) : Formula Atom :=
  Propositional.Formula.atom (.inr (presup, assert))

/-- The negation of a formula. -/
@[match_pattern] abbrev not (F : Formula Atom) : Formula Atom := Propositional.Formula.neg F

/-- A binary connective applied to two formulas. -/
@[match_pattern] abbrev bin (c : Connective) (F G : Formula Atom) : Formula Atom :=
  Propositional.Formula.bin c F G

/-- Induction on formulas by atoms, triggers, negation and the binary connectives. -/
@[elab_as_elim]
theorem induction {motive : Formula Atom → Prop} (atom : ∀ p, motive (atom p))
    (trigger : ∀ p p', motive (trigger p p')) (not : ∀ F, motive F → motive (not F))
    (bin : ∀ c F G, motive F → motive G → motive (bin c F G)) (F : Formula Atom) : motive F := by
  induction F using Propositional.Formula.induction_of_isEmpty with
  | atom a => rcases a with p | ⟨p, p'⟩ <;> [exact atom p; exact trigger p p']
  | neg F ih => exact not F ih
  | bin c F G ihF ihG => exact bin c F G ihF ihG

end Formula

namespace Formula

open Classical Bilattice

variable (I : Atom → Set W)

/-- The classical valuation of the letters gives an atom its interpretation and a trigger the
conjunction of its two parts. -/
def valuation : Atom ⊕ Atom × Atom → Set W := Sum.elim I fun t ↦ I t.1 ∩ I t.2

/-- The classical meaning of a formula (C.2) is its value in sets of worlds. -/
def truth (F : Formula Atom) : Set W :=
  Propositional.Formula.eval (.set W) (valuation I) F

@[simp] theorem truth_atom (p : Atom) : (atom p).truth I = I p := rfl

@[simp] theorem truth_trigger (p p' : Atom) : (trigger p p').truth I = I p ∩ I p' := rfl

@[simp] theorem truth_not (F : Formula Atom) : (not F).truth I = (F.truth I)ᶜ := rfl

@[simp] theorem truth_bin (c : Connective) (F G : Formula Atom) :
    (bin c F G).truth I = {w | c.eval (w ∈ F.truth I) (w ∈ G.truth I)} := by
  cases c <;> rfl

/-- The trivalent model at a world interprets an atom classically and a trigger as the conditional
event of its assertion on its presupposition. -/
noncomputable def model (w : W) : Propositional.Model (Atom ⊕ Atom × Atom) :=
  Sum.elim (fun p ↦ Trivalent.ofProp (w ∈ I p)) fun t ↦
    Trivalent.condEvent (· ∈ I t.1) (· ∈ I t.2) w

/-- The trivalent meaning of a formula under the connectives `C` is, at each world, its value in the
model there. -/
noncomputable def eval (C : Trivalent.Connectives) (F : Formula Atom) (w : W) : Trivalent :=
  Propositional.Formula.eval C.interpretation (model I w) F

section Eval

variable (C : Trivalent.Connectives)

theorem eval_atom (p : Atom) : eval I C (atom p) = fun w ↦ Trivalent.ofProp (w ∈ I p) := rfl

theorem eval_trigger (p p' : Atom) :
    eval I C (trigger p p') = Trivalent.condEvent (· ∈ I p) (· ∈ I p') := rfl

theorem eval_not (F : Formula Atom) : eval I C (not F) = (eval I C F)ᶜ := rfl

theorem eval_bin (c : Connective) (F G : Formula Atom) :
    eval I C (bin c F G) = fun w ↦ c.table C (eval I C F w) (eval I C G w) := rfl

end Eval

/-- The Strong Kleene evaluation. -/
noncomputable abbrev strongKleene : Formula Atom → W → Trivalent := eval I .strongKleene

/-- The Middle Kleene evaluation, by the filtering connectives of [peters-1979]. -/
noncomputable abbrev middleKleene : Formula Atom → W → Trivalent := eval I .middleKleene

/-- The Weak Kleene evaluation. -/
noncomputable abbrev weakKleene : Formula Atom → W → Trivalent := eval I .weakKleene

/-! ### The classical and the trivalent meaning -/

section Classical

variable {I} {w : W}

theorem model_kLE_ofProp (a : Atom ⊕ Atom × Atom) :
    model I w a ≤ₖ Trivalent.ofProp (w ∈ valuation I a) := by
  rcases a with p | ⟨p, p'⟩
  · exact kLE_refl _
  · by_cases h : w ∈ I p <;> simp [model, valuation, Trivalent.condEvent_apply, h, kLE_refl]

/-- Under connectives at most as informative as the Strong Kleene ones, the trivalent meaning of a
formula is at most as informative as its classical meaning. -/
theorem eval_kLE_ofProp {C : Trivalent.Connectives}
    (hC : ∀ (c : Connective) x y, c.table C x y ≤ₖ c.table .strongKleene x y) (F : Formula Atom) :
    eval I C F w ≤ₖ Trivalent.ofProp (w ∈ F.truth I) :=
  Propositional.Formula.eval_rel (R := fun x A ↦ x ≤ₖ Trivalent.ofProp (w ∈ A))
    (fun x A h ↦ by simpa using compl_kLE_compl_iff.2 h) nofun
    (fun c x A hx y B hy ↦ kLE_trans (hC c x y) <| by
      cases c
      · simpa using inf_kLE_inf hx hy
      · simpa using sup_kLE_sup hx hy
      · simpa [himp_eq, or_comm] using sup_kLE_sup (compl_kLE_compl_iff.2 hx) hy)
    model_kLE_ofProp F

theorem middleKleene_eq_ofProp {F : Formula Atom} (h : F.middleKleene I w ≠ .undefined) :
    F.middleKleene I w = Trivalent.ofProp (w ∈ F.truth I) :=
  Trivalent.eq_of_kLE (eval_kLE_ofProp Connective.table_middleKleene_kLE F) h

end Classical

/-! ### Accommodation -/

/-- The local accommodation of [heim-1983] replaces each trigger by the conjunction of its
presupposition and its assertion. -/
def accommodate (F : Formula Atom) : Formula Atom :=
  Propositional.Formula.bind (Sum.elim atom fun t ↦ bin .conj (atom t.1) (atom t.2)) F

/-- With every trigger locally accommodated, the filtering evaluation of a formula is its classical
meaning, so no presupposition projects. -/
theorem middleKleene_accommodate (F : Formula Atom) :
    F.accommodate.middleKleene I = fun w ↦ Trivalent.ofProp (w ∈ F.truth I) := by
  funext w
  rw [middleKleene, eval, accommodate, Propositional.Formula.eval_bind]
  refine Propositional.Formula.eval_rel (R := fun x A ↦ x = Trivalent.ofProp (w ∈ A))
    (fun x A h ↦ by simp [h]) nofun (fun c x A hx y B hy ↦ ?_) (fun a ↦ ?_) F
  · subst hx hy
    cases c <;> by_cases hA : w ∈ A <;> by_cases hB : w ∈ B <;> simp [hA, hB]
  · rcases a with p | ⟨p, p'⟩
    · rfl
    · by_cases h : w ∈ I p <;> simp [model, valuation, h]

end Formula

end Presupposition
