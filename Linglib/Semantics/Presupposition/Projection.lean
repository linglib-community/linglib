/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Semantics.Presupposition.SyntacticEnvironment

/-!
# Projection from the triggers of a formula

The triggers of a formula are listed with their syntactic environments, so that filling the gap of
a trigger's environment with the trigger gives the formula back. The trivalent evaluations of the
formula are defined according to the presuppositions of its triggers. The filtering evaluation is
defined at a world iff every trigger's presupposition holds there whenever the world is in the
local context of the trigger's gap, so it is defined throughout a context iff every trigger's
presupposition is satisfied in its local context. The Weak Kleene evaluation is defined at a world
iff every trigger's presupposition holds there. With every trigger locally accommodated, the
filtering evaluation is defined everywhere.

## Main definitions

* `Formula.triggers F`: the triggers of `F` with their environments.

## Main results

* `Formula.plug_of_mem_triggers`: filling the gap of a trigger's environment with the trigger gives
  the formula.
* `Formula.middleKleene_ne_undefined_iff`: the filtering evaluation is defined where every
  trigger's presupposition holds in its local context.
* `Formula.subset_dom_middleKleene_iff`: the filtering evaluation is defined throughout a
  context iff every trigger's presupposition is satisfied in its local context.
* `Formula.weakKleene_ne_undefined_iff`: the Weak Kleene evaluation is defined where every
  trigger's presupposition holds.

## References

* [schlenker-2009]
* [karttunen-1974-presupposition]
* [peters-1979]
* [langendoen-savin-1971]
* [karttunen-1973]
-/

@[expose] public section

namespace Presupposition

open Propositional (Connective)

variable {Atom W : Type*}

namespace Formula

open SyntacticEnvironment

/-- The triggers of a formula, each with its environment and its presupposition and assertion, so
that `K.plug (trigger p p') = F` for every `(K, p, p')` listed. -/
def triggers : Formula Atom → List (SyntacticEnvironment Atom × Atom × Atom)
  | atom _ => []
  | trigger p p' => [([], p, p')]
  | not F => (triggers F).map fun o ↦ (o.1 ++ [.neg], o.2)
  | bin c F G => (triggers F).map (fun o ↦ (o.1 ++ [.left c G], o.2)) ++
      (triggers G).map fun o ↦ (o.1 ++ [.right c F], o.2)

@[simp] theorem triggers_accommodate (F : Formula Atom) : F.accommodate.triggers = [] := by
  induction F using Formula.induction with
  | atom => rfl
  | trigger => rfl
  | not F ih => simp [triggers, ih]
  | bin c F G ihF ihG => simp [triggers, ihF, ihG]

theorem plug_of_mem_triggers {F : Formula Atom} {o : SyntacticEnvironment Atom × Atom × Atom}
    (h : o ∈ F.triggers) : o.1.plug (trigger o.2.1 o.2.2) = F := by
  induction F using Formula.induction generalizing o with
  | atom => simp [triggers] at h
  | trigger p p' => simp only [triggers, List.mem_singleton] at h; subst h; rfl
  | not F ih =>
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 h
    rw [Propositional.Formula.Context.plug_append, ih ho']; rfl
  | bin c F G ihF ihG =>
    rcases List.mem_append.1 h with h | h <;> obtain ⟨o', ho', rfl⟩ := List.mem_map.1 h
    · rw [Propositional.Formula.Context.plug_append, ihF ho']; rfl
    · rw [Propositional.Formula.Context.plug_append, ihG ho']; rfl

/-- A trigger is a sentence letter of a formula exactly when it is one of its triggers. -/
theorem inr_mem_atoms_iff {F : Formula Atom} {p p' : Atom} :
    Sum.inr (p, p') ∈ Propositional.Formula.atoms F ↔ ∃ K, (K, p, p') ∈ F.triggers := by
  induction F using Formula.induction with
  | atom q => simp [triggers]
  | trigger q q' => simp [triggers]
  | not F ih => simp [triggers, ih]
  | bin c F G ihF ihG => simp [triggers, ihF, ihG, exists_or]

end Formula

theorem Formula.middleKleene_ne_undefined_iff (I : Atom → Set W) (F : Formula Atom) (w : W) :
    F.middleKleene I w ≠ .undefined ↔
      ∀ o ∈ F.triggers, w ∈ o.1.localContext I Set.univ → w ∈ I o.2.1 := by
  open SyntacticEnvironment in
  induction F using Formula.induction with
  | atom p => simp [middleKleene, eval_atom, triggers]
  | trigger p p' => simp [middleKleene, eval_trigger, triggers]
  | not F ih =>
    simp only [middleKleene, eval_not, Pi.compl_apply, ne_eq, Trivalent.compl_eq_undefined_iff,
        triggers,
        List.forall_mem_map, localContext_append, localContext_cons, localContext_nil,
        Step.initial_neg, Step.Initial.localContext_not]
    exact ih
  | bin c F G ihF ihG =>
    simp only [triggers, List.forall_mem_append, List.forall_mem_map, localContext_append,
      localContext_cons, localContext_nil, Step.Initial.localContext_initial_left,
      Step.initial_right, Step.Initial.localContext_second]
    rw [← ihF]
    have hG : (∀ o ∈ G.triggers, w ∈ o.1.localContext I (c.localContext Set.univ (F.truth I)) →
        w ∈ I o.2.1) ↔
        (w ∈ c.localContext Set.univ (F.truth I) → G.middleKleene I w ≠ .undefined) := by
      rw [ihG]
      refine ⟨fun h hc o ho hl ↦ h o ho ?_, fun h o ho hl ↦ ?_⟩
      · rw [localContext_eq_inter]; exact ⟨hc, hl⟩
      · rw [localContext_eq_inter] at hl; exact h hl.1 o ho hl.2
    rw [hG, middleKleene_bin_ne_undefined I]

/-- Under the Weak Kleene connectives every presupposition projects: a formula is defined at a world
iff the presupposition of each of its triggers holds there. This is the projection rule of
[langendoen-savin-1971], on which the presuppositions of a subordinate clause stand as
presuppositions of the complex sentence, which [karttunen-1973] reports under the name of the
cumulative hypothesis. -/
theorem Formula.weakKleene_ne_undefined_iff (I : Atom → Set W) (F : Formula Atom) (w : W) :
    F.weakKleene I w ≠ .undefined ↔ ∀ o ∈ F.triggers, w ∈ I o.2.1 := by
  rw [Formula.weakKleene, Formula.eval, ne_eq,
    Propositional.Formula.eval_weakKleene_eq_undefined_iff, not_exists]
  refine ⟨fun h o ho ↦ by_contra fun hw ↦ h (.inr o.2)
      ⟨Formula.inr_mem_atoms_iff.2 ⟨o.1, ho⟩, by simp [Formula.model, Trivalent.condEvent, hw]⟩,
    ?_⟩
  rintro h (p | ⟨p, p'⟩) ⟨ha, hu⟩
  · simp [Formula.model] at hu
  · obtain ⟨K, hK⟩ := Formula.inr_mem_atoms_iff.1 ha
    simp [Formula.model, Trivalent.condEvent, h _ hK] at hu

/-- With every trigger locally accommodated, the filtering evaluation is defined everywhere. -/
theorem Formula.isBivalent_middleKleene_accommodate (I : Atom → Set W) (F : Formula Atom) :
    Trivalent.IsBivalent (F.accommodate.middleKleene I) :=
  (Trivalent.isBivalent_iff_forall_ne_undefined _).2 fun w ↦
    (Formula.middleKleene_ne_undefined_iff I _ w).2 (by simp)

/-- The filtering evaluation of a formula is defined throughout a context iff the presupposition of
each trigger is satisfied in the local context of its gap. -/
theorem Formula.subset_dom_middleKleene_iff (I : Atom → Set W) (F : Formula Atom)
    (C : Set W) :
    C ⊆ Trivalent.dom (F.middleKleene I) ↔
      ∀ o ∈ F.triggers, Satisfied C (o.1.goodFinals I) (I o.2.1) := by
  simp only [SyntacticEnvironment.satisfied_goodFinals_iff, Set.subset_def,
    Trivalent.mem_dom, Formula.middleKleene_ne_undefined_iff, Set.mem_himp_iff]
  exact ⟨fun h o ho w hw hl ↦ h w hw o ho hl, fun h w hw o ho hl ↦ h o ho w hw hl⟩

end Presupposition
