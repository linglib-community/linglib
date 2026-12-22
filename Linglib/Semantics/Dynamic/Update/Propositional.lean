module

public import Linglib.Semantics.Presupposition.Projection
public import Linglib.Semantics.Dynamic.Update.Trivalent

/-!
# Context change potentials of the propositional fragment

A formula of the propositional fragment has a context change potential: an atom or a trigger
updates a context by its trivalent meaning, so that a trigger is defined in a context that entails
its presupposition, and the connectives are Heim's conjunction and conditional and Beaver's
disjunction. The context change potential of a formula admits a context iff the filtering
evaluation of the formula is defined throughout the context, and it then updates the context to its
worlds at which the formula is classically true.

A context is admitted iff the presupposition of each trigger of the formula is satisfied in its
local context, the least restriction of the trigger's gap that is transparent for every good final
of the string up to it, and iff each of these presuppositions is itself transparent.

## Main definitions

* `Propositional.Interpretation.contextChange`: the interpretation of the connectives in partial
  updates.
* `Formula.contextChange I F`: the context change potential of `F`, where `I` interprets the atoms.

## Main results

* `isHom_ofTrivalent`: the update of a trivalent proposition is a homomorphism from the pointwise
  Middle Kleene interpretation to the dynamic one.
* `Formula.contextChange_eq_ofTrivalent`: the context change potential of a formula is the update
  of its filtering evaluation.
* `Formula.admits_contextChange_iff`: `(F.contextChange I).Admits C ↔ C ⊆ (Trivalent.gapExt
  (F.middleKleene I))ᶜ`.
* `Formula.contextChange_get`: where it is admitted, `F.contextChange I C` is `C ∩ F.truth I`.
* `Formula.admits_contextChange_iff_forall_satisfied`: a context is admitted iff the presupposition
  of every trigger is satisfied in its local context.
* `Formula.admits_contextChange_iff_forall_transparent`: a context is admitted iff the
  presupposition of every trigger is transparent.

## References

* [heim-1983]
* [beaver-2001]
* [peters-1979]
* [schlenker-2009]
-/

@[expose] public section

namespace Presupposition

open DynamicSemantics
open Propositional (Connective)

variable {Atom W : Type*}

/-- The dynamic connectives are [heim-1983]'s conjunction and conditional and [beaver-2001]'s
disjunction. -/
noncomputable def _root_.Propositional.Connective.contextChange :
    Connective → ContextChange.Partial W → ContextChange.Partial W → ContextChange.Partial W
  | .conj => PartialUpdate.seq
  | .cond => PartialUpdate.cond
  | .disj => ContextChange.Partial.disj

/-- The interpretation of the connectives in partial updates by Heim's negation and the dynamic
connectives. -/
noncomputable def _root_.Propositional.Interpretation.contextChange :
    Propositional.Interpretation Empty Connective (ContextChange.Partial W) :=
  ⟨PartialUpdate.neg, nofun, Connective.contextChange⟩

/-- The update of a trivalent proposition is a homomorphism from the pointwise Middle Kleene
interpretation to the dynamic one: Heim's connectives are Peters'. -/
theorem isHom_ofTrivalent :
    (Propositional.Interpretation.middleKleene.pi W).IsHom .contextChange
      ContextChange.Partial.ofTrivalent :=
  ⟨ContextChange.Partial.ofTrivalent_neg, nofun, fun c p q ↦ by
    cases c <;> [exact ContextChange.Partial.ofTrivalent_meetMiddle p q;
      exact ContextChange.Partial.ofTrivalent_joinMiddle p q;
      exact ContextChange.Partial.ofTrivalent_cond p q]⟩

namespace Formula

open Classical

variable (I : Atom → Set W)

/-- The context change potential of a formula is its value in partial updates, an atom or a
trigger updating by its trivalent meaning, so that a trigger is defined in a context that entails
its presupposition. -/
noncomputable def contextChange (F : Formula Atom) : ContextChange.Partial W :=
  Propositional.Formula.eval .contextChange
    (fun a ↦ ContextChange.Partial.ofTrivalent fun w ↦ model I w a) F

/-- The context change potential of a formula is the update of its filtering evaluation. -/
theorem contextChange_eq_ofTrivalent (F : Formula Atom) :
    F.contextChange I = ContextChange.Partial.ofTrivalent (F.middleKleene I) := by
  rw [contextChange, ← isHom_ofTrivalent.map_eval (fun a w ↦ model I w a) F]
  exact congrArg _ (funext fun w ↦ Propositional.Interpretation.eval_pi_apply _ _ F w)

/-- The context change potential of a formula admits a context iff the filtering evaluation is
defined throughout the context. -/
theorem admits_contextChange_iff {F : Formula Atom} {C : Set W} :
    (F.contextChange I).Admits C ↔ C ⊆ (Trivalent.gapExt (F.middleKleene I))ᶜ := by
  rw [contextChange_eq_ofTrivalent]
  rfl

theorem contextChange_get {F : Formula Atom} {C : Set W} (h : (F.contextChange I).Admits C) :
    (F.contextChange I C).get h = C ∩ F.truth I := by
  refine Part.get_eq_of_mem ?_ h
  rw [contextChange_eq_ofTrivalent]
  exact (ContextChange.Partial.mem_ofTrivalent _ _ _).2 ⟨(admits_contextChange_iff I).1 h,
    Set.ext fun w ↦ and_congr_right fun hw ↦ by
      rw [middleKleene_eq_ofProp I ((admits_contextChange_iff I).1 h hw),
        Trivalent.ofProp_eq_true_iff]⟩

/-- The context change potential of a formula admits a context iff the presupposition of each
trigger is satisfied in its local context there, the local context being the least restriction of
the trigger's gap that is transparent for every good final. -/
theorem admits_contextChange_iff_forall_satisfied {F : Formula Atom} {C : Set W} :
    (F.contextChange I).Admits C ↔
      ∀ o ∈ F.triggers, Satisfied C (o.1.goodFinals I) (I o.2.1) :=
  (admits_contextChange_iff I).trans (subset_compl_gapExt_middleKleene_iff I F C)

/-- The context change potential of a formula admits a context iff the presupposition of each
trigger is a transparent restriction of its gap for every good final. -/
theorem admits_contextChange_iff_forall_transparent {F : Formula Atom} {C : Set W} :
    (F.contextChange I).Admits C ↔
      ∀ o ∈ F.triggers, Transparent C (o.1.goodFinals I) (I o.2.1) :=
  (admits_contextChange_iff_forall_satisfied I).trans <| forall₂_congr fun o _ ↦
    (SyntacticEnvironment.isLocalContext_localContext I o.1 C).satisfied_iff_transparent _

end Formula

end Presupposition
