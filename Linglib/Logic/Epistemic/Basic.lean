/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Modal.Semantics
public import Linglib.Logic.Propositional.Basic
public import Mathlib.Logic.Relator

/-!
# The language of knowledge and belief

The propositional language of knowledge and belief has operators for what each agent knows and
believes and for their duals. A model has, for each agent, an epistemic and a doxastic
alternativeness relation, the doxastic alternatives among the epistemic ones. It is a Kripke model
with two modalities for each agent, knowledge and belief, whose necessities are knowing and
believing, and a formula is true at a world when it is true there in that Kripke model.

The *theory* of a world is the set of formulas true at it, and the *truth set* of a formula is the
set of worlds at which it is true. A model is bisimilar to the model that places a new world before
one of its worlds, so the old worlds satisfy there what they satisfied.

## Main definitions

* `EpistemicLogic.Operator`, `EpistemicLogic.Formula`: the four operators for each agent in `A`,
  and the formulas in atoms `V` built with them, negation, conjunction and disjunction.
* `EpistemicLogic.Attitude`, `EpistemicLogic.Operator.toModal`: the modalities, what each agent
  knows and what each agent believes, and the necessity or possibility each operator stands for.
* `EpistemicLogic.Model`: a model with reflexive epistemic and serial doxastic alternativeness.
* `EpistemicLogic.Model.toKripkeModel`: the Kripke model with those relations.
* `EpistemicLogic.Model.Sat`: satisfaction of a formula at a world.
* `EpistemicLogic.Model.theory`, `EpistemicLogic.Model.truthSet`: the formulas true at a world and
  the worlds at which a formula is true.
* `EpistemicLogic.Model.withPredecessor`: a model with a new world placed before a given one.

## Main results

* `EpistemicLogic.Model.isBisimulation_withPredecessor`: a model is bisimilar to its extension by
  a predecessor, along the inclusion of its worlds.
* `EpistemicLogic.Model.sat_withPredecessor`: the old worlds satisfy the same formulas there.

## Implementation notes

The frame conditions every model shares are fields. Transitivity, the condition Hintikka trades
for his (C.KK*) and (C.BB*), is left to `SetRel.IsTrans` instances, so that a result which does
not need it is stated without it.

A bisimulation between two models is a bisimulation of their Kripke models. A bounded morphism is
the case of the graph of a function, and a generated submodel the case of an inclusion.

## References

* [hintikka-1962]
* [blackburn-derijke-venema-2001]
* [chellas-1980]
-/

@[expose] public section

namespace EpistemicLogic

open ModalLogic SetRel

/-- The operators of the language of knowledge and belief: `K a` ("a knows that"), `P a` ("it is
possible, for all that a knows, that"), `B a` ("a believes that") and `C a` ("it is compatible
with everything a believes that"). -/
inductive Operator (A : Type*)
  | K (a : A)
  | P (a : A)
  | B (a : A)
  | C (a : A)
  deriving DecidableEq

/-- The modalities of the language are what each agent knows and what each agent believes. -/
inductive Attitude (A : Type*)
  | knowledge (a : A)
  | belief (a : A)

/-- What each operator stands for: `K a` and `P a` for the necessity and the possibility of what
`a` knows, `B a` and `C a` for those of what `a` believes. -/
def Operator.toModal {A : Type*} : Operator A → ModalLogic.Operator (Attitude A)
  | .K a => .box (.knowledge a)
  | .P a => .diamond (.knowledge a)
  | .B a => .box (.belief a)
  | .C a => .diamond (.belief a)

/-- The formulas of the language of knowledge and belief: atomic sentences, negation,
conjunction, disjunction and the epistemic operators. -/
abbrev Formula (V A : Type*) : Type _ :=
  Propositional.Formula (Operator A) Propositional.Junction V

namespace Formula

variable {V A : Type*}

/-- An atomic sentence. -/
@[match_pattern] abbrev atom (v : V) : Formula V A := Propositional.Formula.atom v

/-- The negation of a formula. -/
@[match_pattern] abbrev neg (p : Formula V A) : Formula V A := Propositional.Formula.neg p

/-- The conjunction of two formulas. -/
@[match_pattern] abbrev and (p q : Formula V A) : Formula V A := .bin .conj p q

/-- The disjunction of two formulas. -/
@[match_pattern] abbrev or (p q : Formula V A) : Formula V A := .bin .disj p q

/-- `a` knows that `p`. -/
@[match_pattern] abbrev K (a : A) (p : Formula V A) : Formula V A := .op (.K a) p

/-- It is possible, for all that `a` knows, that `p`. -/
@[match_pattern] abbrev P (a : A) (p : Formula V A) : Formula V A := .op (.P a) p

/-- `a` believes that `p`. -/
@[match_pattern] abbrev B (a : A) (p : Formula V A) : Formula V A := .op (.B a) p

/-- It is compatible with everything `a` believes that `p`. -/
@[match_pattern] abbrev C (a : A) (p : Formula V A) : Formula V A := .op (.C a) p

/-- Induction on formulas by atoms, negation, conjunction, disjunction and the four operators. -/
@[elab_as_elim]
theorem induction {motive : Formula V A → Prop} (atom : ∀ v, motive (atom v))
    (neg : ∀ p, motive p → motive (neg p)) (and : ∀ p q, motive p → motive q → motive (and p q))
    (or : ∀ p q, motive p → motive q → motive (or p q)) (K : ∀ a p, motive p → motive (K a p))
    (P : ∀ a p, motive p → motive (P a p)) (B : ∀ a p, motive p → motive (B a p))
    (C : ∀ a p, motive p → motive (C a p)) (p : Formula V A) : motive p := by
  induction p with
  | atom v => exact atom v
  | neg p ih => exact neg p ih
  | op o p ih => cases o <;> [exact K _ p ih; exact P _ p ih; exact B _ p ih; exact C _ p ih]
  | bin b p q ihp ihq => cases b <;> [exact and p q ihp ihq; exact or p q ihp ihq]

/-- Negation. -/
scoped notation:max "∼" p:66 => Formula.neg p
/-- Conjunction. -/
scoped infixl:65 " ⋏ " => Formula.and
/-- Disjunction. -/
scoped infixl:60 " ⋎ " => Formula.or

/-- Material implication, eliminated in terms of the other connectives. -/
def imp (p q : Formula V A) : Formula V A := ∼(p ⋏ ∼q)

@[inherit_doc] scoped infixr:55 " ⟹ " => Formula.imp

/-- *a knows whether p*: `a` knows that `p` or knows that not `p`. -/
def knowsWhether (a : A) (p : Formula V A) : Formula V A := K a p ⋎ K a ∼p

/-- *a does not know whether p*: `a` knows neither that `p` nor that not `p`. -/
def notKnowsWhether (a : A) (p : Formula V A) : Formula V A := ∼K a p ⋏ ∼K a ∼p

end Formula

open Formula

variable {V A : Type*}

/-- A possible-worlds model of the epistemic language. -/
structure Model (V A W : Type*) where
  /-- Epistemic alternativeness. -/
  epi : A → SetRel W W
  /-- Doxastic alternativeness. -/
  dox : A → SetRel W W
  /-- Valuation of the atomic sentences. -/
  val : V → W → Prop
  /-- Whatever is known is true. -/
  epi_refl : ∀ a, (epi a).IsRefl
  /-- Some state of affairs is compatible with what each agent believes. -/
  dox_serial : ∀ a, Relator.LeftTotal (· ~[dox a] ·)
  /-- Doxastic alternatives are epistemic alternatives: what is known is believed. -/
  dox_le_epi : ∀ a, dox a ⊆ epi a

namespace Model

variable {W W' : Type*} (M : Model V A W)

instance (a : A) : (M.epi a).IsRefl := M.epi_refl a

/-- The Kripke model whose modalities are the epistemic and the doxastic alternativeness of each
agent. -/
def toKripkeModel : KripkeModel (Attitude A) W V where
  rel
    | .knowledge a => M.epi a
    | .belief a => M.dox a
  val := M.val

instance (a : A) : (M.toKripkeModel.rel (.knowledge a)).IsRefl := M.epi_refl a

/-- Satisfaction of a formula at a world: its truth there in the Kripke model. -/
def Sat (p : Formula V A) : W → Prop :=
  M.toKripkeModel.Sat Operator.toModal Propositional.Junction.eval p

/-- The theory of a world, the formulas true at it. -/
def theory (w : W) : Set (Formula V A) := {p | M.Sat p w}

/-- The truth set of a formula, the worlds at which it is true: the proposition it expresses. -/
def truthSet (p : Formula V A) : Set W := {w | M.Sat p w}

variable {M} in
@[simp] theorem mem_theory {p : Formula V A} {w : W} : p ∈ M.theory w ↔ M.Sat p w := .rfl

variable {M} in
@[simp] theorem mem_truthSet {p : Formula V A} {w : W} : w ∈ M.truthSet p ↔ M.Sat p w := .rfl

/-! ### Decidability over finitely many worlds -/

section Decidable

variable [Fintype W] [∀ a w v, Decidable (w ~[M.epi a] v)] [∀ a w v, Decidable (w ~[M.dox a] v)]
  [∀ v, DecidablePred (M.val v)]

/-- Satisfaction is decidable over finitely many worlds. -/
instance (p : Formula V A) : DecidablePred (M.Sat p) :=
  have : ∀ i w v, Decidable (w ~[M.toKripkeModel.rel i] v)
    | .knowledge a, w, v => inferInstanceAs (Decidable (w ~[M.epi a] v))
    | .belief a, w, v => inferInstanceAs (Decidable (w ~[M.dox a] v))
  have : ∀ v, DecidablePred (M.toKripkeModel.val v) := fun v ↦
    inferInstanceAs (DecidablePred (M.val v))
  M.toKripkeModel.decidableSat _ _ p

instance (p : Formula V A) (w : W) : Decidable (p ∈ M.theory w) :=
  inferInstanceAs (Decidable (M.Sat p w))

end Decidable

/-! ### A world before a world

A model with a new world whose alternatives are those of a given world `w₀` together with `w₀`
itself evaluates every formula at the old worlds as before, since no old world sees the new one;
the new world does not believe what fails at `w₀`. -/

/-- `M` with a new world placed before `w₀`: its epistemic alternatives are itself and those of
`w₀`, and its doxastic alternatives `w₀` and those of `w₀`. -/
def withPredecessor (w₀ : W) : Model V A (Option W) where
  epi a := {(x, y) | match x, y with
    | some w, some v => w ~[M.epi a] v
    | none, some v => w₀ ~[M.epi a] v
    | none, none => True
    | some _, none => False}
  dox a := {(x, y) | match x, y with
    | some w, some v => w ~[M.dox a] v
    | none, some v => v = w₀ ∨ w₀ ~[M.dox a] v
    | _, none => False}
  val v x := x.elim False (M.val v)
  epi_refl a := ⟨fun
    | none => trivial
    | some w => (M.epi_refl a).refl w⟩
  dox_serial a
    | none => ⟨some w₀, Or.inl rfl⟩
    | some w => let ⟨v, hv⟩ := M.dox_serial a w; ⟨some v, hv⟩
  dox_le_epi a := by
    rintro ⟨_ | w, _ | v⟩ h
    · exact False.elim h
    · exact Or.elim h (fun h ↦ h ▸ (M.epi_refl a).refl w₀) fun h ↦ M.dox_le_epi a h
    · exact False.elim h
    · exact M.dox_le_epi a h

variable (w₀ : W)

instance [∀ a, (M.epi a).IsTrans] (a : A) : ((M.withPredecessor w₀).epi a).IsTrans := ⟨by
  rintro (_ | x) (_ | y) (_ | z) hxy hyz
  exacts [trivial, hyz, False.elim hyz, (M.epi a).trans hxy hyz, False.elim hxy, False.elim hxy,
    False.elim hyz, (M.epi a).trans hxy hyz]⟩

instance [∀ a, (M.dox a).IsTrans] (a : A) : ((M.withPredecessor w₀).dox a).IsTrans := ⟨by
  rintro (_ | x) (_ | y) (_ | z) hxy hyz
  exacts [False.elim hxy, False.elim hxy, False.elim hyz,
    Or.inr (Or.elim hxy (fun h ↦ h ▸ hyz) fun h ↦ (M.dox a).trans h hyz), False.elim hxy,
    False.elim hxy, False.elim hyz, (M.dox a).trans hxy hyz]⟩

/-- A model is bisimilar to its extension by a predecessor, along the inclusion of its worlds. -/
theorem isBisimulation_withPredecessor : M.toKripkeModel.IsBisimulation
    (M.withPredecessor w₀).toKripkeModel (Function.graph some) where
  val_iff := by rintro w _ rfl v; exact .rfl
  forth := by rintro (a | a) w _ v rfl h <;> exact ⟨some v, h, rfl⟩
  back := by
    rintro (a | a) w _ (_ | v) rfl h
    exacts [h.elim, ⟨v, h, rfl⟩, h.elim, ⟨v, h, rfl⟩]

theorem sat_withPredecessor (p : Formula V A) (w : W) :
    (M.withPredecessor w₀).Sat p (some w) ↔ M.Sat p w :=
  ((M.isBisimulation_withPredecessor w₀).sat_iff p rfl).symm

theorem sat_withPredecessor_none_neg_B {a : A} {p : Formula V A} (h : ¬ M.Sat p w₀) :
    (M.withPredecessor w₀).Sat (∼B a p) none :=
  fun hB ↦ h ((M.sat_withPredecessor w₀ p w₀).1 (hB (some w₀) (Or.inl rfl)))

end Model

end EpistemicLogic
