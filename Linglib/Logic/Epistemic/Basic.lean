/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Modal.Definability
public import Linglib.Logic.Propositional.Basic

/-!
# The language of knowledge and belief

This file defines the propositional language of knowledge and belief, with operators for what each
agent knows and believes and their duals, and its possible-worlds semantics. A model has, for each
agent, an epistemic and a doxastic alternativeness relation, the doxastic alternatives among the
epistemic ones, and knowing and believing are necessity along them, the box `ModalLogic.Box`.

The *theory* of a world is the set of formulas true at it, and the *truth set* of a formula is the
set of worlds at which it is true. A relation between the worlds of two models is a *bisimulation*
when related worlds satisfy the same atomic sentences and each alternative of one is related to an
alternative of the other. Worlds related by a bisimulation satisfy the same formulas. A model is
related in this way to the model that places a new world before one of its worlds, so the old
worlds satisfy there what they satisfied.

## Main definitions

* `EpistemicLogic.Operator`, `EpistemicLogic.Formula`: the four operators for each agent in `A`,
  and the formulas in atoms `V` built with them, negation, conjunction and disjunction.
* `EpistemicLogic.Model.interpretation`: the interpretation of the language in the propositions
  about the worlds of a model.
* `EpistemicLogic.Model`: a model with reflexive epistemic and serial doxastic alternativeness.
* `EpistemicLogic.Model.Sat`: satisfaction of a formula at a world, its value under that
  interpretation.
* `EpistemicLogic.Model.theory`, `EpistemicLogic.Model.truthSet`: the formulas true at a world and
  the worlds at which a formula is true.
* `EpistemicLogic.Model.IsBisimulation`: a bisimulation between two models.
* `EpistemicLogic.Model.withPredecessor`: a model with a new world placed before a given one.

## Main results

* `EpistemicLogic.Model.IsBisimulation.sat_iff`: worlds related by a bisimulation satisfy the same
  formulas.
* `EpistemicLogic.Model.isBisimulation_withPredecessor`: a model is bisimilar to its extension by
  a predecessor, along the inclusion of its worlds.

## Implementation notes

The frame conditions every model shares are fields. Transitivity, the condition Hintikka trades
for his (C.KK*) and (C.BB*), is left to `SetRel.IsTrans` instances, so that a result which does
not need it is stated without it.

The forth and back conditions of a bisimulation `Z` are the inclusions `Z.inv ○ R ⊆ R' ○ Z.inv`
and `Z ○ R' ⊆ R ○ Z` between composites of relations, as the frame conditions that modal axioms
define are stated. A bounded morphism is the case in which `Z` is the graph of a function, and a
generated submodel the case of an inclusion.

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
  dox_serial : ∀ a, IsSerial (dox a)
  /-- Doxastic alternatives are epistemic alternatives: what is known is believed. -/
  dox_le_epi : ∀ a, dox a ⊆ epi a

namespace Model

variable {W W' : Type*} (M : Model V A W)

instance (a : A) : (M.epi a).IsRefl := M.epi_refl a

instance (a : A) : IsSerial (M.dox a) := M.dox_serial a

/-- The operation on propositions that an operator is interpreted by: necessity or possibility
along the agent's epistemic or doxastic alternativeness. -/
def op : Operator A → (W → Prop) → W → Prop
  | .K a => □[M.epi a]
  | .P a => ◇[M.epi a]
  | .B a => □[M.dox a]
  | .C a => ◇[M.dox a]

/-- The interpretation of the language in the propositions about the worlds of a model. -/
def interpretation :
    Propositional.Interpretation (Operator A) Propositional.Junction (W → Prop) where
  neg p w := ¬ p w
  op := M.op
  bin
    | .conj => fun p q w ↦ p w ∧ q w
    | .disj => fun p q w ↦ p w ∨ q w

/-- Satisfaction of a formula at a world: its value under the interpretation of the model. -/
def Sat (p : Formula V A) : W → Prop := p.eval M.interpretation M.val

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
def decSat : ∀ (p : Formula V A) (w : W), Decidable (M.Sat p w)
  | .atom v, w => inferInstanceAs (Decidable (M.val v w))
  | .neg p, w => @instDecidableNot _ (decSat p w)
  | .and p q, w => @instDecidableAnd _ _ (decSat p w) (decSat q w)
  | .or p q, w => @instDecidableOr _ _ (decSat p w) (decSat q w)
  | .K a p, w => haveI := decSat p; inferInstanceAs (Decidable (□[M.epi a] (M.Sat p) w))
  | .P a p, w => haveI := decSat p; inferInstanceAs (Decidable (◇[M.epi a] (M.Sat p) w))
  | .B a p, w => haveI := decSat p; inferInstanceAs (Decidable (□[M.dox a] (M.Sat p) w))
  | .C a p, w => haveI := decSat p; inferInstanceAs (Decidable (◇[M.dox a] (M.Sat p) w))

instance (p : Formula V A) (w : W) : Decidable (M.Sat p w) := M.decSat p w

instance (p : Formula V A) (w : W) : Decidable (p ∈ M.theory w) := M.decSat p w

end Decidable

/-! ### Bisimulation -/

/-- A relation between the worlds of two models is a *bisimulation* when related worlds satisfy
the same atomic sentences and each epistemic or doxastic alternative of one is related to an
alternative of the other. -/
structure IsBisimulation (M : Model V A W) (M' : Model V A W') (Z : SetRel W W') : Prop where
  /-- Related worlds satisfy the same atomic sentences. -/
  val_iff : ∀ ⦃w w'⦄, w ~[Z] w' → ∀ v, M.val v w ↔ M'.val v w'
  /-- Each epistemic alternative of the first of two related worlds is related to one of the
  second. -/
  epi_forth : ∀ a, Z.inv ○ M.epi a ⊆ M'.epi a ○ Z.inv
  /-- Each epistemic alternative of the second of two related worlds has one of the first related
  to it. -/
  epi_back : ∀ a, Z ○ M'.epi a ⊆ M.epi a ○ Z
  /-- Each doxastic alternative of the first of two related worlds is related to one of the
  second. -/
  dox_forth : ∀ a, Z.inv ○ M.dox a ⊆ M'.dox a ○ Z.inv
  /-- Each doxastic alternative of the second of two related worlds has one of the first related
  to it. -/
  dox_back : ∀ a, Z ○ M'.dox a ⊆ M.dox a ○ Z

variable {M} in
/-- Worlds related by a bisimulation satisfy the same formulas. -/
theorem IsBisimulation.sat_iff {M' : Model V A W'} {Z : SetRel W W'} (h : M.IsBisimulation M' Z)
    (p : Formula V A) {w : W} {w' : W'} (hw : w ~[Z] w') : M.Sat p w ↔ M'.Sat p w' := by
  refine Propositional.Formula.eval_rel
    (R := fun (q : W → Prop) (q' : W' → Prop) ↦ ∀ ⦃w w'⦄, w ~[Z] w' → (q w ↔ q' w'))
    (fun _ _ hq _ _ hw ↦ not_congr (hq hw)) ?_ ?_ (fun v _ _ hw ↦ h.val_iff hw v) p hw
  · rintro (a | a | a | a) _ _ hq _ _ hw
    exacts [box_iff_of_comp_subset (h.epi_forth a) (h.epi_back a) hq hw,
      diamond_iff_of_comp_subset (h.epi_forth a) (h.epi_back a) hq hw,
      box_iff_of_comp_subset (h.dox_forth a) (h.dox_back a) hq hw,
      diamond_iff_of_comp_subset (h.dox_forth a) (h.dox_back a) hq hw]
  · rintro (_ | _) _ _ hp _ _ hq _ _ hw
    exacts [and_congr (hp hw) (hq hw), or_congr (hp hw) (hq hw)]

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
  dox_serial a := ⟨fun
    | none => ⟨some w₀, Or.inl rfl⟩
    | some w => let ⟨v, hv⟩ := (M.dox_serial a).serial w; ⟨some v, hv⟩⟩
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
theorem isBisimulation_withPredecessor :
    M.IsBisimulation (M.withPredecessor w₀) (Function.graph some) where
  val_iff := by rintro w _ rfl v; exact .rfl
  epi_forth a := by
    rintro ⟨x, v⟩ ⟨w, hw, hwv⟩
    obtain rfl : some w = x := hw
    exact ⟨some v, hwv, rfl⟩
  epi_back a := by
    rintro ⟨w, _ | v⟩ ⟨_, rfl, h⟩
    exacts [h.elim, ⟨v, h, rfl⟩]
  dox_forth a := by
    rintro ⟨x, v⟩ ⟨w, hw, hwv⟩
    obtain rfl : some w = x := hw
    exact ⟨some v, hwv, rfl⟩
  dox_back a := by
    rintro ⟨w, _ | v⟩ ⟨_, rfl, h⟩
    exacts [h.elim, ⟨v, h, rfl⟩]

theorem sat_withPredecessor (p : Formula V A) (w : W) :
    (M.withPredecessor w₀).Sat p (some w) ↔ M.Sat p w :=
  ((M.isBisimulation_withPredecessor w₀).sat_iff p rfl).symm

theorem sat_withPredecessor_none_neg_B {a : A} {p : Formula V A} (h : ¬ M.Sat p w₀) :
    (M.withPredecessor w₀).Sat (∼B a p) none :=
  fun hB ↦ h ((M.sat_withPredecessor w₀ p w₀).1 (hB (some w₀) (Or.inl rfl)))

end Model

end EpistemicLogic
