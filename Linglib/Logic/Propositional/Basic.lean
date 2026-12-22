/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Insert
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Logic.Relator
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.DeriveFintype

/-!
# Propositional formulas

`Propositional.Formula O B A` is the language built from the sentence letters `A` by negation, by
one operator for each member of `O` and by one binary connective for each member of `B`. An
interpretation of the language in a type `β` is a negation on `β`, an operation on `β` for each
operator and a binary operation on `β` for each connective, and `Formula.eval` computes the value
of a formula under an interpretation from the values of its letters. A relation between the
carriers of two interpretations that their operations preserve relates the values of every formula
at related values of the letters; in particular a map that commutes with the operations commutes
with the values of all formulas, and the value of a formula depends only on the letters that occur
in it.

A propositional language has no operators, `O = Empty`, and a modal language has one for each of
its modalities. Two choices of `B` are used here, both without operators. `Junction` has
conjunction and disjunction, interpreted in any type with a complement, a meet and a join.
`Connective` adds the conditional, interpreted in any type that also has an implication, as the
Boolean values and the sets of worlds do.

## Main definitions

* `Propositional.Formula`: formulas over operators `O`, binary connectives `B` and letters `A`.
* `Propositional.Interpretation`: a negation, an operation for each operator and a binary operation
  for each connective.
* `Propositional.Formula.atoms`, `Propositional.Formula.operators`: the letters and the operators
  that occur in a formula.
* `Propositional.Formula.eval`: the value of a formula under an interpretation.
* `Propositional.Interpretation.IsHom`: a map that commutes with the operations of two
  interpretations.
* `Propositional.Interpretation.pi`: the pointwise interpretation in functions to the carrier.
* `Propositional.Interpretation.derive`, `Propositional.Formula.translate`: the interpretation
  whose connectives are terms of another, and the translation of formulas by those terms.
* `Propositional.Interpretation.free`: the interpretation of the connectives in the formulas.
* `Propositional.Interpretation.lattice`, `Propositional.Interpretation.heyting`: the
  interpretations by `ᶜ`, `⊓` and `⊔`, and by those and `⇨` for the conditional, of which the
  classical ones in Boolean values and in sets are cases.
* `Propositional.Formula.bind`: substitution of formulas for sentence letters.
* `Propositional.Formula.Interchange`: a formula with occurrences of one subformula replaced by
  another.
* `Propositional.Formula.Subformula`: the subformula relation.

## Main results

* `Propositional.Formula.eval_rel`: a relation preserved by the operations of two interpretations
  relates the values of every formula.
* `Propositional.Formula.eval_rel_of_mem`: the same of one formula, where the relation is preserved
  by the operators that occur in it and relates the values of the letters that occur in it.
* `Propositional.Formula.dependsOn_eval`: the value of a formula depends only on the values of the
  letters that occur in it.
* `Propositional.Interpretation.IsHom.map_eval`: a homomorphism of interpretations commutes with
  the value of a formula.
* `Propositional.Interpretation.isHom_eval`, `Propositional.Interpretation.IsHom.eq_eval`: the
  value of a formula is the one homomorphism from the formulas with given values on the letters.
* `Propositional.Formula.induction_of_isEmpty`: induction on the formulas of a language without
  operators.
* `Propositional.Formula.eval_translate`: the value of a translated formula is the value of the
  formula under the derived interpretation.

## Implementation notes

An interpretation is a value and not a typeclass on `β`, since one carrier has several here: the
three truth values carry five tables of connectives, and conjunction of truthmaker propositions is
not the meet of their lattice. Negation is a constructor of its own and not an operator, since every
language here has it and the operators of a modal language are then exactly its modalities. The
connectives are sorted by arity in two types. A formula is a term, in mathlib's
`FirstOrder.Language.Term`, of the language with a unary symbol for negation and for each operator
and a binary symbol for each connective, and an interpretation is a structure for that language.
The type here is its own inductive type because the arguments of a term are a function out of
`Fin n`, so that a definition by cases on the shape of a formula could not name the connectives in
its patterns.
-/

@[expose] public section

namespace Propositional

/-! ### Formulas and their values -/

/-- Formulas over the operators `O`, the binary connectives `B` and the sentence letters `A`. -/
inductive Formula (O B A : Type*) where
  /-- A sentence letter. -/
  | atom (a : A) : Formula O B A
  /-- The negation of a formula. -/
  | neg (φ : Formula O B A) : Formula O B A
  /-- The operator `o` applied to a formula. -/
  | op (o : O) (φ : Formula O B A) : Formula O B A
  /-- The binary connective `b` applied to two formulas. -/
  | bin (b : B) (φ ψ : Formula O B A) : Formula O B A
  deriving DecidableEq

/-- An interpretation of the operators `O` and the connectives `B` in `β` is a negation on `β`, an
operation on `β` for each operator and a binary operation on `β` for each connective. -/
@[ext]
structure Interpretation (O B β : Type*) where
  /-- The interpretation of negation. -/
  neg : β → β
  /-- The interpretation of an operator. -/
  op : O → β → β
  /-- The interpretation of a binary connective. -/
  bin : B → β → β → β

variable {O B B' A β γ : Type*}

namespace Formula

/-- The value of a formula under an interpretation, given the values of the sentence letters. -/
def eval (I : Interpretation O B β) (v : A → β) : Formula O B A → β
  | .atom a => v a
  | .neg φ => I.neg (φ.eval I v)
  | .op o φ => I.op o (φ.eval I v)
  | .bin b φ ψ => I.bin b (φ.eval I v) (ψ.eval I v)

section Eval

variable (I : Interpretation O B β) (v : A → β)

@[simp] theorem eval_atom (a : A) : (atom a : Formula O B A).eval I v = v a := rfl

@[simp] theorem eval_neg (φ : Formula O B A) : φ.neg.eval I v = I.neg (φ.eval I v) := rfl

@[simp] theorem eval_op (o : O) (φ : Formula O B A) :
    (φ.op o).eval I v = I.op o (φ.eval I v) := rfl

@[simp] theorem eval_bin (b : B) (φ ψ : Formula O B A) :
    (Formula.bin b φ ψ).eval I v = I.bin b (φ.eval I v) (ψ.eval I v) := rfl

end Eval

/-! ### The letters and the operators that occur -/

/-- The sentence letters that occur in a formula. -/
def atoms : Formula O B A → Set A :=
  eval ⟨id, fun _ ↦ id, fun _ s t ↦ s ∪ t⟩ fun a ↦ {a}

@[simp] theorem atoms_atom (a : A) : (atom a : Formula O B A).atoms = {a} := rfl

@[simp] theorem atoms_neg (φ : Formula O B A) : φ.neg.atoms = φ.atoms := rfl

@[simp] theorem atoms_op (o : O) (φ : Formula O B A) : (φ.op o).atoms = φ.atoms := rfl

@[simp] theorem atoms_bin (b : B) (φ ψ : Formula O B A) :
    (Formula.bin b φ ψ).atoms = φ.atoms ∪ ψ.atoms := rfl

/-- The operators that occur in a formula. -/
def operators : Formula O B A → Set O :=
  eval ⟨id, insert, fun _ s t ↦ s ∪ t⟩ fun _ ↦ ∅

@[simp] theorem operators_atom (a : A) : (atom a : Formula O B A).operators = ∅ := rfl

@[simp] theorem operators_neg (φ : Formula O B A) : φ.neg.operators = φ.operators := rfl

@[simp] theorem operators_op (o : O) (φ : Formula O B A) :
    (φ.op o).operators = insert o φ.operators := rfl

@[simp] theorem operators_bin (b : B) (φ ψ : Formula O B A) :
    (Formula.bin b φ ψ).operators = φ.operators ∪ ψ.operators := rfl

/-! ### Relations that the operations preserve

The value of a formula is computed by the operations of an interpretation, so a relation between
two carriers that the operations preserve relates the two values of every formula. The results on
homomorphisms, on the letters a value depends on and on substitution below are cases of this
one. -/

open Relator

/-- A relation between the carriers of two interpretations relates the values of a formula when
their negations and binary operations preserve it, their operations for the operators that occur
in the formula preserve it, and it relates the values of the letters that occur. -/
theorem eval_rel_of_mem {I : Interpretation O B β} {J : Interpretation O B γ} {R : β → γ → Prop}
    (hneg : (R ⇒ R) I.neg J.neg) (hbin : ∀ b, (R ⇒ R ⇒ R) (I.bin b) (J.bin b)) {v : A → β}
    {w : A → γ} (φ : Formula O B A) (hop : ∀ o ∈ φ.operators, (R ⇒ R) (I.op o) (J.op o))
    (hv : ∀ a ∈ φ.atoms, R (v a) (w a)) : R (φ.eval I v) (φ.eval J w) := by
  induction φ with
  | atom a => exact hv a rfl
  | neg φ ih => exact hneg (ih hop hv)
  | op o φ ih => exact hop o (.inl rfl) (ih (fun o ho ↦ hop o (.inr ho)) hv)
  | bin b φ ψ ihφ ihψ =>
    exact hbin b (ihφ (fun o ho ↦ hop o (.inl ho)) fun a ha ↦ hv a (.inl ha))
      (ihψ (fun o ho ↦ hop o (.inr ho)) fun a ha ↦ hv a (.inr ha))

/-- A relation between the carriers of two interpretations that their operations preserve relates
the values of a formula at related values of the letters. -/
theorem eval_rel {I : Interpretation O B β} {J : Interpretation O B γ} {R : β → γ → Prop}
    (hneg : (R ⇒ R) I.neg J.neg) (hop : ∀ o, (R ⇒ R) (I.op o) (J.op o))
    (hbin : ∀ b, (R ⇒ R ⇒ R) (I.bin b) (J.bin b)) {v : A → β} {w : A → γ}
    (hv : ∀ a, R (v a) (w a)) (φ : Formula O B A) : R (φ.eval I v) (φ.eval J w) :=
  eval_rel_of_mem hneg hbin φ (fun o _ ↦ hop o) fun a _ ↦ hv a

/-- The value of a formula depends only on the values of the letters that occur in it. -/
theorem dependsOn_eval (I : Interpretation O B β) (φ : Formula O B A) :
    DependsOn (φ.eval I) φ.atoms := fun _ _ h ↦
  eval_rel_of_mem (R := Eq) (fun _ _ e ↦ congrArg _ e) (fun _ _ _ e _ _ e' ↦ congrArg₂ _ e e') φ
    (fun _ _ _ _ e ↦ congrArg _ e) h

end Formula

/-! ### Homomorphisms -/

namespace Interpretation

/-- A map between the carriers of two interpretations is a homomorphism when it commutes with
negation, with each operator and with each binary connective. -/
structure IsHom (I : Interpretation O B β) (J : Interpretation O B γ) (h : β → γ) : Prop where
  /-- The map commutes with negation. -/
  map_neg (x : β) : h (I.neg x) = J.neg (h x)
  /-- The map commutes with each operator. -/
  map_op (o : O) (x : β) : h (I.op o x) = J.op o (h x)
  /-- The map commutes with each binary connective. -/
  map_bin (b : B) (x y : β) : h (I.bin b x y) = J.bin b (h x) (h y)

/-- A homomorphism of interpretations commutes with the value of a formula. -/
theorem IsHom.map_eval {I : Interpretation O B β} {J : Interpretation O B γ} {h : β → γ}
    (hh : IsHom I J h) (v : A → β) (φ : Formula O B A) :
    h (φ.eval I v) = φ.eval J fun a ↦ h (v a) :=
  Formula.eval_rel (R := fun x y ↦ h x = y) (fun _ _ e ↦ e ▸ hh.map_neg _)
    (fun o _ _ e ↦ e ▸ hh.map_op o _) (fun b _ _ e _ _ e' ↦ e ▸ e' ▸ hh.map_bin b _ _)
    (fun _ ↦ rfl) φ

/-- The pointwise interpretation in the functions to the carrier. -/
def pi (ι : Type*) (I : Interpretation O B β) : Interpretation O B (ι → β) where
  neg f i := I.neg (f i)
  op o f i := I.op o (f i)
  bin b f g i := I.bin b (f i) (g i)

/-- Evaluation at a point is a homomorphism from the pointwise interpretation. -/
theorem isHom_apply (I : Interpretation O B β) {ι : Type*} (i : ι) : IsHom (I.pi ι) I (· i) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

theorem eval_pi_apply (I : Interpretation O B β) {ι : Type*} (v : A → ι → β) (φ : Formula O B A)
    (i : ι) : φ.eval (I.pi ι) v i = φ.eval I fun a ↦ v a i :=
  (I.isHom_apply i).map_eval v φ

/-! ### The interpretation in formulas

The formulas carry an interpretation of their own connectives, and the value of a formula is the
one homomorphism from it that sends each letter to its value. Substitution is the value in the
formulas. -/

/-- The interpretation of the connectives in formulas by the connectives themselves. -/
def free (O B A : Type*) : Interpretation O B (Formula O B A) :=
  ⟨.neg, .op, .bin⟩

/-- The value of a formula is a homomorphism from the formulas. -/
theorem isHom_eval (I : Interpretation O B β) (v : A → β) :
    IsHom (free O B A) I (Formula.eval I v) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

@[simp] theorem _root_.Propositional.Formula.eval_free_atom (φ : Formula O B A) :
    φ.eval (free O B A) .atom = φ := by
  induction φ with
  | atom => rfl
  | neg φ ih => exact congrArg Formula.neg ih
  | op o φ ih => exact congrArg (Formula.op o) ih
  | bin b φ ψ ih ih' => exact congrArg₂ (Formula.bin b) ih ih'

/-- A homomorphism from the formulas is the value of a formula at its values on the letters. -/
theorem IsHom.eq_eval {I : Interpretation O B β} {h : Formula O B A → β}
    (hh : IsHom (free O B A) I h) (φ : Formula O B A) : h φ = φ.eval I fun a ↦ h (.atom a) := by
  simpa using hh.map_eval .atom φ

end Interpretation

namespace Formula

/-- The formula with a formula substituted for each sentence letter. -/
def bind {A' : Type*} (σ : A → Formula O B A') : Formula O B A → Formula O B A' :=
  eval (.free O B A') σ

/-- The value of a substituted formula is the value of the formula at the values of the
substituted formulas. -/
theorem eval_bind {A' : Type*} (I : Interpretation O B β) (v : A' → β) (σ : A → Formula O B A')
    (φ : Formula O B A) : (φ.bind σ).eval I v = φ.eval I fun a ↦ (σ a).eval I v :=
  (I.isHom_eval v).map_eval σ φ

end Formula

/-! ### Derived connectives -/

namespace Interpretation

/-- The interpretation of the connectives `B` derived from an interpretation of `B'` by a term
`t b` in two letters for each connective `b`, the letter `false` standing for the first argument
and `true` for the second. -/
def derive (I : Interpretation O B' β) (t : B → Formula O B' Bool) : Interpretation O B β where
  neg := I.neg
  op := I.op
  bin b x y := (t b).eval I fun i ↦ bif i then y else x

/-- A homomorphism is a homomorphism of the derived interpretations. -/
theorem IsHom.derive {I : Interpretation O B' β} {J : Interpretation O B' γ} {h : β → γ}
    (hh : IsHom I J h) (t : B → Formula O B' Bool) : IsHom (I.derive t) (J.derive t) h :=
  ⟨hh.map_neg, hh.map_op, fun b x y ↦ (hh.map_eval _ (t b)).trans
    (congrArg (fun v ↦ (t b).eval J v) (funext fun i ↦ by cases i <;> rfl))⟩

end Interpretation

namespace Formula

/-- The translation of a formula over `B` into one over `B'` that replaces each connective by its
term. -/
def translate (t : B → Formula O B' Bool) : Formula O B A → Formula O B' A :=
  eval ((Interpretation.free O B' A).derive t) atom

/-- The value of a translated formula is the value of the formula under the derived
interpretation. -/
theorem eval_translate (I : Interpretation O B' β) (t : B → Formula O B' Bool) (v : A → β)
    (φ : Formula O B A) : (φ.translate t).eval I v = φ.eval (I.derive t) v :=
  ((I.isHom_eval v).derive t).map_eval atom φ

end Formula

/-! ### Replacement and subformulas -/

namespace Formula

/-- `χ'` is `χ` with some occurrences of `φ` interchanged with `ψ`. -/
inductive Interchange (φ ψ : Formula O B A) : Formula O B A → Formula O B A → Prop
  | refl (χ : Formula O B A) : Interchange φ ψ χ χ
  | here : Interchange φ ψ φ ψ
  | neg {χ χ' : Formula O B A} : Interchange φ ψ χ χ' → Interchange φ ψ χ.neg χ'.neg
  | op (o : O) {χ χ' : Formula O B A} : Interchange φ ψ χ χ' → Interchange φ ψ (χ.op o) (χ'.op o)
  | bin (b : B) {χ χ' θ θ' : Formula O B A} : Interchange φ ψ χ χ' → Interchange φ ψ θ θ' →
      Interchange φ ψ (.bin b χ θ) (.bin b χ' θ')

/-- Interchanging formulas of the same value does not change the value of a formula. -/
theorem Interchange.eval_eq {I : Interpretation O B β} {v : A → β} {φ ψ χ χ' : Formula O B A}
    (h : Interchange φ ψ χ χ') (hφψ : φ.eval I v = ψ.eval I v) : χ.eval I v = χ'.eval I v := by
  induction h with
  | refl => rfl
  | here => exact hφψ
  | neg _ ih => rw [eval_neg, eval_neg, ih]
  | op o _ ih => rw [eval_op, eval_op, ih]
  | bin b _ _ ih ih' => rw [eval_bin, eval_bin, ih, ih']

/-- `φ` is a subformula of `ψ`: it is `ψ` or a subformula of an immediate part of `ψ`. -/
inductive Subformula : Formula O B A → Formula O B A → Prop
  | refl (φ : Formula O B A) : Subformula φ φ
  | neg {φ ψ : Formula O B A} : Subformula φ ψ → Subformula φ ψ.neg
  | op (o : O) {φ ψ : Formula O B A} : Subformula φ ψ → Subformula φ (ψ.op o)
  | bin_left (b : B) {φ ψ : Formula O B A} (χ : Formula O B A) : Subformula φ ψ →
      Subformula φ (.bin b ψ χ)
  | bin_right (b : B) {φ χ : Formula O B A} (ψ : Formula O B A) : Subformula φ χ →
      Subformula φ (.bin b ψ χ)

/-! ### Languages without operators -/

/-- Induction on the formulas of a language without operators, by letters, negation and the binary
connectives. -/
@[elab_as_elim]
theorem induction_of_isEmpty [IsEmpty O] {motive : Formula O B A → Prop}
    (atom : ∀ a, motive (atom a)) (neg : ∀ φ, motive φ → motive φ.neg)
    (bin : ∀ b φ ψ, motive φ → motive ψ → motive (bin b φ ψ)) (φ : Formula O B A) : motive φ := by
  induction φ with
  | atom a => exact atom a
  | neg φ ih => exact neg φ ih
  | op o => exact isEmptyElim o
  | bin b φ ψ ih ih' => exact bin b φ ψ ih ih'

end Formula

/-! ### Conjunction and disjunction -/

/-- The binary connectives conjunction and disjunction. -/
inductive Junction
  | conj
  | disj
  deriving DecidableEq

/-- The classical truth function of conjunction and of disjunction. -/
def Junction.eval : Junction → Prop → Prop → Prop
  | .conj, a, b => a ∧ b
  | .disj, a, b => a ∨ b

instance {a b : Prop} [Decidable a] [Decidable b] : ∀ j : Junction, Decidable (j.eval a b)
  | .conj => inferInstanceAs (Decidable (a ∧ b))
  | .disj => inferInstanceAs (Decidable (a ∨ b))

namespace Interpretation

variable {D D' : Type*}

/-- The interpretation of conjunction and disjunction by the meet and the join of a type, with
its complement for negation. -/
def lattice (D : Type*) [Compl D] [Min D] [Max D] : Interpretation Empty Junction D where
  neg := (·ᶜ)
  op := nofun
  bin
    | .conj => (· ⊓ ·)
    | .disj => (· ⊔ ·)

@[simp] theorem lattice_neg [Compl D] [Min D] [Max D] (x : D) : (lattice D).neg x = xᶜ := rfl

@[simp] theorem lattice_bin_conj [Compl D] [Min D] [Max D] (x y : D) :
    (lattice D).bin .conj x y = x ⊓ y := rfl

@[simp] theorem lattice_bin_disj [Compl D] [Min D] [Max D] (x y : D) :
    (lattice D).bin .disj x y = x ⊔ y := rfl

/-- A map that preserves complement, meet and join is a homomorphism of the lattice
interpretations. -/
theorem isHom_lattice [Compl D] [Min D] [Max D] [Compl D'] [Min D'] [Max D'] {h : D → D'}
    (hcompl : ∀ x, h xᶜ = (h x)ᶜ) (hinf : ∀ x y, h (x ⊓ y) = h x ⊓ h y)
    (hsup : ∀ x y, h (x ⊔ y) = h x ⊔ h y) : IsHom (lattice D) (lattice D') h :=
  ⟨hcompl, nofun, fun b ↦ by cases b <;> [exact hinf; exact hsup]⟩

end Interpretation

/-! ### The conditional -/

/-- The binary connectives conjunction, disjunction and the conditional. -/
inductive Connective
  | conj
  | disj
  | cond
  deriving DecidableEq, Fintype

/-- The classical truth function of a connective. -/
def Connective.eval : Connective → Prop → Prop → Prop
  | .conj, a, b => a ∧ b
  | .disj, a, b => a ∨ b
  | .cond, a, b => a → b

namespace Interpretation

variable {D : Type*}

/-- The interpretation of conjunction, disjunction and the conditional by the meet, the join and
the implication of a type, with its complement for negation. -/
def heyting (D : Type*) [Compl D] [Min D] [Max D] [HImp D] : Interpretation Empty Connective D where
  neg := (·ᶜ)
  op := nofun
  bin
    | .conj => (· ⊓ ·)
    | .disj => (· ⊔ ·)
    | .cond => (· ⇨ ·)

section Heyting

variable [Compl D] [Min D] [Max D] [HImp D]

@[simp] theorem heyting_neg (x : D) : (heyting D).neg x = xᶜ := rfl

@[simp] theorem heyting_bin_conj (x y : D) : (heyting D).bin .conj x y = x ⊓ y := rfl

@[simp] theorem heyting_bin_disj (x y : D) : (heyting D).bin .disj x y = x ⊔ y := rfl

@[simp] theorem heyting_bin_cond (x y : D) : (heyting D).bin .cond x y = x ⇨ y := rfl

end Heyting

/-- The classical interpretation in Boolean values. -/
abbrev bool : Interpretation Empty Connective Bool := heyting Bool

/-- The classical interpretation in sets, pointwise. -/
abbrev set (W : Type*) : Interpretation Empty Connective (Set W) := heyting (Set W)

end Interpretation

namespace Formula

/-- The conjunction of two formulas. -/
@[match_pattern] abbrev conj (φ ψ : Formula Empty Connective A) : Formula Empty Connective A :=
  .bin .conj φ ψ

/-- The disjunction of two formulas. -/
@[match_pattern] abbrev disj (φ ψ : Formula Empty Connective A) : Formula Empty Connective A :=
  .bin .disj φ ψ

/-- The conditional with antecedent `φ` and consequent `ψ`. -/
@[match_pattern] abbrev cond (φ ψ : Formula Empty Connective A) : Formula Empty Connective A :=
  .bin .cond φ ψ

/-- Classical evaluation on a Boolean valuation. -/
abbrev evalBool (v : A → Bool) (φ : Formula Empty Connective A) : Bool :=
  φ.eval .bool v

theorem evalBool_atom (v : A → Bool) (a : A) : evalBool v (.atom a) = v a := rfl

theorem evalBool_neg (v : A → Bool) (φ : Formula Empty Connective A) :
    evalBool v φ.neg = !evalBool v φ := rfl

theorem evalBool_conj (v : A → Bool) (φ ψ : Formula Empty Connective A) :
    evalBool v (φ.conj ψ) = (evalBool v φ && evalBool v ψ) := rfl

theorem evalBool_disj (v : A → Bool) (φ ψ : Formula Empty Connective A) :
    evalBool v (φ.disj ψ) = (evalBool v φ || evalBool v ψ) := rfl

theorem evalBool_cond (v : A → Bool) (φ ψ : Formula Empty Connective A) :
    evalBool v (φ.cond ψ) = (!evalBool v φ || evalBool v ψ) := by
  change (evalBool v φ ⇨ evalBool v ψ) = _
  cases evalBool v φ <;> cases evalBool v ψ <;> rfl

end Formula

end Propositional
