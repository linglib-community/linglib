/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.ModelTheory.Semantics

/-!
# First-order transductions

A first-order transduction from a language `L` to a relational language `L'` builds an
`L'`-structure inside finitely many copies of an `L`-structure `M`. For each copy an `L`-formula
says which elements of `M` have that copy, and for each relation symbol of `L'` and each choice of
copies an `L`-formula says when the relation holds.

Every sentence of `L'` then has a translation into `L`, which is true in `M` exactly when the
sentence is true in the structure built from `M`. The translation relativizes each quantifier to
the elements that have a copy, and takes the conjunction over the copies.

## Main definitions

* `FirstOrder.Language.Transduction L L' C`: a transduction with copies indexed by `C`.
* `FirstOrder.Language.Transduction.Output T M`: the structure that `T` builds from `M`.
* `FirstOrder.Language.Transduction.onSentence`: the translation of sentences.

## Main results

* `FirstOrder.Language.Transduction.realize_onSentence`: the translation of a sentence is true in
  `M` exactly when the sentence is true in the output.

## Implementation notes

The transductions here have no parameters and no formula restricting the input. The language `L'`
is relational, so that its terms are variables.

## References

* [danis-jardine-2019]
-/

@[expose] public section

universe u v u' v' w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {C : Type*}

variable (L L' C) in
/-- A first-order transduction from `L` to `L'` with copies indexed by `C`. -/
structure Transduction where
  /-- The formula that an element satisfies when it has the given copy. -/
  dom : C → L.Formula (Fin 1)
  /-- The formula that defines a relation between the given copies. -/
  rel : ∀ {n : ℕ}, L'.Relations n → (Fin n → C) → L.Formula (Fin n)

namespace Transduction

variable (T : L.Transduction L' C) (M : Type w) [L.Structure M]

/-- The structure that a transduction builds from `M`. -/
def Output : Type _ := {x : C × M // (T.dom x.1).Realize fun _ ↦ x.2}

variable {T M}

namespace Output

/-- The copy that an element of the output is. -/
def copy (x : T.Output M) : C := x.1.1

/-- The element of the input that an element of the output is a copy of. -/
def val (x : T.Output M) : M := x.1.2

theorem realize_dom (x : T.Output M) : (T.dom x.copy).Realize fun _ ↦ x.val := x.2

theorem ext {x y : T.Output M} (h : x.copy = y.copy) (h' : x.val = y.val) : x = y :=
  Subtype.ext (Prod.ext h h')

end Output

variable [L'.IsRelational]

instance : L'.Structure (T.Output M) where
  funMap f := isEmptyElim f
  RelMap R x := (T.rel R fun i ↦ (x i).copy).Realize fun i ↦ (x i).val

theorem relMap_output {n : ℕ} (R : L'.Relations n) (x : Fin n → T.Output M) :
    Structure.RelMap R x ↔ (T.rel R fun i ↦ (x i).copy).Realize fun i ↦ (x i).val := .rfl

/-! ### The translation of formulas -/

/-- The variable that a term of a relational language is. -/
def _root_.FirstOrder.Language.Term.toVar {γ : Type*} : L'.Term γ → γ
  | .var a => a
  | .func f _ => isEmptyElim f

theorem _root_.FirstOrder.Language.Term.realize_eq_toVar {γ N : Type*} [L'.Structure N]
    (t : L'.Term γ) (v : γ → N) : t.realize v = v t.toVar := by
  cases t with
  | var a => rfl
  | func f _ => exact isEmptyElim f

open Classical in
variable (T) in
/-- The translation of a formula, given the copy that each of its variables ranges over. -/
noncomputable def onBoundedFormula [Finite C] {α : Type*} :
    ∀ {n : ℕ}, L'.BoundedFormula α n → (α ⊕ Fin n → C) → L.BoundedFormula α n
  | _, .falsum, _ => ⊥
  | _, .equal t₁ t₂, c =>
    if c t₁.toVar = c t₂.toVar then (Term.var t₁.toVar).bdEqual (.var t₂.toVar) else ⊥
  | n, .rel R ts, c =>
    (BoundedFormula.relabel (fun i ↦ (ts i).toVar) (T.rel R fun i ↦ c (ts i).toVar) :
      L.BoundedFormula α (n + 0))
  | _, .imp φ ψ, c => (onBoundedFormula φ c).imp (onBoundedFormula ψ c)
  | n, .all φ, c => BoundedFormula.iInf fun d : C ↦
    (((BoundedFormula.relabel (fun _ ↦ .inr (Fin.last n)) (T.dom d) :
      L.BoundedFormula α (n + 1 + 0))).imp
        (onBoundedFormula φ (Sum.elim (c ∘ .inl) (Fin.snoc (c ∘ .inr) d)))).all

theorem realize_onBoundedFormula [Finite C] {α : Type*} {n : ℕ} (φ : L'.BoundedFormula α n)
    (v : α → T.Output M) (x : Fin n → T.Output M) :
    (T.onBoundedFormula φ (Output.copy ∘ Sum.elim v x)).Realize (Output.val ∘ v) (Output.val ∘ x) ↔
      φ.Realize v x := by
  have hv {n : ℕ} (x : Fin n → T.Output M) (i : α ⊕ Fin n) :
      Sum.elim (Output.val ∘ v) (Output.val ∘ x) i = (Sum.elim v x i).val := by cases i <;> rfl
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [onBoundedFormula, BoundedFormula.Realize, Term.realize_eq_toVar, Function.comp_apply]
    split_ifs with h
    · simp only [BoundedFormula.realize_bdEqual, Term.realize_var, hv]
      exact ⟨Output.ext h, congrArg _⟩
    · exact iff_of_false id fun h' ↦ h (congrArg _ h')
  | rel R ts =>
    simp only [onBoundedFormula, BoundedFormula.Realize, Term.realize_eq_toVar, relMap_output]
    refine (BoundedFormula.realize_relabel (n := 0)).trans
      ((Formula.boundedFormula_realize_eq_realize _ _ _).trans ?_)
    exact iff_of_eq (congrArg (Formula.Realize _) (funext fun i ↦ hv x _))
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ x) (ih₂ x)
  | @all n φ ih =>
    simp only [onBoundedFormula, BoundedFormula.realize_iInf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp]
    have key (y : T.Output M) := ih (Fin.snoc x y)
    have hc (y : T.Output M) : Output.copy ∘ Sum.elim v (Fin.snoc x y : Fin (n + 1) → _) =
        Sum.elim ((Output.copy ∘ Sum.elim v x) ∘ .inl)
          (Fin.snoc ((Output.copy ∘ Sum.elim v x) ∘ .inr) y.copy) := by
      funext i
      cases i with
      | inl a => rfl
      | inr i => exact congrFun (Fin.comp_snoc Output.copy x y) i
    have hd (d : C) (a : M) : (BoundedFormula.relabel (fun _ ↦ .inr (Fin.last n)) (T.dom d) :
        L.BoundedFormula α (n + 1 + 0)).Realize (Output.val ∘ v)
          (Fin.snoc (Output.val ∘ x) a : Fin (n + 1) → M) ↔ (T.dom d).Realize fun _ ↦ a := by
      refine (BoundedFormula.realize_relabel (n := 0)).trans
        ((Formula.boundedFormula_realize_eq_realize _ _ _).trans ?_)
      exact iff_of_eq (congrArg (Formula.Realize _)
        (funext fun _ ↦ Fin.snoc_last (α := fun _ ↦ M) _ _))
    simp only [hc, Fin.comp_snoc] at key
    exact ⟨fun h y ↦ (key y).1 (h y.copy y.val ((hd _ _).2 y.realize_dom)),
      fun h d a hda ↦ (key ⟨(d, a), (hd _ _).1 hda⟩).2 (h _)⟩

variable (T) in
/-- The translation of a sentence along a transduction. -/
noncomputable def onSentence [Finite C] (φ : L'.Sentence) : L.Sentence :=
  T.onBoundedFormula φ (Sum.elim Empty.elim Fin.elim0)

/-- The translation of a sentence is true in a structure exactly when the sentence is true in the
output of the transduction. -/
theorem realize_onSentence [Finite C] (φ : L'.Sentence) :
    M ⊨ T.onSentence φ ↔ T.Output M ⊨ φ := by
  rw [Sentence.Realize, Sentence.Realize, Formula.Realize, Formula.Realize,
    ← realize_onBoundedFormula (T := T), onSentence]
  refine iff_of_eq ?_
  congr 1
  · congr 1
    exact funext fun i ↦ i.elim Empty.elim Fin.elim0
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

end Transduction

end FirstOrder.Language
