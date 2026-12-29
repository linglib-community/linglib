module

public import Linglib.Logic.Propositional.Basic

/-!
# One-hole contexts of a formula

A *frame* is a negation, an operator, or a binary connective with one argument missing, and a
*context* is a list of frames, from a hole out to the root: a formula with a hole in it. Plugging
a formula into a context fills the hole. Under an interpretation a context has a value, a function
of the value of what fills the hole, and the value of a plugged context is that function at the
value of the formula plugged in. The subformulas of a formula are the formulas that some context
plugs to it.

## Main definitions

* `Propositional.Formula.Frame`, `Propositional.Formula.Context`: a connective with one argument
  missing, and a list of them.
* `Propositional.Formula.Context.plug K χ`: the formula that `K` makes of `χ`.
* `Propositional.Formula.Context.eval I v K`: the value of `K` as a function of the value of its
  hole.

## Main results

* `Propositional.Formula.Context.eval_plug`: `(K.plug χ).eval I v = K.eval I v (χ.eval I v)`.
* `Propositional.Formula.subformula_iff_exists_plug`: `φ` is a subformula of `ψ` iff some context
  plugs `φ` to `ψ`.

## Implementation notes

A context lists its frames innermost first, so that the string after the hole is read off the
list in order and a context is extended at the root by `++`, on which `plug_append` and
`eval_append` say that contexts act on formulas and on values.
-/

@[expose] public section

namespace Propositional.Formula

variable {O B A β : Type*}

/-- A negation, an operator, or a binary connective with one argument missing: the first argument
of a connective whose second is `ψ` (`left`), or the second of one whose first is `φ`
(`right`). -/
inductive Frame (O B A : Type*) where
  | neg
  | op (o : O)
  | left (b : B) (ψ : Formula O B A)
  | right (b : B) (φ : Formula O B A)
  deriving DecidableEq

/-- A formula with a hole in it, as the frames from the hole out to the root. -/
abbrev Context (O B A : Type*) := List (Frame O B A)

namespace Frame

/-- The formula that a frame makes of a formula put in its hole. -/
def plug : Frame O B A → Formula O B A → Formula O B A
  | neg, χ => χ.neg
  | op o, χ => χ.op o
  | left b ψ, χ => .bin b χ ψ
  | right b φ, χ => .bin b φ χ

/-- The value of a frame as a function of the value of its hole. -/
def eval (I : Interpretation O B β) (v : A → β) : Frame O B A → β → β
  | neg, x => I.neg x
  | op o, x => I.op o x
  | left b ψ, x => I.bin b x (ψ.eval I v)
  | right b φ, x => I.bin b (φ.eval I v) x

@[simp] theorem eval_plug (I : Interpretation O B β) (v : A → β) (f : Frame O B A)
    (χ : Formula O B A) : (f.plug χ).eval I v = f.eval I v (χ.eval I v) := by
  cases f <;> rfl

theorem subformula_plug (f : Frame O B A) (χ : Formula O B A) : χ.Subformula (f.plug χ) := by
  cases f with
  | neg => exact .neg (.refl χ)
  | op o => exact .op o (.refl χ)
  | left b ψ => exact .bin_left b ψ (.refl χ)
  | right b φ => exact .bin_right b φ (.refl χ)

end Frame

namespace Context

variable (I : Interpretation O B β) (v : A → β) (f : Frame O B A) (K K' : Context O B A)
  (χ : Formula O B A) (x : β)

/-- The formula that a context makes of a formula put in its hole. -/
def plug : Formula O B A := K.foldl (fun χ f ↦ f.plug χ) χ

/-- The value of a context as a function of the value of its hole. -/
def eval : β := K.foldl (fun x f ↦ f.eval I v x) x

@[simp] theorem plug_nil : plug [] χ = χ := rfl

@[simp] theorem plug_cons : plug (f :: K) χ = plug K (f.plug χ) := rfl

@[simp] theorem plug_append : plug (K ++ K') χ = plug K' (plug K χ) := List.foldl_append

@[simp] theorem eval_nil : eval I v [] x = x := rfl

@[simp] theorem eval_cons : eval I v (f :: K) x = eval I v K (f.eval I v x) := rfl

@[simp] theorem eval_append : eval I v (K ++ K') x = eval I v K' (eval I v K x) :=
  List.foldl_append

/-- The value of a plugged context is the value of the context at the value of the formula
plugged in. -/
@[simp] theorem eval_plug : (K.plug χ).eval I v = K.eval I v (χ.eval I v) := by
  induction K generalizing χ with
  | nil => rfl
  | cons f K ih => rw [plug_cons, ih, Frame.eval_plug, eval_cons]

end Context

/-- The subformulas of a formula are the formulas that some context plugs to it. -/
theorem subformula_iff_exists_plug {φ ψ : Formula O B A} :
    φ.Subformula ψ ↔ ∃ K : Context O B A, K.plug φ = ψ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | neg _ ih => obtain ⟨K, rfl⟩ := ih; exact ⟨K ++ [.neg], by simp [Frame.plug]⟩
    | op o _ ih => obtain ⟨K, rfl⟩ := ih; exact ⟨K ++ [.op o], by simp [Frame.plug]⟩
    | bin_left b χ _ ih => obtain ⟨K, rfl⟩ := ih; exact ⟨K ++ [.left b χ], by simp [Frame.plug]⟩
    | bin_right b χ _ ih => obtain ⟨K, rfl⟩ := ih; exact ⟨K ++ [.right b χ], by simp [Frame.plug]⟩
  · rintro ⟨K, rfl⟩
    induction K using List.reverseRecOn with
    | nil => exact .refl φ
    | append_singleton K f ih =>
      rw [Context.plug_append, Context.plug_cons, Context.plug_nil]
      cases f with
      | neg => exact .neg ih
      | op o => exact .op o ih
      | left b ψ => exact .bin_left b ψ ih
      | right b χ => exact .bin_right b χ ih

end Propositional.Formula
