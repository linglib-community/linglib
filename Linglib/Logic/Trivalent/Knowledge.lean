/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Basic
public import Linglib.Logic.Bilattice.Involution

/-!
# The knowledge order on three-valued truth

The three truth values are ordered by truth, with false below undefined and undefined below true.
They can also be ordered by how much they say. In the *knowledge order* undefined is below both
true and false, since it says nothing, and true and false are incomparable, since neither says more
than the other. Any two values have a meet, but true and false have no upper bound. Belnap's four
values add one, a value that says both.

An operation is *regular* if it is monotone in the knowledge order, so that a compound with
better-informed parts is at least as well informed. Kleene states the condition on truth tables: a
column may have true in the row for an undefined argument only if it has true in every row, and
likewise for false. His negation and his strong conjunction and disjunction are regular.

The knowledge order is not a further choice. A value is below another in it if and only if it lies
between undefined and the other value in the truth order, and undefined is the one value that is its
own negation.

## Main definitions

* the `PartialOrder`, `OrderBot` and `SemilatticeInf` instances on `Know Trivalent`.
* `Trivalent.IsRegular`: an operation into the truth values is monotone in the knowledge order.

## Main results

* `Trivalent.kLE_iff`: the knowledge order, characterized.
* the `IsInterlaced Trivalent` and `Negation Trivalent` instances: the Strong Kleene connectives are
  regular.
* `Trivalent.isRegular_iff`: Kleene's condition on truth tables.
* `Trivalent.IsRegular.eq_compl`: Kleene's negation is the only regular extension of classical
  negation.
* `Trivalent.kLE_ofProp_eq_true`: Bochvar's assertion operator only adds information.

## Implementation notes

The knowledge order `≤ₖ` is carried by the synonym `Know Trivalent`, since `≤` on `Trivalent` is the
truth order. Like the truth order, it is an inductive relation, so that statements about all three
values are decided by evaluation. That the truth order and negation determine it is
`Bilattice.kLE_iff_mem_uIcc_of_compl_eq_self`, which holds in any Kleene lattice.

## References

* [kleene-1952]
* [belnap-1977]
* [fitting-1994]
-/

@[expose] public section

namespace Trivalent

open Bilattice

/-! ### The knowledge order -/

/-- One truth value is below another in the **knowledge order** if it is undefined or the two are
equal. -/
protected inductive KLE : Trivalent → Trivalent → Prop
  | undefined (a) : Trivalent.KLE .undefined a
  | refl (a) : Trivalent.KLE a a

instance : DecidableRel Trivalent.KLE := fun a b => by
  cases a <;> cases b <;> first | exact isTrue (by constructor!) | exact isFalse (by rintro ⟨_⟩)

instance : LE (Know Trivalent) := ⟨fun a b ↦ Trivalent.KLE (ofKnow a) (ofKnow b)⟩

instance : DecidableLE (Know Trivalent) := fun a b ↦
  inferInstanceAs (Decidable (Trivalent.KLE (ofKnow a) (ofKnow b)))

instance : PartialOrder (Know Trivalent) where
  le_refl _ := KLE.refl _
  le_trans := by decide
  le_antisymm := by decide

/-- Undefined is the least value in the knowledge order. -/
instance : OrderBot (Know Trivalent) where
  bot := toKnow .undefined
  bot_le _ := KLE.undefined _

/-- The meet of two values in the knowledge order is their common value if they agree, and undefined
if they differ. -/
instance : SemilatticeInf (Know Trivalent) where
  inf a b := if a = b then a else ⊥
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- No value is above both true and false in the knowledge order. -/
instance : NoTopOrder (Know Trivalent) := ⟨by decide⟩

variable {a b : Trivalent}

theorem kLE_iff : a ≤ₖ b ↔ a = .undefined ∨ a = b := by
  cases a <;> cases b <;> decide

@[simp] theorem undefined_kLE (a : Trivalent) : .undefined ≤ₖ a := KLE.undefined a

@[simp] theorem true_kLE_iff : .true ≤ₖ a ↔ a = .true := by cases a <;> decide

@[simp] theorem false_kLE_iff : .false ≤ₖ a ↔ a = .false := by cases a <;> decide

/-- A defined value is maximal in the knowledge order. -/
theorem eq_of_kLE (h : a ≤ₖ b) (ha : a ≠ .undefined) : a = b := (kLE_iff.1 h).resolve_left ha

theorem kLE_iff_eq_true_imp_eq_false_imp :
    a ≤ₖ b ↔ (a = .true → b = .true) ∧ (a = .false → b = .false) := by
  cases a <;> simp

/-! ### The Strong Kleene connectives -/

/-- Strong Kleene conjunction and disjunction are regular, since the knowledge order is betweenness
from undefined in the truth order. -/
instance : IsInterlaced Trivalent :=
  .of_neutral (n := .undefined) (fun _ _ ↦ sup_inf_right ..) (fun _ _ ↦ inf_sup_right ..) <| by
    simp only [Set.uIcc, Set.mem_Icc]
    decide

/-- Kleene's negation is regular, since undefined is its own negation. -/
instance : Negation Trivalent := negation_iff_compl_ofKnow_bot.2 rfl

/-! ### Regular operations -/

/-- An operation into the truth values is **regular** if more information about its argument gives
more information about its value ([kleene-1952]). -/
def IsRegular {P : Type*} [LE (Know P)] (T : P → Trivalent) : Prop :=
  ∀ ⦃A A' : P⦄, A ≤ₖ A' → T A ≤ₖ T A'

/-- An operation is regular if and only if it is monotone as a map of the knowledge orders. -/
theorem isRegular_iff_monotone {P : Type*} [Preorder (Know P)] {T : P → Trivalent} :
    IsRegular T ↔ Monotone (toKnow ∘ T ∘ ofKnow) :=
  Iff.rfl

/-- An operation on truth values is regular if and only if it is constant whenever its value at
undefined is defined. This is Kleene's condition on a column of a truth table. -/
theorem isRegular_iff {f : Trivalent → Trivalent} :
    IsRegular f ↔ (f .undefined ≠ .undefined → ∀ a, f a = f .undefined) := by
  refine ⟨fun h hu a ↦ (eq_of_kLE (h (undefined_kLE a)) hu).symm, fun h a b hab ↦ ?_⟩
  obtain rfl | rfl := kLE_iff.1 hab
  · exact kLE_iff.2 (or_iff_not_imp_left.2 fun hu ↦ (h hu b).symm)
  · exact kLE_refl _

/-- Kleene's negation is the only regular operation that exchanges true and false. -/
theorem IsRegular.eq_compl {f : Trivalent → Trivalent} (hf : IsRegular f) (ht : f .true = .false)
    (hf' : f .false = .true) : f = compl := by
  have hu : f .undefined = .undefined := by
    by_contra hu
    have h := isRegular_iff.1 hf hu
    exact absurd (ht.symm.trans ((h _).trans ((h _).symm.trans hf'))) (by decide)
  funext a
  cases a
  exacts [hf', hu, ht]

/-! ### Two-valued propositions -/

/-- Bochvar's assertion of a value carries at least the information of the value. -/
theorem kLE_ofProp_eq_true (a : Trivalent) : a ≤ₖ ofProp (a = .true) := by
  cases a <;> decide

/-- A value carries at most the information of a two-valued proposition if and only if, when it is
defined, it is true just in case the proposition holds. -/
theorem kLE_ofProp_iff {P : Prop} [Decidable P] :
    a ≤ₖ ofProp P ↔ (a ≠ .undefined → (a = .true ↔ P)) := by
  cases a <;> simp

end Trivalent
