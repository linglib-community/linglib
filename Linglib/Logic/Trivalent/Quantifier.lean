/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Connectives
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

/-!
# Trivalent quantifiers

A universal quantifier is a conjunction of its instances and an existential quantifier is a
disjunction of them. For three truth values there are three conjunctions that are minima, one for
each place where undefined can stand among the classical values, and so there are three universal
quantifiers that are infima and three existential quantifiers that are suprema.

* With undefined between false and true we get the Strong Kleene quantifiers, which are defined
  whenever the instances settle the value.
* With undefined lowest the infimum is the Weak Kleene universal, which is undefined as soon as an
  instance is, and the supremum is Haug's existential, which is undefined only if every instance is.
* With undefined highest the infimum is Haug's universal and the supremum is the Weak Kleene
  existential.

The value over the empty domain is a consequence. The infimum of no instances is the greatest value,
which is true for the two Kleene universals and undefined for Haug's. Over a pair of instances each
quantifier is its binary connective.

Each family is the quantifier of a theory of how a presupposition projects from the scope of a
quantifier. The Weak Kleene quantifiers project universally over the domain, the inference
Chemla's experiments find robust under universal quantifiers and *no* and weaker under numerals.
Haug's quantifiers project existentially. The Strong Kleene existential, which Fox adopts, is
defined exactly where some instance is true or every instance is false. Mayr and Sauerland keep
universal projection in the semantics and derive the weaker inference by accommodation into the
restrictor.

## Main definitions

* `Trivalent.forallWeak`, `Trivalent.existsWeak`: the Weak Kleene quantifiers.
* `Trivalent.forallStrong`, `Trivalent.existsStrong`: the Strong Kleene quantifiers.
* `Trivalent.forallHaug`, `Trivalent.existsHaug`: Haug's quantifiers.

## Main results

* `Trivalent.isGLB_forallStrong`, `Trivalent.isLUB_existsStrong`: the Strong Kleene quantifiers are
  the infimum and the supremum of their instances in the truth order.
* `Trivalent.compl_forallWeak`, `Trivalent.compl_forallStrong`, `Trivalent.compl_forallHaug`: in
  each family the two quantifiers are dual under negation.
* `Trivalent.forallWeak_kLE_forallStrong`, `Trivalent.forallStrong_kLE_forallHaug`: over a nonempty
  domain, the Weak Kleene, Strong Kleene and Haug universals are increasingly informative.
* `Trivalent.forallWeak_pair`, `Trivalent.forallStrong_pair`, `Trivalent.forallHaug_pair`: over a
  pair of instances each universal is the conjunction of its family.
* `Trivalent.existsHaug_meetWeak_presuppose`: under Haug's existential a presupposition projects
  as an existentially quantified presupposition.

## Implementation notes

The complete lattice of the truth order is supplied locally, and the Strong Kleene quantifiers are
characterized by `IsGLB` and `IsLUB`. A global `CompleteLinearOrder` instance would bring the
complement of a Heyting algebra, under which undefined has complement false, where Kleene's negation
leaves it undefined. The other two orders are those of `WithBot Bool` and `WithTop Bool`, which are
complete.

Middle Kleene reads its operands from left to right, so no quantifier restricts to it on a pair of
instances.

## References

* [haug-2014]
* [coppock-beaver-2015]
* [cooper-2023]
* [chemla-2009a]
* [mayr-sauerland-2015]
* [spector-sudo-2017]
* [fox-2013]
* [kleene-1952]
-/

@[expose] public section

namespace Trivalent

open Bilattice

variable {ι : Sort*} {p : ι → Trivalent}

/-! ### The classical values in the orders with undefined at an end -/

section Order

variable {a : Trivalent}

private theorem equivWithBot_eq_bot_iff : equivWithBot a = ⊥ ↔ a = .undefined := by
  cases a <;> decide

private theorem equivWithBot_lt_false_iff :
    equivWithBot a < (Bool.false : Bool) ↔ a = .undefined := by
  cases a <;> decide

private theorem false_lt_equivWithBot_iff : (Bool.false : Bool) < equivWithBot a ↔ a = .true := by
  cases a <;> decide

private theorem true_le_equivWithBot_iff : (Bool.true : Bool) ≤ equivWithBot a ↔ a = .true := by
  cases a <;> decide

private theorem equivWithTop_eq_top_iff : equivWithTop a = ⊤ ↔ a = .undefined := by
  cases a <;> decide

private theorem true_lt_equivWithTop_iff :
    (Bool.true : Bool) < equivWithTop a ↔ a = .undefined := by
  cases a <;> decide

private theorem equivWithTop_lt_true_iff : equivWithTop a < (Bool.true : Bool) ↔ a = .false := by
  cases a <;> decide

private theorem equivWithTop_le_false_iff : equivWithTop a ≤ (Bool.false : Bool) ↔ a = .false := by
  cases a <;> decide

end Order

/-! ### Weak Kleene quantifiers -/

/-- The **Weak Kleene universal quantifier** is the infimum of its instances in the order with
undefined lowest. It is undefined if an instance is, and classical otherwise. -/
noncomputable def forallWeak (p : ι → Trivalent) : Trivalent :=
  equivWithBot.symm (⨅ i, equivWithBot (p i))

/-- The **Weak Kleene existential quantifier** is the supremum of its instances in the order with
undefined highest. It is undefined if an instance is, and classical otherwise. -/
noncomputable def existsWeak (p : ι → Trivalent) : Trivalent :=
  equivWithTop.symm (⨆ i, equivWithTop (p i))

section WeakQuantifiers

theorem equivWithBot_forallWeak (p : ι → Trivalent) :
    equivWithBot (forallWeak p) = ⨅ i, equivWithBot (p i) :=
  equivWithBot.apply_symm_apply _

theorem equivWithTop_existsWeak (p : ι → Trivalent) :
    equivWithTop (existsWeak p) = ⨆ i, equivWithTop (p i) :=
  equivWithTop.apply_symm_apply _

@[simp] theorem forallWeak_eq_undefined_iff :
    forallWeak p = .undefined ↔ ∃ i, p i = .undefined := by
  simp_rw [← equivWithBot_lt_false_iff, equivWithBot_forallWeak, iInf_lt_iff]

@[simp] theorem forallWeak_eq_true_iff : forallWeak p = .true ↔ ∀ i, p i = .true := by
  simp_rw [← true_le_equivWithBot_iff, equivWithBot_forallWeak, le_iInf_iff]

@[simp] theorem forallWeak_eq_false_iff :
    forallWeak p = .false ↔ (∀ i, p i ≠ .undefined) ∧ ∃ i, p i = .false := by
  rw [eq_false_iff, ne_eq, ne_eq, forallWeak_eq_undefined_iff,
    forallWeak_eq_true_iff, not_exists, not_forall]
  exact and_congr_right fun h ↦ exists_congr fun i ↦ by
    rw [eq_false_iff, and_iff_right (h i)]

@[simp] theorem existsWeak_eq_undefined_iff :
    existsWeak p = .undefined ↔ ∃ i, p i = .undefined := by
  simp_rw [← true_lt_equivWithTop_iff, equivWithTop_existsWeak, lt_iSup_iff]

@[simp] theorem existsWeak_eq_false_iff : existsWeak p = .false ↔ ∀ i, p i = .false := by
  simp_rw [← equivWithTop_le_false_iff, equivWithTop_existsWeak, iSup_le_iff]

@[simp] theorem existsWeak_eq_true_iff :
    existsWeak p = .true ↔ (∀ i, p i ≠ .undefined) ∧ ∃ i, p i = .true := by
  rw [eq_true_iff, ne_eq, ne_eq, existsWeak_eq_undefined_iff,
    existsWeak_eq_false_iff, not_exists, not_forall]
  exact and_congr_right fun h ↦ exists_congr fun i ↦ by
    rw [eq_true_iff, and_iff_right (h i)]

/-- The Weak Kleene quantifiers are dual under negation. -/
theorem compl_forallWeak : (forallWeak p)ᶜ = existsWeak fun i ↦ (p i)ᶜ :=
  eq_of_eq_undefined_iff_of_eq_true_iff (by simp) (by simp)

end WeakQuantifiers

/-! ### Strong Kleene quantifiers -/

/-- The **Strong Kleene universal quantifier** is the infimum of its instances in the truth order.
It is false if an instance is false, true if all are true, and undefined otherwise. -/
noncomputable def forallStrong (p : ι → Trivalent) : Trivalent :=
  letI := Fintype.toCompleteLattice Trivalent
  ⨅ i, p i

/-- The **Strong Kleene existential quantifier** is the supremum of its instances in the truth
order. It is true if an instance is true, false if all are false, and undefined otherwise. -/
noncomputable def existsStrong (p : ι → Trivalent) : Trivalent :=
  letI := Fintype.toCompleteLattice Trivalent
  ⨆ i, p i

section StrongQuantifiers

/-- The Strong Kleene universal is the greatest lower bound of its instances. -/
theorem isGLB_forallStrong (p : ι → Trivalent) : IsGLB (Set.range p) (forallStrong p) :=
  let _ := Fintype.toCompleteLattice Trivalent
  isGLB_iInf

/-- The Strong Kleene existential is the least upper bound of its instances. -/
theorem isLUB_existsStrong (p : ι → Trivalent) : IsLUB (Set.range p) (existsStrong p) :=
  let _ := Fintype.toCompleteLattice Trivalent
  isLUB_iSup

@[simp] theorem forallStrong_eq_false_iff : forallStrong p = .false ↔ ∃ i, p i = .false := by
  simp_rw [← lt_undefined_iff, isGLB_lt_iff (isGLB_forallStrong p), Set.exists_range_iff]

@[simp] theorem forallStrong_eq_true_iff : forallStrong p = .true ↔ ∀ i, p i = .true := by
  simp_rw [← true_le_iff, le_isGLB_iff (isGLB_forallStrong p), mem_lowerBounds,
    Set.forall_mem_range]

@[simp] theorem forallStrong_eq_undefined_iff :
    forallStrong p = .undefined ↔ (∀ i, p i ≠ .false) ∧ ∃ i, p i = .undefined := by
  rw [eq_undefined_iff, and_comm, ne_eq, ne_eq, forallStrong_eq_false_iff,
    forallStrong_eq_true_iff, not_exists, not_forall]
  exact and_congr_right fun h ↦ exists_congr fun i ↦ by
    rw [eq_undefined_iff, and_iff_left (h i)]

@[simp] theorem existsStrong_eq_true_iff : existsStrong p = .true ↔ ∃ i, p i = .true := by
  simp_rw [← undefined_lt_iff, lt_isLUB_iff (isLUB_existsStrong p), Set.exists_range_iff]

@[simp] theorem existsStrong_eq_false_iff : existsStrong p = .false ↔ ∀ i, p i = .false := by
  simp_rw [← le_false_iff, isLUB_le_iff (isLUB_existsStrong p), mem_upperBounds,
    Set.forall_mem_range]

@[simp] theorem existsStrong_eq_undefined_iff :
    existsStrong p = .undefined ↔ (∀ i, p i ≠ .true) ∧ ∃ i, p i = .undefined := by
  rw [eq_undefined_iff, ne_eq, ne_eq, existsStrong_eq_true_iff, existsStrong_eq_false_iff,
    not_exists, not_forall]
  exact and_congr_right fun h ↦ exists_congr fun i ↦ by
    rw [eq_undefined_iff, and_iff_right (h i)]

/-- The Strong Kleene quantifiers are dual under negation. -/
theorem compl_forallStrong : (forallStrong p)ᶜ = existsStrong fun i ↦ (p i)ᶜ :=
  eq_of_eq_true_iff_of_eq_false_iff (by simp) (by simp)

end StrongQuantifiers

/-! ### Haug's quantifiers -/

/-- **Haug's universal quantifier** is the infimum of its instances in the order with undefined
highest. It skips undefined instances: it is undefined only if every instance is, false if an
instance is false, and true otherwise. -/
noncomputable def forallHaug (p : ι → Trivalent) : Trivalent :=
  equivWithTop.symm (⨅ i, equivWithTop (p i))

/-- **Haug's existential quantifier** is the supremum of its instances in the order with undefined
lowest. It skips undefined instances: it is undefined only if every instance is, true if an instance
is true, and false otherwise. -/
noncomputable def existsHaug (p : ι → Trivalent) : Trivalent :=
  equivWithBot.symm (⨆ i, equivWithBot (p i))

section HaugQuantifiers

theorem equivWithTop_forallHaug (p : ι → Trivalent) :
    equivWithTop (forallHaug p) = ⨅ i, equivWithTop (p i) :=
  equivWithTop.apply_symm_apply _

theorem equivWithBot_existsHaug (p : ι → Trivalent) :
    equivWithBot (existsHaug p) = ⨆ i, equivWithBot (p i) :=
  equivWithBot.apply_symm_apply _

@[simp] theorem forallHaug_eq_undefined_iff :
    forallHaug p = .undefined ↔ ∀ i, p i = .undefined := by
  simp_rw [← equivWithTop_eq_top_iff, equivWithTop_forallHaug, iInf_eq_top]

@[simp] theorem forallHaug_eq_false_iff : forallHaug p = .false ↔ ∃ i, p i = .false := by
  simp_rw [← equivWithTop_lt_true_iff, equivWithTop_forallHaug, iInf_lt_iff]

@[simp] theorem forallHaug_eq_true_iff :
    forallHaug p = .true ↔ (∃ i, p i ≠ .undefined) ∧ ∀ i, p i ≠ .false := by
  rw [eq_true_iff, ne_eq, ne_eq, forallHaug_eq_undefined_iff,
    forallHaug_eq_false_iff, not_forall, not_exists]

@[simp] theorem existsHaug_eq_undefined_iff :
    existsHaug p = .undefined ↔ ∀ i, p i = .undefined := by
  simp_rw [← equivWithBot_eq_bot_iff, equivWithBot_existsHaug, iSup_eq_bot]

@[simp] theorem existsHaug_eq_true_iff : existsHaug p = .true ↔ ∃ i, p i = .true := by
  simp_rw [← false_lt_equivWithBot_iff, equivWithBot_existsHaug, lt_iSup_iff]

@[simp] theorem existsHaug_eq_false_iff :
    existsHaug p = .false ↔ (∃ i, p i ≠ .undefined) ∧ ∀ i, p i ≠ .true := by
  rw [eq_false_iff, ne_eq, ne_eq, existsHaug_eq_undefined_iff,
    existsHaug_eq_true_iff, not_forall, not_exists]

/-- Haug's quantifiers are dual under negation. -/
theorem compl_forallHaug : (forallHaug p)ᶜ = existsHaug fun i ↦ (p i)ᶜ :=
  eq_of_eq_undefined_iff_of_eq_true_iff (by simp) (by simp)

end HaugQuantifiers

/-! ### The families in the knowledge order

Over a nonempty domain the three universals have the same value wherever they are defined, and each
is defined wherever the one before it is. Over the empty domain Haug's is undefined and the others
are true.
-/

section Knowledge

/-- The Strong Kleene universal has the value of the Weak Kleene one wherever that is defined. -/
theorem forallWeak_kLE_forallStrong (p : ι → Trivalent) : forallWeak p ≤ₖ forallStrong p := by
  simp +contextual [kLE_iff_eq_true_imp_eq_false_imp]

/-- The Strong Kleene existential has the value of the Weak Kleene one wherever that is defined. -/
theorem existsWeak_kLE_existsStrong (p : ι → Trivalent) : existsWeak p ≤ₖ existsStrong p := by
  simp +contextual [kLE_iff_eq_true_imp_eq_false_imp]

/-- Over a nonempty domain, Haug's universal has the value of the Strong Kleene one wherever that is
defined. -/
theorem forallStrong_kLE_forallHaug [Nonempty ι] (p : ι → Trivalent) :
    forallStrong p ≤ₖ forallHaug p := by
  simp +contextual [kLE_iff_eq_true_imp_eq_false_imp]

/-- Over a nonempty domain, Haug's existential has the value of the Strong Kleene one wherever that
is defined. -/
theorem existsStrong_kLE_existsHaug [Nonempty ι] (p : ι → Trivalent) :
    existsStrong p ≤ₖ existsHaug p := by
  simp +contextual [kLE_iff_eq_true_imp_eq_false_imp]

end Knowledge

/-! ### Pairs of instances

The infimum of a pair is its minimum, so over a pair of instances each quantifier is the binary
connective of its family.
-/

section Pairs

variable (a b : Trivalent)

theorem forallWeak_pair : forallWeak (fun i : Bool ↦ bif i then a else b) = meetWeak a b :=
  equivWithBot.injective <| by
    rw [equivWithBot_forallWeak, equivWithBot_meetWeak, iInf_bool_eq]; rfl

theorem existsWeak_pair : existsWeak (fun i : Bool ↦ bif i then a else b) = joinWeak a b :=
  equivWithTop.injective <| by
    rw [equivWithTop_existsWeak, equivWithTop_joinWeak, iSup_bool_eq]; rfl

theorem forallStrong_pair : forallStrong (fun i : Bool ↦ bif i then a else b) = a ⊓ b :=
  (isGLB_forallStrong _).unique <| by simpa [Bool.range_eq, Set.pair_comm] using isGLB_pair

theorem existsStrong_pair : existsStrong (fun i : Bool ↦ bif i then a else b) = a ⊔ b :=
  (isLUB_existsStrong _).unique <| by simpa [Bool.range_eq, Set.pair_comm] using isLUB_pair

/-- Haug's universal over a pair of instances is their Belnap conjunction. -/
theorem forallHaug_pair : forallHaug (fun i : Bool ↦ bif i then a else b) = meetBelnap a b :=
  equivWithTop.injective <| by
    rw [equivWithTop_forallHaug, equivWithTop_meetBelnap, iInf_bool_eq]; rfl

/-- Haug's existential over a pair of instances is their Belnap disjunction. -/
theorem existsHaug_pair : existsHaug (fun i : Bool ↦ bif i then a else b) = joinBelnap a b :=
  equivWithBot.injective <| by
    rw [equivWithBot_existsHaug, equivWithBot_joinBelnap, iSup_bool_eq]; rfl

end Pairs

/-! ### Projection from the scope of an existential -/

/-- Quantifier Projection ([coppock-beaver-2015]'s appendix) lets a presupposition under the
existential project as an existentially quantified presupposition, over instances `φ` and `ψ` that
are all defined. -/
theorem existsHaug_meetWeak_presuppose {φ ψ : ι → Trivalent} (hφ : ∀ i, φ i ≠ .undefined)
    (hψ : ∀ i, ψ i ≠ .undefined) :
    existsHaug (fun i ↦ meetWeak (φ i ⊔ .undefined) (ψ i)) =
      meetWeak (existsHaug fun i ↦ φ i ⊔ .undefined)
        (existsHaug fun i ↦ meetWeak (φ i) (ψ i)) := by
  refine eq_of_eq_undefined_iff_of_eq_true_iff ?_ ?_
  · simp only [existsHaug_eq_undefined_iff, meetWeak_eq_undefined_iff,
      sup_undefined_eq_undefined_iff, hφ, hψ, or_false]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h i ↦ (h i).elim⟩
  · simp only [existsHaug_eq_true_iff, meetWeak_eq_true_iff, sup_undefined_eq_true_iff]
    exact ⟨fun ⟨i, h⟩ ↦ ⟨⟨i, h.1⟩, i, h⟩, fun h ↦ h.2⟩

end Trivalent
