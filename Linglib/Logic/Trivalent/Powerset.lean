/-
Copyright (c) 2026 Patrick Elliott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Elliott
-/
module

public import Linglib.Logic.Trivalent.Proposition
public import Linglib.Logic.Trivalent.Supervaluation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Basic

/-!
# Three-valued truth as sets of classical values

A three-valued truth value leaves open a set of classical values: true leaves only true open, false
only false, and undefined both. A classical value is left open by a truth value when it says at
least as much, so the knowledge order is reverse inclusion of these sets, and a truth value is the
supervaluation of the classical values it leaves open. George calls the classical values left open
the repairs of the truth value.

A three-valued predicate leaves open the classical predicates that agree with it wherever it is
defined. They are the sets between its positive extension and the complement of its negative
extension, so the repairs of a predicate form an interval of sets, and every interval of sets arises
from a predicate in this way.

## Main definitions

* `Trivalent.toFinset`: the set of classical values a truth value leaves open.
* `Trivalent.orderIsoNonemptyFinset`: the truth values in the knowledge order are the nonempty sets
  of classical values under reverse inclusion.
* `Trivalent.repairSet`: the repairs of a truth value, as propositions.
* `Trivalent.interval`: the repairs of a predicate, an interval of sets.
* `Trivalent.ofIcc`: the predicate of an interval of sets.

## Main results

* `Trivalent.mem_toFinset`, `Trivalent.mem_repairSet_iff_kLE`, `Trivalent.mem_interval_iff_kLE`: a
  classical value or predicate is left open exactly when it says at least as much.
* `Trivalent.kLE_iff_toFinset_subset`, `Trivalent.repairSet_subset_repairSet`,
  `Trivalent.interval_le_interval`: the knowledge order is reverse inclusion.
* `Trivalent.toFinset_supervaluation`: over a nonempty family, the supervaluation leaves open the
  classical values taken on the family.
* `Trivalent.interval_ofIcc`: every interval of sets is the interval of a predicate.

## Implementation notes

The classical values of a truth value are given twice, as a finite set of Booleans and as a set of
propositions. The first evaluates, so the tables of Boolean operations are checked by `decide`. The
second is what a classical function on propositions applies to.

## References

* [van-fraassen-1966]
* [george-2014]
-/

@[expose] public section

namespace Trivalent

open Bilattice

/-! ### Values as sets of classical values -/

/-- The **set of classical values** of a truth value is the set of values it leaves open: true
alone for true, false alone for false, and both for undefined. -/
def toFinset : Trivalent → Finset Bool
  | .true => {Bool.true}
  | .false => {Bool.false}
  | .undefined => {Bool.true, Bool.false}

@[simp] theorem toFinset_true : toFinset .true = {Bool.true} := rfl

@[simp] theorem toFinset_false : toFinset .false = {Bool.false} := rfl

@[simp] theorem toFinset_undefined : toFinset .undefined = {Bool.true, Bool.false} := rfl

/-- A classical value is left open by a truth value exactly when it says at least as much. -/
theorem mem_toFinset {a : Trivalent} {b : Bool} : b ∈ toFinset a ↔ a ≤ₖ ofProp b := by
  rw [kLE_iff]; cases a <;> cases b <;> decide

theorem true_mem_toFinset {a : Trivalent} : Bool.true ∈ toFinset a ↔ a ≠ .false := by
  cases a <;> decide

theorem false_mem_toFinset {a : Trivalent} : Bool.false ∈ toFinset a ↔ a ≠ .true := by
  cases a <;> decide

theorem toFinset_nonempty (a : Trivalent) : (toFinset a).Nonempty := by
  cases a <;> decide

theorem toFinset_injective : Function.Injective toFinset := by
  intro a b; cases a <;> cases b <;> decide

@[simp] theorem toFinset_inj {a b : Trivalent} : toFinset a = toFinset b ↔ a = b :=
  toFinset_injective.eq_iff

@[simp] theorem toFinset_ofProp (P : Prop) [Decidable P] : toFinset (ofProp P) = {decide P} := by
  by_cases h : P <;> simp [ofProp, h]

@[simp] theorem toFinset_compl (a : Trivalent) : toFinset aᶜ = (toFinset a).image (!·) := by
  cases a <;> decide

/-- The knowledge order is reverse inclusion: a value says more when it leaves fewer classical
values open. -/
theorem kLE_iff_toFinset_subset {a b : Trivalent} : a ≤ₖ b ↔ toFinset b ⊆ toFinset a := by
  rw [kLE_iff]; cases a <;> cases b <;> decide

/-! ### Supervaluation -/

/-- A truth value is the supervaluation of the classical values it leaves open. -/
@[simp] theorem supervaluation_toFinset (a : Trivalent) :
    supervaluation (toFinset a) (· = Bool.true) = a := by
  cases a <;> decide

/-- Over a nonempty family, the supervaluation of `P` leaves open exactly the classical values `P`
takes on the family. -/
theorem toFinset_supervaluation {α : Type*} {s : Finset α} (P : α → Prop) [DecidablePred P]
    (hs : s.Nonempty) : toFinset (supervaluation s P) = s.image fun a ↦ decide (P a) := by
  ext b
  cases b
  · simp [false_mem_toFinset, supervaluation_eq_true_iff]
  · simp [true_mem_toFinset, supervaluation_eq_false_iff, hs]

/-- The truth values in the knowledge order correspond to the nonempty sets of classical values
under reverse inclusion. -/
def orderIsoNonemptyFinset : Know Trivalent ≃o {s : Finset Bool // s.Nonempty}ᵒᵈ where
  toFun a := .toDual ⟨toFinset (ofKnow a), toFinset_nonempty _⟩
  invFun s := toKnow (supervaluation s.ofDual.1 (· = Bool.true))
  left_inv a := supervaluation_toFinset (ofKnow a)
  right_inv s := Subtype.ext (a2 := s.ofDual) <|
    (toFinset_supervaluation _ s.ofDual.2).trans (by simp)
  map_rel_iff' := kLE_iff_toFinset_subset.symm

@[simp] theorem coe_orderIsoNonemptyFinset (a : Know Trivalent) :
    (orderIsoNonemptyFinset a).ofDual.1 = toFinset (ofKnow a) := rfl

/-! ### Repair sets of truth values

A repair of a truth value is a classical value it could be given: a true value can only be repaired
as true, a false one as false, and an undefined one either way. -/

/-- The **repair set** of a truth value is the set of propositions saying that it is designated at
one of the two standards: the true proposition alone for true, the false one alone for false, and
both for undefined (Definition 14 of [george-2014]). -/
def repairSet (a : Trivalent) : Set Prop :=
  Set.range fun d : Trivalent.Designation ↦ d.threshold ≤ a

theorem mem_repairSet_iff {a : Trivalent} {P : Prop} :
    P ∈ a.repairSet ↔ (a = .true → P) ∧ (P → a ≠ .false) := by
  constructor
  · rintro ⟨d, rfl⟩
    cases a <;> cases d <;> simp [Trivalent.Designation.threshold]
  · rintro ⟨h₁, h₂⟩
    by_cases hP : P
    · refine ⟨.lp, propext (iff_of_true ?_ hP)⟩
      have := h₂ hP
      cases a <;> first | decide | exact absurd rfl this
    · refine ⟨.k3, propext (iff_of_false ?_ hP)⟩
      have : a ≠ .true := fun e ↦ hP (h₁ e)
      cases a <;> first | decide | exact absurd rfl this

/-- The repairs of a truth value are the classical values with at least its information. -/
theorem mem_repairSet_iff_kLE {a : Trivalent} {P : Prop} [Decidable P] :
    P ∈ a.repairSet ↔ a ≤ₖ ofProp P := by
  rw [mem_repairSet_iff, kLE_iff_eq_true_imp_eq_false_imp, ofProp_eq_true_iff, ofProp_eq_false_iff]
  exact and_congr_right fun _ ↦ ⟨fun h hf hP ↦ h hP hf, fun h hP hf ↦ h hf hP⟩

theorem repairSet_nonempty (a : Trivalent) : a.repairSet.Nonempty :=
  Set.range_nonempty _

@[simp] theorem repairSet_ofProp (P : Prop) [Decidable P] : (ofProp P).repairSet = {P} := by
  ext R
  rw [mem_repairSet_iff, Set.mem_singleton_iff]
  by_cases hP : P <;> simp [hP, ofProp]

@[simp] theorem repairSet_true : repairSet .true = {True} := repairSet_ofProp True

@[simp] theorem repairSet_false : repairSet .false = {False} := repairSet_ofProp False

@[simp] theorem repairSet_undefined : repairSet .undefined = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ mem_repairSet_iff.2 ⟨by simp, by simp⟩

/-- A truth value is the supervaluation of its repairs. -/
@[simp] theorem supervaluationOn_repairSet_id (a : Trivalent) :
    supervaluationOn a.repairSet id = a := by
  cases a
  · simp [supervaluationOn_eq_false_iff]
  · exact supervaluationOn_eq_undefined_iff.2 ⟨⟨True, by simp⟩, False, by simp⟩
  · simp [supervaluationOn_eq_true_iff]

/-- One truth value has at most the information of another iff every repair of the second is a
repair of the first. -/
theorem repairSet_subset_repairSet {a b : Trivalent} : b.repairSet ⊆ a.repairSet ↔ a ≤ₖ b :=
  ⟨fun h ↦ by
    simpa using supervaluationOn_kLE_supervaluationOn (P := id) h b.repairSet_nonempty,
  fun h _ hP ↦ by
    classical exact mem_repairSet_iff_kLE.2 (kLE_trans h (mem_repairSet_iff_kLE.1 hP))⟩

/-! ### The interval of a predicate -/

section Interval

variable {U : Type*}

theorem posExt_subset (A : U → Trivalent) : posExt A ⊆ (negExt A)ᶜ := fun u hu hn ↦ by
  simp only [mem_posExt, mem_negExt] at hu hn; rw [hu] at hn; exact absurd hn (by decide)

/-- The **interval** of a trivalent predicate is the interval of sets from its positive extension
to the complement of its negative extension. Its members are the repairs of the predicate
(Definition 19 of [george-2014]). -/
protected def interval (A : U → Trivalent) : NonemptyInterval (Set U) :=
  ⟨(posExt A, (negExt A)ᶜ), posExt_subset A⟩

@[simp] theorem fst_interval (A : U → Trivalent) : (Trivalent.interval A).fst = posExt A := rfl

@[simp] theorem snd_interval (A : U → Trivalent) : (Trivalent.interval A).snd = (negExt A)ᶜ := rfl

@[simp] theorem mem_interval {A : U → Trivalent} {X : Set U} :
    X ∈ Trivalent.interval A ↔ posExt A ⊆ X ∧ X ⊆ (negExt A)ᶜ :=
  Iff.rfl

@[simp, norm_cast] theorem coe_interval (A : U → Trivalent) :
    (Trivalent.interval A : Set (Set U)) = Set.Icc (posExt A) (negExt A)ᶜ :=
  rfl

theorem posExt_mem_interval (A : U → Trivalent) : posExt A ∈ Trivalent.interval A :=
  ⟨le_rfl, posExt_subset A⟩

/-- A set is in the interval of a predicate exactly when, at each individual, membership in the set
is a repair of the predicate's value. -/
theorem mem_interval_iff_forall_mem_repairSet {A : U → Trivalent} {X : Set U} :
    X ∈ Trivalent.interval A ↔ ∀ u, (u ∈ X) ∈ (A u).repairSet := by
  simp only [mem_interval, mem_repairSet_iff]
  exact ⟨fun h u ↦ ⟨fun e ↦ h.1 e, fun hu ↦ h.2 hu⟩,
    fun h ↦ ⟨fun u hu ↦ (h u).1 hu, fun u hu ↦ (h u).2 hu⟩⟩

/-- The repairs of a predicate are the two-valued predicates with at least its information. -/
theorem mem_interval_iff_kLE {A : U → Trivalent} {X : Set U} [DecidablePred (· ∈ X)] :
    X ∈ Trivalent.interval A ↔ A ≤ₖ fun u ↦ ofProp (u ∈ X) :=
  mem_interval_iff_forall_mem_repairSet.trans <| forall_congr' fun _ ↦ mem_repairSet_iff_kLE

/-- The repairs of a predicate are the sets that agree with it wherever it is defined. -/
theorem mem_interval_iff_forall_ne_undefined {A : U → Trivalent} {X : Set U} :
    X ∈ Trivalent.interval A ↔ ∀ u, A u ≠ .undefined → (u ∈ X ↔ A u = .true) := by
  classical
  exact mem_interval_iff_kLE.trans <| pi_kLE_iff.trans <| forall_congr' fun _ ↦
    kLE_ofProp_iff.trans <| imp_congr_right fun _ ↦ Iff.comm

/-- The interval of one predicate is contained in that of another exactly when the first is at
least as informative as the second. -/
theorem interval_le_interval {A A' : U → Trivalent} :
    Trivalent.interval A' ≤ Trivalent.interval A ↔ A ≤ₖ A' := by
  simp only [pi_kLE_iff, NonemptyInterval.le_def, fst_interval, snd_interval,
    kLE_iff_eq_true_imp_eq_false_imp]
  exact ⟨fun h u ↦ ⟨fun ht ↦ h.1 ht, fun hf ↦ by_contra fun hn ↦ h.2 hn hf⟩,
    fun h ↦ ⟨fun u hu ↦ (h u).1 hu, fun u hu hn ↦ hu ((h u).2 hn)⟩⟩

/-- The interval of a predicate is got by reading each instance at a standard of its own. -/
theorem coe_interval_eq_range (A : U → Trivalent) :
    (Trivalent.interval A : Set (Set U)) =
      Set.range fun c : U → Designation ↦ {u | (c u).threshold ≤ A u} := by
  ext X
  rw [SetLike.mem_coe, mem_interval_iff_forall_mem_repairSet]
  constructor
  · intro h
    choose c hc using h
    exact ⟨c, Set.ext fun u ↦ iff_of_eq (hc u)⟩
  · rintro ⟨c, rfl⟩ u
    exact ⟨c u, rfl⟩

/-- The interval of a two-valued predicate contains its extension alone. -/
@[simp] theorem interval_ofProp (R : Set U) [DecidablePred (· ∈ R)] :
    Trivalent.interval (fun u ↦ ofProp (u ∈ R)) = NonemptyInterval.pure R := by
  refine NonemptyInterval.toProd_injective (Prod.ext ?_ ?_) <;> ext u <;> simp [Trivalent.interval]

open Classical in
/-- The predicate of an interval of sets is true on the lower end, undefined on the rest of the
upper end and false elsewhere. -/
noncomputable def ofIcc (B C : Set U) : U → Trivalent :=
  fun u ↦ if u ∈ B then .true else if u ∈ C then .undefined else .false

@[simp] theorem ofIcc_eq_true_iff {B C : Set U} {u : U} : ofIcc B C u = .true ↔ u ∈ B := by
  by_cases hu : u ∈ B
  · simp [ofIcc, hu]
  · by_cases hc : u ∈ C <;> simp [ofIcc, hu, hc]

theorem ofIcc_eq_false_iff {B C : Set U} {u : U} (h : B ⊆ C) : ofIcc B C u = .false ↔ u ∉ C := by
  by_cases hu : u ∈ B
  · simp [ofIcc, hu, h hu]
  · by_cases hc : u ∈ C <;> simp [ofIcc, hu, hc]

/-- Every interval of sets is the interval of a predicate. -/
theorem interval_ofIcc {B C : Set U} (h : B ⊆ C) :
    Trivalent.interval (ofIcc B C) = ⟨(B, C), h⟩ := by
  have e₁ : posExt (ofIcc B C) = B := by
    ext u
    by_cases hu : u ∈ B
    · simp [ofIcc, hu]
    · by_cases hc : u ∈ C <;> simp [ofIcc, hu, hc]
  have e₂ : (negExt (ofIcc B C))ᶜ = C := by
    ext u
    by_cases hu : u ∈ B
    · simp [ofIcc, hu, h hu]
    · by_cases hc : u ∈ C <;> simp [ofIcc, hu, hc]
  exact NonemptyInterval.toProd_injective (Prod.ext e₁ e₂)

end Interval

end Trivalent
