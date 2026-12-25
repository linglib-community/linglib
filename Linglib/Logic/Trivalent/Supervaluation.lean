/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Quantifier
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.SetNotation

/-!
# Supervaluation

A supervaluation, van Fraassen's notion, gives the verdict of a family of classical valuations: true
if all make the sentence true, false if all make it false, and undefined if they disagree. Over a
nonempty family it is the infimum, in the knowledge order, of the classical values at the members,
so shrinking the family can only add information. An empty family makes the sentence both true and
false vacuously, and here it counts as true. Over a product of families the supervaluation of
independent conditions is their Strong Kleene conjunction or disjunction, and over the choice
functions of an indexed family of families it is their Strong Kleene quantification. The Strong
Kleene quantifiers are thus supervaluations of the classical ones, over the readings of their
instances at the two designation standards.

A family of propositions is homogeneous at a world when its members are all true there or all
false there, which is where the supervaluation of truth over the family is defined. A homogeneous
predication, in Križ's sense, is such a supervaluation, and presuppositional exhaustification
presupposes homogeneity of its includable alternatives.

## Main definitions

* `Trivalent.supervaluationOn`: the supervaluation of a predicate over a set.
* `Trivalent.supervaluation`: the supervaluation of a decidable property over a finite family.
* `Trivalent.Homogeneous`: the members of a family of propositions agree at a world.

## Main results

* `Trivalent.isGLB_supervaluationOn`, `Trivalent.kLE_supervaluationOn_iff`: over a nonempty set, the
  supervaluation is the infimum of the classical values in the knowledge order.
* `Trivalent.supervaluationOn_coe_finset`: over a finite family the two forms agree.
* `Trivalent.supervaluation_product_and`, `Trivalent.supervaluation_product_or`: over a product of
  families, supervaluation takes independent conjunctions and disjunctions to `⊓` and `⊔`.
* `Trivalent.forallStrong_eq_supervaluation`, `Trivalent.existsStrong_eq_supervaluation`: the
  Strong Kleene quantifiers are supervaluations over the readings of their instances, each at a
  standard of its own.
* `Trivalent.supervaluationOn_kLE_forall`, `Trivalent.supervaluationOn_kLE_exists`: over a nonempty
  set, the supervaluation of a predicate has at most the information of its universal and of its
  existential quantification, and it is undefined exactly where the two differ.
* `Trivalent.supervaluationOn_pi_eq_const_of_monotone`: for a monotone `Q`, reading each index at
  a standard of its own gives the supervaluation of reading every index at one.
* `Trivalent.homogeneous_iff`: a family is homogeneous at a world exactly where the
  supervaluation of truth over it is defined.

## Implementation notes

Supervaluation over a set is decided classically, and its properties are proved there. The form for
finite families evaluates, so tables built from it are checked by `decide`.

## References

* [van-fraassen-1966]
* [lobner-2000]
* [kriz-2016]
* [kriz-2015]
* [delpinal-bassi-sauerland-2024]
-/

@[expose] public section

namespace Trivalent

/-!
### Supervaluation over a set

A supervaluation is true if the predicate holds of every member of the set, false if it holds of
none, and undefined if it holds of some and not of others. It holds of every member of the empty set
and of none, and there the supervaluation is taken to be true.

A predication of a whole that is true where the predicate holds of every part and false where it
holds of none is the supervaluation of the predicate over the parts, Löbner's summative
predication. The universal and the existential quantification over the parts agree with it where
it is defined and decide the remaining case, where the predicate holds of some parts only, as
false and as true.
-/

section SupervaluationOn

variable {α : Type*} {s : Set α} {P Q : α → Prop}

open Classical in
/-- The **supervaluation** of a predicate over a set is true if the predicate holds throughout the
set, false if the set is nonempty and the predicate fails throughout it, and undefined otherwise. -/
noncomputable def supervaluationOn (s : Set α) (P : α → Prop) : Trivalent :=
  if ∀ a ∈ s, P a then .true else if ∃ a ∈ s, P a then .undefined else .false

theorem supervaluationOn_eq_true_iff : supervaluationOn s P = .true ↔ ∀ a ∈ s, P a := by
  unfold supervaluationOn
  split_ifs <;> grind

theorem supervaluationOn_eq_false_iff :
    supervaluationOn s P = .false ↔ s.Nonempty ∧ ∀ a ∈ s, ¬ P a := by
  unfold supervaluationOn
  split_ifs <;> grind [Set.Nonempty]

theorem supervaluationOn_eq_undefined_iff :
    supervaluationOn s P = .undefined ↔ (∃ a ∈ s, P a) ∧ ∃ a ∈ s, ¬ P a := by
  unfold supervaluationOn
  split_ifs <;> simp_all

/-- A supervaluation is defined iff the predicate has one value throughout the set. -/
theorem supervaluationOn_ne_undefined_iff :
    supervaluationOn s P ≠ .undefined ↔ ∀ a ∈ s, ∀ b ∈ s, (P a ↔ P b) := by
  rw [ne_eq, supervaluationOn_eq_undefined_iff]
  grind

open Classical Bilattice in
/-- A supervaluation has at most the information of the universal quantification, which is false
where the predicate holds of some members only. -/
theorem supervaluationOn_kLE_forall : supervaluationOn s P ≤ₖ ofProp (∀ a ∈ s, P a) := by
  rw [kLE_iff_eq_true_imp_eq_false_imp]
  simp only [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff, ofProp_eq_true_iff,
    ofProp_eq_false_iff]
  exact ⟨id, fun ⟨⟨a, ha⟩, h⟩ hall ↦ h a ha (hall a ha)⟩

open Classical Bilattice in
/-- Over a nonempty set, a supervaluation has at most the information of the existential
quantification, which is true where the predicate holds of some members only. -/
theorem supervaluationOn_kLE_exists (hs : s.Nonempty) :
    supervaluationOn s P ≤ₖ ofProp (∃ a ∈ s, P a) := by
  rw [kLE_iff_eq_true_imp_eq_false_imp]
  simp only [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff, ofProp_eq_true_iff,
    ofProp_eq_false_iff]
  exact ⟨fun h ↦ hs.imp fun a ha ↦ ⟨ha, h a ha⟩, fun ⟨_, h⟩ ⟨a, ha, hP⟩ ↦ h a ha hP⟩

open Bilattice in
/-- Over a nonempty set, a value is below the supervaluation in the knowledge order exactly when it
is below the classical value at every member. -/
theorem kLE_supervaluationOn_iff [DecidablePred P] (hs : s.Nonempty) {x : Trivalent} :
    x ≤ₖ supervaluationOn s P ↔ ∀ a ∈ s, x ≤ₖ ofProp (P a) := by
  simp only [kLE_iff_eq_true_imp_eq_false_imp, supervaluationOn_eq_true_iff,
    supervaluationOn_eq_false_iff, ofProp_eq_true_iff, ofProp_eq_false_iff]
  exact ⟨fun h a ha ↦ ⟨fun ht ↦ h.1 ht a ha, fun hf ↦ (h.2 hf).2 a ha⟩,
    fun h ↦ ⟨fun ht a ha ↦ (h a ha).1 ht, fun hf ↦ ⟨hs, fun a ha ↦ (h a ha).2 hf⟩⟩⟩

open Bilattice in
/-- Over a nonempty set, supervaluation is the infimum in the knowledge order of the values at the
members. -/
theorem isGLB_supervaluationOn [DecidablePred P] (hs : s.Nonempty) :
    IsGLB (Set.range (toKnow ∘ fun a : s ↦ ofProp (P a))) (toKnow (supervaluationOn s P)) :=
  isGLB_iff_le_iff.2 fun x ↦ (kLE_supervaluationOn_iff (x := ofKnow x) hs).trans <| by
    simp [mem_lowerBounds, kLE_def]

open Bilattice in
/-- Supervaluation over a smaller nonempty set has at least as much information. -/
theorem supervaluationOn_kLE_supervaluationOn {t : Set α} (h : t ⊆ s) (ht : t.Nonempty) :
    supervaluationOn s P ≤ₖ supervaluationOn t P := by
  classical
  exact (kLE_supervaluationOn_iff ht).2 fun a ha ↦
    (kLE_supervaluationOn_iff (ht.mono h)).1 (kLE_refl _) a (h ha)

/-- Over a nonempty set, a supervaluation is undefined exactly where the universal and the
existential quantification differ. -/
theorem supervaluationOn_eq_undefined_iff_not_forall_iff_exists (hs : s.Nonempty) :
    supervaluationOn s P = .undefined ↔ ¬ ((∀ a ∈ s, P a) ↔ ∃ a ∈ s, P a) := by
  rw [supervaluationOn_eq_undefined_iff]
  constructor
  · rintro ⟨hex, a, ha, hna⟩ h
    exact hna (h.2 hex a ha)
  · intro h
    by_cases hall : ∀ a ∈ s, P a
    · exact absurd ⟨fun _ ↦ hs.imp fun a ha ↦ ⟨ha, hall a ha⟩, fun _ ↦ hall⟩ h
    · refine ⟨by_contra fun hex ↦ h ⟨fun h' ↦ absurd h' hall, fun h' ↦ absurd h' hex⟩, ?_⟩
      push Not at hall
      exact hall

@[simp] theorem supervaluationOn_singleton (a : α) [Decidable (P a)] :
    supervaluationOn {a} P = ofProp (P a) := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;>
    simp [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff]

theorem nontrivial_of_supervaluationOn_eq_undefined (h : supervaluationOn s P = .undefined) :
    s.Nontrivial :=
  let ⟨⟨_, ha, hPa⟩, _, hb, hPb⟩ := supervaluationOn_eq_undefined_iff.1 h
  Set.nontrivial_of_mem_mem_ne ha hb fun e ↦ hPb (e ▸ hPa)

theorem supervaluationOn_congr (h : ∀ a ∈ s, P a ↔ Q a) :
    supervaluationOn s P = supervaluationOn s Q := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp only [supervaluationOn_eq_true_iff]
    exact forall₂_congr h
  · simp only [supervaluationOn_eq_false_iff]
    exact and_congr_right fun _ ↦ forall₂_congr fun a ha ↦ not_congr (h a ha)

theorem supervaluationOn_image {β : Type*} (f : α → β) (Q : β → Prop) :
    supervaluationOn (f '' s) Q = supervaluationOn s (Q ∘ f) := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;>
    simp [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff]

variable {lo hi : α}

/-- Over a set where `P` at each member follows from `P lo` and implies `P hi`, for members `lo`
and `hi`, the supervaluation of `P` is its supervaluation over `lo` and `hi`. -/
theorem supervaluationOn_eq_of_between (hlo : lo ∈ s) (hhi : hi ∈ s)
    (hs : ∀ a ∈ s, (P lo → P a) ∧ (P a → P hi)) :
    supervaluationOn s P = supervaluationOn {lo, hi} P := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp only [supervaluationOn_eq_true_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    exact ⟨fun h ↦ ⟨h lo hlo, h hi hhi⟩, fun h a ha ↦ (hs a ha).1 h.1⟩
  · simp only [supervaluationOn_eq_false_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Set.insert_nonempty, true_and]
    exact ⟨fun h ↦ ⟨h.2 lo hlo, h.2 hi hhi⟩, fun h ↦ ⟨⟨lo, hlo⟩, fun a ha hPa ↦
      h.2 ((hs a ha).2 hPa)⟩⟩

/-- Supervaluation commutes with negation over a nonempty set. -/
theorem supervaluationOn_not (hs : s.Nonempty) :
    supervaluationOn s (¬ P ·) = (supervaluationOn s P)ᶜ := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff, hs]
  · simp [supervaluationOn_eq_true_iff, supervaluationOn_eq_false_iff, hs]

/-- Supervaluation is monotone in the predicate. -/
theorem supervaluationOn_mono (h : ∀ a ∈ s, P a → Q a) :
    supervaluationOn s P ≤ supervaluationOn s Q := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rw [supervaluationOn_eq_true_iff.2 (by simp), supervaluationOn_eq_true_iff.2 (by simp)]
  · exact Bilattice.le_of_isGLB_range (isGLB_supervaluationOn hs) (isGLB_supervaluationOn hs)
      fun a ↦ ofProp_le_ofProp.2 (h a a.2)

end SupervaluationOn

/-!
### Supervaluation over a finite family

Over a finite family the cases of a decidable property are decided by evaluation. The supervaluation
is that of the underlying set, from which its properties follow.
-/

section Supervaluation

variable {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]

/-- The **supervaluation** of a decidable property over a finite family, which evaluates. -/
def supervaluation : Trivalent :=
  if ∀ a ∈ s, P a then .true else if ∃ a ∈ s, P a then .undefined else .false

/-- Over a finite set, supervaluation over the set is the supervaluation of the family. -/
@[simp] theorem supervaluationOn_coe_finset : supervaluationOn ↑s P = supervaluation s P := by
  simp [supervaluationOn, supervaluation]

theorem supervaluation_eq_true_iff : supervaluation s P = .true ↔ ∀ a ∈ s, P a := by
  rw [← supervaluationOn_coe_finset]
  exact supervaluationOn_eq_true_iff

theorem supervaluation_eq_false_iff :
    supervaluation s P = .false ↔ s.Nonempty ∧ ∀ a ∈ s, ¬ P a := by
  rw [← supervaluationOn_coe_finset]
  exact supervaluationOn_eq_false_iff

theorem supervaluation_eq_undefined_iff :
    supervaluation s P = .undefined ↔ (∃ a ∈ s, P a) ∧ ∃ a ∈ s, ¬ P a := by
  rw [← supervaluationOn_coe_finset]
  exact supervaluationOn_eq_undefined_iff

@[simp] theorem supervaluation_empty : supervaluation ∅ P = .true := by simp [supervaluation]

@[simp] theorem supervaluation_singleton (a : α) : supervaluation {a} P = ofProp (P a) := by
  rw [← supervaluationOn_coe_finset, Finset.coe_singleton, supervaluationOn_singleton]

variable {s P} in
theorem supervaluation_congr {Q : α → Prop} [DecidablePred Q] (h : ∀ a ∈ s, P a ↔ Q a) :
    supervaluation s P = supervaluation s Q := by
  rw [← supervaluationOn_coe_finset, ← supervaluationOn_coe_finset]
  exact supervaluationOn_congr h

theorem supervaluation_image {β : Type*} [DecidableEq β] (f : α → β) (Q : β → Prop)
    [DecidablePred Q] : supervaluation (s.image f) Q = supervaluation s (Q ∘ f) := by
  rw [← supervaluationOn_coe_finset, ← supervaluationOn_coe_finset, Finset.coe_image,
    supervaluationOn_image]

variable {s} in
/-- Over a nonempty family, the supervaluation of the negated property is the negation of the
supervaluation. -/
theorem supervaluation_not (hs : s.Nonempty) :
    supervaluation s (¬ P ·) = (supervaluation s P)ᶜ := by
  rw [← supervaluationOn_coe_finset, ← supervaluationOn_coe_finset]
  exact supervaluationOn_not (Finset.coe_nonempty.2 hs)

variable {s P} in
/-- Over a finite family where `P` at each member follows from `P lo` and implies `P hi`, for
members `lo` and `hi`, the supervaluation of `P` is its supervaluation over `lo` and `hi`. -/
theorem supervaluation_eq_of_between [DecidableEq α] {lo hi : α} (hlo : lo ∈ s) (hhi : hi ∈ s)
    (hs : ∀ a ∈ s, (P lo → P a) ∧ (P a → P hi)) :
    supervaluation s P = supervaluation {lo, hi} P := by
  rw [← supervaluationOn_coe_finset, ← supervaluationOn_coe_finset, Finset.coe_insert,
    Finset.coe_singleton]
  exact supervaluationOn_eq_of_between hlo hhi hs

/-- Every truth value is the supervaluation, over the two designation standards, of whether it is
designated. True is designated at both standards, false at neither, and undefined at LP alone. -/
@[simp] theorem supervaluation_threshold_le (a : Trivalent) :
    supervaluation Finset.univ (fun d : Designation ↦ d.threshold ≤ a) = a := by
  cases a <;> decide

section Knowledge

open Bilattice

variable {s P}

/-- Over a nonempty family, a value is below the supervaluation in the knowledge order exactly when
it is below the classical value at every member. -/
theorem kLE_supervaluation_iff (hs : s.Nonempty) {x : Trivalent} :
    x ≤ₖ supervaluation s P ↔ ∀ a ∈ s, x ≤ₖ ofProp (P a) := by
  rw [← supervaluationOn_coe_finset]
  exact kLE_supervaluationOn_iff (Finset.coe_nonempty.2 hs)

variable (P) in
/-- Over a nonempty family, the supervaluation of a property is the meet, in the knowledge order, of
the classical truth values the property has at the members. -/
theorem toKnow_supervaluation (hs : s.Nonempty) :
    toKnow (supervaluation s P) = s.inf' hs fun a ↦ toKnow (ofProp (P a)) :=
  eq_of_forall_le_iff fun x ↦ (kLE_supervaluation_iff (x := ofKnow x) hs).trans
    (Finset.le_inf'_iff hs _).symm

variable (P) in
/-- Shrinking a family to a nonempty subfamily can only add information to a supervaluation. The
subfamily must be nonempty, since the empty family counts as true by convention, and a larger family
none of whose members has the property is false. -/
theorem supervaluation_kLE_supervaluation {t : Finset α} (h : s ⊆ t) (hs : s.Nonempty) :
    supervaluation t P ≤ₖ supervaluation s P := by
  rw [← supervaluationOn_coe_finset, ← supervaluationOn_coe_finset]
  exact supervaluationOn_kLE_supervaluationOn (Finset.coe_subset.2 h) (Finset.coe_nonempty.2 hs)

end Knowledge

end Supervaluation

/-! ### Products of families -/

variable {α β ι : Type*} {s : Finset α} {t : Finset β} (P : α → Prop) [DecidablePred P]
  (Q : β → Prop) [DecidablePred Q]

/-- Over a product of nonempty families, the supervaluation of independent conditions on the two
coordinates, conjoined, is the Strong Kleene conjunction of their supervaluations. -/
theorem supervaluation_product_and (hs : s.Nonempty) (ht : t.Nonempty) :
    supervaluation (s ×ˢ t) (fun x ↦ P x.1 ∧ Q x.2) = supervaluation s P ⊓ supervaluation t Q := by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp only [supervaluation_eq_true_iff, inf_eq_true_iff, Finset.mem_product, and_imp,
      Prod.forall]
    obtain ⟨a₀, ha₀⟩ := hs
    obtain ⟨b₀, hb₀⟩ := ht
    exact ⟨fun h ↦ ⟨fun a ha ↦ (h a b₀ ha hb₀).1, fun b hb ↦ (h a₀ b ha₀ hb).2⟩,
      fun h a b ha hb ↦ ⟨h.1 a ha, h.2 b hb⟩⟩
  · simp only [supervaluation_eq_false_iff, inf_eq_false_iff, hs, ht, hs.product ht,
      true_and, Finset.mem_product, and_imp, Prod.forall, not_and]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_contra! hc
      obtain ⟨⟨a, ha, hPa⟩, b, hb, hQb⟩ := hc
      exact h a b ha hb hPa hQb
    · rintro (h | h) a b ha hb hP hQ
      exacts [h a ha hP, h b hb hQ]

/-- Over a product of nonempty families, the supervaluation of independent conditions on the two
coordinates, disjoined, is the Strong Kleene disjunction of their supervaluations. -/
theorem supervaluation_product_or (hs : s.Nonempty) (ht : t.Nonempty) :
    supervaluation (s ×ˢ t) (fun x ↦ P x.1 ∨ Q x.2) = supervaluation s P ⊔ supervaluation t Q := by
  rw [← InvolutiveCompl.compl_compl (supervaluation s P ⊔ _), InvolutiveCompl.compl_sup,
    ← supervaluation_not _ hs, ← supervaluation_not _ ht, ← supervaluation_product_and _ _ hs ht,
    ← supervaluation_not _ (hs.product ht)]
  exact supervaluation_congr fun _ _ ↦ by tauto

/-! ### Families indexed by a finite type

Over the choice functions of a family of families, supervaluation takes independent conditions to
the Strong Kleene quantifiers, as it takes a pair of them to the connectives. Every value is the
supervaluation of its two readings, so a Strong Kleene quantifier is the supervaluation of the
classical one over the readings of its instances.
-/

section Pi

variable {α ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Finset α} (R : ι → α → Prop)
  [∀ i, DecidablePred (R i)]

/-- Over the choice functions of nonempty families, the supervaluation of independent conditions
on the choices, all holding, is the Strong Kleene universal over their supervaluations. -/
theorem supervaluation_piFinset_forall (hS : ∀ i, (S i).Nonempty) :
    supervaluation (Fintype.piFinset S) (fun c ↦ ∀ i, R i (c i)) =
      forallStrong fun i ↦ supervaluation (S i) (R i) := by
  choose c₀ hc₀ using hS
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · simp only [supervaluation_eq_true_iff, forallStrong_eq_true_iff,
      Fintype.mem_piFinset]
    refine ⟨fun h i a ha ↦ ?_, fun h c hc i ↦ h i (c i) (hc i)⟩
    simpa using h (Function.update c₀ i a) (fun j ↦ by
      rcases eq_or_ne j i with rfl | hj <;> simp [*]) i
  · simp only [supervaluation_eq_false_iff, forallStrong_eq_false_iff,
      Fintype.mem_piFinset, Fintype.piFinset_nonempty, not_forall]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨i, hi, h⟩ ↦ ⟨fun j ↦ ⟨c₀ j, hc₀ j⟩, fun c hc ↦ ⟨i, h _ (hc i)⟩⟩⟩
    by_contra! hc
    choose c hcS hcR using fun i ↦ hc i ⟨c₀ i, hc₀ i⟩
    obtain ⟨i, hi⟩ := h c hcS
    exact hi (hcR i)

/-- Over the choice functions of nonempty families, the supervaluation of independent conditions
on the choices, one holding, is the Strong Kleene existential over their supervaluations. -/
theorem supervaluation_piFinset_exists (hS : ∀ i, (S i).Nonempty) :
    supervaluation (Fintype.piFinset S) (fun c ↦ ∃ i, R i (c i)) =
      existsStrong fun i ↦ supervaluation (S i) (R i) := by
  have h : (fun i ↦ supervaluation (S i) (R i)) = fun i ↦ (supervaluation (S i) (¬R i ·))ᶜ :=
    funext fun i ↦ by rw [supervaluation_not _ (hS i), InvolutiveCompl.compl_compl]
  rw [h, ← Trivalent.compl_forallStrong, ← supervaluation_piFinset_forall _ hS,
    ← supervaluation_not _ (Fintype.piFinset_nonempty.2 hS)]
  exact supervaluation_congr fun _ _ ↦ by simp [not_forall_not]

/-- The Strong Kleene universal is the supervaluation over the readings of its instances, each
at a standard of its own. -/
theorem forallStrong_eq_supervaluation (p : ι → Trivalent) :
    forallStrong p = supervaluation Finset.univ fun c : ι → Designation ↦
      ∀ i, (c i).threshold ≤ p i := by
  simpa using (supervaluation_piFinset_forall (S := fun _ ↦ Finset.univ)
    (fun i (d : Designation) ↦ d.threshold ≤ p i) fun _ ↦ Finset.univ_nonempty).symm

/-- The Strong Kleene existential is the supervaluation over the readings of its instances, each
at a standard of its own. -/
theorem existsStrong_eq_supervaluation (p : ι → Trivalent) :
    existsStrong p = supervaluation Finset.univ fun c : ι → Designation ↦
      ∃ i, (c i).threshold ≤ p i := by
  simpa using (supervaluation_piFinset_exists (S := fun _ ↦ Finset.univ)
    (fun i (d : Designation) ↦ d.threshold ≤ p i) fun _ ↦ Finset.univ_nonempty).symm

end Pi

section Standards

variable {ι : Type*} {Q : (ι → Prop) → Prop} (p : ι → Trivalent)

private theorem between_threshold_le (c : ι → Designation) :
    (fun i ↦ .true ≤ p i) ≤ (fun i ↦ (c i).threshold ≤ p i) ∧
      (fun i ↦ (c i).threshold ≤ p i) ≤ fun i ↦ .undefined ≤ p i := by
  refine ⟨fun i h ↦ le_trans ?_ h, fun i h ↦ le_trans ?_ h⟩ <;> cases c i <;> decide

/-- For a monotone `Q`, reading each index at a standard of its own gives the supervaluation of
reading every index at one standard. -/
theorem supervaluationOn_pi_eq_const_of_monotone (hQ : Monotone Q) :
    supervaluationOn Set.univ (fun c : ι → Designation ↦ Q fun i ↦ (c i).threshold ≤ p i) =
      supervaluationOn Set.univ fun d : Designation ↦ Q fun i ↦ d.threshold ≤ p i := by
  have h := between_threshold_le p
  refine (supervaluationOn_eq_of_between (Set.mem_univ (Function.const ι Designation.k3))
    (Set.mem_univ (Function.const ι Designation.lp)) fun c _ ↦ ⟨hQ (h c).1, hQ (h c).2⟩).trans
    (Eq.trans ?_ (supervaluationOn_eq_of_between (Set.mem_univ Designation.k3)
      (Set.mem_univ Designation.lp) fun d _ ↦ ⟨hQ (h (Function.const ι d)).1,
        hQ (h (Function.const ι d)).2⟩).symm)
  rw [← Set.image_pair, supervaluationOn_image]
  rfl

/-- For an antitone `Q`, reading each index at a standard of its own gives the supervaluation of
reading every index at one standard. -/
theorem supervaluationOn_pi_eq_const_of_antitone (hQ : Antitone Q) :
    supervaluationOn Set.univ (fun c : ι → Designation ↦ Q fun i ↦ (c i).threshold ≤ p i) =
      supervaluationOn Set.univ fun d : Designation ↦ Q fun i ↦ d.threshold ≤ p i := by
  have h := between_threshold_le p
  refine (supervaluationOn_eq_of_between (Set.mem_univ (Function.const ι Designation.lp))
    (Set.mem_univ (Function.const ι Designation.k3)) fun c _ ↦ ⟨hQ (h c).2, hQ (h c).1⟩).trans
    (Eq.trans ?_ (supervaluationOn_eq_of_between (Set.mem_univ Designation.lp)
      (Set.mem_univ Designation.k3) fun d _ ↦ ⟨hQ (h (Function.const ι d)).2,
        hQ (h (Function.const ι d)).1⟩).symm)
  rw [← Set.image_pair, supervaluationOn_image]
  rfl

end Standards

/-! ### Homogeneous families of propositions -/

variable {W : Type*}

/-- The propositions of `S` are homogeneous at `w` when they are all true there or all false
there. -/
def Homogeneous (S : Set (Set W)) (w : W) : Prop :=
  (∀ α ∈ S, w ∈ α) ∨ ∀ α ∈ S, w ∉ α

section Homogeneous

variable {S : Set (Set W)} {φ : Set W} {w : W}

@[simp] theorem homogeneous_empty : Homogeneous (∅ : Set (Set W)) w :=
  .inl fun _ h ↦ h.elim

@[simp] theorem homogeneous_pair {p q : Set W} : Homogeneous {p, q} w ↔ (w ∈ p ↔ w ∈ q) := by
  grind [Homogeneous]

/-- Homogeneity at `w` is definedness at `w` of the supervaluation of truth over the family. -/
theorem homogeneous_iff :
    Homogeneous S w ↔ supervaluationOn S (w ∈ ·) ≠ .undefined := by
  rw [supervaluationOn_ne_undefined_iff]
  grind [Homogeneous]

/-- On a finite family, homogeneity at `w` is definedness at `w` of the supervaluation of truth
over the family. -/
theorem homogeneous_coe_iff (s : Finset (Set W)) [DecidablePred fun α : Set W ↦ w ∈ α] :
    Homogeneous (s : Set (Set W)) w ↔ supervaluation s (w ∈ ·) ≠ .undefined := by
  rw [Ne, supervaluation_eq_undefined_iff]
  grind [Homogeneous]

theorem Homogeneous.mem_iff (h : Homogeneous S w) (hl : ⋂₀ S ⊆ φ) (hu : φ ⊆ ⋃₀ S) :
    w ∈ φ ↔ ∀ α ∈ S, w ∈ α := by
  grind [Homogeneous]

theorem Homogeneous.notMem_iff (h : Homogeneous S w) (hl : ⋂₀ S ⊆ φ) (hu : φ ⊆ ⋃₀ S) :
    w ∉ φ ↔ ∀ α ∈ S, w ∉ α := by
  grind [Homogeneous]

end Homogeneous

end Trivalent
