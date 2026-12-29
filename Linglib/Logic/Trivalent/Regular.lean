/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Powerset
public import Mathlib.Data.Finset.NAry

/-!
# Regular extensions

A three-valued operation extends a classical one if it agrees with it on classical arguments. Among
the regular extensions, those that respect the knowledge order, there is a greatest, the
supervaluation of the classical operation over the classical arguments that the three-valued ones
leave open.

For a binary Boolean operation the greatest regular extension is its strong extension. Kleene's
strong tables are the strong extensions of the classical ones, and his weak tables are regular
extensions that are the strong extension of no operation. For a quantifier it is what George calls
its deployment, the supervaluation of the quantifier over the interval of the predicate. The
deployed universal and existential quantifiers are the Strong Kleene ones. The Weak Kleene universal
is a regular extension of the classical one that says less, and Haug's universal is not regular.

## Main definitions

* `Trivalent.strongExtension₂`: the strong extension of a binary Boolean operation.
* `Trivalent.IsExtensionOf`: a three-valued quantifier extends a classical one.
* `Trivalent.deployQuantifier`: the deployment of a quantifier at a trivalent predicate.

## Main results

* `Trivalent.IsRegular.kLE_supervaluationOn`: a regular extension of a property has at most the
  information of the property's supervaluation.
* `Trivalent.kLE_strongExtension₂`: the strong extension is the greatest regular extension.
* `Trivalent.strongExtension₂_and`, `Trivalent.strongExtension₂_or`,
  `Trivalent.strongExtension₂_imp`, `Trivalent.strongExtension₂_beq`: the Strong Kleene
  connectives are the strong extensions of `&&`, `||`, the material conditional, and `==`.
* `Trivalent.IsRegular.kLE_deployQuantifier`: the deployment of a quantifier is its greatest
  regular extension.
* `Trivalent.deployQuantifier_eq_forallStrong`, `Trivalent.deployQuantifier_eq_existsStrong`: the
  deployed universal and existential quantifiers are the Strong Kleene ones.
* `Trivalent.deployQuantifier_of_monotone`: a monotone quantifier is deployed on the two ends of
  its argument's interval.
* `Trivalent.not_isRegular_forallHaug`: Haug's universal is not regular.

## References

* [kleene-1952]
* [george-2014]
-/

@[expose] public section

namespace Trivalent

open Bilattice

/-! ### The greatest regular extension -/

/-- A regular extension of a property has at most the information of the property's supervaluation.
The map `c` reads a classical argument as a three-valued one, and `X` is a set of classical
arguments that extend `p`. -/
theorem IsRegular.kLE_supervaluationOn {P α : Type*} [LE (Know P)] {T : P → Trivalent}
    (hT : IsRegular T) {c : α → P} {G : α → Prop} [DecidablePred G]
    (hG : ∀ a, T (c a) = ofProp (G a)) {p : P} {X : Set α} (hX : X.Nonempty)
    (hp : ∀ a ∈ X, p ≤ₖ c a) : T p ≤ₖ supervaluationOn X G :=
  (kLE_supervaluationOn_iff hX).2 fun a ha ↦ hG a ▸ hT (hp a ha)

/-! ### Strong extensions of Boolean operations -/

section StrongExtension

variable {f : Bool → Bool → Bool} {a a' b b' : Trivalent}

/-- The **strong extension** of a binary Boolean operation is its supervaluation over the classical
values its arguments leave open: true or false where every way of settling the arguments gives that
value, and undefined otherwise. -/
def strongExtension₂ (f : Bool → Bool → Bool) (a b : Trivalent) : Trivalent :=
  supervaluation (toFinset a ×ˢ toFinset b) fun p ↦ f p.1 p.2

/-- The strong extension leaves open the values of the operation on the classical values its
arguments leave open. -/
theorem toFinset_strongExtension₂ (f : Bool → Bool → Bool) (a b : Trivalent) :
    toFinset (strongExtension₂ f a b) = Finset.image₂ f (toFinset a) (toFinset b) := by
  rw [strongExtension₂,
    toFinset_supervaluation _ ((toFinset_nonempty a).product (toFinset_nonempty b))]
  simp [Finset.image₂, Function.uncurry_def]

/-- The strong extension agrees with the operation on classical values. -/
@[simp] theorem strongExtension₂_ofProp (f : Bool → Bool → Bool) (P Q : Prop) [Decidable P]
    [Decidable Q] :
    strongExtension₂ f (ofProp P) (ofProp Q) = ofProp (f (decide P) (decide Q)) := by
  simp [strongExtension₂]

/-- The strong extension is regular: more information about the arguments gives more information
about the value. -/
theorem strongExtension₂_kLE_strongExtension₂ (f : Bool → Bool → Bool) (ha : a ≤ₖ a')
    (hb : b ≤ₖ b') : strongExtension₂ f a b ≤ₖ strongExtension₂ f a' b' :=
  supervaluation_kLE_supervaluation _
    (Finset.product_subset_product (kLE_iff_toFinset_subset.1 ha) (kLE_iff_toFinset_subset.1 hb))
    ((toFinset_nonempty a').product (toFinset_nonempty b'))

/-- The strong extension is the greatest regular extension: a regular operation that agrees with a
Boolean operation on classical values has the strong extension's value wherever it is defined.
This is the sense in which [kleene-1952] calls the strong tables the strongest regular extensions
of the classical ones. -/
theorem kLE_strongExtension₂ {g : Trivalent → Trivalent → Trivalent}
    (hg : ∀ ⦃a a' b b'⦄, a ≤ₖ a' → b ≤ₖ b' → g a b ≤ₖ g a' b')
    (hf : ∀ x y : Bool, g (ofProp x) (ofProp y) = ofProp (f x y)) (a b : Trivalent) :
    g a b ≤ₖ strongExtension₂ f a b := by
  refine (kLE_supervaluation_iff ((toFinset_nonempty a).product (toFinset_nonempty b))).2
    fun p hp ↦ ?_
  rw [Finset.mem_product, mem_toFinset, mem_toFinset] at hp
  exact hf p.1 p.2 ▸ hg hp.1 hp.2

/-- Strong Kleene conjunction is the strong extension of `&&`. -/
@[simp] theorem strongExtension₂_and (a b : Trivalent) :
    strongExtension₂ (· && ·) a b = a ⊓ b := by
  revert a b; decide

/-- Strong Kleene disjunction is the strong extension of `||`. -/
@[simp] theorem strongExtension₂_or (a b : Trivalent) :
    strongExtension₂ (· || ·) a b = a ⊔ b := by
  revert a b; decide

/-- The Strong Kleene conditional is the strong extension of the material conditional. -/
@[simp] theorem strongExtension₂_imp (a b : Trivalent) :
    strongExtension₂ (fun x y ↦ !x || y) a b = aᶜ ⊔ b := by
  revert a b; decide

/-- The Strong Kleene biconditional is the strong extension of `==`. -/
@[simp] theorem strongExtension₂_beq (a b : Trivalent) :
    strongExtension₂ (· == ·) a b = (aᶜ ⊔ b) ⊓ (a ⊔ bᶜ) := by
  revert a b; decide

/-- Weak Kleene conjunction is the strong extension of no Boolean operation, since an undefined
operand makes it undefined even where every way of settling the operand gives the same value. -/
theorem meetWeak_ne_strongExtension₂ (f : Bool → Bool → Bool) :
    meetWeak ≠ strongExtension₂ f := by
  revert f; decide

/-- Weak Kleene disjunction is the strong extension of no Boolean operation. -/
theorem joinWeak_ne_strongExtension₂ (f : Bool → Bool → Bool) :
    joinWeak ≠ strongExtension₂ f := by
  revert f; decide

end StrongExtension

/-! ### Regular extensions of a quantifier -/

section Regular

variable {U : Type*} {Q : Set U → Prop} {A : U → Trivalent} {T : (U → Trivalent) → Trivalent}

open Classical in
/-- A trivalent quantifier is an extension of `Q` when it has the value of `Q` at every classical
predicate. -/
def IsExtensionOf (Q : Set U → Prop) (T : (U → Trivalent) → Trivalent) : Prop :=
  ∀ R : Set U, T (fun u ↦ ofProp (u ∈ R)) = ofProp (Q R)

/-- The **deployment** of a quantifier at a trivalent predicate is its supervaluation over the
interval of the predicate. -/
noncomputable def deployQuantifier (Q : Set U → Prop) (A : U → Trivalent) : Trivalent :=
  supervaluationOn (Trivalent.interval A) Q

/-- A deployed quantifier is the supervaluation over the readings of its instances, each at a
standard of its own. -/
theorem deployQuantifier_eq_supervaluationOn_standards (Q : Set U → Prop) (A : U → Trivalent) :
    deployQuantifier Q A =
      supervaluationOn Set.univ fun c : U → Designation ↦ Q {u | (c u).threshold ≤ A u} := by
  rw [deployQuantifier, coe_interval_eq_range, ← Set.image_univ, supervaluationOn_image]
  rfl

/-- The deployment of a monotone quantifier at a predicate is the supervaluation of the quantifier
over the two ends of the predicate's interval, its positive extension and the complement of its
negative extension. -/
theorem deployQuantifier_of_monotone (hQ : Monotone Q) (A : U → Trivalent) :
    deployQuantifier Q A =
      supervaluationOn Set.univ fun d : Designation ↦ Q {u | d.threshold ≤ A u} :=
  (deployQuantifier_eq_supervaluationOn_standards Q A).trans
    (supervaluationOn_pi_eq_const_of_monotone (Q := fun p ↦ Q {u | p u}) A fun _ _ h ↦ hQ h)

/-- The deployment of an antitone quantifier at a predicate is the supervaluation of the quantifier
over the two ends of the predicate's interval. -/
theorem deployQuantifier_of_antitone (hQ : Antitone Q) (A : U → Trivalent) :
    deployQuantifier Q A =
      supervaluationOn Set.univ fun d : Designation ↦ Q {u | d.threshold ≤ A u} :=
  (deployQuantifier_eq_supervaluationOn_standards Q A).trans
    (supervaluationOn_pi_eq_const_of_antitone (Q := fun p ↦ Q {u | p u}) A fun _ _ h ↦ hQ h)

/-- At a two-valued predicate, the deployment of a quantifier is the quantifier's value. -/
@[simp] theorem deployQuantifier_ofProp (Q : Set U → Prop) (R : Set U) [DecidablePred (· ∈ R)]
    [Decidable (Q R)] : deployQuantifier Q (fun u ↦ ofProp (u ∈ R)) = ofProp (Q R) := by
  simp [deployQuantifier]

/-- The deployment of the complement of a quantifier is the negation of its deployment. -/
@[simp] theorem deployQuantifier_compl (Q : Set U → Prop) (A : U → Trivalent) :
    deployQuantifier Qᶜ A = (deployQuantifier Q A)ᶜ :=
  supervaluationOn_not (Trivalent.interval A).coe_nonempty

/-- The deployment of the universal quantifier, which holds of the whole domain alone (Definition 16
of [george-2014]), is the Strong Kleene universal. -/
theorem deployQuantifier_eq_forallStrong (A : U → Trivalent) :
    deployQuantifier (· = Set.univ) A = forallStrong A := by
  rw [deployQuantifier, coe_interval]
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [supervaluationOn_eq_true_iff, forallStrong_eq_true_iff]
    refine ⟨fun h u ↦ ?_, fun h X hX ↦ Set.eq_univ_of_forall fun u ↦ hX.1 (mem_posExt.2 (h u))⟩
    exact mem_posExt.1 ((h _ ⟨le_rfl, posExt_subset A⟩).symm ▸ Set.mem_univ u)
  · rw [supervaluationOn_eq_false_iff, forallStrong_eq_false_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨⟨_, le_rfl, posExt_subset A⟩, fun X hX e ↦
      hX.2 (e ▸ Set.mem_univ u) (mem_negExt.2 hu)⟩⟩
    obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 (h _ ⟨posExt_subset A, le_rfl⟩)
    exact ⟨u, mem_negExt.1 (not_not.1 hu)⟩

/-- The deployment of the existential quantifier, which holds of the nonempty sets (Definition 17 of
[george-2014]), is the Strong Kleene existential. -/
theorem deployQuantifier_eq_existsStrong (A : U → Trivalent) :
    deployQuantifier Set.Nonempty A = existsStrong A := by
  rw [deployQuantifier, coe_interval]
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_
  · rw [supervaluationOn_eq_true_iff, existsStrong_eq_true_iff]
    refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ X hX ↦ ⟨u, hX.1 (mem_posExt.2 hu)⟩⟩
    obtain ⟨u, hu⟩ := h _ ⟨le_rfl, posExt_subset A⟩
    exact ⟨u, mem_posExt.1 hu⟩
  · rw [supervaluationOn_eq_false_iff, existsStrong_eq_false_iff]
    refine ⟨fun ⟨_, h⟩ u ↦ ?_, fun h ↦ ⟨⟨_, le_rfl, posExt_subset A⟩, fun X hX ⟨u, hu⟩ ↦
      hX.2 hu (mem_negExt.2 (h u))⟩⟩
    by_contra hu
    exact h _ ⟨posExt_subset A, le_rfl⟩ ⟨u, hu⟩

/-- A deployed quantifier is defined exactly when the quantifier has the same value at every set in
the interval of its argument. -/
theorem deployQuantifier_ne_undefined_iff :
    deployQuantifier Q A ≠ .undefined ↔
      ∀ X ∈ Trivalent.interval A, ∀ Y ∈ Trivalent.interval A, (Q X ↔ Q Y) :=
  supervaluationOn_ne_undefined_iff

/-- The deployment of a quantifier agrees with the quantifier on two-valued predicates. -/
theorem isExtensionOf_deployQuantifier (Q : Set U → Prop) : IsExtensionOf Q (deployQuantifier Q) :=
  fun R ↦ by classical exact deployQuantifier_ofProp Q R

/-- The deployment of a quantifier is regular. -/
theorem isRegular_deployQuantifier (Q : Set U → Prop) : IsRegular (deployQuantifier Q) :=
  fun _ A' h ↦ supervaluationOn_kLE_supervaluationOn
    (NonemptyInterval.coe_subset_coe.2 (interval_le_interval.2 h))
    (Trivalent.interval A').coe_nonempty

/-- The deployment of a quantifier is its greatest regular extension in the knowledge order: a
regular extension has the deployed value wherever it is defined. -/
theorem IsRegular.kLE_deployQuantifier (hT : IsRegular T) (hQ : IsExtensionOf Q T)
    (A : U → Trivalent) : T A ≤ₖ deployQuantifier Q A := by
  classical
  exact hT.kLE_supervaluationOn (c := fun X u ↦ ofProp (u ∈ X)) (fun X ↦ hQ X)
    (Trivalent.interval A).coe_nonempty fun _ ↦ mem_interval_iff_kLE.1

/-- The Weak Kleene universal quantifier is regular. -/
theorem isRegular_forallWeak : IsRegular (forallWeak (ι := U)) := fun A A' h ↦ by
  rw [kLE_iff]
  by_cases hd : ∀ u, A u ≠ .undefined
  · exact .inr (congrArg _ (funext fun u ↦ eq_of_kLE (h u) (hd u)))
  · exact .inl (by simpa using hd)

/-- The Weak Kleene universal quantifier agrees with the classical universal on two-valued
predicates. -/
theorem isExtensionOf_forallWeak : IsExtensionOf (· = Set.univ) (forallWeak (ι := U)) := fun R ↦ by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;> simp [Set.eq_univ_iff_forall]

/-- Haug's universal is not regular: over an undefined instance and a true one it is true, and
making the undefined instance false makes it false. -/
theorem not_isRegular_forallHaug [Nontrivial U] : ¬ IsRegular (forallHaug (ι := U)) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne U
  intro h
  have := h (A := fun u ↦ if u = a then .undefined else .true)
    (A' := fun u ↦ if u = a then .false else .true) <| pi_kLE_iff.2 fun u ↦ by
      split_ifs
      exacts [undefined_kLE _, kLE_iff.2 (.inr rfl)]
  have h₁ : forallHaug (fun u ↦ if u = a then Trivalent.undefined else .true) = .true := by
    rw [forallHaug_eq_true_iff]
    exact ⟨⟨b, by simp [hab.symm]⟩, fun w ↦ by split_ifs <;> decide⟩
  have h₂ : forallHaug (fun u ↦ if u = a then Trivalent.false else .true) = .false := by
    rw [forallHaug_eq_false_iff]
    exact ⟨a, by simp⟩
  rw [h₁, h₂] at this
  exact absurd this (by decide)

end Regular

end Trivalent
