/-
Copyright (c) 2026 Patrick Elliott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Elliott, Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Part
public import Linglib.Logic.Trivalent.Quantifier
public import Linglib.Logic.Trivalent.Supervaluation
public import Linglib.Semantics.Quantifier.Defs
public import Linglib.Semantics.Reference.Iota
public import Mathlib.Order.Interval.Basic

/-!
# Peters-Kleene deployment

A classical function can be applied to an argument whose classical value is only partly known. The
repairs of the argument are the classical values it might have: a false truth value has one, the
false proposition, an undefined one has two, and the repairs of a three-valued predicate are the
sets between its positive extension and the complement of its negative extension. The reduction of
a function `f` by a set `X` of repairs, which George writes `f///X`, is the only value `f` takes on
`X`, the definite description `iota (f '' X)`, and it is missing when `f` takes two.

George's Peters-Kleene deployment reduces a function by the repairs of its arguments one at a time,
from left to right. Reducing a property gives its supervaluation, so on one argument deployment is
supervaluation over the repairs. A function of two arguments is first reduced by the repairs of the
first. This compares functions of the second argument, so it fails if the first matters for any
second argument at all, whatever the second argument in fact is. Deployment therefore has at most
the information of the supervaluation over pairs of repairs, which takes the arguments together, and
has its value where the first argument does not matter.

The deployed connectives have the Middle Kleene tables of Peters, and the deployed universal and
existential quantifiers are the Strong Kleene ones. A deployed quantifier that lives on a set reads
its argument on that set alone, so a restrictor filters the gaps of the scope.

## Main definitions

* `Trivalent.repairSet`: the repairs of a truth value.
* `Trivalent.interval`: the repairs of a trivalent predicate, an interval of sets.
* `Trivalent.deploy`: the deployment of a function of two arguments at the repairs of each.
* `Trivalent.deployQuantifier`, `Trivalent.deployDeterminer`: the deployment of a quantifier and of
  a determiner at trivalent predicates.

## Main results

* `Trivalent.ofPart_iota_image`: the reduction of a property is its supervaluation.
* `Trivalent.deploy_kLE_supervaluationOn_prod`, `Trivalent.deploy_eq_supervaluationOn_prod`:
  taking the arguments one at a time gives at most the information of taking them together, and
  the same where the first does not matter.
* `Trivalent.Connectives.middleKleene_eq_deploy`: the Middle Kleene connectives are the deployed
  classical ones.
* `Trivalent.deployQuantifier_of_monotone`: a monotone quantifier is deployed on the two ends of
  its argument's interval.
* `Trivalent.dependsOn_deployQuantifier`: a quantifier that lives on a set is deployed on what its
  argument does there.

## Implementation notes

The repair set of a value is the set of its readings at the two standards of
`Trivalent.Designation`, so a repair is a `Prop`, and a classical function is one on `Prop`.
`Set U → Prop` is `Quantifier U` by definition, so quantifiers and determiners deploy as they are.
A failed reduction is `Part.none`, where George has a constant function to the failure value.

`Trivalent.deploy` takes the repairs of its arguments and not the arguments, so that truth functions
and determiners are deployed by one definition. George defines deployment for truth functions of any
number of arguments and says that the definition generalizes to any kind of argument that has
repairs; two arguments are what his connectives and determiners need. Deployment is noncomputable,
so its tables are proved by cases and not by `decide`.

## References

* [george-2014]
* [peters-1979]
* [kleene-1952]
* [van-eijck-1996]
-/

@[expose] public section

namespace Trivalent

open Bilattice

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

-- Proposition 3
/-- Negation is deployed as the Kleene negation. -/
@[simp] theorem supervaluationOn_repairSet_not (a : Trivalent) :
    supervaluationOn a.repairSet Not = aᶜ :=
  (supervaluationOn_not a.repairSet_nonempty (P := id)).trans <| by
    rw [supervaluationOn_repairSet_id]

/-! ### Deployment

The reduction of a function `f` by a set `X` is `iota (f '' X)`, the only value of `f` on `X`. -/

section Deploy

variable {α β : Type*} {g : α → β → Prop} {X X' : Set α} {Y Y' : Set β} {a b : α}

/-- The reduction of a property by a nonempty set, read as a truth value, is the supervaluation of
the property over the set. -/
theorem ofPart_iota_image (P : α → Prop) (hX : X.Nonempty) :
    ofPart (iota (P '' X)) = supervaluationOn X P := by
  classical
  have h (x : Trivalent) : x ≤ₖ ofPart (iota (P '' X)) ↔ x ≤ₖ supervaluationOn X P := by
    rw [← toPart_le_toPart, toPart_ofPart, le_iota_iff (hX.image P), Set.forall_mem_image,
      kLE_supervaluationOn_iff hX]
    refine forall₂_congr fun a _ ↦ ?_
    rw [← toPart_le_toPart, ← ofPart_some, toPart_ofPart]
  exact kLE_antisymm ((h _).1 (kLE_refl _)) ((h _).2 (kLE_refl _))

/-- The **deployment** of a function of two arguments reduces it by the repairs of the first
argument, and supervaluates the property of the second argument that is left over the repairs of the
second. It is undefined if the repairs of the first argument leave different properties
(Definition 15 of [george-2014], for two arguments). -/
noncomputable def deploy (g : α → β → Prop) (X : Set α) (Y : Set β) : Trivalent :=
  bindPart (iota (g '' X)) (supervaluationOn Y)

theorem deploy_eq_supervaluationOn (ha : a ∈ X) (h : ∀ x ∈ X, g x = g a) :
    deploy g X Y = supervaluationOn Y (g a) :=
  bindPart_of_mem ((apply_mem_iota_image ha).2 h) _

theorem deploy_eq_undefined (ha : a ∈ X) (h : ¬ ∀ x ∈ X, g x = g a) :
    deploy g X Y = .undefined :=
  bindPart_of_not_dom (fun hd ↦ h fun x hx ↦ (iota_image_dom.1 hd).2 x hx a ha) _

theorem deploy_eq_undefined_of_ne (ha : a ∈ X) (hb : b ∈ X) (h : g a ≠ g b) :
    deploy g X Y = .undefined :=
  deploy_eq_undefined hb fun h' ↦ h (h' a ha)

@[simp] theorem deploy_singleton_left (g : α → β → Prop) (a : α) (Y : Set β) :
    deploy g {a} Y = supervaluationOn Y (g a) :=
  deploy_eq_supervaluationOn rfl (by simp)

theorem deploy_ne_undefined_iff (ha : a ∈ X) : deploy g X Y ≠ .undefined ↔
    (∀ x ∈ X, g x = g a) ∧ supervaluationOn Y (g a) ≠ .undefined := by
  by_cases h : ∀ x ∈ X, g x = g a
  · rw [deploy_eq_supervaluationOn ha h, and_iff_right h]
  · simp [deploy_eq_undefined ha h, h]

/-- Where the first argument does not matter, taking the arguments one at a time is taking them
together. -/
theorem deploy_eq_supervaluationOn_prod (ha : a ∈ X) (h : ∀ x ∈ X, g x = g a) :
    deploy g X Y = supervaluationOn (X ×ˢ Y) fun p ↦ g p.1 p.2 := by
  calc deploy g X Y
    _ = supervaluationOn (Prod.snd '' X ×ˢ Y) (g a) := by
      rw [Set.snd_image_prod ⟨a, ha⟩, deploy_eq_supervaluationOn ha h]
    _ = supervaluationOn (X ×ˢ Y) (g a ∘ Prod.snd) := supervaluationOn_image ..
    _ = _ := supervaluationOn_congr fun p hp ↦ by simp [h p.1 hp.1]

/-- Taking the arguments one at a time gives at most the information of taking them together. -/
theorem deploy_kLE_supervaluationOn_prod (g : α → β → Prop) (hX : X.Nonempty) (Y : Set β) :
    deploy g X Y ≤ₖ supervaluationOn (X ×ˢ Y) fun p ↦ g p.1 p.2 := by
  obtain ⟨a, ha⟩ := hX
  by_cases h : ∀ x ∈ X, g x = g a
  · rw [deploy_eq_supervaluationOn_prod ha h]
  · rw [deploy_eq_undefined ha h]
    exact undefined_kLE _

/-- With more information about the first argument, either deployment is the same function of the
second argument or it was undefined at every second argument. -/
theorem deploy_eq_undefined_or_eq_of_subset (g : α → β → Prop) (h : X' ⊆ X) (hX : X'.Nonempty) :
    (∀ Y, deploy g X Y = .undefined) ∨ deploy g X' = deploy g X := by
  obtain ⟨a, ha⟩ := hX
  by_cases hd : ∀ x ∈ X, g x = g a
  · exact .inr <| funext fun Y ↦ by
      rw [deploy_eq_supervaluationOn ha fun x hx ↦ hd x (h hx),
        deploy_eq_supervaluationOn (h ha) hd]
  · exact .inl fun Y ↦ deploy_eq_undefined (h ha) hd

theorem deploy_kLE_deploy_right (g : α → β → Prop) (X : Set α) (h : Y' ⊆ Y) (hY : Y'.Nonempty) :
    deploy g X Y ≤ₖ deploy g X Y' := by
  by_cases hd : (iota (g '' X)).Dom
  · obtain ⟨q, hq⟩ := Part.dom_iff_mem.1 hd
    rw [deploy, deploy, bindPart_of_mem hq, bindPart_of_mem hq]
    exact supervaluationOn_kLE_supervaluationOn h hY
  · rw [deploy, bindPart_of_not_dom hd]
    exact undefined_kLE _

end Deploy

/-! ### Deployed connectives -/

section Connectives

variable (x y : Trivalent)

-- Proposition 3
@[simp] theorem deploy_and_repairSet : deploy And x.repairSet y.repairSet = meetMiddle x y := by
  cases x
  · rw [repairSet_false, deploy_singleton_left,
      supervaluationOn_eq_false_iff.2 ⟨y.repairSet_nonempty, by simp⟩]
    cases y <;> rfl
  · rw [deploy_eq_undefined_of_ne (a := True) (b := False) (by simp) (by simp)
      fun h ↦ by simpa using congrFun h True]
    cases y <;> rfl
  · rw [repairSet_true, deploy_singleton_left, show And True = id by simp [funext_iff],
      supervaluationOn_repairSet_id]
    cases y <;> rfl

-- Proposition 3
@[simp] theorem deploy_or_repairSet : deploy Or x.repairSet y.repairSet = joinMiddle x y := by
  cases x
  · rw [repairSet_false, deploy_singleton_left, show Or False = id by simp [funext_iff],
      supervaluationOn_repairSet_id]
    cases y <;> rfl
  · rw [deploy_eq_undefined_of_ne (a := True) (b := False) (by simp) (by simp)
      fun h ↦ by simpa using congrFun h False]
    cases y <;> rfl
  · rw [repairSet_true, deploy_singleton_left, supervaluationOn_eq_true_iff.2 (by simp)]
    cases y <;> rfl

-- Proposition 3
@[simp] theorem deploy_imp_repairSet :
    deploy (· → ·) x.repairSet y.repairSet = joinMiddle xᶜ y := by
  cases x
  · rw [repairSet_false, deploy_singleton_left, supervaluationOn_eq_true_iff.2 (by simp)]
    cases y <;> rfl
  · rw [deploy_eq_undefined_of_ne (a := True) (b := False) (by simp) (by simp)
      fun h ↦ by simpa using congrFun h False]
    cases y <;> rfl
  · rw [repairSet_true, deploy_singleton_left, show (True → ·) = id by simp [funext_iff],
      supervaluationOn_repairSet_id]
    cases y <;> rfl

/-- The Middle Kleene conjunction, disjunction and conditional are the Peters-Kleene deployments of
the classical ones (Proposition 3 of [george-2014]). -/
theorem Connectives.middleKleene_eq_deploy :
    Connectives.middleKleene =
      ⟨fun x y ↦ deploy And x.repairSet y.repairSet, fun x y ↦ deploy Or x.repairSet y.repairSet,
        fun x y ↦ deploy (· → ·) x.repairSet y.repairSet⟩ := by
  simp only [deploy_and_repairSet, deploy_or_repairSet, deploy_imp_repairSet]; rfl

end Connectives

/-! ### The interval of a predicate -/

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

/-! ### Deployed quantifiers -/

variable {Q : Set U → Prop}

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

/-! ### Quantifiers that live on a set -/

section DependsOn

open Quantifier

variable {R : Set U} {A : U → Trivalent}

/-- A deployed quantifier is defined exactly when the quantifier has the same value at every set in
the interval of its argument. -/
theorem deployQuantifier_ne_undefined_iff :
    deployQuantifier Q A ≠ .undefined ↔
      ∀ X ∈ Trivalent.interval A, ∀ Y ∈ Trivalent.interval A, (Q X ↔ Q Y) :=
  supervaluationOn_ne_undefined_iff

/-- Intersecting the sets in the interval of a predicate with `R` gives the interval between the
intersections of its ends. -/
theorem image_inter_interval (R : Set U) (A : U → Trivalent) :
    (R ∩ ·) '' (Trivalent.interval A : Set (Set U)) = Set.Icc (R ∩ posExt A) (R ∩ (negExt A)ᶜ) := by
  refine Set.Subset.antisymm ?_ fun X hX ↦ ⟨X ∪ posExt A, ⟨Set.subset_union_right,
    Set.union_subset (hX.2.trans Set.inter_subset_right) (posExt_subset A)⟩, ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    exact ⟨Set.inter_subset_inter_right _ hY.1, Set.inter_subset_inter_right _ hY.2⟩
  · change R ∩ (X ∪ posExt A) = X
    rw [Set.inter_union_distrib_left, Set.inter_eq_right.2 (hX.2.trans Set.inter_subset_left),
      Set.union_eq_left.2 hX.1]

/-- A quantifier that lives on `R` is deployed on the part of its argument inside `R`. -/
theorem deployQuantifier_eq_supervaluationOn_inter {Q : Quantifier U} (hQ : Set.DependsOn Q R)
    (A : U → Trivalent) : deployQuantifier Q A =
      supervaluationOn (Set.Icc (R ∩ posExt A) (R ∩ (negExt A)ᶜ)) Q := by
  rw [deployQuantifier,
    supervaluationOn_congr fun X _ ↦ (Iff.of_eq (hQ.apply_inter X)).symm,
    ← image_inter_interval, supervaluationOn_image]
  rfl

/-- If a quantifier lives on `R`, then so does its deployment: it reads its argument on `R`
alone. -/
theorem dependsOn_deployQuantifier {Q : Quantifier U} (hQ : Set.DependsOn Q R) :
    DependsOn (deployQuantifier Q) R := fun A A' h ↦ by
  rw [deployQuantifier_eq_supervaluationOn_inter hQ, deployQuantifier_eq_supervaluationOn_inter hQ]
  have h' : Set.EqOn A A' R := fun u hu ↦ h u hu
  exact congrArg₂ (fun B C ↦ supervaluationOn (Set.Icc B C) Q)
    (h'.inter_preimage_eq {Trivalent.true}) (h'.inter_preimage_eq {Trivalent.false}ᶜ)

open Classical in
/-- A quantifier that lives on `R`, deployed on a predicate defined throughout `R`, has its
classical value: the gaps of the argument outside `R` are filtered. -/
theorem deployQuantifier_of_dependsOn {Q : Quantifier U} (hQ : Set.DependsOn Q R)
    (h : ∀ u ∈ R, A u ≠ .undefined) : deployQuantifier Q A = ofProp (Q (posExt A)) := by
  rw [← deployQuantifier_ofProp]
  refine dependsOn_deployQuantifier hQ fun u hu ↦ ?_
  have := h u hu
  cases hA : A u <;> simp_all

end DependsOn

/-! ### Deployed determiners -/

section Determiner

variable {D : Set U → Set U → Prop} {B A : U → Trivalent}

/-- The **deployment** of a determiner at a trivalent restrictor and nuclear scope reduces the
restrictor first and then the nuclear scope. -/
noncomputable def deployDeterminer (D : Set U → Set U → Prop) (B A : U → Trivalent) : Trivalent :=
  deploy D (Trivalent.interval B) (Trivalent.interval A)

/-- A deployed determiner is defined exactly when every repair of the restrictor makes the same
quantifier of the determiner, and that quantifier deployed on the nuclear scope is defined. -/
theorem deployDeterminer_ne_undefined_iff : deployDeterminer D B A ≠ .undefined ↔
    (∀ R ∈ Trivalent.interval B, D R = D (posExt B)) ∧
      deployQuantifier (D (posExt B)) A ≠ .undefined :=
  deploy_ne_undefined_iff (posExt_mem_interval B)

/-- With a classical restrictor, a deployed determiner is the deployed quantifier it makes of the
restrictor. -/
@[simp] theorem deployDeterminer_ofProp_left (D : Set U → Set U → Prop) (R : Set U)
    [DecidablePred (· ∈ R)] (A : U → Trivalent) :
    deployDeterminer D (fun u ↦ ofProp (u ∈ R)) A = deployQuantifier (D R) A := by
  simp [deployDeterminer, deployQuantifier]

open Classical in
/-- A conservative determiner with a classical restrictor, deployed on a scope defined throughout
the restrictor, has its classical value: the restrictor filters the gaps of the scope. -/
theorem deployDeterminer_of_conservative {D : Quantifier.Det U} (hD : D.Conservative) {R : Set U}
    (h : ∀ u ∈ R, A u ≠ .undefined) :
    deployDeterminer D (fun u ↦ ofProp (u ∈ R)) A = ofProp (D R (posExt A)) := by
  rw [deployDeterminer_ofProp_left]
  exact deployQuantifier_of_dependsOn (hD.dependsOn R) h

end Determiner

end Trivalent
