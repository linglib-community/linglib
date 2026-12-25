/-
Copyright (c) 2026 Patrick Elliott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Elliott, Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Part
public import Linglib.Logic.Trivalent.Regular
public import Linglib.Semantics.Quantifier.Defs
public import Linglib.Semantics.Reference.Iota

/-!
# Peters-Kleene deployment

The reduction of a function `f` by a set `X` of arguments, which George writes `f///X`, is the only
value `f` takes on `X`, the definite description `iota (f '' X)`, and it is missing when `f` takes
two. George's Peters-Kleene deployment applies a classical function to three-valued arguments by
reducing it by the repairs of its arguments one at a time, from left to right.

Reducing a property gives its supervaluation, so on one argument deployment is supervaluation over
the repairs. A function of two arguments is first reduced by the repairs of the first. This compares
functions of the second argument, so it fails if the first matters for any second argument at all,
whatever the second argument in fact is. Deployment therefore has at most the information of the
supervaluation over pairs of repairs, which takes the arguments together, and has its value where
the first argument does not matter.

An operation of two arguments is incremental when a gap in the first argument is either fatal,
whatever the second argument is, or ignored, whatever the second argument is. Fox states the
condition for the sentences of a propositional language, where an undefined value may be ignored
only if it can be for every continuation of the sentence; here it is stated for any operation of two
arguments. Regularity in the first argument compares the values at each second argument separately,
and incrementality compares the functions of the second argument that the first leaves. Deployment
is the greatest incremental extension that is regular in the second argument. For the classical
connectives it gives the tables of Peters, which Krahmer calls Middle Kleene. For a determiner the
first argument is the restrictor. If the quantifier the determiner makes of a restrictor lives on
it, then the deployed quantifier reads its scope there alone, so the restrictor filters the gaps of
the scope.

## Main definitions

* `Trivalent.deploy`: the deployment of a function of two arguments at the repairs of each.
* `Trivalent.deployDeterminer`: the deployment of a determiner at trivalent predicates.
* `Trivalent.IsIncremental`: an operation treats a gap in its first argument the same way whatever
  its second argument is.

## Main results

* `Trivalent.ofPart_iota_image`: the reduction of a property is its supervaluation.
* `Trivalent.deploy_kLE_supervaluationOn_prod`, `Trivalent.deploy_eq_supervaluationOn_prod`:
  taking the arguments one at a time gives at most the information of taking them together, and
  the same where the first does not matter.
* `Trivalent.Connectives.middleKleene_eq_deploy`: the Middle Kleene connectives are the deployed
  classical ones.
* `Trivalent.dependsOn_deployQuantifier`: a quantifier that lives on a set is deployed on what its
  argument does there.
* `Trivalent.IsIncremental.kLE_deploy`: an incremental extension of a function of two arguments
  that is regular in the second says at most what the deployment does.
* `Trivalent.IsIncremental.kLE_meetMiddle`, `Trivalent.IsIncremental.kLE_joinMiddle`,
  `Trivalent.IsIncremental.kLE_joinMiddle_compl`: the Middle Kleene connectives are the greatest
  incremental regular extensions of the classical ones.
* `Trivalent.IsIncremental.kLE_deployDeterminer`: the deployment of a determiner is its greatest
  incremental regular extension.

## Implementation notes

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
* [fox-2008]
* [krahmer-1998]
-/

@[expose] public section

namespace Trivalent

open Bilattice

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
/-- Negation is deployed as the Kleene negation. -/
@[simp] theorem supervaluationOn_repairSet_not (a : Trivalent) :
    supervaluationOn a.repairSet Not = aᶜ :=
  (supervaluationOn_not a.repairSet_nonempty (P := id)).trans <| by
    rw [supervaluationOn_repairSet_id]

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

/-! ### Quantifiers that live on a set -/

section DependsOn

open Quantifier

variable {U : Type*} {R : Set U} {A : U → Trivalent}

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

variable {U : Type*} {D : Set U → Set U → Prop} {B A : U → Trivalent}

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

/-! ### Incremental operations -/

section Incremental

variable {P Q : Type*} [LE (Know P)]

/-- An operation of two arguments is **incremental** when, for each first argument, either the
operation is undefined whatever its second argument is, or more information about the first
argument changes nothing, whatever the second argument is. For the binary connectives this is the
condition of [fox-2008] that an undefined value may be ignored only if it can be for every
continuation. -/
def IsIncremental (T : P → Q → Trivalent) : Prop :=
  ∀ ⦃p p' : P⦄, p ≤ₖ p' → (∀ q, T p q = .undefined) ∨ T p' = T p

/-- An incremental operation is regular in its first argument. -/
theorem IsIncremental.isRegular_left {T : P → Q → Trivalent} (h : IsIncremental T) (q : Q) :
    IsRegular (T · q) := fun _ _ hp ↦
  kLE_iff.2 <| (h hp).imp (fun hu ↦ hu q) fun he ↦ (congrFun he q).symm

/-- Strong Kleene conjunction is not incremental: a false second conjunct rescues an undefined
first conjunct, and a true one does not. -/
theorem not_isIncremental_inf : ¬ IsIncremental (· ⊓ · : Trivalent → Trivalent → Trivalent) := by
  unfold IsIncremental
  decide

end Incremental

/-! ### Deployment as a greatest extension

Among the extensions of a function of two arguments that are incremental and are regular in the
second argument, deployment is the greatest. For the classical connectives the greatest such
extensions are therefore the Middle Kleene ones.
-/

section Incremental

variable {P Q : Type*} [LE (Know P)]

/-- An incremental extension of `g` that is regular in its second argument has at most the
information of the deployment of `g`. The maps `c` and `d` read a classical argument as a
three-valued one, and `X` and `Y` are sets of classical arguments that extend `p` and `q`. -/
theorem IsIncremental.kLE_deploy [LE (Know Q)] {α β : Type*} {g : α → β → Prop}
    [∀ a b, Decidable (g a b)] {T : P → Q → Trivalent} {c : α → P} {d : β → Q}
    (hi : IsIncremental T) {p : P} (hT : IsRegular (T p))
    (hg : ∀ a b, T (c a) (d b) = ofProp (g a b)) {q : Q} {X : Set α} {Y : Set β}
    (hX : X.Nonempty) (hp : ∀ a ∈ X, p ≤ₖ c a) (hY : Y.Nonempty) (hq : ∀ b ∈ Y, q ≤ₖ d b) :
    T p q ≤ₖ deploy g X Y := by
  by_cases hu : ∀ q, T p q = .undefined
  · rw [hu]
    exact undefined_kLE _
  have h {a : α} (ha : a ∈ X) : T (c a) = T p := (hi (hp a ha)).resolve_left hu
  obtain ⟨a, ha⟩ := hX
  rw [deploy_eq_supervaluationOn ha fun x hx ↦ funext fun b ↦ propext <| by
    rw [← ofProp_eq_true_iff (P := g x b), ← ofProp_eq_true_iff (P := g a b), ← hg, ← hg, h hx,
      h ha]]
  exact hT.kLE_supervaluationOn (fun b ↦ by rw [← h ha, hg]) hY hq

/-- A deployment is incremental if more information about the first argument leaves fewer
repairs. -/
theorem isIncremental_deploy {α β : Type*} (g : α → β → Prop) {r : P → Set α} (s : Q → Set β)
    (hr : ∀ ⦃p p' : P⦄, p ≤ₖ p' → r p' ⊆ r p) (hn : ∀ p, (r p).Nonempty) :
    IsIncremental fun p q ↦ deploy g (r p) (s q) := fun _ p' h ↦
  (deploy_eq_undefined_or_eq_of_subset g (hr h) (hn p')).imp
    (fun hu _ ↦ hu _) fun he ↦ funext fun _ ↦ congrFun he _

/-- A deployment is regular in its second argument if more information about that argument leaves
fewer repairs. -/
theorem isRegular_deploy {α β : Type*} (g : α → β → Prop) (X : Set α) {s : P → Set β}
    (hs : ∀ ⦃p p' : P⦄, p ≤ₖ p' → s p' ⊆ s p) (hn : ∀ p, (s p).Nonempty) :
    IsRegular fun p ↦ deploy g X (s p) := fun _ p' h ↦ deploy_kLE_deploy_right g X (hs h) (hn p')

end Incremental

/-! ### Incremental extensions of truth functions -/

section TruthFunction

variable {g : Prop → Prop → Prop} {T : Trivalent → Trivalent → Trivalent} {a b : Trivalent}

/-- The deployment of a binary truth function agrees with it on classical values. -/
theorem deploy_repairSet_ofProp (g : Prop → Prop → Prop) (P Q : Prop) [Decidable P] [Decidable Q]
    [Decidable (g P Q)] : deploy g (ofProp P).repairSet (ofProp Q).repairSet = ofProp (g P Q) := by
  simp

theorem isIncremental_deploy_repairSet (g : Prop → Prop → Prop) :
    IsIncremental fun a b : Trivalent ↦ deploy g a.repairSet b.repairSet :=
  isIncremental_deploy g repairSet (fun _ _ ↦ repairSet_subset_repairSet.2) repairSet_nonempty

theorem isRegular_deploy_repairSet (g : Prop → Prop → Prop) (a : Trivalent) :
    IsRegular fun b : Trivalent ↦ deploy g a.repairSet b.repairSet :=
  isRegular_deploy g _ (fun _ _ ↦ repairSet_subset_repairSet.2) repairSet_nonempty

/-- The deployment of a binary truth function is its greatest incremental regular extension: an
incremental regular operation that agrees with the truth function on classical values has the
deployed value wherever it is defined. -/
theorem IsIncremental.kLE_deploy_repairSet (hi : IsIncremental T) (hT : ∀ a, IsRegular (T a))
    [∀ x y : Bool, Decidable (g x y)]
    (hg : ∀ x y : Bool, T (ofProp x) (ofProp y) = ofProp (g x y)) (a b : Trivalent) :
    T a b ≤ₖ deploy g a.repairSet b.repairSet := by
  classical
  refine hi.kLE_deploy (hT a) (c := fun P ↦ ofProp P) (d := fun Q ↦ ofProp Q) (fun P Q ↦ ?_)
    a.repairSet_nonempty (fun _ ↦ mem_repairSet_iff_kLE.1) b.repairSet_nonempty
    fun _ ↦ mem_repairSet_iff_kLE.1
  by_cases hP : P <;> by_cases hQ : Q
  · simpa [hP, hQ] using hg Bool.true Bool.true
  · simpa [hP, hQ] using hg Bool.true Bool.false
  · simpa [hP, hQ] using hg Bool.false Bool.true
  · simpa [hP, hQ] using hg Bool.false Bool.false

/-- Middle Kleene conjunction is the greatest incremental regular extension of conjunction. -/
theorem IsIncremental.kLE_meetMiddle (hi : IsIncremental T) (hT : ∀ a, IsRegular (T a))
    (hg : ∀ x y : Bool, T (ofProp x) (ofProp y) = ofProp (x ∧ y)) (a b : Trivalent) :
    T a b ≤ₖ meetMiddle a b :=
  deploy_and_repairSet a b ▸ hi.kLE_deploy_repairSet hT hg a b

/-- Middle Kleene disjunction is the greatest incremental regular extension of disjunction. -/
theorem IsIncremental.kLE_joinMiddle (hi : IsIncremental T) (hT : ∀ a, IsRegular (T a))
    (hg : ∀ x y : Bool, T (ofProp x) (ofProp y) = ofProp (x ∨ y)) (a b : Trivalent) :
    T a b ≤ₖ joinMiddle a b :=
  deploy_or_repairSet a b ▸ hi.kLE_deploy_repairSet hT hg a b

/-- The Middle Kleene conditional is the greatest incremental regular extension of the material
conditional. -/
theorem IsIncremental.kLE_joinMiddle_compl (hi : IsIncremental T) (hT : ∀ a, IsRegular (T a))
    (hg : ∀ x y : Bool, T (ofProp x) (ofProp y) = ofProp (x → y)) (a b : Trivalent) :
    T a b ≤ₖ joinMiddle aᶜ b :=
  deploy_imp_repairSet a b ▸ hi.kLE_deploy_repairSet hT hg a b

end TruthFunction

/-! ### Incremental extensions of a determiner -/

section DeterminerExtension

variable {U : Type*} {D : Set U → Set U → Prop}

/-- The deployment of a determiner is incremental in its restrictor. -/
theorem isIncremental_deployDeterminer (D : Set U → Set U → Prop) :
    IsIncremental (deployDeterminer D) :=
  isIncremental_deploy D (fun A : U → Trivalent ↦ (Trivalent.interval A : Set (Set U)))
    (fun _ _ h ↦ NonemptyInterval.coe_subset_coe.2 (interval_le_interval.2 h))
    fun B ↦ (Trivalent.interval B).coe_nonempty

/-- The deployment of a determiner is regular in its nuclear scope. -/
theorem isRegular_deployDeterminer (D : Set U → Set U → Prop) (B : U → Trivalent) :
    IsRegular (deployDeterminer D B) :=
  isRegular_deploy D _ (fun _ _ h ↦ NonemptyInterval.coe_subset_coe.2 (interval_le_interval.2 h))
    fun A ↦ (Trivalent.interval A).coe_nonempty

open Classical in
/-- The deployment of a determiner extends it. -/
theorem isExtensionOf_deployDeterminer (D : Set U → Set U → Prop) (R : Set U) :
    IsExtensionOf (D R) (deployDeterminer D fun u ↦ ofProp (u ∈ R)) := fun X ↦ by
  rw [deployDeterminer_ofProp_left, deployQuantifier_ofProp]

open Classical in
/-- The deployment of a determiner is its greatest incremental regular extension: an operation on
trivalent restrictors and scopes that is incremental, regular in its scope, and agrees with the
determiner on two-valued predicates has the deployed value wherever it is defined. -/
theorem IsIncremental.kLE_deployDeterminer {T : (U → Trivalent) → (U → Trivalent) → Trivalent}
    (hi : IsIncremental T) (hT : ∀ B, IsRegular (T B))
    (hD : ∀ R, IsExtensionOf (D R) (T fun u ↦ ofProp (u ∈ R))) (B A : U → Trivalent) :
    T B A ≤ₖ deployDeterminer D B A :=
  hi.kLE_deploy (hT B) (fun R S ↦ hD R S) (Trivalent.interval B).coe_nonempty
    (fun _ ↦ mem_interval_iff_kLE.1) (Trivalent.interval A).coe_nonempty
    fun _ ↦ mem_interval_iff_kLE.1

end DeterminerExtension

end Trivalent
