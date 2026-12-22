/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Deployment
public import Linglib.Logic.Trivalent.Powerset
public import Mathlib.Data.Finset.NAry

/-!
# Regular extensions

A three-valued operation is regular when it is monotone for the knowledge order: more information
about its arguments gives more information about its value. Among the regular operations that agree
with a classical one on classical arguments there is a greatest, the supervaluation of the classical
operation over the classical values its arguments leave open. For a binary Boolean operation this is
its strong extension, and for a quantifier it is its deployment. Kleene's strong tables are the
strong extensions of the classical ones, and his weak tables are regular extensions that say less.

An operation of two arguments is incremental when a gap in the first argument is either fatal,
whatever the second argument is, or ignored, whatever the second argument is. Fox states the
condition for the sentences of a propositional language, where an undefined value may be ignored
only if it can be for every continuation of the sentence; here it is stated for any operation of two
arguments. Regularity in the first argument compares the values at each second argument separately,
and incrementality compares the functions of the second argument that the first leaves. The
deployment of a function of two arguments, which takes them one at a time, is its greatest
incremental extension that is regular in the second argument. For the classical connectives these
are the tables of Peters, which Krahmer calls Middle Kleene, and they lie between the weak tables
and the strong ones. For a determiner, whose first argument is its restrictor, it is George's
deployment. Haug's universal is not regular.

## Main definitions

* `Trivalent.strongExtension₂`: the strong extension of a binary Boolean operation.
* `Trivalent.IsRegular`: an operation into the truth values is monotone for the knowledge order.
* `Trivalent.IsIncremental`: an operation treats a gap in its first argument the same way whatever
  its second argument is.
* `Trivalent.IsExtensionOf`: a three-valued quantifier extends a classical one.

## Main results

* `Trivalent.kLE_strongExtension₂`: the strong extension is the greatest regular extension.
* `Trivalent.strongExtension₂_and`, `Trivalent.strongExtension₂_or`,
  `Trivalent.strongExtension₂_imp`, `Trivalent.strongExtension₂_beq`: the Strong Kleene
  connectives are the strong extensions of `&&`, `||`, the material conditional and `==`.
* `Trivalent.IsIncremental.kLE_deploy`: an incremental extension of a function of two arguments
  that is regular in the second says at most what the deployment does.
* `Trivalent.IsIncremental.kLE_meetMiddle`, `Trivalent.IsIncremental.kLE_joinMiddle`,
  `Trivalent.IsIncremental.kLE_joinMiddle_compl`: the Middle Kleene connectives are the greatest
  incremental regular extensions of the classical ones.
* `Trivalent.IsIncremental.kLE_deployDeterminer`: the deployment of a determiner is its greatest
  incremental regular extension.
* `Trivalent.IsRegular.kLE_deployQuantifier`: the deployment of a quantifier is its greatest
  regular extension.
* `Trivalent.not_isRegular_forallHaug`: Haug's universal is not regular.

## References

* [kleene-1952]
* [george-2014]
* [fox-2008]
* [peters-1979]
* [krahmer-1998]
-/

@[expose] public section

namespace Trivalent

open Bilattice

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

/-- Weak Kleene conjunction is a regular extension of `&&`, so it says at most what the strong
conjunction does. -/
theorem meetWeak_kLE_inf (a b : Trivalent) : meetWeak a b ≤ₖ a ⊓ b :=
  strongExtension₂_and a b ▸ kLE_strongExtension₂ (by decide) (by decide) a b

/-- Weak Kleene disjunction is a regular extension of `||`, so it says at most what the strong
disjunction does. -/
theorem joinWeak_kLE_sup (a b : Trivalent) : joinWeak a b ≤ₖ a ⊔ b :=
  strongExtension₂_or a b ▸ kLE_strongExtension₂ (by decide) (by decide) a b

/-- Middle Kleene conjunction is a regular extension of `&&`, so it says at most what the strong
conjunction does. -/
theorem meetMiddle_kLE_inf (a b : Trivalent) : meetMiddle a b ≤ₖ a ⊓ b :=
  strongExtension₂_and a b ▸ kLE_strongExtension₂ (by decide) (by decide) a b

/-- Middle Kleene disjunction is a regular extension of `||`, so it says at most what the strong
disjunction does. -/
theorem joinMiddle_kLE_sup (a b : Trivalent) : joinMiddle a b ≤ₖ a ⊔ b :=
  strongExtension₂_or a b ▸ kLE_strongExtension₂ (by decide) (by decide) a b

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

/-! ### Regular and incremental operations -/

section Incremental

variable {P Q : Type*} [LE (Know P)]

/-- An operation into the truth values is **regular** when more information about its argument gives
more information about its value ([kleene-1952]). -/
def IsRegular (T : P → Trivalent) : Prop :=
  ∀ ⦃A A' : P⦄, A ≤ₖ A' → T A ≤ₖ T A'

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

/-- A regular extension of a property has at most the information of the property's supervaluation.
The map `c` reads a classical argument as a three-valued one, and `X` is a set of classical
arguments that extend `p`. -/
theorem IsRegular.kLE_supervaluationOn {α : Type*} {T : P → Trivalent} (hT : IsRegular T)
    {c : α → P} {G : α → Prop} [DecidablePred G] (hG : ∀ a, T (c a) = ofProp (G a)) {p : P}
    {X : Set α} (hX : X.Nonempty) (hp : ∀ a ∈ X, p ≤ₖ c a) : T p ≤ₖ supervaluationOn X G :=
  (kLE_supervaluationOn_iff hX).2 fun a ha ↦ hG a ▸ hT (hp a ha)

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

/-- Weak Kleene conjunction says at most what the middle conjunction does. -/
theorem meetWeak_kLE_meetMiddle (a b : Trivalent) : meetWeak a b ≤ₖ meetMiddle a b :=
  IsIncremental.kLE_meetMiddle (by unfold IsIncremental; decide) (by unfold IsRegular; decide)
    (by decide) a b

/-- Weak Kleene disjunction says at most what the middle disjunction does. -/
theorem joinWeak_kLE_joinMiddle (a b : Trivalent) : joinWeak a b ≤ₖ joinMiddle a b :=
  IsIncremental.kLE_joinMiddle (by unfold IsIncremental; decide) (by unfold IsRegular; decide)
    (by decide) a b

/-- Strong Kleene conjunction is not incremental: a false second conjunct rescues an undefined
first conjunct, and a true one does not. -/
theorem not_isIncremental_inf : ¬ IsIncremental (· ⊓ · : Trivalent → Trivalent → Trivalent) := by
  unfold IsIncremental
  decide

end TruthFunction

/-! ### Regular extensions of a quantifier -/

section Regular

variable {U : Type*} {Q : Set U → Prop}

open Classical in
/-- A trivalent quantifier is an extension of `Q` when it has the value of `Q` at every classical
predicate. -/
def IsExtensionOf (Q : Set U → Prop) (T : (U → Trivalent) → Trivalent) : Prop :=
  ∀ R : Set U, T (fun u ↦ ofProp (u ∈ R)) = ofProp (Q R)

variable {T : (U → Trivalent) → Trivalent}

/-- The interval of one predicate is contained in that of another exactly when the first is at
least as informative as the second. -/
theorem interval_le_interval {A A' : U → Trivalent} :
    Trivalent.interval A' ≤ Trivalent.interval A ↔ A ≤ₖ A' := by
  simp only [pi_kLE_iff, NonemptyInterval.le_def, fst_interval, snd_interval,
    kLE_iff_eq_true_imp_eq_false_imp]
  exact ⟨fun h u ↦ ⟨fun ht ↦ h.1 ht, fun hf ↦ by_contra fun hn ↦ h.2 hn hf⟩,
    fun h ↦ ⟨fun u hu ↦ (h u).1 hu, fun u hu hn ↦ hu ((h u).2 hn)⟩⟩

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
  · exact .inr (congrArg _ (funext fun u ↦ (kLE_iff.1 (h u)).resolve_left (hd u)))
  · exact .inl (by simpa using hd)

/-- The Weak Kleene universal quantifier agrees with the classical universal on two-valued
predicates. -/
theorem isExtensionOf_forallWeak : IsExtensionOf (· = Set.univ) (forallWeak (ι := U)) := fun R ↦ by
  refine eq_of_eq_true_iff_of_eq_false_iff ?_ ?_ <;> simp [Set.eq_univ_iff_forall]

/-- Haug's universal is not regular: over an undefined instance and a true one it is true, and
making the undefined instance false makes it false. -/
theorem not_isRegular_forallHaug [Nontrivial U] : ¬ IsRegular (forallHaug (W := U)) := by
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

/-! ### Incremental extensions of a determiner -/

section Determiner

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

end Determiner

end Trivalent
