/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.PartialMoore
public import Mathlib.Order.Bounds.Basic

/-!
# Feature structures

A *feature structure* describes a linguistic object by its features: the pronoun *she* has the
feature `PERSON` with the value *third* and `NUMBER` with the value *singular*. A value may have
features of its own, and two paths of features may lead to the same value, so a feature
structure is a rooted graph whose nodes carry types. We define it as a partial Moore machine,
with the features as letters and the types as outputs, and a root from which every state is
reached.

A feature structure `A` *subsumes* `B` when `B` contains all the information in `A`: a map of
nodes sends the root to the root, each node to a node of an equal or more specific type, and the
value of a feature to the value of the same feature. The *abstract feature structure* `A.abs`
keeps only the type at the end of each path and which paths lead to the same node. The main
result, `FeatureStructure.subsumes_iff_abs_le`, says that `A` subsumes `B` exactly when
`A.abs ≤ B.abs`.

A node *contains* the nodes that its features lead to, directly or through other nodes. Containment
is a preorder on the nodes (`PartialMoore.Node`) with the root at the bottom, as dominance is on a
tree, so the command relations of trees are defined on feature structures too.

Grammars describe feature structures by *path equations*. An atomic description says that a path
leads to a node of at least a given type, or that two paths lead to the same node, as the subject
of *try* and the subject of its complement do. It is evaluated at a node of a partial Moore
machine, so that a grammar whose models are single rooted structures and one whose models are
systems of entities state the same descriptions. By `FeatureStructure.subsumes_iff_forall_holds`,
`A` subsumes `B` exactly when every atomic description true of `A` is true of `B`.

A satisfiable set `D` of atomic descriptions has a *most general satisfier*, the feature structure
that contains the information in `D` and no more. By `FeatureStructure.forall_holds_iff_subsumes`,
a feature structure satisfies `D` exactly when `mostGeneralSatisfier D` subsumes it, and by
`FeatureStructure.exists_forall_holds_iff`, `D` is satisfiable exactly when the types it gives to
each node have an upper bound. Singular and plural have none, so a node described as both is a
clash.

## Implementation notes

In the order of types the more specific type is the greater, as in the orders of feature bundles
and flat slots. Subsumption is weaker than a map that keeps every type and every missing
feature: such a map preserves the truth of descriptions, including negative ones, and
subsumption does not.

The most general satisfier takes the operation that joins types as an argument, so that it applies
to types in which only bounded sets have a least upper bound, as clashing types require. Mathlib's
generated equivalences and congruences relate every element to itself, while descriptions force
only some paths to have a value, so `PathAtom.Forced` is defined here. Descriptions of several
objects at once are descriptions of one structure whose root has a feature for each object.

## References

* [kasper-rounds-1990]
* [carpenter-1992]
-/

@[expose] public section

/-- A feature structure: nodes with a root, a type at each node and a partial function on nodes
for each feature, every node being reached from the root ([carpenter-1992], Definition 3.1). -/
structure FeatureStructure (Q F T : Type*) extends PartialMoore Q F T where
  /-- The root node. -/
  root : Q
  /-- Every node is reached from the root. -/
  rooted : ∀ q, toPartialMoore.Reaches root q

namespace PartialMoore

variable {σ α β : Type*} (M : PartialMoore σ α β) (s : σ)

/-- The machine on the states reached from `s`. -/
def reachable : PartialMoore {q // M.Reaches s q} α β where
  step q a :=
    match h : M.step q a with
    | some q' => some ⟨q', q.2.step h⟩
    | none => none
  out q := M.out q

theorem map_val_step_reachable (q : {q // M.Reaches s q}) (a : α) :
    ((M.reachable s).step q a).map Subtype.val = M.step q a := by
  unfold reachable
  dsimp only
  split <;> simp [*]

theorem map_val_evalFrom_reachable (q : {q // M.Reaches s q}) (x : List α) :
    ((M.reachable s).evalFrom q x).map Subtype.val = M.evalFrom q x := by
  induction x generalizing q with
  | nil => rfl
  | cons a x ih =>
    rw [evalFrom_cons, evalFrom_cons, ← map_val_step_reachable, Option.map_bind, Option.bind_map]
    exact congrArg _ (funext fun q' ↦ ih q')

/-- The feature structure of a state: the states reached from it, rooted at it. -/
def featureStructure : FeatureStructure {q // M.Reaches s q} α β where
  toPartialMoore := M.reachable s
  root := ⟨s, .refl⟩
  rooted q := by
    obtain ⟨x, hx⟩ := reaches_iff_exists_evalFrom.1 q.2
    obtain ⟨q', hq', e⟩ := Option.map_eq_some_iff.1
      ((M.map_val_evalFrom_reachable s ⟨s, .refl⟩ x).trans hx)
    exact reaches_iff_exists_evalFrom.2 ⟨x, hq'.trans (congrArg some (Subtype.ext e))⟩

/-! ### Containment -/

/-- The nodes of a machine under containment, in which `q ≤ q'` when a path leads from `q` to `q'`.
It is a preorder, since nodes on a cycle contain each other. -/
def Node (_ : PartialMoore σ α β) := σ

namespace Node

variable {M}

instance : Preorder M.Node where
  le := M.Reaches
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem le_iff {q q' : M.Node} : q ≤ q' ↔ M.Reaches q q' := .rfl

instance [Fintype σ] : Fintype M.Node := inferInstanceAs (Fintype σ)

instance [DecidableEq σ] : DecidableEq M.Node := inferInstanceAs (DecidableEq σ)

instance [Fintype σ] [DecidableEq σ] [DecidableRel M.Succ] : DecidableLE M.Node := fun q q' ↦
  inferInstanceAs (Decidable (Relation.ReflTransGen M.Succ q q'))

instance [Fintype σ] [DecidableEq σ] [DecidableRel M.Succ] : DecidableLT M.Node :=
  decidableLTOfDecidableLE

end Node

end PartialMoore

namespace FeatureStructure

universe u

variable {Q Q' Q'' T : Type*} {F : Type u}

section Preorder

variable [Preorder T] (A : FeatureStructure Q F T) (B : FeatureStructure Q' F T)
  (C : FeatureStructure Q'' F T)

/-- `A` subsumes `B` when a map of nodes sends root to root, sends each node to one of an at
least as specific type, and preserves each feature where it is defined
([carpenter-1992], Definition 3.4). -/
def Subsumes : Prop := A.toPartialMoore.SimulatedBy B.toPartialMoore A.root B.root

variable {A B C}

theorem subsumes_iff_exists : A.Subsumes B ↔ ∃ h : Q → Q', h A.root = B.root ∧
    (∀ q, A.out q ≤ B.out (h q)) ∧ ∀ f q q', A.step q f = some q' → B.step (h q) f = some (h q') :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr
    (forall_congr' fun q ↦ imp_iff_right (A.rooted q))
    (forall₃_congr fun _ q _ ↦ imp_iff_right (A.rooted q))

theorem Subsumes.refl (A : FeatureStructure Q F T) : A.Subsumes A :=
  PartialMoore.SimulatedBy.refl _ _

theorem Subsumes.trans (h₁ : A.Subsumes B) (h₂ : B.Subsumes C) : A.Subsumes C :=
  PartialMoore.SimulatedBy.trans h₁ h₂

end Preorder

/-! ### Descriptions -/

/-- An atomic description of a feature structure says that a path has a value of a type, or that
two paths have the same value. -/
inductive PathAtom (F T : Type*) where
  /-- The path has a value whose type is at least as specific as `a`. -/
  | type (p : List F) (a : T)
  /-- The two paths have the same value. -/
  | eq (p p' : List F)

namespace PathAtom

instance [DecidableEq F] [DecidableEq T] : DecidableEq (PathAtom F T)
  | type p a, type q b => decidable_of_iff (p = q ∧ a = b) (by simp)
  | eq p q, eq p' q' => decidable_of_iff (p = p' ∧ q = q') (by simp)
  | type .., eq .. => isFalse nofun
  | eq .., type .. => isFalse nofun

/-- An atomic description holds at the node `q` when its path leads from `q` to a node of at least
its type, or its two paths lead from `q` to one node. -/
def Holds [LE T] (M : PartialMoore Q F T) (q : Q) : PathAtom F T → Prop
  | type p a => ∃ r ∈ M.evalFrom q p, a ≤ M.out r
  | eq p p' => M.Nerode q p p'

section Holds

variable [LE T] {M : PartialMoore Q F T} {q : Q} {p p' : List F} {a : T}

@[simp] theorem holds_type : (type p a).Holds M q ↔ ∃ r ∈ M.evalFrom q p, a ≤ M.out r := .rfl

@[simp] theorem holds_eq : (eq p p' : PathAtom F T).Holds M q ↔ M.Nerode q p p' := .rfl

instance [DecidableLE T] [DecidableEq Q] : (d : PathAtom F T) → Decidable (d.Holds M q)
  | type _ a => Option.decidableExistsMem (p := fun r ↦ a ≤ M.out r) _
  | eq p p' => inferInstanceAs (Decidable (M.Nerode q p p'))

/-- Paths with the same value have the same descriptions of every continuation. -/
theorem Holds.type_append_iff (h : (eq p p' : PathAtom F T).Holds M q) (r : List F) :
    (type (p ++ r) a).Holds M q ↔ (type (p' ++ r) a).Holds M q := by
  rw [holds_type, holds_type, PartialMoore.Nerode.evalFrom_append h]

end Holds

variable [Preorder T] {M : PartialMoore Q F T} {N : PartialMoore Q' F T} {q : Q} {q' : Q'}

/-- One machine simulates another exactly when every atomic description that holds of the second
holds of the first. -/
theorem _root_.PartialMoore.simulatedBy_iff_forall_holds :
    M.SimulatedBy N q q' ↔ ∀ d : PathAtom F T, d.Holds M q → d.Holds N q' := by
  rw [PartialMoore.simulatedBy_iff]
  constructor
  · rintro ⟨ht, he⟩ (⟨p, a⟩ | ⟨p, p'⟩)
    · rintro ⟨r, hr, ha⟩
      obtain ⟨_, hc, hle⟩ := ht _ _ (congrArg (Option.map M.out) (Option.mem_def.1 hr))
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hc
      exact ⟨r', hr', ha.trans hle⟩
    · exact he p p'
  · refine fun h ↦ ⟨fun _ _ ha ↦ ?_, fun p p' ↦ h (.eq p p')⟩
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨r', hr', hle⟩ := h (.type _ (M.out r)) ⟨r, hr, le_rfl⟩
    exact ⟨N.out r', congrArg (Option.map N.out) (Option.mem_def.1 hr'), hle⟩

/-- An atomic description that holds at a node holds wherever the node is simulated. -/
theorem Holds.of_simulatedBy {d : PathAtom F T} (h : M.SimulatedBy N q q') (hd : d.Holds M q) :
    d.Holds N q' :=
  PartialMoore.simulatedBy_iff_forall_holds.1 h d hd

end PathAtom

/-- A feature structure subsumes another exactly when every atomic description true of it is true
of the other. -/
theorem subsumes_iff_forall_holds [Preorder T] {A : FeatureStructure Q F T}
    {B : FeatureStructure Q' F T} : A.Subsumes B ↔
      ∀ d : PathAtom F T, d.Holds A.toPartialMoore A.root → d.Holds B.toPartialMoore B.root :=
  PartialMoore.simulatedBy_iff_forall_holds

/-! ### The most general satisfier

Descriptions force some paths to have a value and some pairs of paths to share one. The paths with
a value, identified when they are forced to share it, are the nodes of a feature structure that
satisfies the descriptions and subsumes every other that does. It exists unless the descriptions
give a node two types that clash. -/

namespace PathAtom

section Forced

variable (D : Set (PathAtom F T))

/-- The pairs of paths that lead to one node in every feature structure of which the descriptions
in `D` are true. A pair `(p, p)` says that `p` has a value. -/
inductive Forced : List F → List F → Prop
  | eq {p p' : List F} : eq p p' ∈ D → Forced p p'
  | type {p : List F} {a : T} : type p a ∈ D → Forced p p
  | nil : Forced [] []
  | symm {p p' : List F} : Forced p p' → Forced p' p
  | trans {p p' p'' : List F} : Forced p p' → Forced p' p'' → Forced p p''
  | of_append {p : List F} {f : F} : Forced (p ++ [f]) (p ++ [f]) → Forced p p
  | append {p p' : List F} {f : F} :
      Forced p p' → Forced (p ++ [f]) (p ++ [f]) → Forced (p ++ [f]) (p' ++ [f])

/-- The types that the descriptions in `D` give to the value of the path `p`. -/
def forcedTypes (p : List F) : Set T := {a | ∃ p', Forced D p p' ∧ type p' a ∈ D}

/-- The paths with a value, identified when `D` forces them to share it. -/
def forcedSetoid : Setoid {p // Forced D p p} where
  r p p' := Forced D p p'
  iseqv := ⟨fun p ↦ p.2, .symm, .trans⟩

variable {D} {p p' : List F}

theorem Forced.forcedTypes_eq (h : Forced D p p') : forcedTypes D p = forcedTypes D p' :=
  Set.ext fun _ ↦ ⟨fun ⟨r, hr, ha⟩ ↦ ⟨r, h.symm.trans hr, ha⟩,
    fun ⟨r, hr, ha⟩ ↦ ⟨r, h.trans hr, ha⟩⟩

variable [Preorder T] {M : PartialMoore Q F T} {q r : Q}

theorem Forced.nerode (hD : ∀ d ∈ D, d.Holds M q) (h : Forced D p p') : M.Nerode q p p' := by
  induction h with
  | eq h => exact hD _ h
  | type h => obtain ⟨r, hr, -⟩ := hD _ h; exact ⟨r, hr, hr⟩
  | nil => exact ⟨q, rfl, rfl⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | of_append _ ih =>
    obtain ⟨r, hr, -⟩ := ih
    rw [PartialMoore.evalFrom_append] at hr
    obtain ⟨s, hs, -⟩ := Option.bind_eq_some_iff.1 hr
    exact ⟨s, hs, hs⟩
  | append _ _ ih ih' =>
    obtain ⟨r, hr, -⟩ := ih'
    exact ⟨r, hr, (ih.evalFrom_append _).symm.trans hr⟩

theorem out_mem_upperBounds_forcedTypes (hD : ∀ d ∈ D, d.Holds M q)
    (hr : M.evalFrom q p = some r) : M.out r ∈ upperBounds (forcedTypes D p) := by
  rintro a ⟨p', hp, ha⟩
  obtain ⟨s, hs, hle⟩ := hD _ ha
  rwa [Option.some.inj (hr.symm.trans ((hp.nerode hD).evalFrom_eq.trans hs))]

end Forced

end PathAtom

open PathAtom

section MostGeneralSatisfier

variable (D : Set (PathAtom F T)) (sup : Set T → T)

open Classical in
/-- The feature structure whose nodes are the paths that `D` forces to have a value, identified
when `D` forces them to share it. The type of a node is `sup` of the types that `D` gives it. -/
noncomputable def mostGeneralSatisfier : FeatureStructure (Quotient (forcedSetoid D)) F T where
  step q f := Quotient.lift (s := forcedSetoid D)
    (fun p ↦ if h : Forced D (p.1 ++ [f]) (p.1 ++ [f]) then some (.mk _ ⟨_, h⟩) else none)
    (fun p p' (h : Forced D p.1 p'.1) ↦ by
      by_cases hp : Forced D (p.1 ++ [f]) (p.1 ++ [f])
      · have hpp' := h.append hp
        simp only [hp, hpp'.symm.trans hpp', ↓reduceDIte, Option.some.injEq]
        exact Quotient.sound hpp'
      · have hp' : ¬ Forced D (p'.1 ++ [f]) (p'.1 ++ [f]) := fun hp' ↦
          hp ((h.symm.append hp').symm.trans (h.symm.append hp'))
        simp only [hp, hp', ↓reduceDIte]) q
  out := Quotient.lift (s := forcedSetoid D) (fun p ↦ sup (forcedTypes D p.1))
    fun _ _ (h : Forced D _ _) ↦ congrArg sup h.forcedTypes_eq
  root := .mk _ ⟨[], .nil⟩
  rooted q := by
    obtain ⟨⟨p, hp⟩, rfl⟩ := Quotient.exists_rep q
    induction p using List.reverseRecOn with
    | nil => exact .refl
    | append_singleton p f ih => exact (ih hp.of_append).step (a := f) (dite_eq_left hp)

variable {D sup} {p p' : List F}

theorem evalFrom_mostGeneralSatisfier (hp : Forced D p p) :
    (mostGeneralSatisfier D sup).evalFrom (mostGeneralSatisfier D sup).root p =
      some (.mk _ ⟨p, hp⟩) := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p f ih =>
    rw [PartialMoore.evalFrom_append_singleton, ih hp.of_append]
    exact dite_eq_left hp

theorem forced_of_evalFrom_mostGeneralSatisfier {q : Quotient (forcedSetoid D)}
    (h : (mostGeneralSatisfier D sup).evalFrom (mostGeneralSatisfier D sup).root p = some q) :
    Forced D p p := by
  induction p using List.reverseRecOn generalizing q with
  | nil => exact .nil
  | append_singleton p f ih =>
    rw [PartialMoore.evalFrom_append_singleton] at h
    obtain ⟨r, hr, hf⟩ := Option.bind_eq_some_iff.1 h
    rw [← Option.some.inj ((evalFrom_mostGeneralSatisfier (ih hr)).symm.trans hr)] at hf
    by_contra hp
    exact absurd ((dite_eq_right hp).symm.trans hf) nofun

/-- Two paths lead to one node of the most general satisfier exactly when the descriptions force
them to. -/
theorem nerode_mostGeneralSatisfier_iff :
    (mostGeneralSatisfier D sup).Nerode (mostGeneralSatisfier D sup).root p p' ↔
      Forced D p p' := by
  constructor
  · rintro ⟨q, hp, hp'⟩
    have h := forced_of_evalFrom_mostGeneralSatisfier hp
    have h' := forced_of_evalFrom_mostGeneralSatisfier hp'
    rw [evalFrom_mostGeneralSatisfier h] at hp
    rw [evalFrom_mostGeneralSatisfier h'] at hp'
    exact Quotient.exact (Option.some.inj (hp.trans hp'.symm))
  · intro h
    refine ⟨_, evalFrom_mostGeneralSatisfier (h.trans h.symm), ?_⟩
    rw [evalFrom_mostGeneralSatisfier (h.symm.trans h)]
    exact congrArg some (Quotient.sound h.symm)

variable [Preorder T]

theorem holds_mostGeneralSatisfier
    (hsup : ∀ p, Forced D p p → sup (forcedTypes D p) ∈ upperBounds (forcedTypes D p)) :
    ∀ d ∈ D, d.Holds (mostGeneralSatisfier D sup).toPartialMoore (mostGeneralSatisfier D sup).root
  | .type p _, h => ⟨_, evalFrom_mostGeneralSatisfier (.type h), hsup p (.type h) ⟨p, .type h, h⟩⟩
  | .eq _ _, h => nerode_mostGeneralSatisfier_iff.2 (.eq h)

/-- A feature structure satisfies a set of descriptions exactly when their most general satisfier
subsumes it ([carpenter-1992], Theorem 4.5). -/
theorem forall_holds_iff_subsumes {A : FeatureStructure Q F T}
    (hsup : ∀ p, Forced D p p → IsLUB (forcedTypes D p) (sup (forcedTypes D p))) :
    (∀ d ∈ D, d.Holds A.toPartialMoore A.root) ↔ (mostGeneralSatisfier D sup).Subsumes A := by
  refine ⟨fun hA ↦ PartialMoore.simulatedBy_iff.2 ⟨fun p b hb ↦ ?_, fun p p' h ↦
    (nerode_mostGeneralSatisfier_iff.1 h).nerode hA⟩, fun h d hd ↦
      (holds_mostGeneralSatisfier (fun p hp ↦ (hsup p hp).1) d hd).of_simulatedBy h⟩
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
  have hp := forced_of_evalFrom_mostGeneralSatisfier hq
  rw [evalFrom_mostGeneralSatisfier hp] at hq
  obtain rfl := Option.some.inj hq
  obtain ⟨r, hr, -⟩ := hp.nerode hA
  exact ⟨A.out r, congrArg (Option.map A.out) hr,
    (hsup p hp).2 (out_mem_upperBounds_forcedTypes hA hr)⟩

/-- A set of descriptions is satisfiable exactly when the types it gives to each node have an
upper bound. Two types without one, such as singular and plural, clash. -/
theorem exists_forall_holds_iff :
    (∃ (Q : Type u) (A : FeatureStructure Q F T), ∀ d ∈ D, d.Holds A.toPartialMoore A.root) ↔
      ∀ p, Forced D p p → BddAbove (forcedTypes D p) := by
  constructor
  · rintro ⟨Q, A, hA⟩ p hp
    obtain ⟨r, hr, -⟩ := hp.nerode hA
    exact ⟨A.out r, out_mem_upperBounds_forcedTypes hA hr⟩
  · intro h
    obtain ⟨a, -⟩ := h [] .nil
    classical
    let sup (s : Set T) : T := if hs : BddAbove s then hs.choose else a
    have hsup p (hp : Forced D p p) : sup (forcedTypes D p) ∈ upperBounds (forcedTypes D p) := by
      simpa only [sup, h p hp, ↓reduceDIte] using (h p hp).choose_spec
    exact ⟨_, mostGeneralSatisfier D sup, holds_mostGeneralSatisfier hsup⟩

/-- When every bounded set of types has a least upper bound, a satisfiable set of descriptions has
a most general satisfier. -/
theorem exists_forall_holds_iff_subsumes (hT : ∀ s : Set T, BddAbove s → ∃ a, IsLUB s a)
    {A : FeatureStructure Q F T} (hA : ∀ d ∈ D, d.Holds A.toPartialMoore A.root) :
    ∃ (Q₀ : Type u) (A₀ : FeatureStructure Q₀ F T), ∀ {Q' : Type*} (B : FeatureStructure Q' F T),
      (∀ d ∈ D, d.Holds B.toPartialMoore B.root) ↔ A₀.Subsumes B := by
  classical
  have h p (hp : Forced D p p) : ∃ a, IsLUB (forcedTypes D p) a :=
    let ⟨r, hr, _⟩ := hp.nerode hA
    hT _ ⟨A.out r, out_mem_upperBounds_forcedTypes hA hr⟩
  let sup (s : Set T) : T := if hs : ∃ a, IsLUB s a then hs.choose else A.out A.root
  have hsup p (hp : Forced D p p) : IsLUB (forcedTypes D p) (sup (forcedTypes D p)) := by
    simpa only [sup, h p hp, ↓reduceDIte] using (h p hp).choose_spec
  exact ⟨_, mostGeneralSatisfier D sup, fun _ ↦ forall_holds_iff_subsumes hsup⟩

end MostGeneralSatisfier

/-! ### Abstract feature structures -/

/-- An abstract feature structure gives the type at the end of each defined path and the pairs of
paths that lead to one node ([carpenter-1992], Definition 3.8). -/
@[ext] structure Abstract (F T : Type*) where
  /-- The type at the end of a path, where the path is defined. -/
  type : List F → Option T
  /-- Two paths lead to one node. -/
  Equiv : List F → List F → Prop

/-- An abstract feature structure is below another when the second defines every path the first
does, with an at least as specific type, and identifies every two paths the first does. -/
instance [PartialOrder T] : PartialOrder (Abstract F T) where
  le X Y := (∀ p a, X.type p = some a → ∃ b, Y.type p = some b ∧ a ≤ b) ∧
    ∀ p p', X.Equiv p p' → Y.Equiv p p'
  le_refl _ := ⟨fun _ a h ↦ ⟨a, h, le_rfl⟩, fun _ _ h ↦ h⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun p a h ↦
    let ⟨b, hb, hle⟩ := h₁.1 p a h
    let ⟨c, hc, hle'⟩ := h₂.1 p b hb
    ⟨c, hc, hle.trans hle'⟩, fun p p' h ↦ h₂.2 p p' (h₁.2 p p' h)⟩
  le_antisymm X Y h₁ h₂ := by
    ext p a
    · constructor
      · intro hp
        obtain ⟨b, hb, hle⟩ := h₁.1 p a hp
        obtain ⟨c, hc, hle'⟩ := h₂.1 p b hb
        obtain rfl : c = a := Option.some.inj (hc.symm.trans hp)
        rw [hb, le_antisymm hle' hle]
      · intro hp
        obtain ⟨b, hb, hle⟩ := h₂.1 p a hp
        obtain ⟨c, hc, hle'⟩ := h₁.1 p b hb
        obtain rfl : c = a := Option.some.inj (hc.symm.trans hp)
        rw [hb, le_antisymm hle' hle]
    · exact ⟨h₁.2 p a, h₂.2 p a⟩

/-- The abstract feature structure of a feature structure. -/
def abs (A : FeatureStructure Q F T) : Abstract F T where
  type := A.output? A.root
  Equiv := A.Nerode A.root

variable [PartialOrder T] {A : FeatureStructure Q F T} {B : FeatureStructure Q' F T}

/-- Subsumption depends only on the abstract feature structures ([carpenter-1992],
Theorem 3.9). -/
theorem subsumes_iff_abs_le : A.Subsumes B ↔ A.abs ≤ B.abs :=
  PartialMoore.simulatedBy_iff

/-- Feature structures have the same abstract feature structure exactly when they subsume each
other. -/
theorem abs_eq_iff : A.abs = B.abs ↔ A.Subsumes B ∧ B.Subsumes A := by
  rw [subsumes_iff_abs_le, subsumes_iff_abs_le, le_antisymm_iff]

end FeatureStructure
