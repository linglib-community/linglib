/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Computability.PartialMoore.Basic
public import Mathlib.Order.Bounds.Basic

/-!
# Path equations and their least solutions

A feature structure describes a linguistic object by its features: the pronoun *she* has the feature
`PERSON` with the value *third* and `NUMBER` with the value *singular*. A value may have features of
its own, and two paths of features may lead to the same value, so a feature structure is a partial
Moore machine read from one of its states, with the features as letters and the types of the values
as outputs. Subsumption of feature structures is simulation.

Grammars describe feature structures by *path equations*. An atomic description says that a path
leads to a state whose output is at least a given type, or that two paths lead to the same state, as
the subject of *try* and the subject of its complement do. One state is simulated by another if and
only if every atomic description that holds of the first holds of the second.

A satisfiable set `D` of atomic descriptions has a *least solution*, which contains the information
in `D` and no more. The descriptions in `D` hold at a state if and only if the least solution is
simulated there, and `D` is satisfiable if and only if the types it gives to each state have an
upper bound. Singular and plural have none, so a value described as both is a clash.

A feature has at most one value, but the conjuncts of a coordination and the adjuncts of a clause
are any number of members of one value. Membership is a relation on states held beside the machine,
and least solutions extend to it.

## Main definitions

* `PartialMoore.PathAtom`: atomic descriptions.
* `PartialMoore.leastSolution`: the least solution of a set of descriptions.

## Main results

* `PartialMoore.simulatedBy_iff_forall_holds`: simulation is preservation of atomic descriptions.
* `PartialMoore.forall_holds_iff_simulatedBy`: a set of descriptions holds at a state if and only if
  its least solution is simulated there.
* `PartialMoore.exists_forall_holds_iff`: when a set of descriptions is satisfiable.
* `PartialMoore.forall_holds_and_related_iff_simulatedBy`: least solutions with a membership
  relation.

## Implementation notes

In the order of types the more specific type is the greater, as in the orders of feature bundles.
Simulation is weaker than a map that keeps every type and every missing feature: such a map
preserves the truth of negated descriptions too, and simulation does not.

The least solution takes the operation that joins types as an argument, so that it applies to types
in which only bounded sets have a least upper bound, as clashing types require. Mathlib's generated
equivalences and congruences relate every element to itself, while descriptions force only some
paths to have a value, so `PathAtom.Forced` is defined here. Descriptions of several objects at once
are descriptions at one state with a letter for each object.

The least solution is the most general satisfier of Carpenter and the minimal solution of Kaplan and
Bresnan.

## References

* [kasper-rounds-1990]
* [carpenter-1992]
* [kaplan-bresnan-1982]
-/

@[expose] public section

namespace PartialMoore

universe u

variable {Q Q' T : Type*} {F : Type u}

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

/-! ### The least solution

Descriptions force some paths to have a value and some pairs of paths to share one. The paths with
a value, identified when they are forced to share it, are the states of a machine that satisfies
the descriptions and is simulated by every other that does. It exists unless the descriptions give
a state two types that clash. -/

namespace PathAtom

section Forced

variable (D : Set (PathAtom F T))

/-- The pairs of paths that lead to one node in every machine at a state where the
descriptions in `D` hold. A pair `(p, p)` says that `p` has a value. -/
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

/-- Without equations between different paths, no two paths are forced to share a value. -/
theorem Forced.eq_of_forall (hD : ∀ p p', PathAtom.eq p p' ∈ D → p = p') (h : Forced D p p') :
    p = p' := by
  induction h with
  | eq h => exact hD _ _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | append _ _ ih => rw [ih]
  | type | nil | of_append => rfl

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

section LeastSolution

variable (D : Set (PathAtom F T)) (sup : Set T → T)

open Classical in
/-- The machine whose states are the paths that `D` forces to have a value, identified when `D`
forces them to share it. The output at a state is `sup` of the types that `D` gives it. -/
noncomputable def leastSolution : PartialMoore (Quotient (forcedSetoid D)) F T where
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

/-- The state of the least solution at which the descriptions hold, the value of the empty path. -/
def solutionRoot : Quotient (forcedSetoid D) := .mk _ ⟨[], .nil⟩

variable {D sup} {p p' : List F}

theorem evalFrom_leastSolution (hp : Forced D p p) :
    (leastSolution D sup).evalFrom (solutionRoot D) p = some (.mk _ ⟨p, hp⟩) := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p f ih =>
    rw [PartialMoore.evalFrom_append_singleton, ih hp.of_append]
    exact dite_eq_left hp

theorem forced_of_evalFrom_leastSolution {q : Quotient (forcedSetoid D)}
    (h : (leastSolution D sup).evalFrom (solutionRoot D) p = some q) :
    Forced D p p := by
  induction p using List.reverseRecOn generalizing q with
  | nil => exact .nil
  | append_singleton p f ih =>
    rw [PartialMoore.evalFrom_append_singleton] at h
    obtain ⟨r, hr, hf⟩ := Option.bind_eq_some_iff.1 h
    rw [← Option.some.inj ((evalFrom_leastSolution (ih hr)).symm.trans hr)] at hf
    by_contra hp
    exact absurd ((dite_eq_right hp).symm.trans hf) nofun

/-- Two paths lead to one state of the least solution exactly when the descriptions force
them to. -/
theorem nerode_leastSolution_iff :
    (leastSolution D sup).Nerode (solutionRoot D) p p' ↔ Forced D p p' := by
  constructor
  · rintro ⟨q, hp, hp'⟩
    have h := forced_of_evalFrom_leastSolution hp
    have h' := forced_of_evalFrom_leastSolution hp'
    rw [evalFrom_leastSolution h] at hp
    rw [evalFrom_leastSolution h'] at hp'
    exact Quotient.exact (Option.some.inj (hp.trans hp'.symm))
  · intro h
    refine ⟨_, evalFrom_leastSolution (h.trans h.symm), ?_⟩
    rw [evalFrom_leastSolution (h.symm.trans h)]
    exact congrArg some (Quotient.sound h.symm)

variable [Preorder T] {M : PartialMoore Q F T} {q : Q}

theorem holds_leastSolution
    (hsup : ∀ p, Forced D p p → sup (forcedTypes D p) ∈ upperBounds (forcedTypes D p)) :
    ∀ d ∈ D, d.Holds (leastSolution D sup) (solutionRoot D)
  | .type p _, h => ⟨_, evalFrom_leastSolution (.type h), hsup p (.type h) ⟨p, .type h, h⟩⟩
  | .eq _ _, h => nerode_leastSolution_iff.2 (.eq h)

/-- A set of descriptions holds at a state exactly when their least solution is simulated there
([carpenter-1992], Theorem 4.5). -/
theorem forall_holds_iff_simulatedBy
    (hsup : ∀ p, Forced D p p → IsLUB (forcedTypes D p) (sup (forcedTypes D p))) :
    (∀ d ∈ D, d.Holds M q) ↔ (leastSolution D sup).SimulatedBy M (solutionRoot D) q := by
  refine ⟨fun hM ↦ PartialMoore.simulatedBy_iff.2 ⟨fun p b hb ↦ ?_, fun p p' h ↦
    (nerode_leastSolution_iff.1 h).nerode hM⟩, fun h d hd ↦
      (holds_leastSolution (fun p hp ↦ (hsup p hp).1) d hd).of_simulatedBy h⟩
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hb
  have hp := forced_of_evalFrom_leastSolution hr
  rw [evalFrom_leastSolution hp] at hr
  obtain rfl := Option.some.inj hr
  obtain ⟨r, hr, -⟩ := hp.nerode hM
  exact ⟨M.out r, congrArg (Option.map M.out) hr,
    (hsup p hp).2 (out_mem_upperBounds_forcedTypes hM hr)⟩

/-- A set of descriptions is satisfiable exactly when the types it gives to each node have an
upper bound. Two types without one, such as singular and plural, clash. -/
theorem exists_forall_holds_iff :
    (∃ (Q : Type u) (M : PartialMoore Q F T) (q : Q), ∀ d ∈ D, d.Holds M q) ↔
      ∀ p, Forced D p p → BddAbove (forcedTypes D p) := by
  constructor
  · rintro ⟨Q, M, q, hM⟩ p hp
    obtain ⟨r, hr, -⟩ := hp.nerode hM
    exact ⟨M.out r, out_mem_upperBounds_forcedTypes hM hr⟩
  · intro h
    obtain ⟨a, -⟩ := h [] .nil
    classical
    let sup (s : Set T) : T := if hs : BddAbove s then hs.choose else a
    have hsup p (hp : Forced D p p) : sup (forcedTypes D p) ∈ upperBounds (forcedTypes D p) := by
      simpa only [sup, h p hp, ↓reduceDIte] using (h p hp).choose_spec
    exact ⟨_, leastSolution D sup, solutionRoot D, holds_leastSolution hsup⟩

/-- When every bounded set of types has a least upper bound, a satisfiable set of descriptions has
a least solution. -/
theorem exists_forall_holds_iff_simulatedBy (hT : ∀ s : Set T, BddAbove s → ∃ a, IsLUB s a)
    (hM : ∀ d ∈ D, d.Holds M q) :
    ∃ (Q₀ : Type u) (M₀ : PartialMoore Q₀ F T) (q₀ : Q₀), ∀ {Q' : Type*}
      (N : PartialMoore Q' F T) (q' : Q'),
      (∀ d ∈ D, d.Holds N q') ↔ M₀.SimulatedBy N q₀ q' := by
  classical
  have h p (hp : Forced D p p) : ∃ a, IsLUB (forcedTypes D p) a :=
    let ⟨r, hr, _⟩ := hp.nerode hM
    hT _ ⟨M.out r, out_mem_upperBounds_forcedTypes hM hr⟩
  let sup (s : Set T) : T := if hs : ∃ a, IsLUB s a then hs.choose else M.out q
  have hsup p (hp : Forced D p p) : IsLUB (forcedTypes D p) (sup (forcedTypes D p)) := by
    simpa only [sup, h p hp, ↓reduceDIte] using (h p hp).choose_spec
  exact ⟨_, leastSolution D sup, solutionRoot D, fun _ _ ↦ forall_holds_iff_simulatedBy hsup⟩

end LeastSolution

/-! ### Relations beside a machine

Some values are related otherwise than by a feature. The conjuncts of *José and I* are members of
the value of the whole phrase, any number of them and in no order, while the phrase has a person
and number of its own. Such a relation is held beside the machine, as the relation symbols of an
HPSG interpretation are, and a statement that two paths lead to related states adds the pair of
their values to the least solution. -/

section Related

/-- The paths `p` and `p'` lead from `q` to states related by `R`. -/
def Related (M : PartialMoore Q F T) (R : Q → Q → Prop) (q : Q) (p p' : List F) : Prop :=
  ∃ r ∈ M.evalFrom q p, ∃ r' ∈ M.evalFrom q p', R r r'

theorem related_eq_iff {M : PartialMoore Q F T} {q : Q} {p p' : List F} :
    M.Related (· = ·) q p p' ↔ M.Nerode q p p' :=
  ⟨fun ⟨r, hr, _, hr', h⟩ ↦ ⟨r, hr, h ▸ hr'⟩, fun ⟨r, hr, hr'⟩ ↦ ⟨r, hr, r, hr', rfl⟩⟩

/-- The least relation on the least solution of `D` that relates the values of the paths that `E`
relates. -/
def leastRelation (D : Set (PathAtom F T)) (E : List F → List F → Prop)
    (r r' : Quotient (forcedSetoid D)) : Prop :=
  ∃ p p', E p p' ∧ (∃ h, r = .mk _ ⟨p, h⟩) ∧ ∃ h, r' = .mk _ ⟨p', h⟩

variable {D : Set (PathAtom F T)} {sup : Set T → T} {E : List F → List F → Prop} {p p' : List F}

theorem related_leastRelation_iff :
    (leastSolution D sup).Related (leastRelation D E) (solutionRoot D) p p' ↔
      ∃ x x', E x x' ∧ Forced D p x ∧ Forced D p' x' := by
  constructor
  · rintro ⟨r, hr, r', hr', x, x', hE, ⟨h, rfl⟩, ⟨h', rfl⟩⟩
    exact ⟨x, x', hE, nerode_leastSolution_iff.1 ⟨_, hr, evalFrom_leastSolution h⟩,
      nerode_leastSolution_iff.1 ⟨_, hr', evalFrom_leastSolution h'⟩⟩
  · rintro ⟨x, x', hE, h, h'⟩
    have hx := h.symm.trans h
    have hx' := h'.symm.trans h'
    exact ⟨_, (nerode_leastSolution_iff.2 h).evalFrom_eq.trans (evalFrom_leastSolution hx),
      _, (nerode_leastSolution_iff.2 h').evalFrom_eq.trans (evalFrom_leastSolution hx'),
      x, x', hE, ⟨hx, rfl⟩, hx', rfl⟩

/-- A machine with a relation satisfies the descriptions in `D` and relates the values of the paths
that `E` relates exactly when the least solution is simulated there and its related paths are
related there. -/
theorem forall_holds_and_related_iff_simulatedBy [Preorder T] {M : PartialMoore Q F T} {q : Q}
    {R : Q → Q → Prop} (hE : ∀ p p', E p p' → Forced D p p ∧ Forced D p' p')
    (hsup : ∀ p, Forced D p p → IsLUB (forcedTypes D p) (sup (forcedTypes D p))) :
    ((∀ d ∈ D, d.Holds M q) ∧ ∀ p p', E p p' → M.Related R q p p') ↔
      (leastSolution D sup).SimulatedBy M (solutionRoot D) q ∧
        ∀ p p', (leastSolution D sup).Related (leastRelation D E) (solutionRoot D) p p' →
          M.Related R q p p' := by
  rw [forall_holds_iff_simulatedBy hsup]
  refine and_congr_right fun h ↦ ⟨fun hR p p' hp ↦ ?_, fun hR p p' hp ↦
    hR p p' (related_leastRelation_iff.2 ⟨p, p', hp, hE p p' hp⟩)⟩
  obtain ⟨x, x', hx, hpx, hpx'⟩ := related_leastRelation_iff.1 hp
  have hD := (forall_holds_iff_simulatedBy hsup).2 h
  obtain ⟨r, hr, r', hr', hrr'⟩ := hR x x' hx
  exact ⟨r, (hpx.nerode hD).evalFrom_eq.trans hr, r', (hpx'.nerode hD).evalFrom_eq.trans hr', hrr'⟩

end Related

end PartialMoore
