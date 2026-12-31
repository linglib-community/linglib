/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Polarity.Boolean
public import Linglib.Semantics.Quantifier.Counting

/-!
# Strengths of negation of determiners

A determiner is right anti-additive if it distributes over unions in its scope, turning them into
intersections, and left anti-additive if it does so in its restrictor. These are the anti-additive
strength of negation in each argument.

The scope of *nobody* and the restrictors of *every* and *no* are anti-additive and no stronger.
The scopes of *few* and *at most n* are monotone decreasing and no stronger.

## Main results

* `Quantifier.Det.rightAntiAdditive_iff_hasStrength`
* `Quantifier.Det.leftAntiAdditive_iff_hasStrength`
* `Quantifier.hasStrength_nobody_iff`, `Quantifier.hasStrength_fewScope_iff`,
  `Quantifier.hasStrength_atMostScope_iff`: the strengths of negation in the scope.
* `Quantifier.hasStrength_universalRestrictor_iff`, `Quantifier.hasStrength_noRestrictor_iff`: the
  strengths of negation in the restrictor.

## References

* [peters-westerstahl-2006]
* [zwarts-1998]
-/

@[expose] public section

namespace Quantifier.Det

open Negation

variable {α : Type*} {d : Det α}

/-- A determiner is right anti-additive iff its scope is an anti-additive context at every
restrictor. -/
theorem rightAntiAdditive_iff_hasStrength :
    d.RightAntiAdditive ↔ ∀ A, HasStrength (d A) .antiAdditive :=
  ⟨fun h A B B' ↦ propext (h A B B'), fun h A B B' ↦ Iff.of_eq (h A B B')⟩

/-- A determiner is left anti-additive iff its restrictor is an anti-additive context at every
scope. -/
theorem leftAntiAdditive_iff_hasStrength :
    d.LeftAntiAdditive ↔ ∀ B, HasStrength (d · B) .antiAdditive :=
  ⟨fun h B A A' ↦ propext (h A A' B), fun h A A' B ↦ Iff.of_eq (h B A A')⟩

end Quantifier.Det

namespace Quantifier

open Negation PolarityItem.Context

open Negation Presupposition Quantifier

/-- A finite domain and a predicate over it. -/
structure FinitePredicate extends Predicate where
  /-- The domain is finite. -/
  [fin : Fintype ι]

attribute [instance] FinitePredicate.fin

/-- A finite predicate together with a bound, as the restrictor of *at most n* is. -/
structure BoundedPredicate extends FinitePredicate where
  /-- The bound. -/
  n : ℕ

/-- A negative quantifier, as a function of its scope. -/
abbrev nobody (p : Predicate) : Set p.ι → Prop := Det.no p.A

/-- *Few*, as a function of its scope. -/
abbrev fewScope (p : FinitePredicate) : Set p.ι → Prop := Det.few p.A

/-- *At most n*, as a function of its scope. -/
abbrev atMostScope (p : BoundedPredicate) : Set p.ι → Prop := Det.atMost p.n p.A

/-- A universal, as a function of its restrictor. -/
abbrev universalRestrictor (p : Predicate) : Set p.ι → Prop := fun R ↦ Det.every R p.A

/-- A negative quantifier, as a function of its restrictor. -/
abbrev noRestrictor (p : Predicate) : Set p.ι → Prop := fun R ↦ Det.no R p.A

/-- The scope of a negative quantifier is anti-additive and no stronger. -/
theorem hasStrength_nobody_iff {s : Negation.Strength} :
    (∀ p, HasStrength (nobody p) s) ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Predicate ↦ Det.every p.A) (fun _ ↦ rfl) (fun p ↦ Det.every_inf p.A)
    ⟨⟨Bool, .univ⟩,
      Det.not_forall_every_sup (a := true) (b := false) trivial trivial (by decide)⟩

/-- The scope of *few* is monotone decreasing and no stronger. -/
theorem hasStrength_fewScope_iff {s : Negation.Strength} :
    (∀ p, HasStrength (fewScope p) s) ↔ s ≤ .monotoneDecreasing := by
  refine forall_hasStrength_iff_le (fun p ↦ Det.scopeAntitone_few p.A) fun s hs h ↦ ?_
  have := ((h ⟨⟨Fin 3, Set.univ⟩⟩).of_le (s := .antiAdditive)
    (by revert hs; cases s <;> decide)) {0} {1}
  revert this
  show Det.few (Set.univ : Set (Fin 3)) ({0} ∪ {1}) = (_ ∧ _) → False
  rw [eq_iff_iff]
  decide

/-- The scope of *at most n* is monotone decreasing and no stronger. -/
theorem hasStrength_atMostScope_iff {s : Negation.Strength} :
    (∀ p, HasStrength (atMostScope p) s) ↔ s ≤ .monotoneDecreasing := by
  refine forall_hasStrength_iff_le (fun p ↦ Det.scopeAntitone_atMost p.n p.A) fun s hs h ↦ ?_
  have := ((h ⟨⟨⟨Bool, Set.univ⟩⟩, 1⟩).of_le (s := .antiAdditive)
    (by revert hs; cases s <;> decide)) {true} {false}
  revert this
  show Det.atMost 1 (Set.univ : Set Bool) ({true} ∪ {false}) = (_ ∧ _) → False
  rw [eq_iff_iff]
  decide

/-- The restrictor of a universal is anti-additive and no stronger. -/
theorem hasStrength_universalRestrictor_iff {s : Negation.Strength} :
    (∀ p, HasStrength (universalRestrictor p) s) ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Predicate ↦ Det.every p.Aᶜ)
    (fun _ ↦ funext fun _ ↦ propext Set.compl_subset_compl.symm) (fun p ↦ Det.every_inf p.Aᶜ)
    ⟨⟨Bool, ∅⟩, Det.not_forall_every_sup (a := true) (b := false)
      (Set.notMem_empty _) (Set.notMem_empty _) (by decide)⟩

/-- The restrictor of *no* is anti-additive and no stronger. -/
theorem hasStrength_noRestrictor_iff {s : Negation.Strength} :
    (∀ p, HasStrength (noRestrictor p) s) ↔ s ≤ .antiAdditive :=
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Predicate ↦ Det.every p.A)
    (fun _ ↦ funext fun _ ↦ propext Set.subset_compl_comm) (fun p ↦ Det.every_inf p.A)
    ⟨⟨Bool, .univ⟩,
      Det.not_forall_every_sup (a := true) (b := false) trivial trivial (by decide)⟩

theorem not_monotone_nobody : ¬ ∀ p, Monotone (nobody p) :=
  not_forall.2 ⟨⟨Unit, Set.univ⟩,
    fun h ↦ h (bot_le (a := ⊤)) (fun _ _ hx ↦ hx) (Set.mem_univ ()) trivial⟩

theorem not_monotone_fewScope : ¬ ∀ p, Monotone (fewScope p) :=
  not_forall.2 ⟨⟨⟨Unit, Set.univ⟩⟩, fun h ↦ absurd
    (h (a := ∅) (b := Set.univ) (Set.empty_subset _) (by decide)) (by decide)⟩

theorem not_monotone_atMostScope : ¬ ∀ p, Monotone (atMostScope p) :=
  not_forall.2 ⟨⟨⟨⟨Unit, Set.univ⟩⟩, 0⟩, fun h ↦ absurd
    (h (a := ∅) (b := Set.univ) (Set.empty_subset _) (by decide)) (by decide)⟩

theorem not_monotone_universalRestrictor : ¬ ∀ p, Monotone (universalRestrictor p) :=
  not_forall.2 ⟨⟨Unit, ∅⟩,
    fun h ↦ h (bot_le (a := ⊤)) (fun _ hx ↦ hx) (Set.mem_univ ())⟩

theorem not_monotone_noRestrictor : ¬ ∀ p, Monotone (noRestrictor p) :=
  not_forall.2 ⟨⟨Unit, Set.univ⟩,
    fun h ↦ h (bot_le (a := ⊤)) (Set.empty_subset _) (Set.mem_univ ()) (Set.mem_univ ())⟩

end Quantifier
