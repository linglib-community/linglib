/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Negation.Strength.Hom
public import Linglib.Semantics.Quantifier.Counting

/-!
# Strengths of negation of determiners

A determiner is right anti-additive if it distributes over unions in its scope, turning them into
intersections, and left anti-additive if it does so in its restrictor. These are the anti-additive
strength of negation in each argument.

The scope of *no* and the restrictors of *every* and *no* are anti-additive and no stronger.
The scopes of *few* and *at most n* are monotone decreasing and no stronger.

## Main results

* `Quantifier.Det.rightAntiAdditive_iff_hasStrength`
* `Quantifier.Det.leftAntiAdditive_iff_hasStrength`
* `Quantifier.Det.hasStrength_no_iff`, `Quantifier.Det.hasStrength_few_iff`,
  `Quantifier.Det.hasStrength_atMost_iff`: the strengths of negation in the scope.
* `Quantifier.Det.hasStrength_every_restrictor_iff`,
  `Quantifier.Det.hasStrength_no_restrictor_iff`: the strengths of negation in the restrictor.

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

/-! ### Strengths in the scope -/

variable {A B : Set α} {a : α}

/-- *No* is anti-additive in its scope and no stronger. -/
theorem hasStrength_no_iff {s : Negation.Strength} :
    (∀ (α : Type) (A : Set α), HasStrength (no A) s) ↔ s ≤ .antiAdditive :=
  Sigma.forall.symm.trans <| forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Σ α : Type, Set α ↦ every p.2) (fun _ ↦ rfl) (fun p ↦ every_inf p.2)
    ⟨⟨Bool, .univ⟩, not_forall_every_sup (a := true) (b := false) trivial trivial (by decide)⟩

/-- *Few* is monotone decreasing in its scope and no stronger. -/
theorem hasStrength_few_iff {s : Negation.Strength} :
    (∀ (α : Type) [Finite α] (A : Set α), HasStrength (few A) s) ↔ s ≤ .monotoneDecreasing := by
  refine ⟨fun h ↦ by_contra fun hs ↦ ?_, fun hs _ _ A ↦
    HasStrength.of_le (t := .monotoneDecreasing) (scopeAntitone_few A) hs⟩
  have := ((h (Fin 3) Set.univ).of_le (s := .antiAdditive)
    (by revert hs; cases s <;> decide)) {0} {1}
  revert this
  show few (Set.univ : Set (Fin 3)) ({0} ∪ {1}) = (_ ∧ _) → False
  rw [eq_iff_iff]
  decide

/-- *At most n* is monotone decreasing in its scope and no stronger. -/
theorem hasStrength_atMost_iff {s : Negation.Strength} :
    (∀ (α : Type) [Finite α] (n : ℕ) (A : Set α), HasStrength (atMost n A) s) ↔
      s ≤ .monotoneDecreasing := by
  refine ⟨fun h ↦ by_contra fun hs ↦ ?_, fun hs _ _ n A ↦
    HasStrength.of_le (t := .monotoneDecreasing) (scopeAntitone_atMost n A) hs⟩
  have := ((h Bool 1 Set.univ).of_le (s := .antiAdditive)
    (by revert hs; cases s <;> decide)) {true} {false}
  revert this
  show atMost 1 (Set.univ : Set Bool) ({true} ∪ {false}) = (_ ∧ _) → False
  rw [eq_iff_iff]
  decide

theorem not_monotone_no (h : a ∈ A) : ¬ Monotone (no A) := fun hm ↦
  hm (Set.empty_subset Set.univ) (fun _ _ hx ↦ hx) h trivial

theorem not_monotone_few : ¬ Monotone (few (Set.univ : Set Unit)) := fun h ↦
  absurd (h (Set.empty_subset Set.univ) (by decide)) (by decide)

theorem not_monotone_atMost : ¬ Monotone (atMost 0 (Set.univ : Set Unit)) := fun h ↦
  absurd (h (Set.empty_subset Set.univ) (by decide)) (by decide)

/-! ### Strengths in the restrictor -/

/-- *Every* is anti-additive in its restrictor and no stronger. -/
theorem hasStrength_every_restrictor_iff {s : Negation.Strength} :
    (∀ (α : Type) (B : Set α), HasStrength (every · B) s) ↔ s ≤ .antiAdditive :=
  Sigma.forall.symm.trans <| forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (f := fun p A ↦ every A p.2) (g := fun p : Σ α : Type, Set α ↦ every p.2ᶜ)
    (fun _ ↦ funext fun _ ↦ propext Set.compl_subset_compl.symm) (fun p ↦ every_inf p.2ᶜ)
    ⟨⟨Bool, ∅⟩, not_forall_every_sup (a := true) (b := false)
      (Set.notMem_empty _) (Set.notMem_empty _) (by decide)⟩

/-- *No* is anti-additive in its restrictor and no stronger. -/
theorem hasStrength_no_restrictor_iff {s : Negation.Strength} :
    (∀ (α : Type) (B : Set α), HasStrength (no · B) s) ↔ s ≤ .antiAdditive :=
  Sigma.forall.symm.trans <| forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (f := fun p A ↦ no A p.2) (g := fun p : Σ α : Type, Set α ↦ every p.2)
    (fun _ ↦ funext fun _ ↦ propext Set.subset_compl_comm) (fun p ↦ every_inf p.2)
    ⟨⟨Bool, .univ⟩, not_forall_every_sup (a := true) (b := false) trivial trivial (by decide)⟩

theorem not_monotone_every_restrictor (h : a ∉ B) : ¬ Monotone (every · B) := fun hm ↦
  h (hm (Set.empty_subset Set.univ) (Set.empty_subset B) (Set.mem_univ a))

theorem not_monotone_no_restrictor (h : a ∈ B) : ¬ Monotone (no · B) := fun hm ↦
  hm (Set.empty_subset Set.univ) (Set.empty_subset _) (Set.mem_univ a) h

end Quantifier.Det
