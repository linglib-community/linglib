/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Presupposition.Strawson
public import Linglib.Semantics.Negation.Strength.Hom
public import Linglib.Core.Order.StrictBounds
public import Linglib.Semantics.Degree.Superlative
import Mathlib.Order.Interval.Set.Monotone

/-!
# Contexts from degree constructions

The clausal comparative and *too … to* place an individual above every degree of a clause, which
is anti-additive and no stronger. A superlative is anti-additive in its comparison class only
modulo its presupposition.

## References

* [hoeksema-1983]
* [meier-2003]
* [von-fintel-1999]
-/

@[expose] public section

namespace PolarityItem.Context

open Negation Presupposition Quantifier

/-- A measure of individuals on a linearly ordered scale, and the individual compared. -/
structure Measured where
  /-- The individuals. -/
  E : Type
  /-- The degrees. -/
  D : Type
  /-- The degrees are linearly ordered. -/
  [ord : LinearOrder D]
  /-- The measure. -/
  μ : E → D
  /-- The individual compared. -/
  x : E

attribute [instance] Measured.ord

/-- A measure, the individual described, and the worlds at which a comparison class is given. -/
structure Superlative extends Measured where
  /-- The worlds. -/
  W : Type

/-- The compared individual exceeds every degree of a clause, as a function of the degrees. -/
abbrev exceeds (p : Measured) : Set p.D → Prop := fun Δ ↦ p.μ p.x ∈ strictUpperBounds Δ

/-- A superlative, as a function of its comparison class. -/
noncomputable abbrev superlative (p : Superlative) : (p.W → Set p.E) → p.W → Trivalent :=
  fun C ↦ trivalentSuperlative (fun _ ↦ Set.Iic ∘ p.μ) C p.x

/-- The clausal comparative is anti-additive and no stronger. The function placing the compared
individual above the degrees of a clause is the scope of a universal over the degrees from the
degree of the individual upward, applied after negation. -/
theorem hasStrength_exceeds_iff {s : Negation.Strength} :
    (∀ p, HasStrength (exceeds p) s) ↔ s ≤ .antiAdditive :=
  have hfg (p : Measured) : (fun Δ : Set p.D ↦ p.μ p.x ∈ strictUpperBounds Δ) =
      Det.every (Set.Ici (p.μ p.x)) ∘ compl :=
    funext fun _ ↦ propext ⟨fun h _ hd hd' ↦ (h hd').not_ge hd,
      fun h _ hd ↦ not_le.1 fun hd' ↦ h hd' hd⟩
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Measured ↦ Det.every (Set.Ici (p.μ p.x))) hfg
    (fun p ↦ Det.every_inf (Set.Ici (p.μ p.x)))
    ⟨⟨ℕ, ℕ, id, 0⟩, Det.not_forall_every_sup (a := 0) (b := 1) (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 zero_le_one) zero_ne_one⟩

theorem not_monotone_exceeds : ¬ ∀ p, Monotone (exceeds p) :=
  not_forall.2 ⟨⟨ℕ, ℕ, id, 1⟩, fun h ↦
    lt_irrefl _ (h (bot_le (a := ⊤)) (fun _ hd ↦ hd.elim) (Set.mem_univ 1))⟩

theorem not_strawsonMonotone_superlative : ¬ ∀ p, StrawsonMonotone (superlative p) := fun h ↦ by
  simpa using strawsonMonotone_trivalentSuperlative_iff.1 (h ⟨⟨Bool, ℕ, fun _ ↦ 0, true⟩, Unit⟩) ()

/-- A superlative is anti-additive in its comparison class with its presupposition granted. -/
theorem strawsonAntiAdditive_superlative : ∀ p, StrawsonAntiAdditive (superlative p) :=
  fun p ↦ strawsonAntiAdditive_trivalentSuperlative _ p.x fun _ ↦
    .mono (Set.range_comp_subset_range p.μ Set.Iic) monotone_Iic.isChain_range

theorem strawsonAntitone_superlative : ∀ p, StrawsonAntitone (superlative p) :=
  fun p ↦ strawsonAntitone_trivalentSuperlative _ p.x

/-- With its presupposition counted, a superlative is not monotone decreasing. -/
theorem not_hasStrength_superlative :
    ¬ ∀ p, HasStrength (fun x ↦ Trivalent.posExt (superlative p x)) .monotoneDecreasing := fun h ↦
  not_antitone_posExt_trivalentSuperlative (w := ()) ⟨(0 : ℕ), le_refl (0 : ℕ)⟩
    (h ⟨⟨Unit, ℕ, fun _ ↦ 0, ()⟩, Unit⟩)

end PolarityItem.Context
