/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Negation.Strength.Hom
public import Mathlib.Order.Rel.GaloisConnection

/-!
# Verbs of doubting and denying

A verb of doubting holds of a proposition that some accessible world falsifies, and a verb of
denying of a proposition that every accessible world falsifies. *Doubt* is monotone decreasing in
its complement and no stronger, and *deny* is anti-additive and no stronger.

## Main definitions

* `Clause.Embedding.doubtVerb`: a verb of doubting, as a function of its complement.
* `Clause.Embedding.denyVerb`: a verb of denying, as a function of its complement.

## Main results

* `Clause.Embedding.hasStrength_doubtVerb_iff`: the strengths of negation of a verb of doubting.
* `Clause.Embedding.hasStrength_denyVerb_iff`: the strengths of negation of a verb of denying.

## References

* [gajewski-2007]
-/

@[expose] public section

namespace Clause.Embedding

open Negation

/-- A verb of doubting at the world `w`, as a function of its complement. -/
abbrev doubtVerb {W : Type*} (R : SetRel W W) (w : W) : Set W → Prop := fun P ↦ w ∉ R.core P

/-- A verb of denying at the world `w`, as a function of its complement. -/
abbrev denyVerb {W : Type*} (R : SetRel W W) (w : W) : Set W → Prop := fun P ↦ w ∈ R.core Pᶜ

private theorem monotone_mem_core {W : Type} {R : SetRel W W} {w : W} :
    Monotone fun P ↦ w ∈ R.core P :=
  fun _ _ hPQ hP ↦ SetRel.core_mono hPQ hP

private theorem map_inf_mem_core {W : Type} {R : SetRel W W} {w : W} (P Q : Set W) :
    (w ∈ R.core (P ⊓ Q)) = ((w ∈ R.core P) ⊓ (w ∈ R.core Q)) := by
  simp [SetRel.core_inter]

private theorem not_map_sup_mem_core :
    ¬∀ P Q : Set Bool, (true ∈ SetRel.core (.univ : SetRel Bool Bool) (P ⊔ Q)) =
      ((true ∈ SetRel.core (.univ : SetRel Bool Bool) P) ⊔
        (true ∈ SetRel.core (.univ : SetRel Bool Bool) Q)) := fun h ↦ by
  have := eq_iff_iff.1 (h {true} {false})
  simp only [SetRel.mem_core, Set.mem_union, Set.mem_singleton_iff, sup_Prop_eq] at this
  exact (this.1 fun b _ ↦ by cases b <;> simp).elim
    (fun h ↦ absurd (h (b := false) trivial) (by decide))
    fun h ↦ absurd (h (b := true) trivial) (by decide)

/-- A verb of doubting is monotone decreasing and no stronger. -/
theorem hasStrength_doubtVerb_iff {s : Negation.Strength} :
    (∀ (W : Type) (R : SetRel W W) (w : W), HasStrength (doubtVerb R w) s) ↔
      s ≤ .monotoneDecreasing :=
  Iff.trans ⟨fun h ⟨W, R, w⟩ ↦ h W R w, fun h W R w ↦ h ⟨W, R, w⟩⟩ <|
    forall_hasStrength_iff_le_monotoneDecreasing (ι := Σ W : Type, SetRel W W × W)
      (g := fun p P ↦ p.2.2 ∈ p.2.1.core P) (fun _ ↦ rfl)
      (fun _ ↦ monotone_mem_core) ⟨⟨Bool, .univ, true⟩, not_map_sup_mem_core⟩

/-- A verb of denying is anti-additive and no stronger. -/
theorem hasStrength_denyVerb_iff {s : Negation.Strength} :
    (∀ (W : Type) (R : SetRel W W) (w : W), HasStrength (denyVerb R w) s) ↔ s ≤ .antiAdditive :=
  Iff.trans ⟨fun h ⟨W, R, w⟩ ↦ h W R w, fun h W R w ↦ h ⟨W, R, w⟩⟩ <|
    forall_hasStrength_iff_le_antiAdditive_of_not_map_sup (ι := Σ W : Type, SetRel W W × W)
      (g := fun p P ↦ p.2.2 ∈ p.2.1.core P) (fun _ ↦ rfl)
      (fun _ ↦ map_inf_mem_core) ⟨⟨Bool, .univ, true⟩, not_map_sup_mem_core⟩

theorem not_monotone_doubtVerb : ¬ Monotone (doubtVerb (.univ : SetRel Bool Bool) true) := fun h ↦
  h (bot_le (a := ⊤)) (fun hc ↦ Set.notMem_empty _ (hc (Set.mem_univ (true, true))))
    fun _ _ ↦ trivial

theorem not_monotone_denyVerb : ¬ Monotone (denyVerb (.univ : SetRel Bool Bool) true) := fun h ↦
  h (bot_le (a := ⊤)) (fun _ _ ↦ Set.notMem_empty _) (Set.mem_univ (true, true)) (Set.mem_univ true)

end Clause.Embedding
