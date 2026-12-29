/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Natural.ProjectivitySignature
public import Linglib.Semantics.Negation.Strength.Basic
public import Mathlib.Order.WithBot

/-!
# Strengths of negation as projectivity signatures

A projectivity signature of natural logic names a class of maps, and three of the signatures name
the antitone, the anti-additive, and the antimorphic maps, with Icard's unit conditions. A signature
*realizes* the greatest strength of negation whose class contains its own.

## Main definitions

* `Negation.Strength.toProjectivitySignature`: the signature of a strength.
* `NaturalLogic.ProjectivitySignature.negationStrength`: the strength that a signature realizes.
* `Negation.Strength.toProjectivitySignatureEmbedding`: the strengths as a chain among the
  signatures in reverse.

## Main results

* `NaturalLogic.ProjectivitySignature.coe_le_negationStrength_iff`: a signature realizes at least
  a strength iff its class lies in the class of that strength.
* `Negation.HasStrength.of_toProjectivitySignature`: a map in the class of the signature of a
  strength has the strength.
* `Negation.hasStrength_antimorphic_iff_holdsFor`: the antimorphic maps are those of the
  anti-morphism signature.

## Implementation notes

The class of the anti-additive signature is smaller than the class of anti-additive maps, since the
signature also requires that `⊤` be sent to `⊥`.

## References

* [zwarts-1998]
* [icard-2012]
* [ladusaw-1979]
-/

@[expose] public section

namespace Negation.Strength

open NaturalLogic

/-- The signature of a strength of negation is that of the antitone, the anti-additive, or the
antimorphic maps, with Icard's unit conditions. -/
def toProjectivitySignature : Strength → ProjectivitySignature
  | .monotoneDecreasing => .anti
  | .antiAdditive => .antiAdd
  | .antimorphic => .antiAddMult

end Negation.Strength

/-! ### The strength a signature realizes -/

namespace NaturalLogic.ProjectivitySignature

/-- The strength of negation that a signature **realizes** is antimorphic, anti-additive, or
monotone decreasing, the greatest that its class of maps has, and `⊥` if the signature is not
downward entailing. -/
def negationStrength (φ : ProjectivitySignature) : WithBot Negation.Strength :=
  if .antitone ∉ φ.properties then ⊥
  else if .antiAdditive ∈ φ.properties then
    if .antiMultiplicative ∈ φ.properties then Negation.Strength.antimorphic
    else Negation.Strength.antiAdditive
  else Negation.Strength.monotoneDecreasing

/-- A signature realizes at least a strength iff its class of maps lies in the class of that
strength. -/
theorem coe_le_negationStrength_iff {σ : ProjectivitySignature} {s : Negation.Strength} :
    (s : WithBot Negation.Strength) ≤ σ.negationStrength ↔ σ ≤ s.toProjectivitySignature := by
  revert σ s; decide

@[simp]
theorem negationStrength_toProjectivitySignature (s : Negation.Strength) :
    s.toProjectivitySignature.negationStrength = s := by
  cases s <;> rfl

/-- A signature realizes a strength of negation iff it is downward entailing ([ladusaw-1979]). -/
theorem negationStrength_ne_bot_iff (σ : ProjectivitySignature) :
    σ.negationStrength ≠ ⊥ ↔ σ.sign = -1 := by
  cases σ <;> decide

end NaturalLogic.ProjectivitySignature

namespace Negation.Strength

open NaturalLogic

@[simp]
theorem toProjectivitySignature_le_toProjectivitySignature {s t : Strength} :
    s.toProjectivitySignature ≤ t.toProjectivitySignature ↔ t ≤ s := by
  simpa using (ProjectivitySignature.coe_le_negationStrength_iff
    (σ := s.toProjectivitySignature) (s := t)).symm

theorem toProjectivitySignature_antitone : Antitone toProjectivitySignature :=
  fun _ _ h ↦ toProjectivitySignature_le_toProjectivitySignature.2 h

/-- The strengths form a chain among the signatures in reverse. -/
def toProjectivitySignatureEmbedding : Strengthᵒᵈ ↪o ProjectivitySignature :=
  .ofMapLEIff (fun s ↦ s.ofDual.toProjectivitySignature)
    fun _ _ ↦ toProjectivitySignature_le_toProjectivitySignature

@[simp] theorem toProjectivitySignatureEmbedding_apply (s : Strengthᵒᵈ) :
    toProjectivitySignatureEmbedding s = s.ofDual.toProjectivitySignature := rfl

end Negation.Strength

namespace Negation

open NaturalLogic Strength

/-- Between Boolean algebras, an anti-additive map commutes with complement exactly when it
sends `⊤` to `⊥`, sends meets to joins, and sends `⊥` to `⊤`. -/
private theorem map_compl_iff {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β] {f : α → β}
    (h : ∀ p q, f (p ⊔ q) = f p ⊓ f q) :
    (∀ x, f xᶜ = (f x)ᶜ) ↔ f ⊤ = ⊥ ∧ (∀ p q, f (p ⊓ q) = f p ⊔ f q) ∧ f ⊥ = ⊤ := by
  refine ⟨fun hc ↦ ?_, fun ⟨ht, hm, hb⟩ x ↦ ?_⟩
  · have ht : f ⊤ = ⊥ := by rw [← sup_compl_eq_top (x := ⊥), h, hc, inf_compl_self]
    refine ⟨ht, fun p q ↦ ?_, by rw [← compl_top, hc, ht, compl_bot]⟩
    rw [← compl_compl (p ⊓ q), compl_inf, hc, h, hc, hc, compl_inf, compl_compl, compl_compl]
  · exact (IsCompl.of_eq (by rw [← h, compl_sup_eq_top, ht])
      (by rw [← hm, compl_inf_eq_bot, hb])).eq_compl

/-- A map in the class of the signature of a strength has the strength. -/
theorem HasStrength.of_toProjectivitySignature {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β]
    {s : Strength} {f : α → β} (h : s.toProjectivitySignature.HoldsFor f) : HasStrength f s := by
  cases s
  · exact ProjectivitySignature.holdsFor_anti_iff.1 h
  · exact (ProjectivitySignature.holdsFor_antiAdd_iff.1 h).1
  · obtain ⟨⟨ha, ht⟩, hm, hb⟩ := ProjectivitySignature.holdsFor_antiAddMult_iff.1 h
    exact ⟨ha, (map_compl_iff ha).2 ⟨ht, hm, hb⟩⟩

/-- The antimorphic maps are the maps in the class of the anti-morphism signature. -/
theorem hasStrength_antimorphic_iff_holdsFor {α β : Type*} [BooleanAlgebra α] [BooleanAlgebra β]
    {f : α → β} :
    HasStrength f antimorphic ↔ ProjectivitySignature.antiAddMult.HoldsFor f :=
  ⟨fun h ↦ ProjectivitySignature.holdsFor_antiAddMult_iff.2
      (have hc := (map_compl_iff (f := f) h.1).1 h.2
       ⟨⟨h.1, hc.1⟩, hc.2.1, hc.2.2⟩),
    HasStrength.of_toProjectivitySignature (s := antimorphic)⟩

end Negation
