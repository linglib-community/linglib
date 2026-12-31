/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.UpperLower.Heyting
public import Linglib.Semantics.Situation.Basic
public import Mathlib.Order.Heyting.Regular

/-!
# Persistent propositions

A proposition is persistent if it is true in every situation that has a part in which it is true.
Ordered by entailment, the persistent propositions form a Heyting algebra. The implication `P ⇨ Q`
is true in a situation if `Q` is true in every larger situation in which `P` is, and the negation
`Pᶜ` is true in a situation if `P` is true in no larger one.

If every situation is part of a world, then the double negation `Pᶜᶜ` is true in a situation if `P`
is true in every world of which the situation is part. So a persistent proposition is equal to its
double negation exactly when it is settled by the worlds, and the propositions with this property
correspond to the sets of worlds. Possible-worlds semantics is in this sense the classical part of
situation semantics. Logical consequence between persistent propositions is entailment of the double
negation.

In possibility semantics the propositions equal to their double negation are called regular open,
and a larger situation is a refinement of the smaller one.

## Main definitions

* `Situation.PersistentProposition`: the persistent propositions, ordered by entailment.
* `Situation.regularOrderIso`: the persistent propositions equal to their double negation are the
  sets of worlds.

## Main results

* `Situation.mem_compl_compl_iff`: a double negation is true in a situation when the proposition is
  true in every world of which the situation is part.
* `Situation.follows_iff_sInf_le`: persistent premises imply `Q` exactly when their conjunction
  entails the double negation of `Q`.

## Implementation notes

A persistent proposition is an upper set, but mathlib orders `UpperSet S` by reverse inclusion, and
its Heyting implication is then not the implication of propositions. The lower sets of the dual
order are the same sets ordered by inclusion. A proposition that is not assumed to be persistent
remains a `Set S`, as a set that is not assumed to be open remains a set beside mathlib's `Opens`.

Logical consequence stays defined for arbitrary propositions, since compatibility is stated with the
complement of a proposition, which need not be persistent.

The negation of the algebra is Kratzer's generic negation, which is one reading of a negated
sentence. It is not proposed as the meaning of *not*.

## References

* [A. Kratzer, *An investigation of the lumps of thought* (1989)][kratzer-1989]: persistence,
  logical consequence, and generic negation
* [W. H. Holliday, *Possibility semantics* (2024)][holliday-2024]: the correspondence between
  regular propositions and sets of worlds
-/

@[expose] public section

namespace Situation

open Set OrderDual

/-- The persistent propositions, ordered by entailment. -/
abbrev PersistentProposition (S : Type*) [LE S] := LowerSet Sᵒᵈ

variable {S : Type*} [PartialOrder S] {P Q : PersistentProposition S} {s : S}

/-- Where every situation is part of a world, the double negation of a persistent proposition is
true in a situation exactly when the proposition is true in every world the situation is part of. -/
theorem mem_compl_compl_iff (hS : IsCofinal (worlds S)) :
    toDual s ∈ Pᶜᶜ ↔ ∀ w ∈ worlds S, s ≤ w → toDual w ∈ P := by
  simp only [LowerSet.mem_compl_iff_forall, not_forall, not_not, OrderDual.forall, toDual_le_toDual]
  refine ⟨fun h w hw hsw ↦ ?_, fun h t hst ↦ ?_⟩
  · obtain ⟨u, hu, hP⟩ := h w hsw
    exact (mem_worlds.1 hw).eq_of_le hu ▸ hP
  · obtain ⟨w, hw, htw⟩ := hS t
    exact ⟨w, htw, h w hw (hst.trans htw)⟩

/-- A world makes a persistent proposition true exactly when it makes its negation false. -/
theorem mem_compl_iff_of_mem_worlds (hs : s ∈ worlds S) : toDual s ∈ Pᶜ ↔ toDual s ∉ P :=
  LowerSet.mem_compl_iff_forall.trans
    ⟨fun h ↦ h _ le_rfl, fun h _ ht ↦ (mem_worlds.1 hs).eq_of_le ht ▸ h⟩

theorem isRegular_iff (hS : IsCofinal (worlds S)) : Heyting.IsRegular P ↔
    ∀ s, (∀ w ∈ worlds S, s ≤ w → toDual w ∈ P) → toDual s ∈ P :=
  ⟨fun h _ hs ↦ h.eq ▸ (mem_compl_compl_iff hS).2 hs, fun h ↦ le_antisymm
    (fun s hs ↦ h (ofDual s) ((mem_compl_compl_iff hS).1 hs)) le_compl_compl⟩

/-- Where every situation is part of a world, the persistent propositions equal to their double
negation are the sets of worlds: such a proposition corresponds to the worlds in which it is
true. -/
def regularOrderIso (hS : IsCofinal (worlds S)) :
    Heyting.Regular (PersistentProposition S) ≃o Set (worlds S) where
  toFun P := {w | toDual (w : S) ∈ (P : PersistentProposition S)}
  invFun A := ⟨⟨{s | ∀ w : worlds S, ofDual s ≤ w → w ∈ A},
      fun _ _ h hs w hw ↦ hs w (le_trans h hw)⟩,
    (isRegular_iff hS).2 fun _ h w hw ↦ h w w.2 hw w le_rfl⟩
  left_inv P := Subtype.ext <| LowerSet.ext <| Set.ext fun s ↦
    ⟨fun h ↦ (isRegular_iff hS).1 P.2 (ofDual s) fun w hw hsw ↦ h ⟨w, hw⟩ hsw,
      fun h _ hw ↦ P.1.lower hw h⟩
  right_inv _ := Set.ext fun w ↦ ⟨fun h ↦ h w le_rfl,
    fun h _ hv ↦ Subtype.ext ((mem_worlds.1 w.2).eq_of_le hv) ▸ h⟩
  map_rel_iff' {P Q} := ⟨fun h s hs ↦ (isRegular_iff hS).1 Q.2 (ofDual s) fun w hw hsw ↦
    h (a := ⟨w, hw⟩) (P.1.lower hsw hs), fun h _ hw ↦ h hw⟩

theorem mem_regularOrderIso (hS : IsCofinal (worlds S))
    {P : Heyting.Regular (PersistentProposition S)} {w : worlds S} :
    w ∈ regularOrderIso hS P ↔ toDual (w : S) ∈ (P : PersistentProposition S) := Iff.rfl

/-- Where every situation is part of a world, persistent premises logically imply a persistent
proposition exactly when their conjunction entails its double negation. -/
theorem follows_iff_sInf_le (hS : IsCofinal (worlds S)) {A : Set (PersistentProposition S)} :
    Follows ((fun P : PersistentProposition S ↦ toDual ⁻¹' (P : Set Sᵒᵈ)) '' A) (toDual ⁻¹' Q) ↔
      sInf A ≤ Qᶜᶜ := by
  refine ⟨fun h s hs ↦ (mem_compl_compl_iff (s := ofDual s) hS).2 fun w hw hsw ↦ h ⟨hw, ?_⟩,
    fun h w ⟨hw, hA⟩ ↦ (mem_compl_compl_iff hS).1 (h (LowerSet.mem_sInf_iff.2 fun P hP ↦ ?_)) w hw
      le_rfl⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact P.lower hsw (LowerSet.mem_sInf_iff.1 hs P hP)
  · exact hA _ ⟨P, hP, rfl⟩

end Situation
