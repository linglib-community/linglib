/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.Hierarchy.Realization
public import Linglib.Phonology.Autosegmental.TwoTier

/-!
# Two tiers as a tree

On two tiers, with the autosegments below their slots, a slot bears the labels of the
autosegments linked to it, which is `AR.SurfacesWith` (`mem_melody_twoTier_upper_iff`). A
primitive bears its melody (`melody_primitive`), and a realization by primitives bears at each
slot the melody of its symbol (`melody_prod_map_primitive`), so that taking melodies inverts
realization.

## References

* [goldsmith-1976]
* [jardine-2019]
-/

@[expose] public section

namespace Autosegmental.AR

open Tier

universe u

variable {α β : Type u} {X : AR (TwoTier α β)} {a : α} {j q : ℕ}

/-- The map that sends both tiers to the tier of slots is the parent map of the tiers. -/
theorem isParentMap_lower : Function.IsParentMap (fun _ ↦ lower) lower :=
  .of_iterate_eq 1 fun _ ↦ rfl

/-- The tier of autosegments stands below the tier of slots. -/
instance : PartialOrder Tier := isParentMap_lower.toPartialOrder

instance : DecidableLE Tier := isParentMap_lower.decidableLE

instance : DecidableLT Tier := decidableLTOfDecidableLE

instance : OrderBot Tier := isParentMap_lower.toOrderBot

instance : PredOrder Tier := isParentMap_lower.toPredOrder

theorem dom_twoTier_upper_iff :
    X.Dom (· ⋖ ·) (lower, j) (upper, q) ↔ X.Link upper lower q j := by
  refine (dom_root_iff_exists_link (j := upper) (by decide)).trans
    ⟨fun ⟨p, hp, h⟩ ↦ ?_, fun h ↦ ⟨j, .refl, h.symm⟩⟩
  obtain rfl := (dom_root_root_iff).1 hp
  exact h.symm

/-- On two tiers, a slot bears the labels of the autosegments linked to it. -/
theorem mem_melody_twoTier_upper_iff : a ∈ X.melody j upper ↔ X.SurfacesWith a j := by
  exact mem_melody_iff_exists_dom.trans
    (exists_congr fun _ ↦ and_congr_left fun _ ↦ dom_twoTier_upper_iff)

/-- A primitive bears its melody. -/
theorem melody_primitive {as : List α} {b : β} : (primitive as b).melody 0 upper = as := by
  have h : ((primitive as b).word upper).zipIdx.filter
      (fun x ↦ (primitive as b).Dom (· ⋖ ·) (⊥, 0) (upper, x.2)) =
      ((primitive as b).word upper).zipIdx :=
    List.filter_eq_self.2 fun x hx ↦ decide_eq_true (dom_twoTier_upper_iff.2
      (link_primitive.2 ⟨by simpa using List.snd_lt_of_mem_zipIdx hx, rfl⟩))
  rw [melody, h, List.zipIdx_map_fst]
  rfl

/-- A realization by primitives bears at each slot the labels of the melody of its symbol. -/
theorem mem_melody_prod_map_primitive {S : Type*} (as : S → List α) (b : S → β) {w : List S}
    {k : ℕ} :
    a ∈ (w.map fun s ↦ primitive (as s) (b s)).prod.melody k upper ↔
      ∃ hk : k < w.length, a ∈ as w[k] :=
  (mem_melody_prod_map _ fun _ ↦ rfl).trans
    (exists_congr fun _ ↦ by rw [melody_primitive])

/-- A realization by primitives bears at each slot the melody of its symbol. -/
theorem melody_prod_map_primitive {S : Type*} (as : S → List α) (b : S → β) {w : List S}
    {k : ℕ} (hk : k < w.length) :
    (w.map fun s ↦ primitive (as s) (b s)).prod.melody k upper = as w[k] :=
  (melody_prod_map _ (fun _ ↦ rfl) hk).trans melody_primitive

end Autosegmental.AR
