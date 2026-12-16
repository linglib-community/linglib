/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Set.Image
public import Mathlib.Order.Preorder.Chain

/-!
# Chains of sets  `[UPSTREAM]`

A family of sets `f : β → Set α` is a relation between `β` and `α`, and it can be read from the
other side, as the family that sends `a` to the indices of the sets that contain it. The sets of one
family form a chain exactly when the sets of the other do. Such a relation is a Ferrers relation.

Upstream home: `Mathlib/Order/Preorder/Chain.lean`.

## Main results

* `isChain_range_iff`: the values of a function form a chain exactly when any two of them are
  related.
* `IsChain.not_subset_iff_ssubset`: in a chain of sets, one is not included in another exactly when
  it strictly includes it.
* `isChain_image_iff_isChain_range`: the sets `f b` for `b ∈ s` form a chain exactly when the sets
  `{b ∈ s | a ∈ f b}` do.
-/

@[expose] public section

open Set

variable {α β : Type*}

theorem isChain_range_iff {r : α → α → Prop} [Std.Refl r] {f : β → α} :
    IsChain r (range f) ↔ ∀ x y, r (f x) (f y) ∨ r (f y) (f x) :=
  ⟨fun h x y ↦ h.total (mem_range_self x) (mem_range_self y), by
    rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
    exact h x y⟩

theorem IsChain.not_subset_iff_ssubset {c : Set (Set α)} {s t : Set α} (h : IsChain (· ⊆ ·) c)
    (hs : s ∈ c) (ht : t ∈ c) : ¬ s ⊆ t ↔ t ⊂ s :=
  ⟨fun hst ↦ ⟨(h.total hs ht).resolve_left hst, hst⟩, And.right⟩

/-- The sets of a family with indices in `s` form a chain exactly when the sets of indices at which
the family contains a point do. -/
theorem isChain_image_iff_isChain_range {f : β → Set α} {s : Set β} :
    IsChain (· ⊆ ·) (f '' s) ↔ IsChain (· ⊆ ·) (range fun a ↦ {b ∈ s | a ∈ f b}) := by
  rw [isChain_range_iff]
  refine ⟨fun h x y ↦ ?_, ?_⟩
  · by_contra hn
    obtain ⟨⟨b, ⟨hb, hx⟩, hy⟩, c, ⟨hc, hy'⟩, hx'⟩ := (not_or.1 hn).imp not_subset.1 not_subset.1
    exact (h.total (mem_image_of_mem f hb) (mem_image_of_mem f hc)).elim
      (fun hbc ↦ hx' ⟨hc, hbc hx⟩) fun hcb ↦ hy ⟨hb, hcb hy'⟩
  · rintro h _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ -
    by_contra hn
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := (not_or.1 hn).imp not_subset.1 not_subset.1
    exact (h x y).elim (fun hxy ↦ hy' (hxy ⟨hb, hx⟩).2) fun hyx ↦ hx' (hyx ⟨hc, hy⟩).2

theorem isChain_range_iff_isChain_range {f : β → Set α} :
    IsChain (· ⊆ ·) (range f) ↔ IsChain (· ⊆ ·) (range fun a ↦ {b | a ∈ f b}) := by
  simpa using isChain_image_iff_isChain_range (f := f) (s := univ)
