/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Finset.Sort
import Mathlib.Order.WellFounded

/-!
# The rank of a member of a finite set

The *rank* of a member `c` of a finite set `s` in a linear order is the number of members of `s`
less than `c`. The rank is an order isomorphism from `s` onto `Fin #s`. In `{2, 5, 7}`, for example,
the rank of `5` is `1`.

An injection of a finite type with `n` elements into a linear order likewise numbers the elements by
`Fin n` in the order of their values, and a numbering is determined by the order of the elements.

## Main definitions

* `Finset.rank`: the number of members of a finite set less than a given member.
* `Finset.rankOrderIso`: the rank as an order isomorphism onto `Fin #s`.
* `Fintype.equivFinOfInjective`: the numbering of a finite type by the values of an injection.

## Implementation notes

`Finset.orderIsoOfFin` enumerates a finite set by sorting it with `List.mergeSort`, and its inverse
does not reduce by evaluation. The rank is defined by counting, so that `decide` evaluates it on a
concrete finite set.
-/

@[expose] public section

namespace Finset

variable {α : Type*} [LinearOrder α] (s : Finset α)

/-- The rank of a member of a finite set is the number of members less than it. -/
def rank (c : s) : Fin #s :=
  ⟨#{d ∈ s | d < (c : α)}, card_lt_card (filter_ssubset.2 ⟨c, c.2, lt_irrefl _⟩)⟩

theorem rank_strictMono : StrictMono s.rank := fun c d hcd ↦ by
  have hcd' : (c : α) < d := Subtype.coe_lt_coe.2 hcd
  simp only [rank, Fin.mk_lt_mk]
  exact card_lt_card ((ssubset_iff_of_subset
    (monotone_filter_right _ fun _ _ he ↦ lt_trans he hcd')).2
    ⟨c, mem_filter.2 ⟨c.2, hcd'⟩, by simp⟩)

theorem card_filter_le_coe (c : s) : #{d ∈ s | d ≤ (c : α)} = s.rank c + 1 := by
  rw [rank, ← card_insert_of_notMem (a := (c : α)) (by simp)]
  congr 1
  ext x
  simp only [mem_filter, mem_insert, le_iff_lt_or_eq]
  grind

/-- The rank as an order isomorphism from a finite set onto `Fin #s`. -/
noncomputable def rankOrderIso : s ≃o Fin #s where
  toEquiv := Equiv.ofBijective s.rank
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨s.rank_strictMono.injective, by simp⟩)
  map_rel_iff' := s.rank_strictMono.le_iff_le

@[simp] theorem coe_rankOrderIso : ⇑s.rankOrderIso = s.rank := rfl

theorem symm_rankOrderIso : s.rankOrderIso.symm = s.orderIsoOfFin rfl :=
  Subsingleton.elim _ _

end Finset

section Numbering

variable {α β : Type*} {n : ℕ}

/-- Two numberings that order the elements alike are equal. -/
theorem Equiv.eq_of_forall_lt_imp_lt {e f : α ≃ Fin n} (h : ∀ x y, e x < e y → f x < f y) :
    e = f := by
  have hm : StrictMono (e.symm.trans f) := fun i j hij ↦ h _ _ (by simpa using hij)
  have := (StrictMono.range_inj_of_wellFoundedLT hm strictMono_id).1
    ((e.symm.trans f).surjective.range_eq.trans Set.range_id.symm)
  exact Equiv.ext fun x ↦ by simpa using (congrFun this (e x)).symm

namespace Fintype

variable [LinearOrder β] [Fintype α] {f : α → β}

/-- The numbering of a finite type in the order of the values of an injection. -/
noncomputable def equivFinOfInjective (f : α → β) (hf : Function.Injective f)
    (hn : card α = n) : α ≃ Fin n :=
  let _ : LinearOrder α := LinearOrder.lift' f hf
  (orderIsoFinOfCardEq α hn).symm.toEquiv

@[simp] theorem equivFinOfInjective_lt_iff (hf : Function.Injective f) (hn : card α = n)
    {x y : α} : equivFinOfInjective f hf hn x < equivFinOfInjective f hf hn y ↔ f x < f y :=
  let _ : LinearOrder α := LinearOrder.lift' f hf
  (orderIsoFinOfCardEq α hn).symm.lt_iff_lt

end Fintype

end Numbering
