module

public import Linglib.Semantics.Polarity.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.UpperLower.Basic

/-!
# Sets of degrees

A *gradable* predicate is one that holds of an individual to a degree, as *high* does. The degrees
to which it holds of an individual form a set. A mountain 4,000 m high is 3,000 m high too, so
*high* holds of it to every degree up to 4,000 m, and a measure `μ : α → D` gives each individual
`x` the set of degrees `Set.Iic (μ x)`. In general a predicate gives each individual `x` some set of
degrees `P x`, for `P : α → Set D`.

An extent is a set of degrees closed in one direction. A positive extent is a lower set, as the
degrees an individual reaches are, and a negative extent is an upper set, as the degrees it falls
short of are. The negative polarity acts on sets by complement and the complement of an upper set is
a lower set, so `s` is an extent of polarity `p` when `p • s` is a lower set. On a linear scale a
nonempty extent included in an extent other than the whole scale has the polarity of that extent.

## Main definitions

* `Polarity.IsExtent p s`: the set of degrees `s` is an extent of polarity `p`.

## Main results

* `Polarity.IsExtent.polarity_eq`: an extent included in another has its polarity.

## References

* [kennedy-1999]
* [kennedy-2001]
-/

@[expose] public section

namespace Polarity

variable {D : Type*} {p q : Polarity} {s t : Set D} {a b : D}

section Preorder

variable [Preorder D]

/-- A set of degrees is an **extent** of polarity `p` when it is a lower set for the positive
polarity and an upper set for the negative one. -/
def IsExtent (p : Polarity) (s : Set D) : Prop := IsLowerSet (p • s)

theorem isExtent_positive : IsExtent .positive s ↔ IsLowerSet s := .rfl

theorem isExtent_negative : IsExtent .negative s ↔ IsUpperSet s := isLowerSet_compl

theorem isExtent_Iic (a : D) : IsExtent .positive (Set.Iic a) := IsLowerSet.Iic a

theorem isExtent_Ici (a : D) : IsExtent .negative (Set.Ici a) :=
  isExtent_negative.mpr (IsUpperSet.Ici a)

theorem isExtent_smul_Iic (q : Polarity) (a : D) : IsExtent q (q • Set.Iic a) := by
  cases q
  · exact IsLowerSet.Iic a
  · simpa [IsExtent] using IsLowerSet.Iic a

end Preorder

variable [LinearOrder D]

/-- A set that contains everything below one of its points and is convex is a nonempty lower
set: the positive degrees of [kennedy-2001] are the nonempty positive extents. -/
theorem exists_forall_le_mem_iff (hs : s.OrdConnected) :
    (∃ p ∈ s, ∀ q, q ≤ p → q ∈ s) ↔ s.Nonempty ∧ IsExtent .positive s :=
  ⟨fun ⟨p, hp, h⟩ ↦ ⟨⟨p, hp⟩, fun a b hba ha ↦ by
      by_cases hbp : b ≤ p
      · exact h b hbp
      · exact hs.out hp ha ⟨le_of_not_ge hbp, hba⟩⟩,
    fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨p, hp, fun _ hq ↦ h hq hp⟩⟩

/-- On a linear scale, a nonempty extent included in an extent other than the whole scale has
the polarity of that extent. -/
theorem IsExtent.polarity_eq (hs : IsExtent p s) (ht : IsExtent q t) (hne : s.Nonempty)
    (ht' : t ≠ Set.univ) (h : s ⊆ t) : p = q := by
  obtain ⟨a, ha⟩ := hne
  rcases p with _ | _ <;> rcases q with _ | _
  · rfl
  · exact absurd (Set.eq_univ_of_forall fun b ↦ (le_total b a).elim (fun hb ↦ h (hs hb ha))
      fun hb ↦ isExtent_negative.mp ht hb (h ha)) ht'
  · exact absurd (Set.eq_univ_of_forall fun b ↦ (le_total b a).elim (fun hb ↦ ht hb (h ha))
      fun hb ↦ h (isExtent_negative.mp hs hb ha)) ht'
  · rfl

theorem nonempty_smul_Iic [NoMaxOrder D] (q : Polarity) (a : D) : (q • Set.Iic a).Nonempty := by
  cases q
  · exact ⟨a, le_rfl⟩
  · exact (exists_gt a).imp fun _ h ↦ not_le.mpr h

theorem smul_Iic_ne_univ [NoMaxOrder D] (q : Polarity) (a : D) : q • Set.Iic a ≠ Set.univ := by
  cases q
  · exact fun h ↦ (exists_gt a).elim fun d hd ↦ hd.not_ge (h.ge trivial)
  · exact fun h ↦ (h.ge trivial : a ∈ (Set.Iic a)ᶜ) le_rfl

/-- On a scale with no greatest degree, the extents of two measures are included in one another
only if they have the same polarity. -/
theorem eq_of_smul_Iic_subset [NoMaxOrder D] (h : p • Set.Iic a ⊆ q • Set.Iic b) : p = q :=
  (isExtent_smul_Iic p a).polarity_eq (isExtent_smul_Iic q b) (nonempty_smul_Iic p a)
    (smul_Iic_ne_univ q b) h

end Polarity
