module

public import Mathlib.Order.Concept
public import Linglib.Phonology.Segmental.Basic

/-!
# Natural classes

In Hayes's definition a *natural class* is any complete set of sounds of a language that share the
same value for a feature or set of features, so that /p t k/ are the voiceless stops of English and
not of Persian, which has /q/ as well. The natural class of a feature matrix `d` in an inventory `I`
is the set of the segments of `I` that include `d`.

The natural classes of an inventory are the extents, in the sense of formal concept analysis, of the
relation between its segments and the feature values they bear. A set of segments is therefore a
natural class if and only if it has every segment of the inventory that bears all the values its
members share, and two natural classes meet in a natural class. Ordered by inclusion, the natural
classes form Broe's lattice of representations.

## Main definitions

* `Phonology.Segment.Bears x p`: the segment `x` has the feature value `p`.
* `Phonology.naturalClass d I`: the segments of `I` that include the matrix `d`.
* `Phonology.IsNaturalClass I S`: `S` is an extent of the relation `Segment.Bears` on `I`.

## Main results

* `Phonology.isNaturalClass_iff`: `S ⊆ I` is a natural class of `I` exactly when it has every
  segment of `I` that bears the feature values common to `S`.
* `Phonology.IsNaturalClass.inter`: two natural classes meet in a natural class.
* `Phonology.isNaturalClass_pair_iff`: two segments are a natural class exactly when they are the
  natural class of their meet.
* `Phonology.naturalClass_setFeature_inf`: the meet of two such segments, with a feature on which
  they differ set, has the one with that value as its natural class.

## Implementation notes

No segment bears both values of a feature, so the empty set is a natural class, the bottom of the
lattice.

## References

* [hayes-2009]
* [broe-1993]
-/

@[expose] public section

namespace Phonology

open Order

variable {I S T : Finset Segment} {d x y : Segment} {f : Feature} {v : Bool}

/-- A segment bears a feature value when it is specified for the feature with that value. -/
def Segment.Bears (x : Segment) (p : Feature × Bool) : Prop := x p.1 = some p.2

instance (x : Segment) (p : Feature × Bool) : Decidable (x.Bears p) :=
  inferInstanceAs (Decidable (x p.1 = some p.2))

theorem Segment.le_iff_forall_bears : d ≤ x ↔ ∀ p, d.Bears p → x.Bears p :=
  le_def.trans (Prod.forall (p := fun p ↦ d.Bears p → x.Bears p)).symm

theorem Segment.bears_inf_iff {p : Feature × Bool} :
    (x ⊓ y).Bears p ↔ x.Bears p ∧ y.Bears p := by
  simpa [Bears, specs] using Finset.ext_iff.1 (specs_inf x y) p

/-! ### The natural class of a matrix -/

/-- The natural class of a feature matrix `d` in an inventory `I` is the complete set of
segments of `I` that include `d`. -/
def naturalClass (d : Segment) (I : Finset Segment) : Finset Segment := I.filter (d ≤ ·)

@[simp] theorem mem_naturalClass : x ∈ naturalClass d I ↔ x ∈ I ∧ d ≤ x :=
  Finset.mem_filter

theorem naturalClass_subset (d : Segment) (I : Finset Segment) : naturalClass d I ⊆ I :=
  Finset.filter_subset _ _

theorem naturalClass_mono (d : Segment) : Monotone (naturalClass d) :=
  fun _ _ h ↦ Finset.filter_subset_filter _ h

/-- The natural class of a matrix with one more value is the part of the natural class of the
rest that has that value. -/
theorem naturalClass_setFeature (h : d f = none) (v : Bool) (I : Finset Segment) :
    naturalClass (d.setFeature f v) I = (naturalClass d I).filter (· f = some v) := by
  ext x
  simp only [mem_naturalClass, Finset.mem_filter, Segment.setFeature_le_iff h]
  tauto

/-- When two segments are the natural class of their meet and differ on a feature, setting that
feature on the meet leaves the one with that value: the archisegment of an alternation, with
the alternating feature supplied, picks out one alternant. -/
theorem naturalClass_setFeature_inf (h : naturalClass (x ⊓ y) I = {x, y})
    (hx : x f = some v) (hy : y f = some !v) :
    naturalClass ((x ⊓ y).setFeature f v) I = {x} := by
  have hne : x f ≠ y f := by rw [hx, hy]; cases v <;> decide
  rw [naturalClass_setFeature (Segment.inf_apply_of_ne hne), h, Finset.filter_insert,
    ite_eq_left hx, Finset.filter_singleton, ite_eq_right (by rw [hy]; cases v <;> decide)]
  rfl

/-! ### Natural classes -/

/-- A set of segments is a natural class of the inventory `I` when it is the complete set of
segments of `I` that bear some set of feature values. -/
def IsNaturalClass (I S : Finset Segment) : Prop :=
  S ⊆ I ∧ IsExtent (fun x : I ↦ (x : Segment).Bears) {x | (x : Segment) ∈ S}

theorem IsNaturalClass.subset (h : IsNaturalClass I S) : S ⊆ I := h.1

/-- A set is a natural class exactly when it has every segment of the inventory that bears the
feature values common to its members. -/
theorem isNaturalClass_iff : IsNaturalClass I S ↔
    S ⊆ I ∧ ∀ z ∈ I, (∀ p, (∀ x ∈ S, x.Bears p) → z.Bears p) → z ∈ S := by
  refine and_congr_right fun hS ↦ (isExtent_iff.trans
    ⟨Eq.subset, fun h ↦ h.antisymm (subset_lowerPolar_upperPolar _ _)⟩).trans ?_
  refine Subtype.forall.trans <| forall₂_congr fun z hz ↦ imp_congr_left ?_
  exact forall_congr' fun p ↦ imp_congr_left
    ⟨fun h x hx ↦ h (a := ⟨x, hS hx⟩) hx, fun h x hx ↦ h x hx⟩

instance (I S : Finset Segment) : Decidable (IsNaturalClass I S) :=
  decidable_of_iff _ isNaturalClass_iff.symm

theorem isNaturalClass_naturalClass (d : Segment) (I : Finset Segment) :
    IsNaturalClass I (naturalClass d I) :=
  isNaturalClass_iff.2 ⟨naturalClass_subset d I, fun _ hz h ↦ mem_naturalClass.2
    ⟨hz, Segment.le_iff_forall_bears.2 fun p hp ↦
      h p fun _ hx ↦ Segment.le_iff_forall_bears.1 (mem_naturalClass.1 hx).2 p hp⟩⟩

theorem isNaturalClass_self (I : Finset Segment) : IsNaturalClass I I :=
  isNaturalClass_iff.2 ⟨subset_rfl, fun _ hz _ ↦ hz⟩

/-- Two natural classes meet in a natural class. -/
theorem IsNaturalClass.inter (hS : IsNaturalClass I S) (hT : IsNaturalClass I T) :
    IsNaturalClass I (S ∩ T) :=
  ⟨Finset.inter_subset_left.trans hS.1, by simpa [Set.ofPred_and] using hS.2.inter hT.2⟩

/-- Two segments of an inventory are a natural class of it exactly when they are the natural
class of their meet: an archisegment stands for its two alternants when no third segment has
what the two share. -/
theorem isNaturalClass_pair_iff :
    IsNaturalClass I {x, y} ↔ naturalClass (x ⊓ y) I = {x, y} := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isNaturalClass_naturalClass _ I⟩
  refine Finset.Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ mem_naturalClass.2 ⟨h.1 hz, ?_⟩
  · rw [mem_naturalClass, Segment.le_iff_forall_bears] at hz
    exact (isNaturalClass_iff.1 h).2 z hz.1 fun p hp ↦
      hz.2 p (Segment.bears_inf_iff.2 (by simpa using hp))
  · rcases Finset.mem_insert.1 hz with rfl | hz
    · exact inf_le_left
    · exact Finset.mem_singleton.1 hz ▸ inf_le_right

end Phonology
