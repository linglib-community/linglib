module

public import Linglib.Core.Order.StrictBounds
public import Linglib.Semantics.Degree.Comparative
public import Linglib.Semantics.Degree.Comparison
public import Linglib.Semantics.Degree.Quantifier
public import Mathlib.Order.Completion

/-!
# The max-quantified comparative

The clausal comparative of von Stechow and Rullmann relates the degrees `S` of the than-clause to
the degrees `T` of the matrix clause: `S` has a greatest degree, and some degree of `T` stands in a
comparison to it, *more* at `.gt` and *as* at `.ge`. At these it says that `S` has a greatest degree
and that some degree of `T` bounds `S`, strictly or weakly. When `T` has a greatest degree it is the
degree quantifier of the than-clause below that degree. The matrix degree is existential, so at
`.le` and `.lt` the relation does not compare greatest degrees.

Between lower sets on a linear scale the strict relation is the comparative by inclusion together
with the requirement that the than-clause have a greatest degree. It is also `<` in the
Dedekind–MacNeille completion of the scale, between the principal cut of the greatest degree of `S`
and the cut that `T` generates.

## Main definitions

* `MaxComparative c S T`: the greatest degree of `S` stands in the comparison `c` to some degree of
  `T`.

## Main results

* `maxComparative_gt_iff_comparative`: between lower sets it is the comparative by inclusion.
* `maxComparative_gt_iff_principal_lt`: the strict comparative as a comparison of cuts.

## References

* [von-stechow-1984]
* [rullmann-1995]
* [hoeksema-1983]
* [bhatt-pancheva-2004]
-/

@[expose] public section

open Quantifier.Det Set

variable {α D : Type*}

section MaxComparative
variable [Preorder D] {c c' : Comparison} {R S T : Set D} {a b : D}

/-- The max-quantified comparative under the comparison `c` holds of the than-clause degrees `S`
and the matrix degrees `T` when `S` has a greatest degree `δ` and some degree of `T` stands in
`c` to `δ`. -/
def MaxComparative (c : Comparison) (S T : Set D) : Prop :=
  ∃ δ, IsGreatest S δ ∧ (T ∩ c.interval δ).Nonempty

/-- A max-quantified comparative entails the comparatives with weaker comparisons, the equative
from the strict comparative in particular. -/
theorem MaxComparative.mono (hc : ∀ a b : D, c.Rel a b → c'.Rel a b)
    (h : MaxComparative c S T) : MaxComparative c' S T :=
  let ⟨δ, hδ, d, hd, hr⟩ := h
  ⟨δ, hδ, d, hd, hc _ _ hr⟩

/-- The strict comparative holds when the than-clause has a greatest degree and some matrix
degree lies strictly above every degree of the than-clause. -/
theorem maxComparative_gt_iff :
    MaxComparative .gt S T ↔ (∃ δ, IsGreatest S δ) ∧ (T ∩ strictUpperBounds S).Nonempty :=
  ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨⟨δ, hδ⟩, by rwa [hδ.strictUpperBounds_eq]⟩,
    fun ⟨⟨δ, hδ⟩, h⟩ ↦ ⟨δ, hδ, by rwa [hδ.strictUpperBounds_eq] at h⟩⟩

/-- The equative holds when the than-clause has a greatest degree and some matrix degree is an
upper bound of the than-clause. -/
theorem maxComparative_ge_iff :
    MaxComparative .ge S T ↔ (∃ δ, IsGreatest S δ) ∧ (T ∩ upperBounds S).Nonempty :=
  ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨⟨δ, hδ⟩, by rwa [hδ.upperBounds_eq]⟩,
    fun ⟨⟨δ, hδ⟩, h⟩ ↦ ⟨δ, hδ, by rwa [hδ.upperBounds_eq] at h⟩⟩

theorem MaxComparative.exists_lt (h : MaxComparative .gt S T) (ha : a ∈ S) : ∃ d ∈ T, a < d :=
  let ⟨_, hδ, d, hd, hlt⟩ := h
  ⟨d, hd, (hδ.2 ha).trans_lt hlt⟩

/-- The max-quantified comparative is transitive, so *more P than Q* and *more Q than R* give
*more P than R* with no uniqueness assumption on any of the three sides. -/
theorem MaxComparative.trans (h₁ : MaxComparative .gt S T) (h₂ : MaxComparative .gt R S) :
    MaxComparative .gt R T :=
  let ⟨δ, hδ, _, hd, hlt⟩ := h₂
  let ⟨e, he, hlt'⟩ := h₁.exists_lt hd
  ⟨δ, hδ, e, he, hlt.trans hlt'⟩

@[simp]
theorem maxComparative_singleton : MaxComparative c {b} {a} ↔ c.Rel a b :=
  ⟨fun ⟨_, hδ, _, hd, hr⟩ ↦ mem_singleton_iff.1 hδ.1 ▸ mem_singleton_iff.1 hd ▸ hr,
    fun h ↦ ⟨b, isGreatest_singleton, a, rfl, h⟩⟩

/-- Under unique matrix and than-clause witnesses, the max-quantified comparative compares their
measures directly. -/
theorem maxComparative_image_iff_of_unique {μ : α → D} {P Q : Set α} {xa xb : α} (ha : xa ∈ P)
    (ha' : ∀ x ∈ P, x = xa) (hb : xb ∈ Q) (hb' : ∀ x ∈ Q, x = xb) :
    MaxComparative c (μ '' Q) (μ '' P) ↔ c.Rel (μ xa) (μ xb) := by
  rw [eq_singleton_iff_unique_mem.2 ⟨ha, ha'⟩, eq_singleton_iff_unique_mem.2 ⟨hb, hb'⟩,
    image_singleton, image_singleton, maxComparative_singleton]

/-- When the matrix degrees have a greatest degree `a`, the equative says that the greatest
than-clause degree is at most `a`. -/
theorem maxComparative_ge_iff_maxIn (hT : IsGreatest T a) :
    MaxComparative .ge S T ↔ Quantifier.MaxIn (Iic a) S :=
  ⟨fun ⟨δ, hδ, _, hd, hle⟩ ↦ ⟨δ, hle.trans (hT.2 hd), hδ⟩,
    fun ⟨δ, hle, hδ⟩ ↦ ⟨δ, hδ, a, hT.1, hle⟩⟩

/-- When the matrix degrees have a greatest degree `a`, the strict comparative says that the
greatest than-clause degree is below `a`. -/
theorem maxComparative_gt_iff_maxIn (hT : IsGreatest T a) :
    MaxComparative .gt S T ↔ Quantifier.MaxIn (Iio a) S :=
  ⟨fun ⟨δ, hδ, _, hd, hlt⟩ ↦ ⟨δ, lt_of_lt_of_le hlt (hT.2 hd), hδ⟩,
    fun ⟨δ, hlt, hδ⟩ ↦ ⟨δ, hδ, a, hT.1, hlt⟩⟩

/-- Into a lower set of matrix degrees, the equative is inclusion of a than-clause that has a
greatest degree. -/
theorem maxComparative_ge_iff_subset (hT : IsLowerSet T) :
    MaxComparative .ge S T ↔ (∃ δ, IsGreatest S δ) ∧ S ⊆ T :=
  ⟨fun ⟨δ, hδ, _, hd, hle⟩ ↦ ⟨⟨δ, hδ⟩, fun _ hs ↦ hT ((hδ.2 hs).trans hle) hd⟩,
    fun ⟨⟨δ, hδ⟩, h⟩ ↦ ⟨δ, hδ, δ, h hδ.1, le_rfl⟩⟩

theorem maxComparative_gt_image_iff_of_isGreatest [Preorder α] {μ : α → D} {P Q : Set α}
    {xa xb : α} (ha : IsGreatest P xa) (hμa : MonotoneOn μ P) (hb : IsGreatest Q xb)
    (hμb : MonotoneOn μ Q) : MaxComparative .gt (μ '' Q) (μ '' P) ↔ μ xb < μ xa :=
  (maxComparative_gt_iff_maxIn (hμa.map_isGreatest ha)).trans
    ⟨fun ⟨_, hm, hg⟩ ↦ (hg.2 ⟨xb, hb.1, rfl⟩).trans_lt hm,
      fun h ↦ ⟨_, h, hμb.map_isGreatest hb⟩⟩

end MaxComparative

section MaxComparativePartialOrder
variable [PartialOrder D] {S T : Set D} {a b : D}

@[simp]
theorem maxComparative_ge_Iic_Iic : MaxComparative .ge (Iic b) (Iic a) ↔ b ≤ a := by
  rw [maxComparative_ge_iff_maxIn isGreatest_Iic, Quantifier.maxIn_Iic, mem_Iic]

@[simp]
theorem maxComparative_gt_Iic_Iic : MaxComparative .gt (Iic b) (Iic a) ↔ b < a := by
  rw [maxComparative_gt_iff_maxIn isGreatest_Iic, Quantifier.maxIn_Iic, mem_Iio]

theorem MaxComparative.antisymm (ha : IsGreatest S a) (hb : IsGreatest T b)
    (h₁ : MaxComparative .ge S T) (h₂ : MaxComparative .ge T S) : a = b :=
  let ⟨_, hle, hm⟩ := (maxComparative_ge_iff_maxIn hb).1 h₁
  let ⟨_, hle', hm'⟩ := (maxComparative_ge_iff_maxIn ha).1 h₂
  (hm.unique ha ▸ hle : a ≤ b).antisymm (hm'.unique hb ▸ hle')

end MaxComparativePartialOrder

section MaxComparativeLinearOrder
variable [LinearOrder D] {S T : Set D} {a b : D}

theorem maxComparative_ge_total (ha : IsGreatest S a) (hb : IsGreatest T b) :
    MaxComparative .ge S T ∨ MaxComparative .ge T S :=
  (le_total a b).imp (fun h ↦ ⟨a, ha, b, hb.1, h⟩) fun h ↦ ⟨b, hb, a, ha.1, h⟩

theorem maxComparative_gt_trichotomy (ha : IsGreatest S a) (hb : IsGreatest T b) :
    MaxComparative .gt S T ∨ a = b ∨ MaxComparative .gt T S :=
  (lt_trichotomy a b).imp (fun h ↦ ⟨a, ha, b, hb.1, h⟩) <|
    Or.imp_right fun h ↦ ⟨b, hb, a, ha.1, h⟩

/-- Between lower sets, the strict comparative is the comparative by inclusion of a than-clause that
has a greatest degree. -/
theorem maxComparative_gt_iff_comparative (hS : IsLowerSet S) (hT : IsLowerSet T) :
    MaxComparative .gt S T ↔ (∃ δ, IsGreatest S δ) ∧ Polarity.Comparative .positive S T := by
  refine ⟨fun ⟨δ, hδ, d, hd, hlt⟩ ↦ ⟨⟨δ, hδ⟩, fun _ hs ↦ hT ((hδ.2 hs).trans hlt.le) hd,
    fun h ↦ (hδ.2 (h hd)).not_gt hlt⟩, fun ⟨⟨δ, hδ⟩, h⟩ ↦ ?_⟩
  obtain ⟨d, hd, hdS⟩ := not_subset.1 h.2
  exact ⟨δ, hδ, d, hd, lt_of_not_ge fun hle ↦ hdS (hS hle hδ.1)⟩

end MaxComparativeLinearOrder

/-! ### Set-of-degrees comparative

The S-comparative of [hoeksema-1983] generalizes the point-standard comparative from a single
standard to a degree-set standard. Its extension is `μ ⁻¹' strictUpperBounds Δ`, the entities
measuring above every standard degree, and the binary comparator is its singleton case
(`strictUpperBounds_singleton`). It is the strict max-quantified comparative without the
requirement that the standard have a greatest degree (`maxComparative_gt_iff`). -/

section SetOfDegrees
variable [Preorder D] (μ : α → D) {Δ : Set D}

theorem mem_gtOverSet_iff_subset_Iio (y : α) : y ∈ μ ⁻¹' strictUpperBounds Δ ↔ Δ ⊆ Iio (μ y) :=
  Iff.rfl

theorem gtOverSet_union (Δ Δ' : Set D) :
    μ ⁻¹' strictUpperBounds (Δ ∪ Δ') = μ ⁻¹' strictUpperBounds Δ ∩ μ ⁻¹' strictUpperBounds Δ' :=
  (congrArg (μ ⁻¹' ·) (upperPolar_union (· < ·) Δ Δ')).trans Set.preimage_inter

theorem gtOverSet_eq_singleton_of_isGreatest {m : D} (hm : IsGreatest Δ m) :
    μ ⁻¹' strictUpperBounds Δ = μ ⁻¹' strictUpperBounds {m} := by
  ext y
  simp only [mem_gtOverSet_iff_subset_Iio, singleton_subset_iff, mem_Iio]
  exact ⟨(· hm.1), fun h _ hd ↦ (hm.2 hd).trans_lt h⟩

end SetOfDegrees

/-! ### Comparison in the completion

A set of degrees generates a cut of the scale, `Concept.ofObjects (· ≤ ·) S`, its least upper
bound in the Dedekind–MacNeille completion, and a set with a greatest degree generates the
principal cut of that degree. Comparing two degrees is comparing their principal cuts, along
`DedekindCut.principalEmbedding`, and the strict comparative compares the greatest than-clause
degree with the cut of the matrix degrees. -/

section Cut
open DedekindCut

theorem DedekindCut.ofObjects_eq_principal [PartialOrder D] {S : Set D} {δ : D}
    (h : IsGreatest S δ) : Concept.ofObjects (· ≤ ·) S = principal δ :=
  DedekindCut.ext' <| Set.ext fun _ ↦ ⟨fun hx ↦ hx h.1, fun hx _ hs ↦ (h.2 hs).trans hx⟩

theorem Comparison.rel_principal [PartialOrder D] (c : Comparison) {a b : D} :
    c.Rel (principal a) (principal b) ↔ c.Rel a b :=
  Comparison.rel_map_iff principalEmbedding c

variable [LinearOrder D] {S T : Set D} {a b : D}

/-- On a linear scale the strict comparative holds when the principal cut of the greatest
than-clause degree lies strictly below the cut the matrix degrees generate. -/
theorem maxComparative_gt_iff_principal_lt :
    MaxComparative .gt S T ↔
      ∃ δ, IsGreatest S δ ∧ principal δ < Concept.ofObjects (· ≤ ·) T := by
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ Iff.trans ?_ principal_lt_iff.symm
  exact ⟨fun ⟨t, ht, hlt⟩ ↦ ⟨t, fun _ hu ↦ hu ht, hlt⟩, fun ⟨_, hb, hlt⟩ ↦ by_contra fun hn ↦
    (hb (b := δ) fun t ht ↦ le_of_not_gt fun h ↦ hn ⟨t, ht, h⟩).not_gt hlt⟩

/-- When both sets have a greatest degree, the equative is `≤` of the cuts they generate. -/
theorem maxComparative_ge_iff_ofObjects_le (hS : IsGreatest S b) (hT : IsGreatest T a) :
    MaxComparative .ge S T ↔
      Concept.ofObjects (· ≤ ·) S ≤ Concept.ofObjects (· ≤ ·) T := by
  rw [ofObjects_eq_principal hS, ofObjects_eq_principal hT, principal_le_principal,
    maxComparative_ge_iff_maxIn hT]
  exact ⟨fun ⟨_, hm, h⟩ ↦ h.unique hS ▸ hm, fun h ↦ ⟨b, h, hS⟩⟩

/-- When both sets have a greatest degree, the strict comparative is `<` of the cuts they
generate. -/
theorem maxComparative_gt_iff_ofObjects_lt (hS : IsGreatest S b) (hT : IsGreatest T a) :
    MaxComparative .gt S T ↔
      Concept.ofObjects (· ≤ ·) S < Concept.ofObjects (· ≤ ·) T := by
  rw [ofObjects_eq_principal hS, ofObjects_eq_principal hT, principal_lt_principal,
    maxComparative_gt_iff_maxIn hT]
  exact ⟨fun ⟨_, hm, h⟩ ↦ h.unique hS ▸ hm, fun h ↦ ⟨b, h, hS⟩⟩

end Cut
