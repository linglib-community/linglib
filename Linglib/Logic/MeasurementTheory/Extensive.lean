module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Algebra.Order.Hom.Monoid
public import Linglib.Logic.MeasurementTheory.Invariance

/-!
# Extensive measurement

Quantities that can be added and compared, such as lengths with their differences, form an ordered
group, and a measure of them is an additive, order-preserving, injective map into the reals. By
Hölder's theorem an Archimedean ordered group has such a measure, and any two measures `f` and `g`
of one group differ by a positive factor: `g x = c * f x` for some `0 < c` and every `x`. A measure
is fixed by the choice of a unit, the similarities are the changes of scale of extensive
measurement, and a ratio between two quantities does not depend on the measure.

## Main results

* `OrderAddMonoidHom.exists_pos_forall_eq_mul`: two injective ordered additive homomorphisms of an
  ordered group into the reals differ by a positive factor.
* `MeasurementTheory.exists_mem_similarity_eq_comp`: two additive measures of an ordered group
  differ by a similarity.
* `MeasurementTheory.exists_orderAddMonoidHom_eq_comp`: a similarity carries an additive measure to
  an additive measure.
* `MeasurementTheory.orderAddMonoidHom_apply_eq_mul_iff`: a ratio between two quantities is the same
  under any two additive measures.

## Implementation notes

The quantities are an ordered additive group, the case of Hölder's theorem, to which [krantz-1971]
reduce a closed extensive structure: a weakly ordered set with a concatenation that is associative
only up to equivalence and has no inverses. The group is only assumed linearly ordered, with no
compatibility of the order with addition: an injective measure carries that compatibility back from
the reals.

The uniqueness proof fixes a positive quantity `a` and shows that `f x / f a` is the cut of
rationals `m / n` with `m • a < n • x`, which mentions no measure.

## TODO

* The representation and uniqueness theorems for a closed extensive structure in that sense, by way
  of its group of differences.

## References

* [krantz-1971]
-/

@[expose] public section

open Function

variable {M : Type*} [AddCommGroup M] [LinearOrder M]

namespace OrderAddMonoidHom

private theorem ratCast_lt_div_iff {f : M →+o ℝ} (hf : StrictMono f) {a : M} (ha : 0 < f a)
    (x : M) (q : ℚ) : (q : ℝ) < f x / f a ↔ q.num • a < (q.den : ℤ) • x := by
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [← hf.lt_iff_lt, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast,
    lt_div_iff₀ ha, Rat.cast_def, div_mul_eq_mul_div, div_lt_iff₀ hden, mul_comm (f x)]

/-- Two injective ordered additive homomorphisms of an ordered group into the reals differ by a
positive factor. -/
-- [krantz-1971] Theorem 2.5, p. 53
theorem exists_pos_forall_eq_mul (f g : M →+o ℝ) (hf : Injective f) (hg : Injective g) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, g x = c * f x := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact ⟨1, one_pos, fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero, mul_zero]⟩
  have hfs : StrictMono f := (OrderHomClass.mono f).strictMono_of_injective hf
  have hgs : StrictMono g := (OrderHomClass.mono g).strictMono_of_injective hg
  obtain ⟨a, ha⟩ : ∃ a : M, 0 < a := by
    obtain ⟨b, hb⟩ := exists_ne (0 : M)
    rcases (hfs.injective.ne hb).lt_or_gt with h | h
    · exact ⟨-b, hfs.lt_iff_lt.1 (by simpa using h)⟩
    · exact ⟨b, hfs.lt_iff_lt.1 (by simpa using h)⟩
  have hfa : 0 < f a := by simpa using hfs ha
  have hga : 0 < g a := by simpa using hgs ha
  refine ⟨g a / f a, div_pos hga hfa, fun x ↦ ?_⟩
  have h : g x / g a = f x / f a := eq_of_forall_rat_lt_iff_lt fun q ↦ by
    rw [ratCast_lt_div_iff hgs hga, ratCast_lt_div_iff hfs hfa]
  rw [div_eq_div_iff hga.ne' hfa.ne'] at h
  rw [div_mul_eq_mul_div, eq_div_iff hfa.ne', h, mul_comm]

end OrderAddMonoidHom

namespace MeasurementTheory

/-- A similarity carries an additive measure of an ordered group to an additive measure. -/
-- [krantz-1971] Theorem 2.5, p. 53
theorem exists_orderAddMonoidHom_eq_comp (f : M →+o ℝ) (hf : Injective f) {u : ℝ ≃o ℝ}
    (hu : u ∈ (similarity : Set (ℝ ≃o ℝ))) : ∃ g : M →+o ℝ, Injective g ∧ ⇑g = u ∘ f := by
  obtain ⟨c, hc, hu⟩ := hu
  refine ⟨⟨(AddMonoidHom.mulLeft c).comp (f : M →+ ℝ), fun x y h ↦
    mul_le_mul_of_nonneg_left (OrderHomClass.mono f h) hc.le⟩,
    fun x y h ↦ hf (mul_left_cancel₀ hc.ne' h), funext fun x ↦ (hu (f x)).symm⟩

/-- Two additive measures of an ordered group differ by a similarity. -/
-- [krantz-1971] Theorem 2.5, p. 53
theorem exists_mem_similarity_eq_comp (f g : M →+o ℝ) (hf : Injective f) (hg : Injective g) :
    ∃ u ∈ (similarity : Set (ℝ ≃o ℝ)), ⇑g = u ∘ f := by
  obtain ⟨c, hc, h⟩ := f.exists_pos_forall_eq_mul g hf hg
  exact ⟨OrderIso.mulLeft₀ c hc, ⟨c, hc, fun t ↦ by simp⟩, funext fun x ↦ by simp [h]⟩

/-- A ratio between two quantities is the same under any two additive measures of them, so ratios
are meaningful in extensive measurement. -/
theorem orderAddMonoidHom_apply_eq_mul_iff (f g : M →+o ℝ) (hf : Injective f) (hg : Injective g)
    (x y : M) (n : ℝ) : g x = n * g y ↔ f x = n * f y := by
  obtain ⟨c, hc, h⟩ := f.exists_pos_forall_eq_mul g hf hg
  rw [h, h, mul_left_comm, mul_right_inj' hc.ne']

end MeasurementTheory
