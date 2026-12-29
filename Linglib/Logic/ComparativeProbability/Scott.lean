module

public import Linglib.Core.LinearAlgebra.Matrix.Motzkin
public import Linglib.Core.MeasureTheory.Measure.Dirac
public import Linglib.Logic.ComparativeProbability.Cancellation
public import Linglib.Logic.ComparativeProbability.Representability
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Scott's theorem

This file proves Scott's theorem: a relation on the subsets of a finite `W` is induced by a
probability measure iff `W` is strictly more likely than `∅`, every set is at least as likely as
`∅`, any two sets compare, and cancellation holds. Without the first two conditions, totality and
cancellation characterize the orders of weightings of the atoms whose weights may be negative.

Measures satisfy cancellation because balanced families of measurable sets have the same total
measure, on any measurable space. For the converse, each comparison that fails is refuted by a
weighting of the atoms that respects every comparison that holds, and for a total relation the sum
of these weightings induces the relation.

## Main results

* `MeasureTheory.sum_measure_eq_of_balanced`: balanced families have equal total measure.
* `MeasureTheory.Measure.cancellation`, `ComparativeProbability.Representable.cancellation`: the
  order a finite measure induces satisfies cancellation.
* `MeasureTheory.Measure.not_asymmRel_of_balanced`: a balanced family of comparisons is never
  satisfied with one strict.
* `ComparativeProbability.GeneralizedCancellation.exists_weights_lt`: a comparison that fails is
  refuted by a weighting of the atoms that respects every comparison that holds.
* `ComparativeProbability.Cancellation.exists_weights`: a total relation satisfying cancellation
  is the order of a weighting of the atoms.
* `ComparativeProbability.Cancellation.representable`: the weighting normalized to a probability
  measure.
* `ComparativeProbability.exists_weights_iff`: totality and cancellation characterize the orders
  of weightings.
* `ComparativeProbability.representable_iff`: Scott's theorem.
* `ComparativeProbability.representable_iff_cancellation`: Scott's theorem for a qualitative
  probability.

## Implementation notes

The separation step is Motzkin's transposition theorem for the integer matrix with a row
`1_X - 1_Y` for each comparison `X ≿ Y` that holds and one strict row `1_B - 1_A` for the comparison
`A ≿ B` that fails. A rational solution is the weighting. The alternative is a list of valid
comparisons, with repetitions, that is balanced against some number of copies of `(B, A)`, from
which generalized cancellation concludes `A ≿ B`.

## References

* [scott-1964]
* [kraft-pratt-seidenberg-1959]
-/

@[expose] public section

namespace ComparativeProbability

variable {W : Type*}

/-! ### Measures satisfy cancellation -/

section

open MeasureTheory

variable [MeasurableSpace W] (μ : Measure W) {ι : Type*} [Fintype ι] {A B : ι → Set W}

/-- Balanced families of measurable sets have equal total measure. -/
theorem _root_.MeasureTheory.sum_measure_eq_of_balanced (hA : ∀ i, MeasurableSet (A i))
    (hB : ∀ i, MeasurableSet (B i))
    (hbal : ∑ i, (A i).indicator 1 = ∑ i, (B i).indicator (1 : W → ℕ)) :
    ∑ i, μ (A i) = ∑ i, μ (B i) := by
  have key {C : ι → Set W} (hC : ∀ i, MeasurableSet (C i)) :
      ∑ i, μ (C i) = ∫⁻ s, ((∑ i, (C i).indicator (1 : W → ℕ)) s : ℕ) ∂μ := by
    simp_rw [← lintegral_indicator_one (hC _)]
    rw [← lintegral_finsetSum _ fun i _ ↦ measurable_one.indicator (hC i)]
    exact lintegral_congr fun s ↦ by simp [Set.indicator]
  rw [key hA, key hB, hbal]

variable [DiscreteMeasurableSpace W] [IsFiniteMeasure μ]

private lemma sum_measureReal_eq_of_balanced
    (hbal : ∑ i, (A i).indicator 1 = ∑ i, (B i).indicator (1 : W → ℕ)) :
    ∑ i, μ.real (A i) = ∑ i, μ.real (B i) := by
  simp_rw [measureReal_def, ← ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ _,
    sum_measure_eq_of_balanced μ (fun _ ↦ .of_discrete) (fun _ ↦ .of_discrete) hbal]

/-- The order a finite measure induces satisfies cancellation, since a balanced pair of families
has equal total measure on its two sides. -/
theorem _root_.MeasureTheory.Measure.cancellation : Cancellation (μ ⁻¹'o (· ≥ ·)) := by
  intro n x y hbal hprem
  have hsum := sum_measureReal_eq_of_balanced μ hbal
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ μ.preimage_ge_iff_real.mp (hprem i)
  rw [μ.preimage_ge_iff_real]
  linarith

/-- In the order a finite measure induces, the comparisons `A i ≿ B i` of a balanced family, every
state lying in as many `A i` as `B i`, cannot all hold with one strict. -/
theorem _root_.MeasureTheory.Measure.not_asymmRel_of_balanced
    (hbal : ∑ i, (A i).indicator 1 = ∑ i, (B i).indicator (1 : W → ℕ))
    (hle : ∀ i, (μ ⁻¹'o (· ≥ ·)) (A i) (B i)) (i : ι) : ¬AsymmRel (μ ⁻¹'o (· ≥ ·)) (A i) (B i) :=
  fun h ↦ (Finset.sum_lt_sum (fun j _ ↦ μ.preimage_ge_iff_real.mp (hle j))
    ⟨i, Finset.mem_univ _, μ.asymmRel_preimage_ge_iff_real.mp h⟩).ne'
    (sum_measureReal_eq_of_balanced μ hbal)

end

/-- A representable relation satisfies cancellation, the soundness half of Scott's theorem. -/
theorem Representable.cancellation [MeasurableSpace W] [DiscreteMeasurableSpace W]
    {r : Set W → Set W → Prop} (h : Representable r) : Cancellation r := by
  obtain ⟨μ, _, rfl⟩ := h
  exact μ.cancellation

/-! ### Weightings of the atoms -/

section Weights

open scoped Classical Matrix
open MeasureTheory

variable [Fintype W] {r : Set W → Set W → Prop}

/-- The comparison a row stands for: `(B, A)` for the strict row, a valid comparison otherwise. -/
private def side (A B : Set W) (o : Option {p : Set W × Set W // r p.1 p.2}) : Set W × Set W :=
  o.elim (B, A) (↑)

/-- `coeffs A B` has a row `1_X - 1_Y` for each comparison `X ≿ Y` and a row `1_B - 1_A`. -/
private noncomputable def coeffs (A B : Set W) :
    Matrix (Option {p : Set W × Set W // r p.1 p.2}) W ℤ :=
  Matrix.of fun o j ↦ (side A B o).1.indicator 1 j - (side A B o).2.indicator 1 j

omit [Fintype W] in
private theorem cast_indicator_one (X : Set W) (j : W) :
    ((X.indicator (1 : W → ℕ) j : ℕ) : ℤ) = X.indicator (1 : W → ℤ) j := by
  by_cases h : j ∈ X <;> simp [h]

/-- Under generalized cancellation a comparison that fails is refuted by a weighting of the atoms
that respects every comparison that holds. -/
theorem GeneralizedCancellation.exists_weights_lt (h : GeneralizedCancellation r) {A B : Set W}
    (hAB : ¬r A B) :
    ∃ x : W → ℚ, (∀ X Y, r X Y → ∑ j, Y.indicator x j ≤ ∑ j, X.indicator x j) ∧
      ∑ j, A.indicator x j < ∑ j, B.indicator x j := by
  rcases Matrix.motzkin_int (coeffs (r := r) A B) {none} with ⟨x, hx, hxS⟩ | ⟨m, hm, o, rfl, hmo⟩
  · have hrow (o) : ((coeffs (r := r) A B).map (↑) *ᵥ x) o =
        ∑ j, (side A B o).1.indicator x j - ∑ j, (side A B o).2.indicator x j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, coeffs, Matrix.of_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : j ∈ (side A B o).1 <;> by_cases h2 : j ∈ (side A B o).2 <;> simp [h1, h2]
    refine ⟨x, fun X Y hXY ↦ ?_, ?_⟩
    · have := hx (some ⟨(X, Y), hXY⟩)
      rw [hrow] at this
      simpa [side] using this
    · have := hxS none rfl
      rw [hrow] at this
      simpa [side] using this
  · refine absurd (h.of_fintype (ι := Σ p : {p : Set W × Set W // r p.1 p.2}, Fin (m (some p)))
      (m none - 1) (fun i ↦ i.1.1.1) (fun i ↦ i.1.1.2) B A (funext fun j ↦ ?_) fun i ↦ i.1.2) hAB
    have hj := congrFun hm j
    simp only [Matrix.vecMul, dotProduct, coeffs, Matrix.of_apply, Fintype.sum_option, side,
      Option.elim_none, Option.elim_some, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib] at hj
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Fintype.sum_sigma,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hmo, smul_eq_mul]
    apply Nat.cast_injective (R := ℤ)
    push_cast [cast_indicator_one]
    linarith

/-- A total relation on the subsets of a finite set that satisfies cancellation is the order of a
weighting of the atoms, whose weights may be negative. -/
theorem Cancellation.exists_weights [Std.Total r] (h : Cancellation r) :
    ∃ x : W → ℚ, ∀ A B, r A B ↔ ∑ j, B.indicator x j ≤ ∑ j, A.indicator x j := by
  -- add up one weighting for each comparison that fails
  choose f hf hlt using fun p : {p : Set W × Set W // ¬r p.1 p.2} ↦
    h.generalizedCancellation.exists_weights_lt p.2
  have hsum (A : Set W) : ∑ j, A.indicator (∑ p, f p) j = ∑ p, ∑ j, A.indicator (f p) j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ A <;> simp [hj]
  refine ⟨∑ p, f p, fun A B ↦ ?_⟩
  rw [hsum, hsum]
  refine ⟨fun hAB ↦ Finset.sum_le_sum fun p _ ↦ hf p A B hAB, fun hle ↦ ?_⟩
  by_contra hAB
  exact hle.not_gt <| Finset.sum_lt_sum
    (fun p _ ↦ hf p B A ((total_of r A B).resolve_left hAB))
    ⟨⟨(A, B), hAB⟩, Finset.mem_univ _, hlt ⟨(A, B), hAB⟩⟩

/-- Nonnegative weights on the atoms of a finite carrier with positive total normalize to a
probability measure. -/
theorem exists_measure_real_eq_sum_indicator_div [MeasurableSpace W] [DiscreteMeasurableSpace W]
    {x : W → ℚ} (hnn : ∀ j, 0 ≤ x j) (hσ : 0 < ∑ j, x j) :
    ∃ μ : Measure W, IsProbabilityMeasure μ ∧ ∀ A : Set W,
      μ.real A = ((∑ j, A.indicator x j : ℚ) : ℝ) / ((∑ j, x j : ℚ) : ℝ) := by
  have hσR : (0 : ℝ) < ∑ j, (x j : ℝ) := by exact_mod_cast hσ
  have hw (j : W) : 0 ≤ (x j : ℝ) / ∑ j, (x j : ℝ) :=
    div_nonneg (by exact_mod_cast hnn j) hσR.le
  have hw1 : ∑ j, (x j : ℝ) / ∑ j, (x j : ℝ) = 1 := by rw [← Finset.sum_div, div_self hσR.ne']
  refine ⟨∑ j, ENNReal.ofReal ((x j : ℝ) / ∑ j, (x j : ℝ)) • Measure.dirac j,
    Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac hw hw1, fun A ↦ ?_⟩
  rw [Measure.finsetSum_ofReal_smul_dirac_real_apply hw]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ A <;> simp [hj]

/-- **Scott's theorem**, hard direction. A qualitative probability on a finite carrier
satisfying cancellation is represented by a probability measure, the normalization of its
weighting of the atoms. -/
theorem Cancellation.representable [MeasurableSpace W] [DiscreteMeasurableSpace W]
    [IsQualitativeProbability r] (h : Cancellation r) :
    Representable r := by
  obtain ⟨x, hx⟩ := h.exists_weights
  have hσ : 0 < ∑ j, x j := by simpa using (hx ∅ Set.univ).not.1 not_rel_empty_univ
  obtain ⟨μ, hμ, hm⟩ := exists_measure_real_eq_sum_indicator_div
    (fun j ↦ by simpa using (hx {j} ∅).1 (rel_empty _)) hσ
  refine ⟨μ, hμ, funext₂ fun A B ↦ propext ?_⟩
  rw [μ.preimage_ge_iff_real, hm, hm, div_le_div_iff_of_pos_right (by exact_mod_cast hσ),
    Rat.cast_le, hx]

end Weights

/-! ### Scott's theorem -/

/-- The order of a weighting of the atoms satisfies cancellation. -/
theorem cancellation_sum_indicator [Fintype W] (x : W → ℚ) :
    Cancellation fun A B : Set W ↦ ∑ j, B.indicator x j ≤ ∑ j, A.indicator x j := by
  intro n a b hbal hprem
  have key (c : Fin (n + 1) → Set W) : ∑ i, ∑ j, (c i).indicator x j =
      ∑ j, ((∑ i, (c i).indicator (1 : W → ℕ)) j : ℚ) * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_apply, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : j ∈ c i <;> simp [h]
  have hsum : ∑ i, ∑ j, (a i).indicator x j = ∑ i, ∑ j, (b i).indicator x j := by
    rw [key a, key b, hbal]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hprem i
  linarith

/-- A relation on the subsets of a finite set is the order of a weighting of the atoms, whose
weights may be negative, iff any two sets compare and cancellation holds. -/
theorem exists_weights_iff [Fintype W] {r : Set W → Set W → Prop} :
    (∃ x : W → ℚ, ∀ A B, r A B ↔ ∑ j, B.indicator x j ≤ ∑ j, A.indicator x j) ↔
      Std.Total r ∧ Cancellation r := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨_, h⟩ ↦ ?_⟩
  · obtain rfl : r = fun A B ↦ _ := funext₂ fun A B ↦ propext (hx A B)
    exact ⟨⟨fun A B ↦ le_total _ _⟩, cancellation_sum_indicator x⟩
  · exact h.exists_weights

/-- **Scott's theorem** for a qualitative probability. -/
theorem representable_iff_cancellation [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    (r : Set W → Set W → Prop) [IsQualitativeProbability r] :
    Representable r ↔ Cancellation r :=
  ⟨Representable.cancellation, fun h ↦ h.representable⟩

/-- **Scott's theorem**. A relation on the subsets of a finite set is induced by a probability
measure iff the whole space is strictly more likely than `∅`, every set is at least as likely
as `∅`, any two sets compare, and cancellation holds ([scott-1964] Theorem 4.1). -/
theorem representable_iff [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W]
    {r : Set W → Set W → Prop} :
    Representable r ↔ IsNontrivial r ∧ (∀ A, r A ∅) ∧ Std.Total r ∧ Cancellation r := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hnn, _, h⟩ ↦ ?_⟩
  · have hc := h.cancellation
    obtain ⟨μ, _, rfl⟩ := h
    exact ⟨inferInstance, rel_empty, inferInstance, hc⟩
  · have := h.isQualitativeProbability hnn
    exact h.representable

end ComparativeProbability
