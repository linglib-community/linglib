/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Vanishing of the product of `1 - f i`

For a family of real numbers with `0 ≤ f i ≤ 1`, the finite products of the `1 - f i` are at most
`exp (-∑ i ∈ s, f i)`, so they tend to zero when `f` is not summable. When `f` is summable and no
factor vanishes, the infinite product is nonzero. The product is therefore zero exactly when some
factor vanishes or `f` is not summable, and the same holds in `ℝ≥0∞` with no hypothesis on `f`.

An antitone sequence `f` in `ℝ≥0∞` with `f 0 = 1` is the product of one minus its relative decreases
`(f n - f (n + 1)) / f n`, so it tends to zero exactly when one of them is one or they have infinite
sum.

## Main results

* `tprod_one_sub_ne_zero_of_summable`: in a complete normed commutative ring, `∏' i, (1 - f i)`
  is nonzero when the `‖f i‖` are summable and no factor is zero.
* `Real.hasProd_one_sub_zero_iff`: for `0 ≤ f i ≤ 1`, the product of the `1 - f i` is zero
  exactly when some `f i = 1` or `f` is not summable.
* `ENNReal.tprod_one_sub_eq_zero_iff`: in `ℝ≥0∞`, `∏' i, (1 - f i) = 0` exactly when some
  `1 ≤ f i` or `∑' i, f i = ∞`.
* `ENNReal.iInf_eq_zero_iff_of_antitone`: an antitone sequence from one tends to zero exactly when
  a relative decrease is one or the relative decreases have infinite sum.

`[UPSTREAM]` candidate for `Mathlib/Analysis/SpecialFunctions/Log/Summable.lean`.
-/

public section

open Filter Finset Topology
open scoped ENNReal NNReal

variable {ι : Type*}

section NormedRing

variable {R : Type*} [NormedCommRing R] [NormOneClass R] [NormMulClass R] [CompleteSpace R]
  {f : ι → R}

theorem tprod_one_sub_ne_zero_of_summable (hf : ∀ i, 1 - f i ≠ 0) (hu : Summable (‖f ·‖)) :
    ∏' i, (1 - f i) ≠ 0 := by
  simpa [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable (f := fun i ↦ -f i)
    (by simpa [sub_eq_add_neg] using hf) (by simpa using hu)

end NormedRing

namespace Real

variable {f : ι → ℝ}

theorem prod_one_sub_le_exp_neg_sum (s : Finset ι) (hf : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, (1 - f i) ≤ exp (-∑ i ∈ s, f i) := by
  rw [← sum_neg_distrib, exp_sum]
  exact prod_le_prod₀ (fun i hi ↦ sub_nonneg.2 (hf i hi)) fun i _ ↦ one_sub_le_exp_neg _

theorem hasProd_one_sub_zero_of_not_summable (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1)
    (hf : ¬Summable f) : HasProd (fun i ↦ 1 - f i) 0 :=
  squeeze_zero (fun _ ↦ prod_nonneg fun i _ ↦ sub_nonneg.2 (h₁ i))
    (fun s ↦ prod_one_sub_le_exp_neg_sum s fun i _ ↦ h₁ i) <|
    tendsto_exp_neg_atTop_nhds_zero.comp <|
      (tendsto_atTop_of_monotone (sum_mono_set_of_nonneg h₀)).resolve_right hf

/-- For `0 ≤ f i ≤ 1`, the product of the `1 - f i` is zero exactly when some factor vanishes or
`f` is not summable. -/
theorem hasProd_one_sub_zero_iff (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1) :
    HasProd (fun i ↦ 1 - f i) 0 ↔ (∃ i, f i = 1) ∨ ¬Summable f := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hc
    exact tprod_one_sub_ne_zero_of_summable (fun i ↦ sub_ne_zero.2 (hc.1 i).symm)
      (by simpa [abs_of_nonneg (h₀ _)] using hc.2) h.tprod_eq
  · rintro (⟨i, hi⟩ | hf)
    · exact hasProd_zero_of_exists_eq_zero ⟨i, by simp [hi]⟩
    · exact hasProd_one_sub_zero_of_not_summable h₀ h₁ hf

end Real

namespace ENNReal

variable {f : ι → ℝ≥0∞} {a : ℝ≥0∞}

theorem hasProd_toReal_iff (hf : ∀ i, f i ≠ ∞) (ha : a ≠ ∞) :
    HasProd (fun i ↦ (f i).toReal) a.toReal ↔ HasProd f a := by
  simp_rw [HasProd, ← toReal_prod]
  exact tendsto_toReal_iff (fun s ↦ prod_ne_top fun i _ ↦ hf i) ha

/-- The product of the `1 - f i` is zero exactly when some factor vanishes or the `f i` have
infinite sum. -/
theorem hasProd_one_sub_zero_iff :
    HasProd (fun i ↦ 1 - f i) 0 ↔ (∃ i, 1 ≤ f i) ∨ ∑' i, f i = ∞ := by
  by_cases! h : ∃ i, 1 ≤ f i
  · simpa [h] using hasProd_zero_of_exists_eq_zero (h.imp fun i ↦ tsub_eq_zero_of_le)
  lift f to ι → ℝ≥0 using fun i ↦ (h i).ne_top
  replace h i : f i < 1 := by simpa using h i
  rw [← hasProd_toReal_iff (fun i ↦ sub_ne_top one_ne_top) zero_ne_top]
  simpa [toReal_sub_of_le, (h _).le, (h _).ne, (h _).not_ge,
    tsum_coe_eq_top_iff_not_summable_coe] using Real.hasProd_one_sub_zero_iff
      (fun i ↦ (f i).coe_nonneg) fun i ↦ mod_cast (h i).le

theorem tprod_one_sub_eq_zero_iff : ∏' i, (1 - f i) = 0 ↔ (∃ i, 1 ≤ f i) ∨ ∑' i, f i = ∞ := by
  rw [← hasProd_one_sub_zero_iff, (multipliable_of_le_one fun _ ↦ tsub_le_self).hasProd_iff]

/-! ### Antitone sequences -/

variable {f : ℕ → ℝ≥0∞}

/-- An antitone sequence is the sum of its successive decreases and its limit. -/
theorem tsum_sub_succ_add_iInf (hf : Antitone f) :
    ∑' n, (f n - f (n + 1)) + ⨅ n, f n = f 0 := by
  have h (n : ℕ) : ∑ i ∈ range n, (f i - f (i + 1)) + f n = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_assoc, tsub_add_cancel_of_le (hf n.le_succ), ih]
  refine tendsto_nhds_unique ((tendsto_nat_tsum _).add (tendsto_atTop_iInf hf)) ?_
  simp_rw [h]
  exact tendsto_const_nhds

/-- An antitone sequence from one tends to zero exactly when a relative decrease is one or the
relative decreases have infinite sum. -/
theorem iInf_eq_zero_iff_of_antitone (hf : Antitone f) (h0 : f 0 = 1) :
    ⨅ n, f n = 0 ↔ (∃ n, (f n - f (n + 1)) / f n = 1) ∨ ∑' n, (f n - f (n + 1)) / f n = ∞ := by
  have htop (n : ℕ) : f n ≠ ∞ := ne_top_of_le_ne_top (h0 ▸ one_ne_top) (hf n.zero_le)
  have h1 (n : ℕ) : (f n - f (n + 1)) / f n ≤ 1 :=
    div_le_of_le_mul (by rw [one_mul]; exact tsub_le_self)
  have hprod (n : ℕ) : f n = ∏ k ∈ range n, (1 - (f k - f (k + 1)) / f k) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [prod_range_succ, ← ih, ENNReal.mul_sub fun _ _ ↦ htop n, mul_one,
        ENNReal.mul_div_cancel' (fun h ↦ by simp [h]) fun h ↦ absurd h (htop n),
        ENNReal.sub_sub_cancel (htop n) (hf n.le_succ)]
  rw [tendsto_nhds_unique (tendsto_atTop_iInf hf) (((multipliable_of_le_one
    fun n ↦ tsub_le_self (a := 1) (b := (f n - f (n + 1)) / f n)).hasProd.tendsto_prod_nat).congr
    fun n ↦ (hprod n).symm), tprod_one_sub_eq_zero_iff]
  simp_rw [(h1 _).ge_iff_eq]

end ENNReal
