/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.Monotone.Monovary
public import Linglib.Core.Order.SetRel
public import Linglib.Phonology.OptimalityTheory.Correspondence.Basic
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# LINEARITY, CONTIGUITY, and ANCHORING

Some faithfulness constraints read the order of the positions. LINEARITY requires a
correspondence to preserve precedence, CONTIGUITY requires its domain or its range to be an
interval, and ANCHORING requires the first or the last positions of the two structures to
correspond.

LINEARITY is not preserved by composition in general, since coalescence followed by breaking can
reverse precedence. It is preserved when the first correspondence does not coalesce or the second
does not break.

## Main definitions

* `Correspondence.linearityViol`: the inversions of a correspondence.
* `Correspondence.contigIViol`, `Correspondence.contigOViol`: I-CONTIG and O-CONTIG.
* `Correspondence.anchorLViol`, `Correspondence.anchorRViol`: L-ANCHOR and R-ANCHOR.
* `Correspondence.IsFaithful`: no violation of MAX, DEP, INTEGRITY, UNIFORMITY, or LINEARITY.

## Main results

* `Correspondence.linearityViol_eq_zero_iff`: LINEARITY is satisfied when the pairs of the
  correspondence are a chain in the product order.
* `Correspondence.linearityViol_comp_eq_zero`, `Correspondence.linearityViol_comp_le`: LINEARITY of
  a composite.
* `Correspondence.isFaithful_iff_exists_orderIso`: the faithful correspondences are the graphs of
  the order isomorphisms.

## Implementation notes

LINEARITY counts inversions, the pairs of correspondences $x ℜ x'$ and $y ℜ y'$ with $x < y$
and $y' < x'$, so that coalescence and breaking violate UNIFORMITY and INTEGRITY alone. O-CONTIG
is I-CONTIG of the converse.

## References

* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
* [G. Magri, *Idempotency in Optimality Theory* (2018)][magri-2018]
-/

@[expose] public section

namespace OptimalityTheory.Correspondence

open scoped SetRel

variable {ι κ μ : Type*}

/-! ### LINEARITY -/

section Linearity

variable [LinearOrder ι] [LinearOrder κ]

/-- LINEARITY counts the pairs of correspondences `(i₁, j₁)` and `(i₂, j₂)` with `i₁ < i₂` but
`j₂ < j₁`. -/
def linearityViol (R : Correspondence ι κ) : ℕ :=
  ((R ×ˢ R).filter fun xy ↦ xy.1.1 < xy.2.1 ∧ xy.2.2 < xy.1.2).card

/-- A correspondence satisfies LINEARITY exactly when its pairs are totally ordered
componentwise. -/
theorem linearityViol_eq_zero_iff (R : Correspondence ι κ) :
    R.linearityViol = 0 ↔ IsChain (· ≤ ·) R.rel := by
  rw [isChain_iff_monovaryOn, linearityViol, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_product, not_and, not_lt]
  exact ⟨fun h _ ha _ hb ↦ h (x := (_, _)) ⟨ha, hb⟩, fun h _ hab ↦ h hab.1 hab.2⟩

/-- LINEARITY counts the same inversions from either string. -/
@[simp] theorem linearityViol_inv (R : Correspondence ι κ) :
    R.inv.linearityViol = R.linearityViol :=
  Finset.card_bij' (fun x _ ↦ (x.2.swap, x.1.swap)) (fun x _ ↦ (x.2.swap, x.1.swap))
    (by simp +contextual) (by simp +contextual) (by simp) (by simp)

/-- The correspondence of a map satisfies LINEARITY exactly when the map is monotone. -/
theorem linearityViol_eq_zero_iff_of_graph {R : Correspondence ι κ} {f : ι → κ}
    (hf : R.rel = Function.graph f) : R.linearityViol = 0 ↔ Monotone f := by
  rw [linearityViol_eq_zero_iff, hf, isChain_iff_monovaryOn, monotone_iff_forall_lt]
  exact ⟨fun h i i' hlt ↦ h (i := (i, f i)) rfl (j := (i', f i')) rfl hlt,
    fun h ⟨_, _⟩ hi ⟨_, _⟩ hi' hlt ↦ hi ▸ hi' ▸ h hlt⟩

/-- A composite of two correspondences that satisfy LINEARITY satisfies it, provided the first
does not coalesce or the second does not break. -/
theorem linearityViol_comp_eq_zero [Fintype κ] [LinearOrder μ] {R : Correspondence ι κ}
    {S : Correspondence κ μ} (hR : R.linearityViol = 0) (hS : S.linearityViol = 0)
    (h : R.uniformityViol = 0 ∨ S.integrityViol = 0) : (R.comp S).linearityViol = 0 := by
  rw [linearityViol_eq_zero_iff] at *
  rw [uniformityViol_eq_zero_iff, integrityViol_eq_zero_iff] at h
  exact rel_comp R S ▸ hR.relComp hS h

/-- A composite has no more inversions than its first correspondence, provided the second has none
and does not break. -/
theorem linearityViol_comp_le [Fintype κ] [LinearOrder μ] {R : Correspondence ι κ}
    {S : Correspondence κ μ} (hS : S.linearityViol = 0) (hb : S.integrityViol = 0) :
    (R.comp S).linearityViol ≤ R.linearityViol := by
  rw [linearityViol_eq_zero_iff, isChain_iff_monovaryOn] at hS
  refine card_filter_product_comp_le hb fun i j k i' j' k' hk hk' ⟨hi, hlt⟩ ↦ ⟨hi, ?_⟩
  refine lt_of_le_of_ne (not_lt.1 fun hj ↦ hlt.not_ge (hS hk hk' hj)) fun e ↦ hlt.ne ?_
  obtain rfl : j' = j := e
  exact (integrityViol_eq_zero_iff S).1 hb hk' hk

end Linearity

/-! ### CONTIGUITY -/

section ContigI

variable [Fintype ι] [LinearOrder ι]

/-- I-CONTIG is violated once unless the domain of the relation is a contiguous substring of
the first string. -/
def contigIViol (R : Correspondence ι κ) : ℕ :=
  if ∀ i ∈ R.image Prod.fst, ∀ k ∈ R.image Prod.fst, ∀ j, i ≤ j → j ≤ k → j ∈ R.image Prod.fst
  then 0 else 1

theorem contigIViol_eq_zero_iff (R : Correspondence ι κ) :
    R.contigIViol = 0 ↔ R.rel.dom.OrdConnected := by
  rw [Set.ordConnected_def, dom_rel, contigIViol, ite_eq_left_iff]
  simp only [one_ne_zero, imp_false, not_not, Finset.mem_coe, Set.subset_def, Set.mem_Icc, and_imp]

/-- A relation that deletes nothing skips nothing. -/
theorem contigIViol_eq_zero_of_maxViol_eq_zero {R : Correspondence ι κ} (h : R.maxViol = 0) :
    R.contigIViol = 0 :=
  R.contigIViol_eq_zero_iff.2 <| R.maxViol_eq_zero_iff.1 h ▸ Set.ordConnected_univ

end ContigI

section ContigO

variable [Fintype κ] [LinearOrder κ]

/-- O-CONTIG is violated once unless the range of the relation is a contiguous substring of the
second string. -/
def contigOViol (R : Correspondence ι κ) : ℕ :=
  R.inv.contigIViol

@[simp] theorem contigIViol_inv (R : Correspondence ι κ) : R.inv.contigIViol = R.contigOViol := rfl

@[simp] theorem contigOViol_inv (S : Correspondence κ ι) : S.inv.contigOViol = S.contigIViol := by
  rw [contigOViol, inv_inv]

theorem contigOViol_eq_zero_iff (R : Correspondence ι κ) :
    R.contigOViol = 0 ↔ R.rel.cod.OrdConnected := by
  rw [contigOViol, contigIViol_eq_zero_iff, rel_inv, SetRel.dom_inv]

/-- A relation that inserts nothing intrudes nowhere. -/
theorem contigOViol_eq_zero_of_depViol_eq_zero {R : Correspondence ι κ} (h : R.depViol = 0) :
    R.contigOViol = 0 :=
  contigIViol_eq_zero_of_maxViol_eq_zero h

end ContigO

variable [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] {R : Correspondence ι κ}

/-! ### ANCHORING -/

/-- L-ANCHOR is violated once unless the leftmost positions of the two strings correspond. -/
def anchorLViol (R : Correspondence ι κ) : ℕ :=
  if ∀ i j, (∀ k, i ≤ k) → (∀ k, j ≤ k) → (i, j) ∈ R then 0 else 1

/-- R-ANCHOR is violated once unless the rightmost positions of the two strings correspond. -/
def anchorRViol (R : Correspondence ι κ) : ℕ :=
  if ∀ i j, (∀ k, k ≤ i) → (∀ k, k ≤ j) → (i, j) ∈ R then 0 else 1

variable (R) in
theorem anchorLViol_eq_zero_iff :
    R.anchorLViol = 0 ↔ ∀ ⦃i j⦄, IsBot i → IsBot j → i ~[R.rel] j := by
  rw [anchorLViol, ite_eq_left_iff]
  simp only [one_ne_zero, imp_false, not_not]
  exact ⟨fun h i j ↦ h i j, fun h i j ↦ @h i j⟩

variable (R) in
theorem anchorRViol_eq_zero_iff :
    R.anchorRViol = 0 ↔ ∀ ⦃i j⦄, IsTop i → IsTop j → i ~[R.rel] j := by
  rw [anchorRViol, ite_eq_left_iff]
  simp only [one_ne_zero, imp_false, not_not]
  exact ⟨fun h i j ↦ h i j, fun h i j ↦ @h i j⟩

/-! ### Faithfulness as order isomorphism -/

variable (R) in
/-- A correspondence is *faithful* when it has no MAX, DEP, INTEGRITY, UNIFORMITY, or LINEARITY
violation. -/
structure IsFaithful : Prop where
  max : R.maxViol = 0
  dep : R.depViol = 0
  integrity : R.integrityViol = 0
  uniformity : R.uniformityViol = 0
  linearity : R.linearityViol = 0

/-- With no UNIFORMITY or LINEARITY violation either, the map is an order embedding: UNIFORMITY
rules out collisions and LINEARITY inversions. -/
theorem exists_orderEmbedding_rel_eq_graph (hmax : R.maxViol = 0) (hint : R.integrityViol = 0)
    (huni : R.uniformityViol = 0) (hlin : R.linearityViol = 0) :
    ∃ f : ι ↪o κ, R.rel = Function.graph f := by
  obtain ⟨f, hf⟩ := exists_rel_eq_graph hmax hint
  rw [uniformityViol_eq_zero_iff, hf] at huni
  exact ⟨.ofStrictMono f <| ((linearityViol_eq_zero_iff_of_graph hf).1 hlin).strictMono_of_injective
    fun _ _ h ↦ huni h rfl, hf⟩

/-- A correspondence is faithful exactly when it is the graph of an order isomorphism between
the positions of the two strings. -/
theorem isFaithful_iff_exists_orderIso :
    R.IsFaithful ↔ ∃ e : ι ≃o κ, R.rel = Function.graph e := by
  constructor
  · rintro ⟨hmax, hdep, hint, huni, hlin⟩
    obtain ⟨f, hf⟩ := exists_orderEmbedding_rel_eq_graph hmax hint huni hlin
    rw [depViol_eq_zero_iff, hf] at hdep
    exact ⟨StrictMono.orderIsoOfSurjective f f.strictMono (Set.eq_univ_iff_forall.1 hdep), hf⟩
  · rintro ⟨e, he⟩
    exact ⟨maxViol_eq_zero_of_graph he, depViol_eq_zero_of_graph he e.surjective,
      integrityViol_eq_zero_of_graph he, uniformityViol_eq_zero_of_graph he e.injective,
      (linearityViol_eq_zero_iff_of_graph he).2 e.monotone⟩

theorem IsFaithful.inv (h : R.IsFaithful) : R.inv.IsFaithful :=
  ⟨h.dep, by simpa using h.max, h.uniformity, by simpa using h.integrity,
    by simpa using h.linearity⟩

theorem IsFaithful.contigIViol_eq_zero (h : R.IsFaithful) : R.contigIViol = 0 :=
  contigIViol_eq_zero_of_maxViol_eq_zero h.max

theorem IsFaithful.contigOViol_eq_zero (h : R.IsFaithful) : R.contigOViol = 0 :=
  contigOViol_eq_zero_of_depViol_eq_zero h.dep

theorem IsFaithful.anchorLViol_eq_zero (h : R.IsFaithful) : R.anchorLViol = 0 := by
  obtain ⟨e, he⟩ := isFaithful_iff_exists_orderIso.1 h
  exact R.anchorLViol_eq_zero_iff.2 fun i j hi hj ↦
    he ▸ le_antisymm (e.le_symm_apply.1 (hi _)) (hj _)

theorem IsFaithful.anchorRViol_eq_zero (h : R.IsFaithful) : R.anchorRViol = 0 := by
  obtain ⟨e, he⟩ := isFaithful_iff_exists_orderIso.1 h
  exact R.anchorRViol_eq_zero_iff.2 fun i j hi hj ↦
    he ▸ le_antisymm (hj _) (e.symm_apply_le.1 (hi _))

end OptimalityTheory.Correspondence
