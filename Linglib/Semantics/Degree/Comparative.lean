module

public import Linglib.Semantics.Degree.Basic
public import Linglib.Semantics.Negation.Strength.Hom
public import Mathlib.Order.UpperLower.Closure

/-!
# The comparative

*John is taller than Mary is* says that the degrees to which Mary is tall are properly included in
the degrees to which John is tall. The degree phrase of a comparative may also contain the degree
negation *little*, as in *less tall*, which replaces both sets of degrees by their complements. The
negative polarity acts on sets of degrees by complement, so the comparative of polarity `m` holds
of a than-clause `S` and a matrix clause `T` if `m • S ⊂ m • T`.

## Main definitions

* `Polarity.Comparative`: the comparative of a polarity.
* `Degree.exceeds`: an individual measures above every degree of a clause.

## Main results

* `Polarity.comparative_smul`: a polarity on both clauses moves into the degree phrase.
* `Polarity.comparative_positive_lowerClosure`: the comparative with the degrees up to a set holds
  of the degrees above every degree in the set.
* `Polarity.comparative_positive_lowerClosure_lowerClosure`: on a linear scale, some degree of the
  matrix clause is above every degree of the than-clause.
* `Polarity.eq_of_comparative_smul_Iic`: extents that stand in a comparative have one polarity.
* `Degree.hasStrength_exceeds_iff`: the clausal comparative is anti-additive in its clause and no
  stronger.

## Implementation notes

The comparative is stated of arbitrary sets of degrees and does not ask that either have a greatest
element. The comparative of the greatest degree of the than-clause is the stronger
max-quantified comparative.

`Degree.exceeds` also serves for *too … to*, which places an individual above every degree of its
clause.

## References

* [heim-2006]
* [buring-2007]
* [hoeksema-1983]
* [meier-2003]
-/

@[expose] public section

open Set

namespace Polarity

variable {D : Type*} {S T : Set D}

/-- The **comparative** of polarity `m` holds of the than-clause degrees `S` and the matrix degrees
`T` if `m • S` is properly included in `m • T`. -/
def Comparative (m : Polarity) (S T : Set D) : Prop := m • S ⊂ m • T

theorem comparative_positive : Comparative .positive S T ↔ S ⊂ T := .rfl

/-- The negative comparative is the positive one with its clauses exchanged. -/
theorem comparative_negative : Comparative .negative S T ↔ T ⊂ S := compl_lt_compl_iff_lt

/-- A polarity on both clauses can be moved into the degree phrase. -/
theorem comparative_smul (m q : Polarity) :
    Comparative m (q • S) (q • T) ↔ Comparative (m * q) S T := by
  simp only [Comparative, mul_smul]

variable {a b : D}

/-- The positive comparative of the degrees up to some degree in `S` and the degrees up to `a` holds
iff `a` is above every degree in `S`. -/
theorem comparative_positive_lowerClosure [Preorder D] :
    Comparative .positive (lowerClosure S : Set D) (Iic a) ↔ ∀ s ∈ S, s < a := by
  refine comparative_positive.trans ⟨fun h s hs ↦ ?_, fun h ↦ ⟨?_, fun hle ↦ ?_⟩⟩
  · exact lt_iff_le_not_ge.2 ⟨h.1 (subset_lowerClosure hs),
      fun has ↦ h.2 fun _ hd ↦ ⟨s, hs, le_trans hd has⟩⟩
  · rintro _ ⟨s, hs, hd⟩
    exact hd.trans (h s hs).le
  · obtain ⟨s, hs, has⟩ := hle (mem_Iic.2 le_rfl)
    exact (h s hs).not_ge has

/-- On a linear scale, the positive comparative of the degrees up to some degree in `S` and the
degrees up to some degree in `T` holds iff some degree in `T` is above every degree in `S`. -/
theorem comparative_positive_lowerClosure_lowerClosure [LinearOrder D] :
    Comparative .positive (lowerClosure S : Set D) (lowerClosure T) ↔ ∃ t ∈ T, ∀ s ∈ S, s < t := by
  refine comparative_positive.trans ⟨fun h ↦ ?_, fun ⟨t, ht, h⟩ ↦
    (comparative_positive_lowerClosure.2 h).trans_subset ?_⟩
  · obtain ⟨d, ⟨t, ht, hdt⟩, hd⟩ := exists_of_ssubset h
    exact ⟨t, ht, fun s hs ↦ lt_of_not_ge fun hts ↦ hd ⟨s, hs, hdt.trans hts⟩⟩
  · exact fun _ hd ↦ (lowerClosure T).lower hd (subset_lowerClosure ht)

/-- The positive comparative of the degrees up to `b` and the degrees up to `a` holds iff `b < a`.
-/
theorem comparative_positive_Iic [Preorder D] :
    Comparative .positive (Iic b) (Iic a) ↔ b < a :=
  Iic_ssubset_Iic

theorem comparative_negative_Iic [Preorder D] :
    Comparative .negative (Iic b) (Iic a) ↔ a < b :=
  comparative_negative.trans Iic_ssubset_Iic

/-- On a scale with no greatest degree, two extents that stand in a comparative have the same
polarity. -/
theorem eq_of_comparative_smul_Iic [LinearOrder D] [NoMaxOrder D] {m p q : Polarity}
    (h : Comparative m (q • Iic b) (p • Iic a)) : p = q := by
  cases m
  · exact (eq_of_smul_Iic_subset h.subset).symm
  · exact eq_of_smul_Iic_subset (comparative_negative.1 h).subset

end Polarity

/-! ### Strength of negation -/

namespace Degree

open Negation

variable {E D : Type*} [LinearOrder D]

/-- The individual `x` measures above every degree of a clause, as a function of the degrees. -/
abbrev exceeds (μ : E → D) (x : E) : Set D → Prop := fun Δ ↦ ∀ d ∈ Δ, d < μ x

theorem exceeds_sup (μ : E → D) (x : E) (Δ Δ' : Set D) :
    exceeds μ x (Δ ⊔ Δ') = (exceeds μ x Δ ⊓ exceeds μ x Δ') :=
  propext Set.forall_mem_union

/-- The clausal comparative is anti-additive in its clause and no stronger. -/
theorem hasStrength_exceeds_iff {s : Negation.Strength} :
    (∀ (E D : Type) [LinearOrder D] (μ : E → D) (x : E), HasStrength (exceeds μ x) s) ↔
      s ≤ .antiAdditive := by
  refine ⟨fun h ↦ by_contra fun hs ↦ ?_, fun hs _ _ _ μ x ↦
    HasStrength.of_le (t := .antiAdditive) (exceeds_sup μ x) hs⟩
  obtain rfl : s = .antimorphic := by revert hs; cases s <;> decide
  exact Nat.not_lt_zero 1 ((eq_iff_iff.1 ((h ℕ ℕ id 0).2 {0})).2
    (fun h ↦ lt_irrefl 0 (h 0 rfl)) 1 one_ne_zero)

theorem not_monotone_exceeds (μ : E → D) (x : E) : ¬ Monotone (exceeds μ x) := fun h ↦
  lt_irrefl _ (h (Set.empty_subset Set.univ) (fun _ hd ↦ hd.elim) (μ x) (Set.mem_univ _))

end Degree
