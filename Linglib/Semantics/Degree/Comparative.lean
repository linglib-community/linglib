module

public import Linglib.Core.Order.StrictBounds
public import Linglib.Semantics.Degree.Basic

/-!
# The comparative

*John is taller than Mary is* says that the degrees to which Mary is tall are properly included in
the degrees to which John is tall. The degree phrase of a comparative may also contain the degree
negation *little*, in *less tall*, which replaces both sets of degrees by their complements. With
the negation as the negative polarity, acting on sets of degrees by complement, the comparative of
polarity `m` holds of a than-clause `S` and a matrix clause `T` when `m • S ⊂ m • T`.

Between the degrees up to `b` and up to `a` the positive comparative says that `b < a` and the
negative that `a < b`. When the than-clause holds the degrees up to some degree in a set `S`, the
positive comparative says that `a` is above every degree in `S`. A polarity on both clauses moves
into the degree phrase. Two extents of one scale stand in a comparative only when they have the same
polarity, on a scale with no greatest degree.

## Main definitions

* `Polarity.Comparative m S T`: the comparative of polarity `m` with the than-clause degrees `S` and
  the matrix degrees `T`.

## Main results

* `Polarity.comparative_positive_lowerClosure`: the comparative with the degrees up to a set holds
  of the degrees above every degree in the set.
* `Polarity.comparative_smul`: a polarity on both clauses moves into the degree phrase.
* `Polarity.eq_of_comparative_smul_Iic`: extents that stand in a comparative have one polarity.

## Implementation notes

The comparative is stated of arbitrary sets of degrees and does not ask that either have a greatest
element. The comparative of the greatest degree of the than-clause is the stronger
max-quantified comparative.

## References

* [heim-2006]
* [buring-2007]
-/

@[expose] public section

open Set

namespace Polarity

variable {D : Type*} {S T : Set D}

/-- The comparative with the polarity `m` in its degree phrase holds of the than-clause degrees `S`
and the matrix degrees `T` when `m • S` is properly included in `m • T`. -/
def Comparative (m : Polarity) (S T : Set D) : Prop := m • S ⊂ m • T

theorem comparative_positive : Comparative .positive S T ↔ S ⊂ T := .rfl

/-- The negative comparative is the positive one with its clauses exchanged. -/
theorem comparative_negative : Comparative .negative S T ↔ T ⊂ S := compl_lt_compl_iff_lt

/-- A polarity on both clauses moves into the degree phrase. -/
theorem comparative_smul (m q : Polarity) :
    Comparative m (q • S) (q • T) ↔ Comparative (m * q) S T := by
  simp only [Comparative, mul_smul]

variable {a b : D}

/-- Between the degrees up to some degree in `S` and the degrees up to `a`, the positive comparative
says that `a` is above every degree in `S`. -/
theorem comparative_positive_lowerClosure [Preorder D] :
    Comparative .positive (lowerClosure S : Set D) (Iic a) ↔ a ∈ strictUpperBounds S := by
  refine comparative_positive.trans ⟨fun h s hs ↦ ?_, fun h ↦ ⟨?_, fun hle ↦ ?_⟩⟩
  · exact lt_iff_le_not_ge.2 ⟨h.1 (subset_lowerClosure hs),
      fun has ↦ h.2 fun _ hd ↦ ⟨s, hs, le_trans hd has⟩⟩
  · rintro _ ⟨s, hs, hd⟩
    exact hd.trans (h hs).le
  · obtain ⟨s, hs, has⟩ := hle (mem_Iic.2 le_rfl)
    exact (h hs).not_ge has

/-- Between the degrees up to `b` and the degrees up to `a`, the positive comparative says that `b`
is below `a`. -/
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
