module

public import Linglib.Semantics.Degree.Basic
public import Linglib.Semantics.Negation.Strength.Hom
public import Linglib.Semantics.Quantifier.Basic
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

open Negation Quantifier

/-- A measure of individuals on a linearly ordered scale, and the individual compared. -/
structure Measured where
  /-- The individuals. -/
  E : Type
  /-- The degrees. -/
  D : Type
  /-- The degrees are linearly ordered. -/
  [ord : LinearOrder D]
  /-- The measure. -/
  μ : E → D
  /-- The individual compared. -/
  x : E

attribute [instance] Measured.ord

/-- The compared individual exceeds every degree of a clause, as a function of the degrees. -/
abbrev exceeds (p : Measured) : Set p.D → Prop := fun Δ ↦ ∀ d ∈ Δ, d < p.μ p.x

/-- The clausal comparative is anti-additive and no stronger. -/
theorem hasStrength_exceeds_iff {s : Negation.Strength} :
    (∀ p, HasStrength (exceeds p) s) ↔ s ≤ .antiAdditive :=
  have hfg (p : Measured) : exceeds p =
      Det.every (Set.Ici (p.μ p.x)) ∘ compl :=
    funext fun _ ↦ propext ⟨fun h _ hd hd' ↦ (h _ hd').not_ge hd,
      fun h _ hd ↦ not_le.1 fun hd' ↦ h hd' hd⟩
  forall_hasStrength_iff_le_antiAdditive_of_not_map_sup
    (g := fun p : Measured ↦ Det.every (Set.Ici (p.μ p.x))) hfg
    (fun p ↦ Det.every_inf (Set.Ici (p.μ p.x)))
    ⟨⟨ℕ, ℕ, id, 0⟩, Det.not_forall_every_sup (a := 0) (b := 1) (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 zero_le_one) zero_ne_one⟩

theorem not_monotone_exceeds : ¬ ∀ p, Monotone (exceeds p) :=
  not_forall.2 ⟨⟨ℕ, ℕ, id, 1⟩, fun h ↦
    lt_irrefl _ (h (bot_le (a := ⊤)) (fun _ hd ↦ hd.elim) 1 (Set.mem_univ 1))⟩

end Degree
