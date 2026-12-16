module

public import Linglib.Semantics.Polarity.Basic
public import Linglib.Semantics.Quantifier.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.UpperLower.Closure

/-!
# Degree properties

The degree property of an individual, a property of degrees, is the set of degrees to which a
gradable predicate holds of it. A mountain 4,000 m high is 3,000 m high too, so the degree property
of what measures `a` is the set `Set.Iic a` of the degrees up to `a`, and a measure `μ : α → D`
gives the family of degree properties `Set.Iic ∘ μ`. In general a family is any `P : α → Set D`.

A quantifier `Q` over individuals has a degree property too, the degrees `d` such that `Q` holds of
the individuals that have the property to degree `d`. These are the degrees that *some* member of a
set reaches, the union of the members' degree properties, or the degrees that *every* member
reaches, their intersection. The Boolean operations on quantifiers are those on their degrees.

An extent is a degree property closed in one direction. A positive extent is a lower set, as the
degrees an individual reaches are, and a negative extent is an upper set, as the degrees it falls
short of are. The negative polarity acts on sets by complement and the complement of an upper set is
a lower set, so `s` is an extent of polarity `p` when `p • s` is a lower set. On a linear scale a
nonempty extent included in an extent other than the whole scale has the polarity of that extent.

## Main definitions

* `Quantifier.scopeDegrees Q P`: the degrees at which the quantifier `Q` holds of the individuals
  whose degree property contains them.
* `Quantifier.scopeDegreesHom P`: the same, as a homomorphism of complete lattices.
* `Polarity.IsExtent p s`: the set of degrees `s` is an extent of polarity `p`.

## Main results

* `Quantifier.scopeDegrees_dual`: complementing each degree property complements the degrees of the
  dual quantifier.
* `Quantifier.isLowerSet_scopeDegrees`, `Quantifier.isUpperSet_scopeDegrees`: the degrees of a
  monotone quantifier are a lower set and those of an antitone one an upper set.
* `Quantifier.exists_isGreatest_scopeDegrees`: over finitely many individuals the degrees of a
  monotone quantifier have a greatest element, the measure of some individual.
* `Polarity.IsExtent.polarity_eq`: an extent included in another has its polarity.

## Implementation notes

The lemmas about monotone and antitone quantifiers ask only that each degree property be a lower
set. A measured degree property `Iic (μ x)` contains the bottom degree. For a count, the
cardinalities of the pluralities a numeral ranges over, `Iic` is pluralization with the empty sum;
pluralization without it gives `Icc 1 n`, and a collective predicate need give no lower set.

## References

* [heim-2001]
* [kennedy-1999]
* [kennedy-2001]
* [heim-2006]
-/

@[expose] public section

open Quantifier.Det Set

variable {α D : Type*}

/-! ### The degrees of a quantifier -/

namespace Quantifier

section Scope
variable {Q : Quantifier α} {P : α → Set D} {d : D}

/-- The degrees at which `Q` holds of the entities whose degree property contains them, the
degree predicate abstracted over the scope of `Q`. -/
def scopeDegrees (Q : Quantifier α) (P : α → Set D) : Set D := {d | Q {x | d ∈ P x}}

theorem mem_scopeDegrees : d ∈ scopeDegrees Q P ↔ Q {x | d ∈ P x} := Iff.rfl

theorem scopeDegrees_some (R : Set α) (P : α → Set D) :
    scopeDegrees (Det.some R) P = ⋃ x ∈ R, P x := by
  ext
  simp [mem_scopeDegrees, Det.some, Set.Nonempty]

theorem scopeDegrees_every (R : Set α) (P : α → Set D) :
    scopeDegrees (every R) P = ⋂ x ∈ R, P x := by
  ext
  simp [mem_scopeDegrees, every, Set.subset_def]

theorem scopeDegrees_no (R : Set α) (P : α → Set D) :
    scopeDegrees (no R) P = (scopeDegrees (Det.some R) P)ᶜ :=
  Set.ext fun _ ↦ no_iff_not_some

theorem scopeDegrees_preimage {D' : Type*} (f : D' → D) (Q : Quantifier α) (P : α → Set D) :
    scopeDegrees Q (fun x ↦ f ⁻¹' P x) = f ⁻¹' scopeDegrees Q P := rfl

/-! In its quantifier, `scopeDegrees` is a preimage, so it commutes with the Boolean operations:
outer negation complements the degrees, and inner negation complements each entity's degree
property. -/

theorem scopeDegrees_compl (Q : Quantifier α) (P : α → Set D) :
    scopeDegrees Qᶜ P = (scopeDegrees Q P)ᶜ := rfl

theorem scopeDegrees_inf (Q Q' : Quantifier α) (P : α → Set D) :
    scopeDegrees (Q ⊓ Q') P = scopeDegrees Q P ∩ scopeDegrees Q' P := rfl

theorem scopeDegrees_sup (Q Q' : Quantifier α) (P : α → Set D) :
    scopeDegrees (Q ⊔ Q') P = scopeDegrees Q P ∪ scopeDegrees Q' P := rfl

/-- `scopeDegrees` in its quantifier, as a homomorphism of complete lattices. -/
def scopeDegreesHom (P : α → Set D) : CompleteLatticeHom (Quantifier α) (Set D) where
  toFun Q := scopeDegrees Q P
  map_sInf' s := by
    ext d
    simp [mem_scopeDegrees, sInf_apply]
  map_sSup' s := by
    ext d
    simp [mem_scopeDegrees, sSup_apply]

@[simp] theorem scopeDegreesHom_apply (P : α → Set D) (Q : Quantifier α) :
    scopeDegreesHom P Q = scopeDegrees Q P := rfl

theorem scopeDegrees_mono (P : α → Set D) : Monotone (scopeDegrees · P) :=
  OrderHomClass.mono (scopeDegreesHom P)

theorem scopeDegrees_innerNeg (Q : Quantifier α) (P : α → Set D) :
    scopeDegrees Q.innerNeg P = scopeDegrees Q fun x ↦ (P x)ᶜ := by
  ext e
  simp [mem_scopeDegrees, Set.compl_ofPred]

/-- A degree negation below a quantifier is a degree negation above its dual: complementing each
entity's degree property complements the degrees of the dual quantifier. -/
theorem scopeDegrees_dual (Q : Quantifier α) (P : α → Set D) :
    scopeDegrees Q.dual P = (scopeDegrees Q fun x ↦ (P x)ᶜ)ᶜ := by
  rw [← scopeDegrees_innerNeg]
  rfl

end Scope

section Preorder
variable [Preorder D] {Q : Quantifier α} {P : α → Set D}

theorem scopeDegrees_some_Iic (R : Set α) (μ : α → D) :
    scopeDegrees (Det.some R) (Iic ∘ μ) = lowerClosure (μ '' R) := by
  ext d
  simp [mem_scopeDegrees, Det.some, mem_lowerClosure, Set.Nonempty]

theorem scopeDegrees_every_Iic (R : Set α) (μ : α → D) :
    scopeDegrees (every R) (Iic ∘ μ) = lowerBounds (μ '' R) := by
  ext d
  exact (mem_lowerBounds.trans forall_mem_image).symm

theorem isLowerSet_scopeDegrees (hQ : Monotone Q) (hP : ∀ x, IsLowerSet (P x)) :
    IsLowerSet (scopeDegrees Q P) :=
  fun _ _ h hd ↦ hQ (fun x hx ↦ hP x h hx) hd

theorem isUpperSet_scopeDegrees (hQ : Antitone Q) (hP : ∀ x, IsLowerSet (P x)) :
    IsUpperSet (scopeDegrees Q P) :=
  fun _ _ h hd ↦ hQ (fun x hx ↦ hP x h hx) hd

/-- Under an antitone quantifier, negation, *at most n* or *refuse*, the degree set has no
maximum on a scale without a top, so the high-scope reading is a presupposition failure. -/
theorem not_isGreatest_scopeDegrees [NoMaxOrder D] (hQ : Antitone Q)
    (hP : ∀ x, IsLowerSet (P x)) : ¬ ∃ m, IsGreatest (scopeDegrees Q P) m :=
  fun ⟨_, hm⟩ ↦ (isUpperSet_scopeDegrees hQ hP).not_bddAbove ⟨_, hm.1⟩ hm.bddAbove

theorem scopeDegrees_eq_Iic (hQ : Monotone Q) (hP : ∀ x, IsLowerSet (P x)) {m : D}
    (hm : IsGreatest (scopeDegrees Q P) m) : scopeDegrees Q P = Iic m :=
  (mem_upperBounds_iff_subset_Iic.1 hm.2).antisymm
    ((isLowerSet_scopeDegrees hQ hP).Iic_subset hm.1)

end Preorder

section LinearOrder
variable [LinearOrder D] {Q Q' : Quantifier α} {μ : α → D}

theorem exists_isGreatest_scopeDegrees [Finite α] (hQ : Monotone Q) (hQ₀ : ¬ Q ⊥)
    (h : (scopeDegrees Q (Iic ∘ μ)).Nonempty) :
    ∃ x, IsGreatest (scopeDegrees Q (Iic ∘ μ)) (μ x) := by
  -- every degree of the set lies below a measured degree of the set
  have step : ∀ d ∈ scopeDegrees Q (Iic ∘ μ), ∃ x, d ≤ μ x ∧ μ x ∈ scopeDegrees Q (Iic ∘ μ) := by
    intro d hd
    have : Nonempty {x // d ≤ μ x} :=
      not_isEmpty_iff.1 fun h ↦ hQ₀ (hQ (fun x hx ↦ h.false ⟨x, hx⟩) hd)
    obtain ⟨⟨x₀, hx₀⟩, hmin⟩ := Finite.exists_min fun x : {x // d ≤ μ x} ↦ μ x.1
    exact ⟨x₀, hx₀, hQ (fun x hx ↦ hmin ⟨x, hx⟩) hd⟩
  obtain ⟨d, hd⟩ := h
  obtain ⟨x₀, -, hx₀⟩ := step d hd
  have : Nonempty {x // μ x ∈ scopeDegrees Q (Iic ∘ μ)} := ⟨⟨x₀, hx₀⟩⟩
  obtain ⟨⟨m, hm⟩, hmax⟩ := Finite.exists_max fun x : {x // μ x ∈ scopeDegrees Q (Iic ∘ μ)} ↦ μ x.1
  refine ⟨m, hm, fun d hd ↦ ?_⟩
  obtain ⟨y, hdy, hy⟩ := step d hd
  exact hdy.trans (hmax ⟨y, hy⟩)

/-- Under the meet of a quantifier with an antitone one, *exactly n* as *at least n* and *at
most n*, the maximum of the degree set, when defined, is that of the other conjunct, so
high-scope *exactly two girls are taller than t* means *at least two*. -/
theorem isGreatest_scopeDegrees_of_inf {P : α → Set D} (hQ' : Antitone Q')
    (hP : ∀ x, IsLowerSet (P x)) {m : D} (h : IsGreatest (scopeDegrees (Q ⊓ Q') P) m) :
    IsGreatest (scopeDegrees Q P) m :=
  ⟨h.1.1, fun _ hd ↦ le_of_not_gt fun hmd ↦
    (h.2 ⟨hd, hQ' (fun x hx ↦ hP x hmd.le hx) h.1.2⟩).not_gt hmd⟩

theorem isGLB_compl_scopeDegrees [DenselyOrdered D] {P : α → Set D} (hQ : Monotone Q)
    (hP : ∀ x, IsLowerSet (P x)) {m : D} (hm : IsGreatest (scopeDegrees Q P) m) :
    IsGLB (scopeDegrees Q P)ᶜ m := by
  rw [scopeDegrees_eq_Iic hQ hP hm, compl_Iic]
  exact isGLB_Ioi

theorem isGLB_compl_scopeDegrees_iff [DenselyOrdered D] {P : α → Set D} (hQ : Monotone Q)
    (hP : ∀ x, IsLowerSet (P x)) {m : D} (h : ∃ m, IsGreatest (scopeDegrees Q P) m) :
    IsGLB (scopeDegrees Q P)ᶜ m ↔ IsGreatest (scopeDegrees Q P) m :=
  let ⟨_, hm'⟩ := h
  ⟨fun hg ↦ hg.unique (isGLB_compl_scopeDegrees hQ hP hm') ▸ hm', isGLB_compl_scopeDegrees hQ hP⟩

end LinearOrder

section CompleteLinearOrder
variable [CompleteLinearOrder D] {μ : α → D}

/-- The supremum of the degrees every member of `R` reaches is the infimum of their measures. -/
theorem sSup_scopeDegrees_every (R : Set α) (μ : α → D) :
    sSup (scopeDegrees (every R) (Iic ∘ μ)) = sInf (μ '' R) := by
  rw [scopeDegrees_every_Iic]
  exact (isGLB_sInf _).isLUB.sSup_eq

/-- The supremum of the degrees some member of `R` reaches is the supremum of their measures. -/
theorem sSup_scopeDegrees_some (R : Set α) (μ : α → D) :
    sSup (scopeDegrees (Det.some R) (Iic ∘ μ)) = sSup (μ '' R) := by
  refine le_antisymm (sSup_le fun d ⟨x, hx, hd⟩ ↦ le_sSup_of_le ⟨x, hx, rfl⟩ hd)
    (sSup_le_sSup ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, le_rfl⟩

end CompleteLinearOrder

end Quantifier

/-! ### Extents -/

namespace Polarity

variable {D : Type*} {p q : Polarity} {s t : Set D} {a b : D}

section Preorder

variable [Preorder D]

/-- A set of degrees is an extent of polarity `p` when it is a lower set for the positive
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
