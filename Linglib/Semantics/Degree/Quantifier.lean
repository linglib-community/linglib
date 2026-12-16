module

public import Linglib.Semantics.Quantifier.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Order.UpperLower.Closure

/-!
# Quantifiers and degrees

A quantifier `Q` over individuals has a set of degrees too, the degrees `d` such that `Q` holds of
the individuals that a gradable predicate holds of to degree `d`. These are the degrees that *some*
member of a set reaches, the union of the members' sets of degrees, or the degrees that *every*
member reaches, their intersection. The Boolean operations on quantifiers are those on their
degrees.

A degree phrase says that the maximum of a set of degrees lies in a set `U`. *Taller than `t`* takes
`U = Set.Ioi t`, *at least `t` tall* takes `Set.Ici t` and *exactly `t` tall* takes `{t}`. Under a
quantifier `Q` over individuals a degree quantifier scopes low, applied to the set of degrees of
each individual, or high, applied to the degrees of `Q`.

Over a monotone quantifier on a finite domain, a degree quantifier at an upper set takes scope
without truth-conditional effect. The exact degree quantifier over *every* names the infimum of the
measures and over *some* their greatest.

## Main definitions

* `Quantifier.scopeDegrees Q P`: the degrees at which the quantifier `Q` holds of the individuals
  whose sets of degrees contain them.
* `Quantifier.scopeDegreesHom P`: the same, as a homomorphism of complete lattices.
* `Quantifier.MaxIn U X`: the greatest element of `X` lies in `U`.
* `Quantifier.LowScope 𝒟 Q P`, `Quantifier.HighScope 𝒟 Q P`: the degree quantifier `𝒟` scopes below
  or above `Q`.

## Main results

* `Quantifier.scopeDegrees_dual`: complementing each individual's degrees complements the degrees of
  the dual quantifier.
* `Quantifier.isLowerSet_scopeDegrees`, `Quantifier.isUpperSet_scopeDegrees`: the degrees of a
  monotone quantifier are a lower set and those of an antitone one an upper set.
* `Quantifier.exists_isGreatest_scopeDegrees`: over finitely many individuals the degrees of a
  monotone quantifier have a greatest element, the measure of some individual.
* `Quantifier.highScope_maxIn_iff_lowScope`: the two scopes are equivalent at an upper set, over a
  monotone quantifier on a finite domain.
* `Quantifier.highScope_maxIn_singleton_every`, `Quantifier.highScope_maxIn_singleton_some`: the
  exact degree quantifier over *every* and *some*.

## Implementation notes

The lemmas about monotone and antitone quantifiers ask only that each set of degrees be a lower set.
The degrees up to a measure, `Iic (μ x)`, contain the bottom degree. For a count, the cardinalities
of the pluralities a numeral ranges over, `Iic` is pluralization with the empty sum; pluralization
without it gives `Icc 1 n`, and a collective predicate need give no lower set.

## References

* [heim-2001]
* [heim-2006]
* [von-stechow-1984]
* [rullmann-1995]
-/

@[expose] public section

open Quantifier.Det Set

variable {α D : Type*}

namespace Quantifier

/-! ### The degrees of a quantifier -/

section Scope
variable {Q : Quantifier α} {P : α → Set D} {d : D}

/-- The degrees at which `Q` holds of the entities whose sets of degrees contain them, the degree
predicate abstracted over the scope of `Q`. -/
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
entity's set of degrees complements the degrees of the dual quantifier. -/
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

/-! ### Scope of degree quantifiers -/

section Scope

/-- A degree quantifier `𝒟` scoping under `Q`, applied to each entity's own set of degrees. -/
def LowScope (𝒟 : Quantifier D) (Q : Quantifier α) (P : α → Set D) : Prop :=
  Q {x | 𝒟 (P x)}

/-- A degree quantifier `𝒟` scoping over `Q`. -/
def HighScope (𝒟 : Quantifier D) (Q : Quantifier α) (P : α → Set D) : Prop :=
  𝒟 (scopeDegrees Q P)

end Scope

section Preorder
variable [Preorder D] {Q : Quantifier α} {P : α → Set D} {μ : α → D} {d : D}

/-- The greatest element of `P` lies in `U`. These are the degree quantifiers of [heim-2001],
*-er than `t`* at `U = Ioi t`, *less than `t`* at `Iio t`, *exactly `δ` -er than `t`* at
`{t + δ}`, and the equative at `Ici t`. -/
def MaxIn (U X : Set D) : Prop := ∃ m ∈ U, IsGreatest X m

theorem maxIn_singleton {X : Set D} {a : D} : MaxIn {a} X ↔ IsGreatest X a := exists_eq_left

/-- At an upper set, the greatest degree of a set lies in it exactly when some degree of the set
does: the positive form of a gradable predicate at a standard. -/
theorem maxIn_iff_inter_nonempty {U X : Set D} {m : D} (hU : IsUpperSet U) (h : IsGreatest X m) :
    MaxIn U X ↔ (X ∩ U).Nonempty :=
  ⟨fun ⟨n, hn, hg⟩ ↦ ⟨n, hg.1, hn⟩, fun ⟨_, hd, hdU⟩ ↦ ⟨m, hU (h.2 hd) hdU, h⟩⟩

end Preorder

section PartialOrder
variable [PartialOrder D] {U P : Set D} {Q : Quantifier α} {μ : α → D}

theorem maxIn_Iic {a : D} : MaxIn U (Iic a) ↔ a ∈ U :=
  ⟨fun ⟨_, hm, h⟩ ↦ h.unique isGreatest_Iic ▸ hm, fun h ↦ ⟨a, h, isGreatest_Iic⟩⟩

theorem maxIn_compl : MaxIn Uᶜ P ↔ (∃ m, IsGreatest P m) ∧ ¬ MaxIn U P :=
  ⟨fun ⟨m, hm, h⟩ ↦ ⟨⟨m, h⟩, fun ⟨_, hm', h'⟩ ↦ hm (h'.unique h ▸ hm')⟩,
    fun ⟨⟨m, h⟩, hn⟩ ↦ ⟨m, fun hm ↦ hn ⟨m, hm, h⟩, h⟩⟩

theorem lowScope_maxIn : LowScope (MaxIn U) Q (Iic ∘ μ) ↔ Q {x | μ x ∈ U} := by
  simp only [LowScope, Function.comp_apply, maxIn_Iic]

theorem lowScope_of_highScope (hQ : Monotone Q) (hU : IsUpperSet U)
    (h : HighScope (MaxIn U) Q (Iic ∘ μ)) : LowScope (MaxIn U) Q (Iic ∘ μ) :=
  let ⟨_, hmU, hm⟩ := h; lowScope_maxIn.2 (hQ (fun _ hx ↦ hU hx hmU) hm.1)

theorem highScope_every_of_lowScope {R : Set α} (hR : ∃ x ∈ R, ∀ y ∈ R, μ x ≤ μ y)
    (h : LowScope (MaxIn U) (every R) (Iic ∘ μ)) : HighScope (MaxIn U) (every R) (Iic ∘ μ) := by
  rw [lowScope_maxIn] at h
  obtain ⟨x₀, hx₀, hmin⟩ := hR
  exact ⟨μ x₀, h hx₀, fun y hy ↦ hmin y hy, fun _ hd ↦ hd hx₀⟩

/-- Over `every R` the greatest degree every `R`-witness reaches is the infimum of their measures.
-/
theorem highScope_maxIn_singleton_every {R : Set α} {m : D} :
    HighScope (MaxIn {m}) (every R) (Iic ∘ μ) ↔ IsGLB (μ '' R) m := by
  rw [HighScope, maxIn_singleton, scopeDegrees_every_Iic]; rfl

/-- Over `some R` the greatest degree some `R`-witness reaches is the greatest of their measures. -/
theorem highScope_maxIn_singleton_some {R : Set α} {m : D} :
    HighScope (MaxIn {m}) (Det.some R) (Iic ∘ μ) ↔ IsGreatest (μ '' R) m := by
  rw [HighScope, maxIn_singleton, scopeDegrees_some_Iic, IsGreatest, upperBounds_lowerClosure]
  exact and_congr_left fun hm ↦
    ⟨fun ⟨_, ha, hma⟩ ↦ hma.antisymm (hm ha) ▸ ha, (subset_lowerClosure ·)⟩

theorem lowScope_some_of_highScope {R : Set α}
    (h : HighScope (MaxIn U) (Det.some R) (Iic ∘ μ)) :
    LowScope (MaxIn U) (Det.some R) (Iic ∘ μ) := by
  obtain ⟨m, hmU, ⟨x, hx, hmx⟩, hub⟩ := h
  exact lowScope_maxIn.2 ⟨x, hx, show μ x ∈ U from hmx.antisymm (hub ⟨x, hx, le_rfl⟩) ▸ hmU⟩

end PartialOrder

section LinearOrder
variable [LinearOrder D] {U : Set D} {Q Q' : Quantifier α} {μ : α → D}

theorem highScope_of_lowScope [Finite α] (hQ : Monotone Q) (hQ₀ : ¬ Q ⊥) (hU : IsUpperSet U)
    (h : LowScope (MaxIn U) Q (Iic ∘ μ)) : HighScope (MaxIn U) Q (Iic ∘ μ) := by
  rw [lowScope_maxIn] at h
  have : Nonempty {x // μ x ∈ U} :=
    not_isEmpty_iff.1 fun h' ↦ hQ₀ (hQ (fun x hx ↦ h'.false ⟨x, hx⟩) h)
  obtain ⟨⟨x₀, hx₀⟩, hmin⟩ := Finite.exists_min fun x : {x // μ x ∈ U} ↦ μ x.1
  have hd₀ : μ x₀ ∈ scopeDegrees Q (Iic ∘ μ) := hQ (fun x hx ↦ hmin ⟨x, hx⟩) h
  obtain ⟨m, hm⟩ := exists_isGreatest_scopeDegrees hQ hQ₀ ⟨_, hd₀⟩
  exact ⟨μ m, hU (hm.2 hd₀) hx₀, hm⟩

/-- Over a monotone quantifier on a finite domain, a degree quantifier at an upper set,
comparative or equative, takes scope without truth-conditional effect. -/
theorem highScope_maxIn_iff_lowScope [Finite α] (hQ : Monotone Q) (hQ₀ : ¬ Q ⊥)
    (hU : IsUpperSet U) : HighScope (MaxIn U) Q (Iic ∘ μ) ↔ LowScope (MaxIn U) Q (Iic ∘ μ) :=
  ⟨lowScope_of_highScope hQ hU, highScope_of_lowScope hQ hQ₀ hU⟩

theorem highScope_maxIn_Iio_iff [Finite α] (hQ : Monotone Q) (hQ₀ : ¬ Q ⊥)
    (hne : (scopeDegrees Q (Iic ∘ μ)).Nonempty) {t : D} :
    HighScope (MaxIn (Iio t)) Q (Iic ∘ μ) ↔ ¬ Q {x | t ≤ μ x} := by
  have h := highScope_maxIn_iff_lowScope (μ := μ) hQ hQ₀ (IsUpperSet.Ici t)
  simp only [lowScope_maxIn, mem_Ici] at h
  rw [← compl_Ici, ← h]
  obtain ⟨x, hx⟩ := exists_isGreatest_scopeDegrees hQ hQ₀ hne
  exact maxIn_compl.trans (and_iff_right ⟨_, hx⟩)

end LinearOrder

end Quantifier
