module

public import Linglib.Semantics.Quantifier.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.Interval.Set.LinearOrder
public import Mathlib.Order.UpperLower.Closure

/-!
# Quantifiers and degrees

A quantifier `Q` over individuals has a set of degrees, the degrees `d` such that `Q` holds of the
individuals that a gradable predicate holds of to degree `d`. For *some* it is the union of the
individuals' sets of degrees, and for *every* it is their intersection.

A *degree quantifier* says that the maximum of a set of degrees lies in a set `U`, which is
`Set.Ioi t` for *taller than `t`*, `Set.Ici t` for *at least `t` tall*, and `{t}` for *exactly `t`
tall*. Under a quantifier `Q` over individuals a degree quantifier `𝒟` can scope low, in
`Q {x | 𝒟 (P x)}`, where it applies to the degrees of each individual, or high, in
`𝒟 (scopeDegrees Q P)`, where it applies to the degrees of `Q`.

## Main definitions

* `Quantifier.scopeDegrees`: the degrees of a quantifier.
* `Quantifier.scopeDegreesHom`: the same, as a homomorphism of complete lattices.
* `Quantifier.MaxIn`: the degree quantifier at a set of degrees.

## Main results

* `Quantifier.scopeDegrees_dual`: complementing each individual's degrees complements the degrees of
  the dual quantifier.
* `Quantifier.exists_isGreatest_scopeDegrees`: over finitely many individuals the degrees of a
  monotone quantifier have a greatest element, the measure of some individual.
* `Quantifier.maxIn_scopeDegrees_iff`: the two scopes are equivalent at an upper set, over a
  monotone quantifier on a finite domain.

## Implementation notes

The lemmas about monotone and antitone quantifiers ask only that each set of degrees be a lower set.
The degrees up to a measure, `Iic (μ x)`, contain the bottom degree. For a count, the cardinalities
of the pluralities a numeral ranges over, `Iic` is pluralization with the empty sum. Pluralization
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

/-- The degrees of a quantifier `Q` are the degrees `d` such that `Q` holds of the entities whose
sets of degrees contain `d`. -/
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

/-! As a function of the quantifier, `scopeDegrees` is a preimage, so it commutes with the Boolean
operations. -/

theorem scopeDegrees_compl (Q : Quantifier α) (P : α → Set D) :
    scopeDegrees Qᶜ P = (scopeDegrees Q P)ᶜ := rfl

theorem scopeDegrees_inf (Q Q' : Quantifier α) (P : α → Set D) :
    scopeDegrees (Q ⊓ Q') P = scopeDegrees Q P ∩ scopeDegrees Q' P := rfl

theorem scopeDegrees_sup (Q Q' : Quantifier α) (P : α → Set D) :
    scopeDegrees (Q ⊔ Q') P = scopeDegrees Q P ∪ scopeDegrees Q' P := rfl

/-- The map from a quantifier to its degrees is a homomorphism of complete lattices. -/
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

/-- Complementing the degrees of each entity complements the degrees of the dual quantifier, so a
degree negation below a quantifier is a degree negation above its dual. -/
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

/-- On a scale with no greatest degree, the degrees of an antitone quantifier such as *at most `n`*
have no maximum if each entity's degrees form a lower set. The high scope of a degree quantifier
over it is then a presupposition failure. -/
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

/-- If the meet of a quantifier `Q` with an antitone one has a greatest degree, it is the greatest
degree of `Q`. *Exactly two* is the meet of *at least two* and *at most two*, so high-scope *exactly
two girls are taller than `t`* means *at least two*. -/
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

theorem sSup_scopeDegrees_every (R : Set α) (μ : α → D) :
    sSup (scopeDegrees (every R) (Iic ∘ μ)) = sInf (μ '' R) := by
  rw [scopeDegrees_every_Iic]
  exact (isGLB_sInf _).isLUB.sSup_eq

theorem sSup_scopeDegrees_some (R : Set α) (μ : α → D) :
    sSup (scopeDegrees (Det.some R) (Iic ∘ μ)) = sSup (μ '' R) := by
  refine le_antisymm (sSup_le fun d ⟨x, hx, hd⟩ ↦ le_sSup_of_le ⟨x, hx, rfl⟩ hd)
    (sSup_le_sSup ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, le_rfl⟩

end CompleteLinearOrder

/-! ### Scope of degree quantifiers -/

section Preorder
variable [Preorder D] {Q : Quantifier α} {P : α → Set D} {μ : α → D} {d : D}

/-- The **degree quantifier** at `U` holds of a set of degrees `X` if the greatest element of `X`
lies in `U`. In [heim-2001] *-er than `t`* is the degree quantifier at `Ioi t`, *less than `t`* at
`Iio t`, *exactly `δ` -er than `t`* at `{t + δ}`, and the equative at `Ici t`. -/
def MaxIn (U X : Set D) : Prop := ∃ m ∈ U, IsGreatest X m

theorem maxIn_singleton {X : Set D} {a : D} : MaxIn {a} X ↔ IsGreatest X a := exists_eq_left

/-- If `U` is an upper set, the greatest degree of `X` lies in `U` iff some degree of `X` does. -/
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

theorem of_maxIn_scopeDegrees (hQ : Monotone Q) (hU : IsUpperSet U)
    (h : MaxIn U (scopeDegrees Q (Iic ∘ μ))) : Q {x | μ x ∈ U} :=
  let ⟨_, hmU, hm⟩ := h; hQ (fun _ hx ↦ hU hx hmU) hm.1

theorem maxIn_scopeDegrees_every {R : Set α} (hR : ∃ x ∈ R, ∀ y ∈ R, μ x ≤ μ y)
    (h : every R {x | μ x ∈ U}) : MaxIn U (scopeDegrees (every R) (Iic ∘ μ)) := by
  obtain ⟨x₀, hx₀, hmin⟩ := hR
  exact ⟨μ x₀, h hx₀, fun y hy ↦ hmin y hy, fun _ hd ↦ hd hx₀⟩

/-- The greatest degree that every member of `R` reaches is `m` iff `m` is the infimum of their
measures. -/
theorem maxIn_singleton_scopeDegrees_every {R : Set α} {m : D} :
    MaxIn {m} (scopeDegrees (every R) (Iic ∘ μ)) ↔ IsGLB (μ '' R) m := by
  rw [maxIn_singleton, scopeDegrees_every_Iic]; rfl

/-- The greatest degree that some member of `R` reaches is `m` iff `m` is the greatest of their
measures. -/
theorem maxIn_singleton_scopeDegrees_some {R : Set α} {m : D} :
    MaxIn {m} (scopeDegrees (Det.some R) (Iic ∘ μ)) ↔ IsGreatest (μ '' R) m := by
  rw [maxIn_singleton, scopeDegrees_some_Iic, IsGreatest, upperBounds_lowerClosure]
  exact and_congr_left fun hm ↦
    ⟨fun ⟨_, ha, hma⟩ ↦ hma.antisymm (hm ha) ▸ ha, (subset_lowerClosure ·)⟩

theorem some_of_maxIn_scopeDegrees {R : Set α}
    (h : MaxIn U (scopeDegrees (Det.some R) (Iic ∘ μ))) : Det.some R {x | μ x ∈ U} := by
  obtain ⟨m, hmU, ⟨x, hx, hmx⟩, hub⟩ := h
  exact ⟨x, hx, show μ x ∈ U from hmx.antisymm (hub ⟨x, hx, le_rfl⟩) ▸ hmU⟩

end PartialOrder

section LinearOrder
variable [LinearOrder D] {U : Set D} {Q Q' : Quantifier α} {μ : α → D}

theorem maxIn_scopeDegrees [Finite α] (hQ : Monotone Q) (hQ₀ : ¬ Q ⊥) (hU : IsUpperSet U)
    (h : Q {x | μ x ∈ U}) : MaxIn U (scopeDegrees Q (Iic ∘ μ)) := by
  have : Nonempty {x // μ x ∈ U} :=
    not_isEmpty_iff.1 fun h' ↦ hQ₀ (hQ (fun x hx ↦ h'.false ⟨x, hx⟩) h)
  obtain ⟨⟨x₀, hx₀⟩, hmin⟩ := Finite.exists_min fun x : {x // μ x ∈ U} ↦ μ x.1
  have hd₀ : μ x₀ ∈ scopeDegrees Q (Iic ∘ μ) := hQ (fun x hx ↦ hmin ⟨x, hx⟩) h
  obtain ⟨m, hm⟩ := exists_isGreatest_scopeDegrees hQ hQ₀ ⟨_, hd₀⟩
  exact ⟨μ m, hU (hm.2 hd₀) hx₀, hm⟩

/-- Over a finite domain, the two scopes of a degree quantifier at an upper set, such as the
comparative or the equative, are equivalent under a monotone quantifier that is false of the empty
set. -/
theorem maxIn_scopeDegrees_iff [Finite α] (hQ : Monotone Q) (hQ₀ : ¬ Q ⊥)
    (hU : IsUpperSet U) : MaxIn U (scopeDegrees Q (Iic ∘ μ)) ↔ Q {x | μ x ∈ U} :=
  ⟨of_maxIn_scopeDegrees hQ hU, maxIn_scopeDegrees hQ hQ₀ hU⟩

theorem maxIn_Iio_scopeDegrees_iff [Finite α] (hQ : Monotone Q) (hQ₀ : ¬ Q ⊥)
    (hne : (scopeDegrees Q (Iic ∘ μ)).Nonempty) {t : D} :
    MaxIn (Iio t) (scopeDegrees Q (Iic ∘ μ)) ↔ ¬ Q {x | t ≤ μ x} := by
  have h := maxIn_scopeDegrees_iff (μ := μ) hQ hQ₀ (IsUpperSet.Ici t)
  simp only [mem_Ici] at h
  rw [← compl_Ici, ← h]
  obtain ⟨x, hx⟩ := exists_isGreatest_scopeDegrees hQ hQ₀ hne
  exact maxIn_compl.trans (and_iff_right ⟨_, hx⟩)

end LinearOrder

end Quantifier
