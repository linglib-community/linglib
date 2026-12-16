module

public import Linglib.Semantics.Degree.Basic

/-!
# Degree quantifiers

A degree phrase says that the maximum of its degree property lies in a set `U` of degrees. *Taller
than `t`* takes `U = Set.Ioi t`, *at least `t` tall* takes `Set.Ici t` and *exactly `t` tall* takes
`{t}`. Under a quantifier `Q` over individuals a degree quantifier scopes low, applied to the degree
property of each individual, or high, applied to the degrees of `Q`.

Over a monotone quantifier on a finite domain, a degree quantifier at an upper set takes scope
without truth-conditional effect. The exact degree quantifier over *every* names the infimum of the
measures and over *some* their greatest.

## Main definitions

* `Quantifier.MaxIn U X`: the greatest element of `X` lies in `U`.
* `Quantifier.LowScope 𝒟 Q P`, `Quantifier.HighScope 𝒟 Q P`: the degree quantifier `𝒟` scopes below
  or above `Q`.

## Main results

* `Quantifier.highScope_maxIn_iff_lowScope`: the two scopes are equivalent at an upper set, over a
  monotone quantifier on a finite domain.
* `Quantifier.highScope_maxIn_singleton_every`, `Quantifier.highScope_maxIn_singleton_some`: the
  exact degree quantifier over *every* and *some*.

## References

* [heim-2001]
* [von-stechow-1984]
* [rullmann-1995]
-/

@[expose] public section

open Quantifier.Det Set

variable {α D : Type*}

namespace Quantifier

section Scope

/-- A degree quantifier `𝒟` scoping under `Q`, applied to each entity's own degree property. -/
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
does: the positive form of a degree property at a standard. -/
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
