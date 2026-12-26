/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Measurable spaces on `Option`, and sums of measurable spaces

A set in a sum `Σ i, X i` of measurable spaces is measurable when its trace on every summand is,
and a function out of the sum is measurable when its restriction to every summand is. Each summand
embeds measurably. When there are countably many summands the product with a further space is the
sum of the products, so a function out of `(Σ i, X i) × β` is measurable when it is measurable on
every `X i × β`.

`Option α` is the sum of `α` and a point. We give it the image of the σ-algebra of `α` under
`some`, in which a set is measurable when its preimage under `some` is, and a function is
measurable when its composite with `some` is.

`[UPSTREAM]` candidates for `Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean` and
`Mathlib/MeasureTheory/MeasurableSpace/Embedding.lean`.

## Main definitions

* `MeasurableEquiv.sigmaProdDistrib`: `(Σ i, X i) × β ≃ᵐ Σ i, X i × β` for a countable index.
* `Option.instMeasurableSpace`: the σ-algebra on `Option α`.
* `MeasurableEquiv.optionEquivSumPUnit`: `Option α ≃ᵐ α ⊕ PUnit`.

## Main results

* `MeasurableEmbedding.sigmaMk`, `MeasurableEmbedding.some`: the summands embed measurably.
* `measurable_sigma_iff`, `measurable_sigma_prod_iff`: measurability out of a sum, and out of the
  product of a countable sum with another space, is checked on each summand.
* `measurable_option_iff`, `measurable_option_prod_iff`: the same for `Option α`.

## Implementation notes

`WithTop α` and `ℕ∞` are synonyms of `Option α` with σ-algebras of their own, the Borel and the
discrete one, which the instance here does not reach.
-/

@[expose] public section

open Function Set

section Sum

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

instance Sum.instMeasurableSingletonClass [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] : MeasurableSingletonClass (α ⊕ β) where
  measurableSet_singleton
    | .inl a => image_singleton ▸ (measurableSet_singleton a).inl_image
    | .inr b => image_singleton ▸ (measurableSet_singleton b).inr_image

instance Sum.instDiscreteMeasurableSpace [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] : DiscreteMeasurableSpace (α ⊕ β) :=
  ⟨fun _ ↦ measurableSet_sum_iff.2 ⟨.of_discrete, .of_discrete⟩⟩

end Sum

section Sigma

variable {ι β γ : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] {_ : MeasurableSpace γ}

theorem measurableSet_sigma_iff {s : Set (Sigma X)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) :=
  MeasurableSpace.measurableSet_iInf

@[fun_prop]
theorem measurable_sigmaMk (i : ι) : Measurable (Sigma.mk i : X i → Sigma X) :=
  fun _ hs ↦ measurableSet_sigma_iff.1 hs i

theorem measurable_sigma_iff {f : Sigma X → γ} : Measurable f ↔ ∀ i, Measurable fun x ↦ f ⟨i, x⟩ :=
  ⟨fun h i ↦ h.comp (measurable_sigmaMk i), fun h _ hs ↦ measurableSet_sigma_iff.2 fun i ↦ h i hs⟩

theorem MeasurableEmbedding.sigmaMk (i : ι) :
    MeasurableEmbedding (Sigma.mk i : X i → Sigma X) where
  injective := sigma_mk_injective
  measurable := measurable_sigmaMk i
  measurableSet_image' s hs := measurableSet_sigma_iff.2 fun j ↦ by
    obtain rfl | h := eq_or_ne i j
    · rwa [preimage_image_eq _ sigma_mk_injective]
    · rw [preimage_image_sigmaMk_of_ne h.symm]
      exact .empty

instance Sigma.instMeasurableSingletonClass [∀ i, MeasurableSingletonClass (X i)] :
    MeasurableSingletonClass (Sigma X) where
  measurableSet_singleton := fun ⟨i, x⟩ ↦ image_singleton ▸
    (MeasurableEmbedding.sigmaMk i).measurableSet_image' (measurableSet_singleton x)

instance Sigma.instDiscreteMeasurableSpace [∀ i, DiscreteMeasurableSpace (X i)] :
    DiscreteMeasurableSpace (Sigma X) :=
  ⟨fun _ ↦ measurableSet_sigma_iff.2 fun _ ↦ .of_discrete⟩

variable [Countable ι] [MeasurableSpace β]

/-- The product of a countable sum of measurable spaces with `β` is the sum of the products. -/
@[simps! apply symm_apply]
def MeasurableEquiv.sigmaProdDistrib : (Σ i, X i) × β ≃ᵐ Σ i, X i × β where
  toEquiv := .sigmaProdDistrib X β
  measurable_toFun s hs := by
    have : Equiv.sigmaProdDistrib X β ⁻¹' s =
        ⋃ i, Prod.map (Sigma.mk i) id '' (Sigma.mk (β := fun i ↦ X i × β) i ⁻¹' s) := by
      ext ⟨⟨i, x⟩, b⟩
      simp only [mem_iUnion, mem_image, Prod.exists]
      refine ⟨fun h ↦ ⟨i, x, b, h, rfl⟩, ?_⟩
      rintro ⟨j, y, c, h, hyc⟩
      obtain ⟨⟨rfl, hx⟩, rfl⟩ := by simpa using hyc
      cases hx
      exact h
    exact this ▸ .iUnion fun i ↦ ((MeasurableEmbedding.sigmaMk i).prodMap .id).measurableSet_image'
      (measurableSet_sigma_iff.1 hs i)
  measurable_invFun := measurable_sigma_iff.2 fun i ↦
    ((measurable_sigmaMk i).comp measurable_fst).prodMk measurable_snd

theorem measurable_sigma_prod_iff {f : (Σ i, X i) × β → γ} :
    Measurable f ↔ ∀ i, Measurable fun p : X i × β ↦ f (⟨i, p.1⟩, p.2) := by
  rw [← (MeasurableEquiv.sigmaProdDistrib (X := X) (β := β)).symm.measurable_comp_iff,
    measurable_sigma_iff]
  rfl

end Sigma

section Option

variable {α β γ : Type*} [MeasurableSpace α] {_ : MeasurableSpace γ}

instance Option.instMeasurableSpace : MeasurableSpace (Option α) := ‹MeasurableSpace α›.map some

theorem measurableSet_option_iff {s : Set (Option α)} :
    MeasurableSet s ↔ MeasurableSet (some ⁻¹' s) :=
  Iff.rfl

theorem measurable_option_iff {f : Option α → γ} : Measurable f ↔ Measurable fun a ↦ f (some a) :=
  Iff.rfl

@[fun_prop]
theorem measurable_some : Measurable (some : α → Option α) := fun _ ↦ id

theorem MeasurableEmbedding.some : MeasurableEmbedding (some : α → Option α) where
  injective := Option.some_injective α
  measurable := measurable_some
  measurableSet_image' s hs := by
    rwa [measurableSet_option_iff, preimage_image_eq _ (Option.some_injective α)]

/-- `Option α` is the sum of `α` and a point. -/
def MeasurableEquiv.optionEquivSumPUnit : Option α ≃ᵐ α ⊕ PUnit where
  toEquiv := .optionEquivSumPUnit α
  measurable_toFun := measurable_option_iff.2 measurable_inl
  measurable_invFun := measurable_fun_sum measurable_some measurable_const

theorem Option.measurableSet_singleton_none : MeasurableSet ({none} : Set (Option α)) :=
  compl_range_some α ▸ MeasurableEmbedding.some.measurableSet_range.compl

instance Option.instMeasurableSingletonClass [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Option α) where
  measurableSet_singleton
    | none => Option.measurableSet_singleton_none
    | some a => image_singleton ▸
        MeasurableEmbedding.some.measurableSet_image' (measurableSet_singleton a)

instance Option.instDiscreteMeasurableSpace [DiscreteMeasurableSpace α] :
    DiscreteMeasurableSpace (Option α) :=
  ⟨fun _ ↦ measurableSet_option_iff.2 .of_discrete⟩

theorem measurable_option_prod_iff [MeasurableSpace β] {f : Option α × β → γ} :
    Measurable f ↔
      (Measurable fun b ↦ f (none, b)) ∧ Measurable fun p : α × β ↦ f (some p.1, p.2) := by
  refine ⟨fun h ↦ ⟨by fun_prop, by fun_prop⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  refine .of_union_range_cover (MeasurableEmbedding.some.prodMap .id) (i₂ := Prod.mk none)
    ⟨Prod.mk_right_injective _, measurable_prodMk_left, fun s hs ↦ ?_⟩ ?_ h₁ h₀
  · rw [← singleton_prod]
    exact Option.measurableSet_singleton_none.prod hs
  · rintro ⟨_ | a, b⟩ - <;> simp

end Option
