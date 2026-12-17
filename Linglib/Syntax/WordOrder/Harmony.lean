/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.WordOrder.HeadDirection
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Harmony and the final-over-final effect

A head whose dependent is itself the head of a phrase comes in four orders, by the directions of
the upper and the lower head. An order is harmonic if the two directions agree. A valuation
`v top bottom` of the four orders, such as a processing score, a count of languages or a
probability, prefers harmony if it values each harmonic order above each disharmonic one, and
shows a final-over-final effect if it values the final-over-initial order below the
initial-over-final one.

A valuation that does not change when both directions are reversed shows no final-over-final
effect. For an additive valuation the effect compares the two heads separately: adding the
final-over-final order to both sides, it holds exactly when the upper head is final less often
than the lower head. It is therefore a fact about the marginals of `v`, while the preference for
harmony is one about the interaction of the two heads.

For a valuation that multiplies, the interaction is a single factor `κ` for disharmony, whose
square is `v I F * v F I / (v I I * v F F)`, and the rest is one factor for each head. This needs
every value to be nonzero. A valuation that excludes the final-over-initial order alone is not of
this form.

## Main definitions

* `WordOrder.PrefersHarmony`: each harmonic order is valued above each disharmonic one.
* `WordOrder.FinalOverFinalEffect`: the final-over-initial order is valued below the
  initial-over-final one.

## Main results

* `WordOrder.prefersHarmony_iff_of_swap`: for a valuation invariant under reversal, one comparison
  decides the preference for harmony.
* `WordOrder.not_finalOverFinalEffect_of_swap`: a valuation invariant under reversal shows no
  final-over-final effect.
* `WordOrder.finalOverFinalEffect_iff_sum_lt_sum`: the effect as a comparison of marginals.
* `WordOrder.exists_eq_mul_ite_iff`: a valuation without zeros is one factor for disharmony times
  one factor for each head, and the first is fixed up to sign by a cross ratio.
* `WordOrder.not_exists_eq_mul_ite`: a valuation that excludes final over initial alone is not of
  that form.

## Implementation notes

The final-over-final condition proper excludes the final-over-initial order within an extended
projection. The effect defined here is its gradient counterpart, a comparison of that order with
its mirror image.

## References

* [greenberg-1963]
* [dryer-1992]
* [biberauer-holmberg-roberts-2014]
* [sheehan-2017b]
-/

@[expose] public section

namespace WordOrder

variable {α : Type*} {v : HeadDirection → HeadDirection → α}

section Preorder

variable [Preorder α]

/-- A valuation of the four orders of a head over a phrase, by the directions of the upper and
the lower head, prefers harmony if it values each harmonic order above each disharmonic one. -/
def PrefersHarmony (v : HeadDirection → HeadDirection → α) : Prop :=
  ∀ top bottom d, top ≠ bottom → v top bottom < v d d

/-- A valuation of the four orders of a head over a phrase shows a final-over-final effect if it
values the final-over-initial order below the initial-over-final one. -/
def FinalOverFinalEffect (v : HeadDirection → HeadDirection → α) : Prop :=
  v .headFinal .headInitial < v .headInitial .headFinal

instance [DecidableLT α] : Decidable (PrefersHarmony v) :=
  inferInstanceAs (Decidable (∀ top bottom d, top ≠ bottom → v top bottom < v d d))

instance [DecidableLT α] : Decidable (FinalOverFinalEffect v) :=
  inferInstanceAs (Decidable (v .headFinal .headInitial < v .headInitial .headFinal))

theorem prefersHarmony_iff_of_swap (h : ∀ top bottom, v top.swap bottom.swap = v top bottom) :
    PrefersHarmony v ↔ v .headInitial .headFinal < v .headInitial .headInitial := by
  have h₁ := h .headInitial .headInitial
  have h₂ := h .headInitial .headFinal
  simp only [HeadDirection.swap_headInitial, HeadDirection.swap_headFinal] at h₁ h₂
  refine ⟨fun hv ↦ hv _ _ _ (by decide), fun hv top bottom d hne ↦ ?_⟩
  cases top <;> cases bottom <;> cases d <;> first | exact absurd rfl hne | simpa only [h₁, h₂]

theorem not_finalOverFinalEffect_of_swap
    (h : ∀ top bottom, v top.swap bottom.swap = v top bottom) : ¬ FinalOverFinalEffect v :=
  fun hv ↦ lt_irrefl _ (hv.trans_eq (h .headFinal .headInitial))

end Preorder

/-- An additive valuation shows a final-over-final effect exactly when the upper head is final
less often than the lower one. -/
theorem finalOverFinalEffect_iff_sum_lt_sum [AddCommMonoid α] [LinearOrder α]
    [AddLeftMono α] (h : AddLECancellable (v .headFinal .headFinal)) :
    FinalOverFinalEffect v ↔ ∑ bottom, v .headFinal bottom < ∑ top, v top .headFinal := by
  simp only [HeadDirection.sum_univ, add_comm _ (v .headFinal .headFinal)]
  rw [FinalOverFinalEffect, ← not_le, ← not_le, h.add_le_add_iff_left]

section Field

variable [Field α]

/-- A valuation without zeros is a factor `κ` for disharmony times one factor for each head exactly
when `κ` squared is the cross ratio of its disharmonic and harmonic values. -/
theorem exists_eq_mul_ite_iff (h : ∀ top bottom, v top bottom ≠ 0) {κ : α} :
    (∃ a b : HeadDirection → α, ∀ top bottom,
        v top bottom = a top * b bottom * if top = bottom then 1 else κ) ↔
      κ ^ 2 * (v .headInitial .headInitial * v .headFinal .headFinal) =
        v .headInitial .headFinal * v .headFinal .headInitial := by
  constructor
  · rintro ⟨a, b, hv⟩
    simp only [hv, reduceCtorEq, ite_true, ite_false]
    ring
  · intro hκ
    have hκ₀ : κ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, zero_mul] at hκ
      exact mul_ne_zero (h _ _) (h _ _) hκ.symm
    have hII := h .headInitial .headInitial
    refine ⟨fun
        | .headInitial => 1
        | .headFinal => v .headFinal .headInitial / (κ * v .headInitial .headInitial),
      fun
        | .headInitial => v .headInitial .headInitial
        | .headFinal => v .headInitial .headFinal / κ, ?_⟩
    rintro (_ | _) (_ | _) <;> simp only [reduceCtorEq, ite_true, ite_false] <;> field_simp
    linear_combination hκ

/-- A valuation that is zero on the final-over-initial order alone is no product of a factor for
disharmony and one factor for each head. -/
theorem not_exists_eq_mul_ite (h₀ : v .headFinal .headInitial = 0)
    (hII : v .headInitial .headInitial ≠ 0) (hFF : v .headFinal .headFinal ≠ 0)
    (hIF : v .headInitial .headFinal ≠ 0) (κ : α) :
    ¬ ∃ a b : HeadDirection → α, ∀ top bottom,
      v top bottom = a top * b bottom * if top = bottom then 1 else κ := by
  rintro ⟨a, b, hv⟩
  simp only [hv, reduceCtorEq, ite_true, ite_false, mul_one, mul_eq_zero, ne_eq, not_or] at *
  tauto

end Field

end WordOrder
