module

public import Linglib.Pragmatics.RSA.Literal
public import Linglib.Core.Probability.UniformOn

/-!
# Rational Speech Acts at a uniform prior

With finitely many states, Boolean meanings, and a uniform prior, the literal listener is uniform on
the extension of an utterance. The speaker who knows the state weighs a true utterance by the
inverse size of its extension to the power of the rationality, and so prefers the smaller of two
true extensions.

## Main results

* `RSA.literalListener_uniformOn_apply`: the literal listener is uniform on the extension.
* `RSA.speaker_uniformOn_dirac_real_singleton_lt_iff`: the speaker prefers the smaller extension.

## Implementation notes

* There are no new kernels: the literal listener is `RSA.listener` at the uniform prior and the
  truthful channel, and the speaker is `RSA.speaker` at no cost, abbreviated `L₀` and `S₁[α]`.
  What holds at every prior is proved in `Linglib.Pragmatics.RSA.Literal` and specialized
  here.
* Meanings are `Finset`-valued, so that extension sizes are decidable.
* Equation numbers are Franke and Bergen's.

## References

* [franke-bergen-2020]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RSA

section Model

variable {W U : Type*} [Fintype W] [MeasurableSpace W] [DiscreteMeasurableSpace W] [Fintype U]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] (sem : U → Finset W)

/-! ### The literal listener -/

/-- The literal listener at a uniform prior. -/
local notation "L₀" => literalListener (uniformOn (Set.univ : Set W)) (fun u ↦ (sem u : Set W))

/-- The literal listener at a uniform prior (eq. 5) is uniform on the extension of the
utterance. -/
theorem literalListener_uniformOn_apply (u : U) : L₀ u = uniformOn ↑(sem u) := by
  rw [literalListener_apply, uniformOn_univ_cond]

section

variable [DecidableEq W]

theorem literalListener_uniformOn_apply_singleton (u : U) (w : W) :
    L₀ u {w} = if w ∈ sem u then ((sem u).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [literalListener_uniformOn_apply, uniformOn_finset_apply_singleton]

theorem literalListener_uniformOn_real_singleton (u : U) (w : W) :
    (L₀ u).real {w} = if w ∈ sem u then ((sem u).card : ℝ)⁻¹ else 0 := by
  rw [measureReal_def, literalListener_uniformOn_apply_singleton]
  split <;> simp

end

/-! ### The speaker

The speaker of eq. 7 knows the state and addresses the literal listener at no cost. -/

/-- The speaker at a uniform prior and no cost. -/
local notation "S₁[" α "]" => speaker α 0 L₀ Measure.dirac

section Speaker

variable {α : ℝ}

theorem speaker_uniformOn_dirac_apply_singleton_ne_zero_iff (hα : 0 < α) (C : U → ℝ) (w : W)
    (u : U) : speaker α C L₀ Measure.dirac w {u} ≠ 0 ↔ w ∈ sem u := by
  rw [speaker_literalListener_dirac_apply_singleton_ne_zero_iff hα]
  exact and_iff_left (uniformOn_univ_singleton_ne_zero w)

/-- Of two utterances true at a state, the speaker prefers the one with the smaller extension, at
every positive rationality. -/
theorem speaker_uniformOn_dirac_real_singleton_lt_iff (hα : 0 < α) {w : W} {u u' : U}
    (h : w ∈ sem u) (h' : w ∈ sem u') :
    (S₁[α] w).real {u} < (S₁[α] w).real {u'} ↔ (sem u').card < (sem u).card := by
  have : Nonempty W := ⟨w⟩
  rw [speaker_zero_literalListener_real_singleton_lt_iff (sem := fun v ↦ (sem v : Set W))
    (u := u) (u' := u') hα (absolutelyContinuous_uniformOn_univ _)
    ((ae_dirac_iff .of_discrete).2 h) ((ae_dirac_iff .of_discrete).2 h'), ← not_le,
    uniformOn_univ_le_iff, not_le, Set.ncard_coe_finset, Set.ncard_coe_finset]

theorem speaker_uniformOn_dirac_real_singleton_lt_of_card_lt (hα : 0 < α) {w : W} {u u' : U}
    (h : w ∈ sem u) (h' : w ∈ sem u') (hcard : (sem u').card < (sem u).card) :
    (S₁[α] w).real {u} < (S₁[α] w).real {u'} :=
  (speaker_uniformOn_dirac_real_singleton_lt_iff sem hα h h').2 hcard

end Speaker

end Model

end RSA
