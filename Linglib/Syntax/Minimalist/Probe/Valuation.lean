/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Feature.Slot

/-!
# Valuation

A feature bundle has a checking slot at each of some dimensions, and the dimensions with their
values are a parameter. This file defines the valuation of a bundle, the copying of Agree that
gives a probe the value of its goal, from the unification of a single slot. Valuing a bundle at a
dimension it bears is unifying it with the bundle that bears only the value. A bundle that lacks
the dimension is unchanged, since it is not a probe for it, and so is one offered no value, so
that Agree can fail without causing a crash.

## Main definitions

* `Minimalist.FeatureBundle`: a checking slot at each dimension.
* `Minimalist.FeatureBundle.unifyAt`: a bundle unified with a value or none at a dimension.
* `Minimalist.FeatureBundle.valueAt`: a bundle valued at a dimension.

## Main results

* `Minimalist.FeatureBundle.unifyAt_eq_coe_iff`: unification at a dimension the bundle bears is a
  join.
* `Minimalist.FeatureBundle.le_of_unifyAt_eq_coe`: unification only adds values.

## References

* [chomsky-2000]
* [preminger-2014]
-/

@[expose] public section

namespace Minimalist

variable {ι : Type*} {V : ι → Type*}

/-- A checking slot at each dimension `t`, over the values `V t`. -/
abbrev FeatureBundle (V : ι → Type*) := (t : ι) → FeatureSlot (V t)

namespace FeatureBundle

variable [DecidableEq ι] [∀ t, DecidableEq (V t)]

/-- The bundle `b` unified with the value `x` or none at `t`, or `⊤` if it is valued otherwise
there. A bundle that lacks the dimension is unchanged. -/
def unifyAt (b : FeatureBundle V) (t : ι) (x : Option (V t)) : WithTop (FeatureBundle V) :=
  ((b t).unify x).map (Function.update b t)

/-- The bundle `b` valued with `v` at `t`, or `⊤` if `b` is valued otherwise at `t`. -/
def valueAt (b : FeatureBundle V) (t : ι) (v : V t) : WithTop (FeatureBundle V) :=
  b.unifyAt t (some v)

variable {t : ι} {b b' : FeatureBundle V} {x : Option (V t)}

/-- Unifying a bundle at a dimension it bears is unifying it with the bundle that bears only the
slot. -/
theorem unifyAt_eq_coe_iff (hb : b t ≠ .absent) :
    b.unifyAt t x = ↑b' ↔ IsLUB {b, Function.update (⊥ : FeatureBundle V) t (.offer x)} b' := by
  rw [isLUB_pair_update_bot_iff, unifyAt, WithTop.map_eq_some_iff]
  have key {s' : FeatureSlot (V t)} := FeatureSlot.unify_eq_coe_iff (o := x) (s' := s') hb
  exact ⟨fun ⟨s, hs, hb'⟩ ↦ hb' ▸ ⟨by simpa using key.1 hs, by simp⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨b' t, key.2 h₁, h₂.symm⟩⟩

theorem le_of_unifyAt_eq_coe (h : b.unifyAt t x = ↑b') : b ≤ b' := by
  rcases eq_or_ne (b t) .absent with hb | hb
  · rw [unifyAt, hb, FeatureSlot.unify_absent, WithTop.map_coe, WithTop.coe_inj] at h
    exact h ▸ le_update_self_iff.2 (hb ▸ le_rfl)
  · exact (isLUB_pair_iff_forall_le.1 ((unifyAt_eq_coe_iff hb).1 h)).1

@[simp] theorem unifyAt_none (b : FeatureBundle V) (t : ι) : b.unifyAt t none = b := by
  rw [unifyAt, FeatureSlot.unify_none, WithTop.map_coe, Function.update_eq_self]

/-- A bundle that bears a dimension unvalued takes the value it is unified with there. -/
theorem unifyAt_of_eq_unvalued (h : b t = .unvalued) :
    b.unifyAt t x = ↑(Function.update b t (.offer x)) := by
  rw [unifyAt, h, FeatureSlot.unify_unvalued, WithTop.map_coe]

end FeatureBundle

end Minimalist
