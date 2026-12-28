/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Logic.Function.Basic

/-!
# Transparency and local contexts

The *gap* of a sentence is the position of a presupposition trigger. The *continuations* of the gap
are functions from its denotation to the set of worlds where the sentence is true, one for each
completion of the sentence. The *context* is the set of worlds compatible with the common ground.

A restriction `x` of the gap is *transparent* in the context `C` if replacing a denotation `d` by
`x ⊓ d` changes the truth value at no world of `C`. The *local context* of the gap is its least
transparent restriction, and a presupposition of the gap is *satisfied* if the local context entails
it. For the second conjunct of `A and _`, the local context is `C ∩ A`.

## Main definitions

* `Transparent`: transparent restrictions of the gap.
* `IsLocalContext`: the least transparent restriction.
* `Satisfied`: the local context exists and entails the presupposition.
* `TransparentAt`: transparency for the denotations that agree with a given assertion.

## Main results

* `Transparent.inf`: transparent restrictions are closed under conjunction.
* `IsLocalContext.satisfied_iff_transparent`: where the local context exists, a presupposition is
  satisfied iff it is transparent.
* `Transparent.comp`: transparency for composite continuations.

## Implementation notes

The denotations of the gap form a meet-semilattice, so the gap may denote a proposition, a property,
or a relation between worlds. Schlenker states transparency for the expressions that may fill the
gap. Here the denotation ranges over the whole type, which is the Expressivity assumption of
that paper. The local context is restricted to the context.

## References

* [schlenker-2009]
-/

@[expose] public section

namespace Presupposition

variable {W α : Type*} [SemilatticeInf α]

/-- A restriction `x` of the gap is **transparent** in the context `C` if, for every continuation
in `env` and every denotation `d` of the gap, replacing `d` by `x ⊓ d` changes the truth value at
no world of `C`. -/
def Transparent (C : Set W) (env : Set (α → Set W)) (x : α) : Prop :=
  ∀ f ∈ env, ∀ d : α, ∀ w ∈ C, w ∈ f (x ⊓ d) ↔ w ∈ f d

/-- The **local context** of the gap in `C` is its least transparent restriction. -/
def IsLocalContext (C : Set W) (env : Set (α → Set W)) (x : α) : Prop :=
  IsLeast {x | Transparent C env x} x

theorem Transparent.anti {C : Set W} {env env' : Set (α → Set W)} {x : α} (h : env' ⊆ env)
    (hx : Transparent C env x) : Transparent C env' x :=
  fun f hf ↦ hx f (h hf)

theorem transparent_iff_forall_singleton {C : Set W} {env : Set (α → Set W)} {x : α} :
    Transparent C env x ↔ ∀ w ∈ C, Transparent {w} env x :=
  ⟨fun h w hw f hf d _ hv ↦ hv ▸ h f hf d w hw, fun h f hf d w hw ↦ h w hw f hf d w rfl⟩

theorem IsLocalContext.unique {C : Set W} {env : Set (α → Set W)} {x y : α}
    (hx : IsLocalContext C env x) (hy : IsLocalContext C env y) : x = y :=
  IsLeast.unique hx hy

/-- A presupposition `P` of the gap is **satisfied** in `C` if the local context of the gap exists
and entails `P`. -/
def Satisfied (C : Set W) (env : Set (α → Set W)) (P : α) : Prop :=
  ∃ x, IsLocalContext C env x ∧ x ≤ P

theorem IsLocalContext.satisfied_iff {C : Set W} {env : Set (α → Set W)} {x : α}
    (h : IsLocalContext C env x) (P : α) : Satisfied C env P ↔ x ≤ P :=
  ⟨fun ⟨_, hy, hP⟩ ↦ h.unique hy ▸ hP, fun hP ↦ ⟨x, h, hP⟩⟩

section Lattice

variable {C : Set W} {env : Set (α → Set W)} {x y : α}

theorem transparent_iff_factorsThrough : Transparent C env x ↔
    ∀ f ∈ env, ∀ w ∈ C, Function.FactorsThrough (fun d ↦ w ∈ f d) (x ⊓ ·) := by
  refine ⟨fun h f hf w hw d d' hd ↦ ?_, fun h f hf d w hw ↦ Iff.of_eq (h f hf w hw ?_)⟩
  · change x ⊓ d = x ⊓ d' at hd
    exact propext ((h f hf d w hw).symm.trans (by rw [hd]; exact h f hf d' w hw))
  · exact (inf_assoc x x d).symm.trans (congrArg (· ⊓ d) (inf_idem x))

theorem Transparent.mono (hx : Transparent C env x) (hxy : x ≤ y) : Transparent C env y :=
  fun f hf d w hw ↦ by
    rw [← hx f hf (y ⊓ d) w hw, ← inf_assoc, inf_eq_left.2 hxy]
    exact hx f hf d w hw

/-- Transparent restrictions are closed under conjunction (C.13). -/
theorem Transparent.inf (hx : Transparent C env x) (hy : Transparent C env y) :
    Transparent C env (x ⊓ y) := fun f hf d w hw ↦ by
  rw [inf_assoc, hx f hf (y ⊓ d) w hw]
  exact hy f hf d w hw

/-- Where the local context exists, a presupposition is satisfied iff it is transparent. -/
theorem IsLocalContext.satisfied_iff_transparent (h : IsLocalContext C env x) (P : α) :
    Satisfied C env P ↔ Transparent C env P := by
  rw [h.satisfied_iff]
  exact ⟨h.1.mono, fun hP ↦ h.2 hP⟩

theorem Satisfied.transparent (h : Satisfied C env x) : Transparent C env x :=
  let ⟨_, hy, hyx⟩ := h
  hy.1.mono hyx

end Lattice

/-! ### Composite continuations -/

section Comp

variable {κ : Type*} {C : Set W} {G : Set (Set κ → Set W)} {F : Set (α → Set κ)} {y : Set κ}
  {x : α}

/-- A restriction that is transparent for the inner continuations in a transparent restriction of
the outer gap is transparent for the composite continuations. -/
theorem Transparent.comp (hy : Transparent C G y) (hx : Transparent y F x) :
    Transparent C (Set.image2 (· ∘ ·) G F) x := by
  rintro _ ⟨g, hg, f, hf, rfl⟩ d w hw
  have e : y ⊓ f (x ⊓ d) = y ⊓ f d := Set.ext fun k ↦ and_congr_right fun hk ↦ hx f hf d k hk
  change w ∈ g (f (x ⊓ d)) ↔ w ∈ g (f d)
  rw [← hy g hg (f (x ⊓ d)) w hw, e, hy g hg (f d) w hw]

end Comp

/-! ### Transparency at an assertion -/

/-- A restriction `x` is **transparent at the assertion** `a` in `C` if it is transparent for the
denotations of the gap that agree with `a` within `x`. For a trigger that presupposes `x` and
asserts `a`, every resolution of the trigger then gives the sentence the same truth value at each
world of `C`. -/
def TransparentAt (C : Set W) (env : Set (α → Set W)) (x a : α) : Prop :=
  ∀ f ∈ env, ∀ d, x ⊓ d = x ⊓ a → ∀ w ∈ C, w ∈ f (x ⊓ d) ↔ w ∈ f d

section At

variable {C : Set W} {env : Set (α → Set W)} {x a : α}

theorem Transparent.transparentAt (h : Transparent C env x) (a : α) : TransparentAt C env x a :=
  fun f hf d _ ↦ h f hf d

theorem transparent_iff_forall_transparentAt : Transparent C env x ↔ ∀ a, TransparentAt C env x a :=
  ⟨Transparent.transparentAt, fun h f hf d ↦ h d f hf d rfl⟩

theorem transparentAt_iff : TransparentAt C env x a ↔
    ∀ f ∈ env, ∀ d d', x ⊓ d = x ⊓ a → x ⊓ d' = x ⊓ a → ∀ w ∈ C, (w ∈ f d ↔ w ∈ f d') := by
  refine ⟨fun h f hf d d' hd hd' w hw ↦ ?_, fun h f hf d hd w hw ↦ h f hf _ _ ?_ hd w hw⟩
  · rw [← h f hf d hd w hw, ← h f hf d' hd' w hw, hd, hd']
  · rw [← inf_assoc, inf_idem, hd]

end At

/-! ### Negating the gap -/

section Compl

variable {β : Type*} [BooleanAlgebra β]

private theorem forall_inf_compl_iff {P : β → Prop} {x : β} :
    (∀ d, P (x ⊓ d)ᶜ ↔ P dᶜ) ↔ ∀ d, P (x ⊓ d) ↔ P d := by
  have hY : (∀ d, P (x ⊓ d)ᶜ ↔ P dᶜ) ↔ ∀ y, P (xᶜ ⊔ y) ↔ P y :=
    ⟨fun h y ↦ by simpa [compl_inf] using h yᶜ, fun h d ↦ by simpa [compl_inf] using h dᶜ⟩
  rw [hY]
  refine ⟨fun h d ↦ ?_, fun h y ↦ ?_⟩
  · rw [← h (x ⊓ d), sup_inf_left, compl_sup_eq_top, top_inf_eq, h d]
  · rw [← h (xᶜ ⊔ y), inf_sup_left, inf_compl_eq_bot, bot_sup_eq, h y]

theorem transparent_image_compl_iff {C : Set W} {env : Set (β → Set W)} {x : β} :
    Transparent C ((fun f d ↦ f dᶜ) '' env) x ↔ Transparent C env x := by
  simp only [Transparent, Set.forall_mem_image]
  refine forall₂_congr fun f _ ↦ ⟨fun h d w hw ↦ ?_, fun h d w hw ↦ ?_⟩
  · exact (forall_inf_compl_iff (P := (w ∈ f ·))).1 (fun d ↦ h d w hw) d
  · exact (forall_inf_compl_iff (P := (w ∈ f ·))).2 (fun d ↦ h d w hw) d

end Compl

end Presupposition
