/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Logic.Function.DependsOn
public import Mathlib.Basic.Rel
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Transparency and local contexts

The *gap* of a sentence is the position of a presupposition trigger. The *continuations* of the gap
are functions from its denotation to the set of worlds where the sentence is true, one for each
completion of the sentence. The *context* is the set of worlds compatible with the common ground.

A restriction `x` of the gap is *transparent* in the context `C` if replacing a denotation `d` by
`x ⊓ d` changes the truth value at no world of `C`. The *local context* of the gap is its least
transparent restriction, and a presupposition of the gap is *satisfied* if the local context entails
it. For the second conjunct of `A and _`, the local context is `C ∩ A`.

Suppose that the gap denotes a set of indices, such as worlds or pairs of a world and an individual.
The *dependence relation* of an environment relates a world `w` to each index on which the truth
value at `w` depends under some continuation. For the second conjunct of `A and _`, it relates `w`
to itself when `w ∈ A`. If each truth value depends on finitely many indices, the local context of a
context `C` is the image of `C` under the dependence relation `R`, and a presupposition `P` is
satisfied in `C` iff `C ⊆ R.core P`. The core of `P` is the weakest context that satisfies it.

A continuation is *truth-functional* if the truth value of the sentence at a world depends only on
the truth value of the gap there, as it does under the connectives.

## Main definitions

* `Transparent`: transparent restrictions of the gap.
* `IsLocalContext`: the least transparent restriction.
* `Satisfied`: the local context exists and entails the presupposition.
* `TransparentAt`: transparency for the denotations that agree with a given assertion.
* `dependence`: the dependence relation of an environment.
* `IsTruthFunctional`: truth-functional continuations.

## Main results

* `Transparent.inf`: transparent restrictions are closed under conjunction.
* `IsLocalContext.satisfied_iff_transparent`: where the local context exists, a presupposition is
  satisfied iff it is transparent.
* `Transparent.comp`: transparency for composite continuations.
* `transparent_iff_dependsOn`: a restriction is transparent iff each truth value depends only on
  the gap's denotation within it.
* `isLocalContext_of_dependsOn`: under finite dependence, the local context is the image of the
  context under the dependence relation.
* `satisfied_iff_subset_core`: a presupposition is satisfied in the contexts included in its core.
* `isLocalContext_of_isTruthFunctional`: the local context of truth-functional continuations.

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

/-! ### Transparency and dependence

The gap denotes a set of indices of a type `ι`. -/

section Dependence

variable {ι : Type*} {C : Set W} {env : Set (Set ι → Set W)} {x : Set ι}

/-- A restriction is transparent iff, at each world of the context and under each continuation, the
truth value depends only on the gap's denotation within the restriction. -/
theorem transparent_iff_dependsOn :
    Transparent C env x ↔ ∀ f ∈ env, ∀ w ∈ C, Set.DependsOn (fun d ↦ w ∈ f d) x :=
  forall₂_congr fun _ _ ↦
    ⟨fun h w hw ↦ Set.dependsOn_iff.2 fun d ↦ propext (h d w hw),
      fun h d w hw ↦ Iff.of_eq (Set.dependsOn_iff.1 (h w hw) d)⟩

/-- The **dependence relation** of an environment relates a world `w` to an index `i` when, under
some continuation, the truth value at `w` depends on whether `i` is in the gap's denotation. -/
def dependence (env : Set (Set ι → Set W)) : SetRel W ι :=
  {(w, i) | ∃ f ∈ env, ¬ Set.DependsOn (fun d ↦ w ∈ f d) {i}ᶜ}

@[gcongr]
theorem dependence_mono {env' : Set (Set ι → Set W)} (h : env ⊆ env') :
    dependence env ⊆ dependence env' :=
  fun _ ⟨f, hf, hi⟩ ↦ ⟨f, h hf, hi⟩

theorem dependence_sUnion (S : Set (Set (Set ι → Set W))) :
    dependence (⋃₀ S) = ⋃ env ∈ S, dependence env := by
  ext ⟨w, i⟩
  simp only [dependence, Set.mem_sUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨f, ⟨e, he, hf⟩, h⟩ ↦ ⟨e, he, f, hf, h⟩, fun ⟨e, he, f, hf, h⟩ ↦ ⟨f, ⟨e, he, hf⟩, h⟩⟩

/-- The dependence relation as a map from environments to relations that preserves unions. -/
def dependenceHom : sSupHom (Set (Set ι → Set W)) (SetRel W ι) where
  toFun := dependence
  map_sSup' S := by rw [Set.sSup_eq_sUnion, dependence_sUnion, sSup_image]; rfl

@[simp] theorem coe_dependenceHom :
    ⇑(dependenceHom : sSupHom (Set (Set ι → Set W)) (SetRel W ι)) = dependence := rfl

theorem mem_image_dependence {i : ι} : i ∈ (dependence env).image C ↔
    ∃ f ∈ env, ∃ w ∈ C, ¬ Set.DependsOn (fun d ↦ w ∈ f d) {i}ᶜ :=
  ⟨fun ⟨w, hw, f, hf, h⟩ ↦ ⟨f, hf, w, hw, h⟩, fun ⟨f, hf, w, hw, h⟩ ↦ ⟨w, hw, f, hf, h⟩⟩

/-- If each truth value at a world of the context depends on finitely many indices, the local
context is the image of the context under the dependence relation. -/
theorem isLocalContext_of_dependsOn
    (h : ∀ f ∈ env, ∀ w ∈ C, ∃ s : Set ι, s.Finite ∧ Set.DependsOn (fun d ↦ w ∈ f d) s) :
    IsLocalContext C env ((dependence env).image C) := by
  refine ⟨transparent_iff_dependsOn.2 fun f hf w hw ↦ ?_, fun y hy i ⟨w, hw, f, hf, hi⟩ ↦ ?_⟩
  · obtain ⟨s, hs, hd⟩ := h f hf w hw
    exact (hd.isLeast hs).1.mono fun i hi ↦ ⟨w, hw, f, hf, hi⟩
  · exact by_contra fun hiy ↦ hi ((transparent_iff_dependsOn.1 hy f hf w hw).mono
      (Set.subset_compl_singleton_iff.2 hiy))

theorem satisfied_iff_subset_core_dependence
    (h : ∀ f ∈ env, ∀ w ∈ C, ∃ s : Set ι, s.Finite ∧ Set.DependsOn (fun d ↦ w ∈ f d) s)
    (P : Set ι) : Satisfied C env P ↔ C ⊆ (dependence env).core P :=
  ((isLocalContext_of_dependsOn h).satisfied_iff P).trans (SetRel.image_core_gc _ _)

end Dependence

/-! ### Local contexts as images -/

section Image

variable {ι : Type*} {C : Set W} {env : Set (Set ι → Set W)} {R : SetRel W ι}

/-- The local context of a context is the union of the local contexts of its worlds, the image of
the context under the relation `R` of each world to the members of its local context. -/
theorem isLocalContext_image (h : ∀ w ∈ C, IsLocalContext {w} env (R.image {w})) :
    IsLocalContext C env (R.image C) := by
  refine ⟨transparent_iff_forall_singleton.2 fun w hw ↦ (h w hw).1.mono ?_, fun y hy ↦ ?_⟩
  · exact fun v ⟨u, hu, huv⟩ ↦ ⟨w, hw, hu ▸ huv⟩
  · rintro v ⟨w, hw, hwv⟩
    exact (h w hw).2 (transparent_iff_forall_singleton.1 hy w hw) ⟨w, rfl, hwv⟩

/-- A presupposition is satisfied in a context iff the context is included in the core of the
presupposition along the relation of each world to its local context. -/
theorem satisfied_iff_subset_core (h : ∀ w ∈ C, IsLocalContext {w} env (R.image {w}))
    (P : Set ι) : Satisfied C env P ↔ C ⊆ R.core P :=
  (IsLocalContext.satisfied_iff (isLocalContext_image h) P).trans (SetRel.image_core_gc C P)

end Image

/-! ### Truth-functional environments -/

/-- A continuation is **truth-functional** if the truth value of the sentence at a world depends
only on the truth value of the gap at that world. -/
def IsTruthFunctional (f : Set W → Set W) : Prop :=
  ∀ w d d', (w ∈ d ↔ w ∈ d') → (w ∈ f d ↔ w ∈ f d')

/-- The truth value at `w` **depends on the gap** of the continuation `f` if a gap true everywhere
and a gap false everywhere give the sentence different truth values at `w`. -/
def DependsAt (f : Set W → Set W) (w : W) : Prop := ¬ (w ∈ f Set.univ ↔ w ∈ f ∅)

section TruthFunctional

variable {C x : Set W} {env : Set (Set W → Set W)}

theorem IsTruthFunctional.mem_iff_of_mem {f : Set W → Set W} (hf : IsTruthFunctional f)
    {w : W} {d : Set W} (h : w ∈ d) : w ∈ f d ↔ w ∈ f Set.univ :=
  hf w _ _ (by simp [h])

theorem IsTruthFunctional.mem_iff_of_notMem {f : Set W → Set W} (hf : IsTruthFunctional f)
    {w : W} {d : Set W} (h : w ∉ d) : w ∈ f d ↔ w ∈ f ∅ :=
  hf w _ _ (by simp [h])

theorem IsTruthFunctional.comp {f g : Set W → Set W} (hg : IsTruthFunctional g)
    (hf : IsTruthFunctional f) : IsTruthFunctional (g ∘ f) :=
  fun w d d' h ↦ hg w _ _ (hf w d d' h)

theorem IsTruthFunctional.dependsAt_comp {f g : Set W → Set W} (hg : IsTruthFunctional g)
    {w : W} : DependsAt (g ∘ f) w ↔ DependsAt f w ∧ DependsAt g w := by
  unfold DependsAt
  by_cases ha : w ∈ f Set.univ <;> by_cases hb : w ∈ f ∅ <;>
    simp only [Function.comp_apply, hg.mem_iff_of_mem, hg.mem_iff_of_notMem, ha, hb,
      not_false_eq_true] <;> tauto

theorem transparent_iff_subset (henv : ∀ f ∈ env, IsTruthFunctional f) :
    Transparent C env x ↔ C ∩ {w | ∃ f ∈ env, DependsAt f w} ⊆ x := by
  refine ⟨fun h w ⟨hw, f, hf, hdep⟩ ↦ by_contra fun hx ↦ hdep ?_, fun h f hf d w hw ↦ ?_⟩
  · exact ((h f hf Set.univ w hw).symm.trans
      ((henv f hf).mem_iff_of_notMem (by simpa using hx)))
  · by_cases hx : w ∈ x
    · exact henv f hf w _ _ (by simp [hx])
    · have hind : w ∈ f Set.univ ↔ w ∈ f ∅ := by
        by_contra hdep; exact hx (h ⟨hw, f, hf, hdep⟩)
      rw [(henv f hf).mem_iff_of_notMem (by simp [hx] : w ∉ x ⊓ d)]
      by_cases hd : w ∈ d
      · rw [(henv f hf).mem_iff_of_mem hd, hind]
      · rw [(henv f hf).mem_iff_of_notMem hd]

/-- The local context of truth-functional continuations is the set of worlds of the context at which
the truth value depends on the gap for some continuation. -/
theorem isLocalContext_of_isTruthFunctional (henv : ∀ f ∈ env, IsTruthFunctional f) :
    IsLocalContext C env (C ∩ {w | ∃ f ∈ env, DependsAt f w}) :=
  ⟨(transparent_iff_subset henv).2 le_rfl, fun _ hy ↦ (transparent_iff_subset henv).1 hy⟩

theorem isLocalContext_self (henv : ∀ f ∈ env, IsTruthFunctional f)
    (h : ∀ w ∈ C, ∃ f ∈ env, DependsAt f w) : IsLocalContext C env C := by
  simpa [Set.inter_eq_left.2 (show C ⊆ {w | ∃ f ∈ env, DependsAt f w} from h)] using
    isLocalContext_of_isTruthFunctional (C := C) henv

theorem satisfied_iff_transparent_of_isTruthFunctional (henv : ∀ f ∈ env, IsTruthFunctional f)
    (P : Set W) :
    Satisfied C env P ↔ Transparent C env P :=
  (isLocalContext_of_isTruthFunctional henv).satisfied_iff_transparent P

end TruthFunctional

end Presupposition
