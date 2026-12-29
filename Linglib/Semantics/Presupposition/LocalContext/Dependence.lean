/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Presupposition.LocalContext.Defs
public import Linglib.Core.Logic.Function.DependsOn
public import Mathlib.Basic.Rel
public import Mathlib.Order.Hom.CompleteLattice

/-!
# The dependence relation

Suppose that the gap denotes a set of indices, such as worlds or pairs of a world and an individual.
The *dependence relation* of an environment relates a world `w` to each index on which the truth
value at `w` depends under some continuation. For the second conjunct of `A and _`, it relates `w`
to itself when `w ∈ A`.

If each truth value depends on finitely many indices, the local context of a context `C` is the
image of `C` under the dependence relation `R`, and a presupposition `P` is satisfied in `C` iff
`C ⊆ R.core P`. The core of `P` is the weakest context that satisfies it.

A continuation is *truth-functional* if the truth value of the sentence at a world depends only on
the truth value of the gap there, as it does under the connectives.

## Main definitions

* `dependence`: the dependence relation of an environment.
* `IsTruthFunctional`: truth-functional continuations.

## Main results

* `transparent_iff_dependsOn`: a restriction is transparent iff each truth value depends only on
  the gap's denotation within it.
* `isLocalContext_of_dependsOn`: under finite dependence, the local context is the image of the
  context under the dependence relation.
* `satisfied_iff_subset_core`: a presupposition is satisfied in the contexts included in its core.
* `isLocalContext_of_isTruthFunctional`: the local context of truth-functional continuations.

## References

* [schlenker-2009]
-/

@[expose] public section

namespace Presupposition

variable {W : Type*}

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
