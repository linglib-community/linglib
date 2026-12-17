/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.WordOrder.Arrangement
public import Linglib.Syntax.WordOrder.DirectionPattern
public import Linglib.Syntax.WordOrder.Projectivity
public import Linglib.Syntax.WordOrder.ArcLength
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Fintype.Sort

/-!
# Linearizations of a dependency tree

A linearization of a digraph `G` of dependencies orders its words so that every phrase is
unbroken. Each head then precedes or follows each of its dependents. Conversely, on a branching
every choice of these directions is realized by some projective order: a word without dependents
can be put next to its head, on either side, and breaks no phrase.

Random linearization takes a direction pattern to the uniform law on the projective orders that
realize it. It is a Markov kernel, and a law of the directions composed with it is a law of the
sentence. Random baselines for dependency length arise in this way. They draw the direction of
each dependency independently, or keep the observed directions, and then linearize.

## Main definitions

* `WordOrder.linearizations`: the projective arrangements with given directions.
* `WordOrder.linearize`: random linearization, as a kernel.
* `WordOrder.fairDirections`: independent directions, each with equal probability.

## Main results

* `WordOrder.exists_isProjective_headDirection_eq`: every direction pattern on a branching is
  realized by a projective arrangement.
* `WordOrder.linearize_comp_preimage_pattern`: the directions of the linearized sentence have the
  law they were drawn from.
* `WordOrder.linearize_comp_withDensity`: a density on directions commutes with linearization.
* `WordOrder.measurePreserving_mirror_linearize`: a law of the directions invariant under reversal
  gives a law of the sentence invariant under mirroring.

## Implementation notes

The realizing order is built as an injection into the rationals, by induction on the arcs, so that
a word can be placed between two others without renumbering. Directions are drawn for all pairs of
words, and only those of the arcs matter.

## References

* [jing-blasi-bickel-2022]
* [kuhlmann-nivre-2006]
-/

@[expose] public section

open Function Relation

namespace WordOrder

variable {V : Type*} {G : Digraph V}

/-- Positions `f` at which every yield is unbroken and every arc has the direction `d` gives it. -/
private structure IsPlacement (G : Digraph V) (d : DirectionPattern V) (f : V → ℚ) : Prop where
  injective : Injective f
  mem_of_between {u x y z : V} : G.Reachable u x → G.Reachable u y → f x < f z → f z < f y →
    G.Reachable u z
  direction {v w : V} : G.Adj v w → HeadDirection.ofLT (f v) (f w) = d (v, w)

private theorem exists_near [Finite V] (f : V → ℚ) (v : V) (s : HeadDirection) :
    ∃ t, HeadDirection.ofLT (f v) t = s ∧ (∀ z, t ≠ f z) ∧
      ∀ z, f z ≠ f v → (f z < t ↔ f z < f v) := by
  classical
  have := Fintype.ofFinite V
  cases s
  · obtain ⟨t, h₁, h₂⟩ := Order.exists_between_finsets
      ((Finset.univ.image f).filter (· ≤ f v)) ((Finset.univ.image f).filter (f v < ·))
      (fun x hx y hy ↦ (Finset.mem_filter.1 hx).2.trans_lt (Finset.mem_filter.1 hy).2)
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_imp,
      forall_exists_index, forall_apply_eq_imp_iff] at h₁ h₂
    refine ⟨t, HeadDirection.ofLT_eq_headInitial.2 (h₁ v le_rfl), fun z h ↦ ?_, fun z hz ↦ ?_⟩
    · rcases le_or_gt (f z) (f v) with h' | h'
      exacts [(h₁ z h').ne' h, (h₂ z h').ne h]
    · rcases lt_or_gt_of_ne hz with h' | h'
      exacts [iff_of_true (h₁ z h'.le) h', iff_of_false (h₂ z h').not_gt h'.not_gt]
  · obtain ⟨t, h₁, h₂⟩ := Order.exists_between_finsets
      ((Finset.univ.image f).filter (· < f v)) ((Finset.univ.image f).filter (f v ≤ ·))
      (fun x hx y hy ↦ (Finset.mem_filter.1 hx).2.trans_le (Finset.mem_filter.1 hy).2)
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_imp,
      forall_exists_index, forall_apply_eq_imp_iff] at h₁ h₂
    refine ⟨t, HeadDirection.ofLT_eq_headFinal.2 (h₂ v le_rfl).not_gt, fun z h ↦ ?_, fun z hz ↦ ?_⟩
    · rcases lt_or_ge (f z) (f v) with h' | h'
      exacts [(h₁ z h').ne' h, (h₂ z h').ne h]
    · rcases lt_or_gt_of_ne hz with h' | h'
      exacts [iff_of_true (h₁ z h') h', iff_of_false (h₂ z h'.le).not_gt h'.not_gt]

/-- A branching without its arcs into `w`. -/
private def prune (G : Digraph V) (w : V) : Digraph V := ⟨fun a b ↦ G.Adj a b ∧ b ≠ w⟩

private theorem reachable_prune {w a b : V} (h : (prune G w).Reachable a b) : G.Reachable a b :=
  ReflTransGen.mono (fun _ _ h ↦ h.1) _ _ h

private theorem reachable_prune_of_leaf (hG : G.IsBranching) {v w : V} (hvw : G.Adj v w)
    (hw : ∀ x, ¬ G.Adj w x) {u x : V} (h : G.Reachable u x) (hu : u ≠ w) :
    (x ≠ w → (prune G w).Reachable u x) ∧ (x = w → (prune G w).Reachable u v) := by
  induction h with
  | refl => exact ⟨fun _ ↦ .refl, fun h ↦ absurd h hu⟩
  | @tail b c _ hbc ih =>
    have hb : b ≠ w := fun h ↦ hw c (h ▸ hbc)
    refine ⟨fun hc ↦ (ih.1 hb).tail ⟨hbc, hc⟩, fun hc ↦ ?_⟩
    rw [← hG.leftUnique_adj (hc ▸ hbc) hvw]
    exact ih.1 hb

private theorem IsPlacement.update [DecidableEq V] (hG : G.IsBranching) {d : DirectionPattern V}
    {f : V → ℚ} {v w : V} (hvw : G.Adj v w) (hw : ∀ x, ¬ G.Adj w x)
    (hf : IsPlacement (prune G w) d f) {t : ℚ} (hs : HeadDirection.ofLT (f v) t = d (v, w))
    (ht : ∀ z, t ≠ f z) (hn : ∀ z, f z ≠ f v → (f z < t ↔ f z < f v)) :
    IsPlacement G d (update f w t) where
  injective a b h := by
    by_cases ha : a = w <;> by_cases hb : b = w
    · rw [ha, hb]
    · subst ha; rw [update_self, update_of_ne hb] at h; exact absurd h (ht b)
    · subst hb; rw [update_self, update_of_ne ha] at h; exact absurd h.symm (ht a)
    · rw [update_of_ne ha, update_of_ne hb] at h; exact hf.injective h
  mem_of_between {u x y z} hx hy hxz hzy := by
    by_cases hu : u = w
    · subst hu
      have key : ∀ {x}, G.Reachable u x → x = u := fun h ↦
        ((ReflTransGen.cases_head h).resolve_right fun ⟨c, hc, _⟩ ↦ hw c hc).symm
      rw [key hx, key hy] at *
      exact absurd (hxz.trans hzy) (lt_irrefl _)
    have hx' := reachable_prune_of_leaf hG hvw hw hx hu
    have hy' := reachable_prune_of_leaf hG hvw hw hy hu
    have hne : v ≠ w := hG.ne_of_adj hvw
    -- it is enough to reach the head of the added word when `z` is that head or the word itself
    by_cases hz : z = v ∨ z = w
    · suffices h : (prune G w).Reachable u v by
        rcases hz with rfl | rfl
        exacts [reachable_prune h, (reachable_prune h).tail hvw]
      by_cases hxw : x = w
      · exact hx'.2 hxw
      by_cases hyw : y = w
      · exact hy'.2 hyw
      by_cases hxv : x = v
      · exact hxv ▸ hx'.1 hxw
      by_cases hyv : y = v
      · exact hyv ▸ hy'.1 hyw
      rw [update_of_ne hxw] at hxz
      rw [update_of_ne hyw] at hzy
      refine hf.mem_of_between (hx'.1 hxw) (hy'.1 hyw) ?_ ?_
      · rcases hz with rfl | rfl
        · rwa [update_of_ne hne] at hxz
        · rw [update_self] at hxz
          exact (hn x (hf.injective.ne hxv)).1 hxz
      · rcases hz with rfl | rfl
        · rwa [update_of_ne hne] at hzy
        · rw [update_self] at hzy
          refine (lt_or_gt_of_ne (hf.injective.ne hyv)).resolve_left fun h ↦ ?_
          exact hzy.not_gt ((hn y (hf.injective.ne hyv)).2 h)
    · push Not at hz
      have hzv := hn z (hf.injective.ne hz.1)
      rw [update_of_ne hz.2] at hxz hzy
      refine reachable_prune (hf.mem_of_between (x := if x = w then v else x)
        (y := if y = w then v else y) ?_ ?_ ?_ ?_)
      · split_ifs with h
        exacts [hx'.2 h, hx'.1 h]
      · split_ifs with h
        exacts [hy'.2 h, hy'.1 h]
      · split_ifs with h
        · subst h
          rw [update_self] at hxz
          exact (lt_or_gt_of_ne (hf.injective.ne hz.1)).resolve_left
            fun h ↦ hxz.not_gt (hzv.2 h)
        · rwa [update_of_ne h] at hxz
      · split_ifs with h
        · subst h
          rw [update_self] at hzy
          exact hzv.1 hzy
        · rwa [update_of_ne h] at hzy
  direction {a b} hab := by
    have ha : a ≠ w := fun h ↦ hw b (h ▸ hab)
    rw [update_of_ne ha]
    by_cases hb : b = w
    · subst hb
      rw [update_self, hG.leftUnique_adj hab hvw, hs]
    · rw [update_of_ne hb]
      exact hf.direction ⟨hab, hb⟩

private theorem exists_isPlacement [Finite V] (hG : G.IsBranching) (d : DirectionPattern V) :
    ∃ f, IsPlacement G d f := by
  classical
  induction hS : {p : V × V | G.Adj p.1 p.2} using WellFoundedLT.induction generalizing G with
  | _ S ih =>
  by_cases h : ∃ v w, G.Adj v w
  · obtain ⟨v₀, w₀, h₀⟩ := h
    obtain ⟨w, ⟨v, hvw⟩, hw⟩ := hG.wellFounded_flip_transGen.has_min {w | ∃ v, G.Adj v w}
      ⟨w₀, v₀, h₀⟩
    have hw : ∀ x, ¬ G.Adj w x := fun x hx ↦ hw x ⟨w, hx⟩ (.single hx)
    have hG' : (prune G w).IsBranching :=
      ⟨fun _ _ h h' ↦ hG.not_reachable_of_adj h.1 (reachable_prune h'),
        fun _ _ _ h h' ↦ hG.leftUnique_adj h.1 h'.1⟩
    obtain ⟨f, hf⟩ := ih {p | (prune G w).Adj p.1 p.2}
      (hS ▸ ⟨fun _ h ↦ h.1, fun h ↦ (h (show (v, w) ∈ _ from hvw)).2 rfl⟩) hG' rfl
    obtain ⟨t, hs, ht, hn⟩ := exists_near f v (d (v, w))
    exact ⟨_, hf.update hG hvw hw hs ht hn⟩
  · push Not at h
    have := Fintype.ofFinite V
    have key : ∀ {u x}, G.Reachable u x → x = u := fun h' ↦
      ((ReflTransGen.cases_head h').resolve_right fun ⟨c, hc, _⟩ ↦ h _ c hc).symm
    refine ⟨fun v ↦ (Fintype.equivFin V v : ℕ), ⟨fun a b hab ↦ ?_, fun hx hy hxz hzy ↦ ?_,
      fun hab ↦ absurd hab (h _ _)⟩⟩
    · exact (Fintype.equivFin V).injective (Fin.ext (by exact_mod_cast hab))
    · rw [key hx, key hy] at *
      exact absurd (hxz.trans hzy) (lt_irrefl _)

/-- Every assignment of directions to the arcs of a branching is realized by a projective
arrangement. -/
theorem exists_isProjective_headDirection_eq [Fintype V] {n : ℕ} (hn : Fintype.card V = n)
    (hG : G.IsBranching) (d : DirectionPattern V) :
    ∃ σ : Arrangement V n, (G.comap σ.symm).IsProjective ∧
      ∀ v w, G.Adj v w → σ.headDirection v w = d (v, w) := by
  obtain ⟨f, hf⟩ := exists_isPlacement hG d
  let : LinearOrder V := LinearOrder.lift' f hf.injective
  let σ := (Fintype.orderIsoFinOfCardEq V hn).symm
  refine ⟨σ.toEquiv, (Digraph.isProjective_iff _).2 fun v x hx y hy z hxz hzy ↦ ?_,
    fun v w h ↦ ?_⟩
  · rw [Digraph.reachable_comap] at hx hy ⊢
    rcases hxz.eq_or_lt with rfl | hxz
    · exact hx
    rcases hzy.eq_or_lt with rfl | hzy
    · exact hy
    exact hf.mem_of_between hx hy (σ.symm.strictMono hxz) (σ.symm.strictMono hzy)
  · rw [← hf.direction h]
    by_cases hvw : f v < f w
    · rw [HeadDirection.ofLT_eq_headInitial.2 hvw, Arrangement.headDirection_eq_headInitial]
      exact σ.strictMono hvw
    · rw [HeadDirection.ofLT_eq_headFinal.2 hvw, Arrangement.headDirection_eq_headFinal]
      exact fun h' ↦ hvw (σ.lt_iff_lt.1 h')

/-! ### Random linearization -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

instance : MeasurableSpace HeadDirection := ⊤

instance : DiscreteMeasurableSpace HeadDirection := ⟨fun _ ↦ trivial⟩

/-- The projective arrangements in which the arcs of `G` have the directions `d` gives them. -/
def linearizations {n : ℕ} (G : Digraph V) (d : DirectionPattern V) : Set (Arrangement V n) :=
  {σ | (∀ p : V × V, G.Adj p.1 p.2 → σ.pattern p = d p) ∧ (G.comap σ.symm).IsProjective}

variable {n : ℕ} {d : DirectionPattern V}

theorem linearizations_congr {d' : DirectionPattern V}
    (h : ∀ p : V × V, G.Adj p.1 p.2 → d p = d' p) :
    (linearizations G d : Set (Arrangement V n)) = linearizations G d' := by
  ext σ
  exact and_congr_left' (forall₂_congr fun p hp ↦ by rw [h p hp])

theorem linearizations_nonempty [Fintype V] (hn : Fintype.card V = n) (hG : G.IsBranching)
    (d : DirectionPattern V) : (linearizations G d : Set (Arrangement V n)).Nonempty := by
  obtain ⟨σ, h₁, h₂⟩ := exists_isProjective_headDirection_eq hn hG d
  exact ⟨σ, fun p hp ↦ h₂ _ _ hp, h₁⟩

theorem preimage_mirror_linearizations (hG : G.IsBranching) (d : DirectionPattern V) :
    Arrangement.mirror ⁻¹' (linearizations G d.swap : Set (Arrangement V n)) =
      linearizations G d := by
  ext σ
  refine and_congr (forall₂_congr fun p hp ↦ ?_) ?_
  · rw [Arrangement.pattern_apply, Arrangement.headDirection_mirror (hG.ne_of_adj hp),
      DirectionPattern.swap_apply, HeadDirection.swap_injective.eq_iff, Arrangement.pattern_apply]
  · exact Digraph.isProjective_mirror (G := G.comap σ.symm)

section Kernel

variable [Fintype V] [MeasurableSpace (Arrangement V n)] [DiscreteMeasurableSpace (Arrangement V n)]

/-- Random linearization: the uniform law on the projective arrangements with the given
directions. -/
noncomputable def linearize (G : Digraph V) : Kernel (DirectionPattern V) (Arrangement V n) :=
  Kernel.ofFunOfCountable fun d ↦ uniformOn (linearizations G d)

omit [DiscreteMeasurableSpace (Arrangement V n)] in
theorem linearize_apply (d : DirectionPattern V) :
    (linearize G d : Measure (Arrangement V n)) = uniformOn (linearizations G d) := rfl

theorem isMarkovKernel_linearize (hn : Fintype.card V = n) (hG : G.IsBranching) :
    IsMarkovKernel (linearize G : Kernel (DirectionPattern V) (Arrangement V n)) :=
  ⟨fun d ↦ isProbabilityMeasure_uniformOn (Set.toFinite _) (linearizations_nonempty hn hG d)⟩

/-- Random linearization realizes the directions it is given: a set of patterns that depends on the
directions of the arcs alone keeps its probability. -/
theorem linearize_comp_preimage_pattern (hn : Fintype.card V = n) (hG : G.IsBranching)
    (π : Measure (DirectionPattern V)) {S : Set (DirectionPattern V)}
    (hS : ∀ d d' : DirectionPattern V, (∀ p : V × V, G.Adj p.1 p.2 → d p = d' p) →
      (d ∈ S ↔ d' ∈ S)) :
    (linearize G ∘ₘ π : Measure (Arrangement V n)) (Arrangement.pattern ⁻¹' S) = π S := by
  rw [Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    ← lintegral_indicator_one (.of_discrete)]
  refine lintegral_congr fun d ↦ ?_
  rw [linearize_apply]
  by_cases h : d ∈ S
  · rw [Set.indicator_of_mem h, Pi.one_apply]
    exact uniformOn_eq_one_of (Set.toFinite _) (linearizations_nonempty hn hG d)
      fun σ hσ ↦ (hS _ _ hσ.1).2 h
  · rw [Set.indicator_of_notMem h, uniformOn_eq_zero_iff (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    exact fun σ hσ ↦ h ((hS _ _ hσ.1.1).1 hσ.2)

theorem linearize_comp_agree (hn : Fintype.card V = n) (hG : G.IsBranching)
    (π : Measure (DirectionPattern V)) (d : DirectionPattern V) :
    (linearize G ∘ₘ π : Measure (Arrangement V n))
        {σ | ∀ p : V × V, G.Adj p.1 p.2 → σ.pattern p = d p} =
      π {d' | ∀ p : V × V, G.Adj p.1 p.2 → d' p = d p} :=
  linearize_comp_preimage_pattern hn hG π
    (S := {d' : DirectionPattern V | ∀ p : V × V, G.Adj p.1 p.2 → d' p = d p})
    fun _ _ h ↦ forall₂_congr fun p hp ↦ by rw [h p hp]

theorem linearize_comp_singleton (π : Measure (DirectionPattern V)) {σ : Arrangement V n}
    (hσ : (G.comap σ.symm).IsProjective) :
    (linearize G ∘ₘ π : Measure (Arrangement V n)) {σ} =
      (Measure.count (linearizations G σ.pattern : Set (Arrangement V n)))⁻¹ *
        π {d | ∀ p : V × V, G.Adj p.1 p.2 → d p = σ.pattern p} := by
  rw [Measure.bind_apply .of_discrete (Kernel.aemeasurable _), ← lintegral_indicator_const
    .of_discrete]
  refine lintegral_congr fun d ↦ ?_
  rw [linearize_apply]
  by_cases h : ∀ p : V × V, G.Adj p.1 p.2 → d p = σ.pattern p
  · rw [Set.indicator_of_mem
      (s := {d : DirectionPattern V | ∀ p : V × V, G.Adj p.1 p.2 → d p = σ.pattern p}) h,
      linearizations_congr h, uniformOn,
      cond_apply .of_discrete, Set.inter_eq_right.2, Measure.count_singleton, mul_one]
    exact Set.singleton_subset_iff.2 ⟨fun _ _ ↦ rfl, hσ⟩
  · rw [Set.indicator_of_notMem
      (s := {d : DirectionPattern V | ∀ p : V × V, G.Adj p.1 p.2 → d p = σ.pattern p}) h,
      uniformOn_eq_zero_iff (Set.toFinite _), Set.inter_singleton_eq_empty]
    exact fun hd ↦ h fun p hp ↦ (hd.1 p hp).symm

/-- A density that depends on the directions of the arcs alone can be applied before or after
linearization. -/
theorem linearize_comp_withDensity (π : Measure (DirectionPattern V))
    {f : DirectionPattern V → ℝ≥0∞}
    (hf : ∀ d d' : DirectionPattern V, (∀ p : V × V, G.Adj p.1 p.2 → d p = d' p) → f d = f d') :
    (linearize G ∘ₘ π : Measure (Arrangement V n)).withDensity (fun σ ↦ f σ.pattern) =
      linearize G ∘ₘ π.withDensity f := by
  refine Measure.ext_of_singleton fun σ ↦ ?_
  rw [withDensity_apply _ .of_discrete, lintegral_singleton,
    Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    lintegral_withDensity_eq_lintegral_mul _ .of_discrete .of_discrete,
    ← lintegral_const_mul _ .of_discrete]
  refine lintegral_congr fun d ↦ ?_
  rw [Pi.mul_apply, linearize_apply]
  by_cases h : σ ∈ linearizations G d
  · rw [hf _ _ h.1]
  · rw [(uniformOn_eq_zero_iff (Set.toFinite _)).2 (Set.inter_singleton_eq_empty.2 h), mul_zero,
      mul_zero]

theorem linearize_comp_singleton_eq_zero (π : Measure (DirectionPattern V)) {σ : Arrangement V n}
    (hσ : ¬ (G.comap σ.symm).IsProjective) :
    (linearize G ∘ₘ π : Measure (Arrangement V n)) {σ} = 0 := by
  rw [Measure.bind_apply .of_discrete (Kernel.aemeasurable _)]
  refine (lintegral_congr fun d ↦ ?_).trans lintegral_zero
  rw [linearize_apply, uniformOn_eq_zero_iff (Set.toFinite _), Set.inter_singleton_eq_empty]
  exact fun hd ↦ hσ hd.2

/-- If the law of the directions is invariant under reversal, so is the law of the sentence. -/
theorem measurePreserving_mirror_linearize (hG : G.IsBranching) {π : Measure (DirectionPattern V)}
    (hπ : MeasurePreserving DirectionPattern.swap π π) :
    MeasurePreserving Arrangement.mirror (linearize G ∘ₘ π : Measure (Arrangement V n))
      (linearize G ∘ₘ π) := by
  refine ⟨.of_discrete, Measure.ext fun s _ ↦ ?_⟩
  have hc : ∀ s : Set (Arrangement V n), Measure.count (Arrangement.mirror ⁻¹' s) =
      Measure.count s := fun s ↦ by
    rw [Measure.count_apply .of_discrete, Measure.count_apply .of_discrete,
      Set.encard_preimage_of_bijective Arrangement.mirror_involutive.bijective]
  rw [Measure.map_apply .of_discrete .of_discrete,
    Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    Measure.bind_apply .of_discrete (Kernel.aemeasurable _),
    ← hπ.lintegral_comp .of_discrete]
  refine lintegral_congr fun d ↦ ?_
  have h := preimage_mirror_linearizations (n := n) hG d.swap
  rw [DirectionPattern.swap_swap] at h
  rw [linearize_apply, linearize_apply, uniformOn, uniformOn, cond_apply .of_discrete,
    cond_apply .of_discrete, ← h, ← Set.preimage_inter, hc, hc]

end Kernel

/-! ### Fair directions -/

/-- The law of independent directions, each head-initial or head-final with equal probability. -/
noncomputable def fairDirections (V : Type*) [Fintype V] : Measure (DirectionPattern V) :=
  .pi fun _ ↦ uniformOn .univ

section Fair

variable [Fintype V]

instance : Nonempty HeadDirection := ⟨.headInitial⟩

instance : IsProbabilityMeasure (uniformOn .univ : Measure HeadDirection) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

instance : IsProbabilityMeasure (fairDirections V) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem measurePreserving_swap_fairDirections :
    MeasurePreserving DirectionPattern.swap (fairDirections V) (fairDirections V) := by
  refine measurePreserving_pi (f := fun _ ↦ HeadDirection.swap) _ _ fun _ ↦ ⟨.of_discrete, ?_⟩
  refine Measure.ext_of_singleton fun s ↦ ?_
  rw [Measure.map_apply .of_discrete .of_discrete, show HeadDirection.swap ⁻¹' {s} = {s.swap} by
    ext; simp [HeadDirection.swap_eq_iff_eq_swap], uniformOn_univ, uniformOn_univ]
  simp

theorem fairDirections_agree [DecidableEq V] [DecidableRel G.Adj] (d : DirectionPattern V) :
    fairDirections V {d' | ∀ p : V × V, G.Adj p.1 p.2 → d' p = d p} = 2⁻¹ ^ G.arcs.card := by
  have : {d' : DirectionPattern V | ∀ p : V × V, G.Adj p.1 p.2 → d' p = d p} =
      Set.pi .univ fun p ↦ if G.Adj p.1 p.2 then {d p} else .univ := by
    ext d'
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine forall_congr' fun p ↦ ?_
    split_ifs with h <;> simp [h]
  rw [this, fairDirections, Measure.pi_pi, Digraph.arcs, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs
  · simp [uniformOn_univ, show Fintype.card HeadDirection = 2 from rfl]
  · exact measure_univ

end Fair

end WordOrder
