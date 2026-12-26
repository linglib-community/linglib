/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.DependencyGrammar.Basic
public import Linglib.Syntax.WordOrder.DirectionPattern
public import Linglib.Syntax.WordOrder.Harmony
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Order.SuccPred.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

/-!
# The weight of a direction pattern

A valuation `v` of the four orders of a head over a phrase weighs the direction patterns of a
whole sentence: the weight of a pattern is the product of `v` over the consecutive arcs of the
dependency tree. A preference stated for two heads becomes a distribution over the orders of a
tree, in which neighbouring dependencies influence one another.

Suppose that `v` values the two harmonic orders alike, that it shows a final-over-final effect,
and that the product of its two disharmonic values is less than the square of the harmonic one. In
a tree, every pair of consecutive dependencies then shows the same asymmetry. Let `Z s t` be
the total weight of the patterns with directions `s` and `t` at the pair. The lower dependency is
less often harmonic with the upper one when it is head-final than when it is head-initial, which
multiplied out is `Z F F * Z F I < Z I I * Z I F`.

A valuation that is a factor for disharmony times one factor for each head weighs a tree in the
same form. The interaction between dependencies is then harmony alone, and all else is a weight on
each dependency by itself, which depends on how many dependents and heads its two ends have.

## Main definitions

* `WordOrder.DirectionPattern.weight`: the product of a valuation over consecutive arcs.

## Main results

* `WordOrder.DirectionPattern.weight_eq_pow_mul_prod`: a valuation that is a factor for disharmony
  times one factor for each head weighs a tree by its disharmony and by one factor for each arc.
* `WordOrder.DirectionPattern.sum_weight_swap`: a valuation invariant under reversal gives a pair
  of directions at two dependencies the weight of the reversed pair, so that it shows no such
  asymmetry.
* `WordOrder.DirectionPattern.sum_weight_mul_sum_weight_lt`: the asymmetry at every pair of
  consecutive arcs of a tree.

## Implementation notes

A product over pairs of heads is one way to extend a valuation to a tree, the one by which a factor
for each occurrence of an order acts. A theory that averages the scores of the phrases of a
sentence extends its valuation differently, and the results here are not about it.

The final-over-final effect itself is not inherited by every pair of a tree, and so the
conclusion compares products of weights and not `Z F I` with `Z I F`. The condition on the product
of the disharmonic values follows from a preference for harmony and is weaker. It is met by a
penalty on final over initial alone, whose other three values are equal.

The asymmetry is stated for patterns weighed also by factors of the single dependencies, none of
which favours head-final order. The proof sums out one dependency at a time, the last first, and
this turns the weights of the remaining dependencies into others of the same kind.

## References

* [biberauer-holmberg-roberts-2014]
* [jing-blasi-bickel-2022]
-/

@[expose] public section

open DependencyGrammar Finset Function

namespace WordOrder

variable {R : Type*}

section Induction

variable [CommRing R] {ι : Type*} [DecidableEq ι] {r : ι → ι → Prop} [DecidableRel r]
  {v : HeadDirection → HeadDirection → R} {g : ι → HeadDirection → R} {S : Finset ι} {a b e q : ι}

/-- The product of the single weights `g` over `S` and of `v` over the pairs related by `r`. -/
private def fieldWeight (r : ι → ι → Prop) [DecidableRel r]
    (v : HeadDirection → HeadDirection → R) (g : ι → HeadDirection → R) (S : Finset ι)
    (d : ι → HeadDirection) : R :=
  ∏ e ∈ S, g e (d e) * ∏ q ∈ S with r q e, v (d q) (d e)

private theorem fieldWeight_update (he : e ∉ S) (d : ι → HeadDirection) (s : HeadDirection) :
    fieldWeight r v g S (update d e s) = fieldWeight r v g S d := by
  have h : ∀ i ∈ S, update d e s i = d i := fun i hi ↦
    update_of_ne (ne_of_mem_of_not_mem hi he) _ _
  refine prod_congr rfl fun i hi ↦ ?_
  rw [h i hi]
  exact congrArg _ (prod_congr rfl fun q hq ↦ by rw [h q (mem_filter.1 hq).1])

private theorem fieldWeight_eq_erase (he : e ∈ S) (hl : ∀ i ∈ S, ¬ r e i)
    (d : ι → HeadDirection) :
    fieldWeight r v g S d =
      (g e (d e) * ∏ q ∈ S.erase e with r q e, v (d q) (d e)) *
        fieldWeight r v g (S.erase e) d := by
  have h : ∀ i ∈ S, ({q ∈ S | r q i} : Finset ι) = {q ∈ S.erase e | r q i} := fun i hi ↦ by
    ext q
    simp only [mem_filter, mem_erase]
    exact ⟨fun hq ↦ ⟨⟨fun hqe ↦ hl i hi (hqe ▸ hq.2), hq.1⟩, hq.2⟩, fun hq ↦ ⟨hq.1.2, hq.2⟩⟩
  rw [fieldWeight, ← mul_prod_erase _ _ he, h e he]
  exact congrArg _ (prod_congr rfl fun i hi ↦ by rw [h i (mem_of_mem_erase hi)])

private theorem filter_erase_eq_singleton (hu : ∀ p q e, r p e → r q e → p = q) (hq : q ∈ S)
    (hqe : r q e) (hl : ∀ i ∈ S, ¬ r e i) (he : e ∈ S) :
    ({p ∈ S.erase e | r p e} : Finset ι) = {q} := by
  ext p
  simp only [mem_filter, mem_erase, mem_singleton]
  refine ⟨fun hp ↦ hu _ _ _ hp.2 hqe, ?_⟩
  rintro rfl
  exact ⟨⟨fun h ↦ hl e he (h ▸ hqe), hq⟩, hqe⟩

private theorem filter_erase_eq_empty (h : ∀ q ∈ S, ¬ r q e) :
    ({p ∈ S.erase e | r p e} : Finset ι) = ∅ :=
  filter_eq_empty_iff.2 fun _ hp ↦ h _ (mem_of_mem_erase hp)

variable [Fintype ι]

private theorem two_mul_sum (e : ι) (F : (ι → HeadDirection) → R) :
    2 * ∑ d, F d = ∑ d, ∑ s, F (update d e s) := by
  have h : Involutive fun x : (ι → HeadDirection) × HeadDirection ↦
      (update x.1 e x.2, x.1 e) := fun x ↦ by simp
  rw [← Fintype.sum_prod_type', ← h.bijective.sum_comp, Fintype.sum_prod_type]
  simp [mul_sum, two_mul, show Fintype.card HeadDirection = 2 from rfl]

/-- Summing out a dependency that is last and whose direction is prescribed. -/
private theorem two_mul_sum_prescribed {φ : (ι → HeadDirection) → R}
    (hφ : ∀ d s, φ (update d e s) = φ d) (he : e ∈ S) (hl : ∀ i ∈ S, ¬ r e i)
    (t : HeadDirection) :
    2 * ∑ d, (if d e = t then φ d else 0) * fieldWeight r v g S d =
      g e t * ∑ d, φ d * ((∏ q ∈ S.erase e with r q e, v (d q) t) *
        fieldWeight r v g (S.erase e) d) := by
  rw [two_mul_sum e, mul_sum]
  refine sum_congr rfl fun d _ ↦ ?_
  have hp : ∀ s, ∏ q ∈ S.erase e with r q e, v (update d e s q) s =
      ∏ q ∈ S.erase e with r q e, v (d q) s := fun s ↦ prod_congr rfl fun q hq ↦ by
    rw [update_of_ne (ne_of_mem_erase (mem_filter.1 hq).1)]
  simp only [fieldWeight_eq_erase he hl, fieldWeight_update (notMem_erase e S), update_self, hp,
    hφ, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

/-- Summing out a dependency that is last leaves weights on the others of the same kind. -/
private theorem exists_sum_erase [LinearOrder R] [IsStrictOrderedRing R]
    (hu : ∀ p q e, r p e → r q e → p = q)
    (hv : ∀ s t, 0 ≤ v s t) (hd : ∀ s, 0 < v s s)
    (hM : ∀ x y, 0 < x → 0 < y → x ≤ y → v .headFinal .headInitial * y +
      v .headFinal .headFinal * x ≤ v .headInitial .headInitial * y + v .headInitial .headFinal * x)
    (hg : ∀ i s, 0 < g i s) (hg' : ∀ i, g i .headFinal ≤ g i .headInitial)
    (he : e ∈ S) (hl : ∀ i ∈ S, ¬ r e i) :
    ∃ g' : ι → HeadDirection → R, ∃ c > 0, (∀ i s, 0 < g' i s) ∧
      (∀ i, g' i .headFinal ≤ g' i .headInitial) ∧
      ∀ φ : (ι → HeadDirection) → R, (∀ d s, φ (update d e s) = φ d) →
        2 * ∑ d, φ d * fieldWeight r v g S d =
          c * ∑ d, φ d * fieldWeight r v g' (S.erase e) d := by
  have key : ∀ φ : (ι → HeadDirection) → R, (∀ d s, φ (update d e s) = φ d) →
      2 * ∑ d, φ d * fieldWeight r v g S d = ∑ d, φ d * ((∑ t, g e t *
        ∏ q ∈ S.erase e with r q e, v (d q) t) * fieldWeight r v g (S.erase e) d) := fun φ hφ ↦ by
    have hs : ∀ d : ι → HeadDirection, φ d * fieldWeight r v g S d =
        ∑ t, (if d e = t then φ d else 0) * fieldWeight r v g S d := fun d ↦ by simp
    simp only [hs]
    rw [sum_comm, mul_sum]
    simp only [two_mul_sum_prescribed hφ he hl, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ ↦ sum_congr rfl fun t _ ↦ by ring
  by_cases h : ∃ q ∈ S, r q e
  · obtain ⟨q, hq, hqe⟩ := h
    have hqe' : q ≠ e := fun h ↦ hl e he (h ▸ hqe)
    have hM₀ : ∀ s, 0 < ∑ t, g e t * v s t := fun s ↦ by
      refine sum_pos' (fun t _ ↦ mul_nonneg (hg e t).le (hv s t)) ⟨s, mem_univ _, ?_⟩
      exact mul_pos (hg e s) (hd s)
    refine ⟨fun i s ↦ g i s * if i = q then ∑ t, g e t * v s t else 1, 1, one_pos,
      fun i s ↦ ?_, fun i ↦ ?_, fun φ hφ ↦ ?_⟩
    · dsimp only
      split_ifs
      exacts [mul_pos (hg i s) (hM₀ s), by simpa using hg i s]
    · dsimp only
      split_ifs
      · refine mul_le_mul (hg' i) ?_ (hM₀ _).le (hg i _).le
        have := hM _ _ (hg e .headFinal) (hg e .headInitial) (hg' e)
        simp only [HeadDirection.sum_univ]
        linarith
      · simpa using hg' i
    · rw [key φ hφ, one_mul, filter_erase_eq_singleton hu hq hqe hl he]
      refine sum_congr rfl fun d _ ↦ congrArg _ ?_
      simp only [prod_singleton, fieldWeight, prod_mul_distrib]
      rw [prod_ite_eq' (S.erase e) q fun i ↦ ∑ t, g e t * v (d i) t,
        ite_eq_left (mem_erase.2 ⟨hqe', hq⟩)]
      ring
  · push Not at h
    refine ⟨g, ∑ t, g e t, sum_pos (fun t _ ↦ hg e t) ⟨.headFinal, mem_univ _⟩, hg, hg',
      fun φ hφ ↦ ?_⟩
    rw [key φ hφ, filter_erase_eq_empty h, mul_sum]
    exact sum_congr rfl fun d _ ↦ by simp only [prod_empty, mul_one]; ring

private theorem sum_fieldWeight_pos [LinearOrder R] [IsStrictOrderedRing R]
    (hv : ∀ s t, 0 ≤ v s t) (hd : ∀ s, 0 < v s s) (hg : ∀ i s, 0 < g i s) :
    0 < ∑ d, fieldWeight r v g S d := by
  refine sum_pos' (fun d _ ↦ prod_nonneg fun i _ ↦ ?_) ⟨fun _ ↦ .headInitial, mem_univ _, ?_⟩
  · exact mul_nonneg (hg _ _).le (prod_nonneg fun _ _ ↦ hv _ _)
  · exact prod_pos fun i _ ↦ mul_pos (hg _ _) (prod_pos fun _ _ ↦ hd _)

variable [LinearOrder R] [IsStrictOrderedRing R]

private theorem mul_sq_lt_mul_sq_of_le {α β x y z w : R} (hβ : 0 ≤ β) (hx : 0 < x) (hxy : x ≤ y)
    (h : β * z ^ 2 < α * w ^ 2) : β * (x * z) ^ 2 < α * (y * w) ^ 2 :=
  calc β * (x * z) ^ 2 = x ^ 2 * (β * z ^ 2) := by ring
    _ ≤ y ^ 2 * (β * z ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hxy 2) (mul_nonneg hβ (sq_nonneg z))
    _ < y ^ 2 * (α * w ^ 2) := mul_lt_mul_of_pos_left h (pow_pos (hx.trans_le hxy) 2)
    _ = α * (y * w) ^ 2 := by ring

private theorem mul_sq_lt_mul_sq_iff {α β c z w z' w' : R} (hc : 0 < c) (hz : 2 * z = c * z')
    (hw : 2 * w = c * w') (h : β * z' ^ 2 < α * w' ^ 2) : β * z ^ 2 < α * w ^ 2 := by
  have h₁ : 4 * (β * z ^ 2) = c ^ 2 * (β * z' ^ 2) := by
    linear_combination β * (2 * z + c * z') * hz
  have h₂ : 4 * (α * w ^ 2) = c ^ 2 * (α * w' ^ 2) := by
    linear_combination α * (2 * w + c * w') * hw
  have := mul_lt_mul_of_pos_left h (pow_pos hc 2)
  linarith

variable (hr : WellFounded fun x y ↦ r y x)
  (hu : ∀ p q e, r p e → r q e → p = q)
  (hv : ∀ s t, 0 ≤ v s t) (hd : ∀ s, 0 < v s s)
  (hM : ∀ x y, 0 < x → 0 < y → x ≤ y → v .headFinal .headInitial * y +
    v .headFinal .headFinal * x ≤ v .headInitial .headInitial * y + v .headInitial .headFinal * x)
  (hs : v .headFinal .headFinal = v .headInitial .headInitial)
  (he : v .headFinal .headInitial < v .headInitial .headFinal)
  (hm : v .headInitial .headFinal * v .headFinal .headInitial < v .headInitial .headInitial ^ 2)
include hr hu hv hd hM hs he hm

/-- The marginal of a single dependency leans towards head-initial order. -/
private theorem marginal_lt (hg : ∀ i s, 0 < g i s)
    (hg' : ∀ i, g i .headFinal ≤ g i .headInitial) (ha : a ∈ S) :
    v .headFinal .headInitial *
        (∑ d, (if d a = .headFinal then 1 else 0) * fieldWeight r v g S d) ^ 2 <
      v .headInitial .headFinal *
        (∑ d, (if d a = .headInitial then 1 else 0) * fieldWeight r v g S d) ^ 2 := by
  induction hn : #S generalizing S g a with
  | zero => simp [card_eq_zero.1 hn] at ha
  | succ n ih =>
  by_cases hl : ∀ i ∈ S, ¬ r a i
  · have key := two_mul_sum_prescribed (v := v) (g := g) (φ := fun _ ↦ 1) (fun _ _ ↦ rfl) ha hl
    by_cases h : ∃ q ∈ S, r q a
    · obtain ⟨q, hq, hqa⟩ := h
      have hq' : q ∈ S.erase a := mem_erase.2 ⟨fun h ↦ hl a ha (h ▸ hqa), hq⟩
      have IH := ih hg hg' hq' (by rw [card_erase_of_mem ha, hn]; rfl)
      simp only [filter_erase_eq_singleton hu hq hqa hl ha, prod_singleton, one_mul] at key
      have split : ∀ t, ∑ d, v (d q) t * fieldWeight r v g (S.erase a) d =
          v .headInitial t * ∑ d, (if d q = .headInitial then 1 else 0) *
              fieldWeight r v g (S.erase a) d +
            v .headFinal t * ∑ d, (if d q = .headFinal then 1 else 0) *
              fieldWeight r v g (S.erase a) d := fun t ↦ by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun d _ ↦ ?_
        cases d q <;> simp
      simp only [split] at key
      refine mul_sq_lt_mul_sq_iff one_pos ((key _).trans (one_mul _).symm)
        ((key _).trans (one_mul _).symm)
        (mul_sq_lt_mul_sq_of_le (hv _ _) (hg a _) (hg' a) (sub_pos.1 ?_))
      rw [hs]
      refine (mul_pos (sub_pos.2 hm) (sub_pos.2 IH)).trans_eq ?_
      ring
    · push Not at h
      simp only [filter_erase_eq_empty h, prod_empty, one_mul] at key
      have hZ := sum_fieldWeight_pos (r := r) (S := S.erase a) hv hd hg
      refine mul_sq_lt_mul_sq_iff one_pos ((key _).trans (one_mul _).symm)
        ((key _).trans (one_mul _).symm)
        (mul_sq_lt_mul_sq_of_le (hv _ _) (hg a _) (hg' a) ?_)
      exact mul_lt_mul_of_pos_right he (pow_pos hZ 2)
  · push Not at hl
    obtain ⟨i, hi, hai⟩ := hl
    obtain ⟨e, heS, hle⟩ := hr.has_min (S : Set ι) ⟨a, ha⟩
    have hea : e ≠ a := fun h ↦ hle i hi (h ▸ hai)
    obtain ⟨g₁, c, hc, h₁, h₁', hφ⟩ := exists_sum_erase hu hv hd hM hg hg' heS hle
    have hinv : ∀ t (d : ι → HeadDirection) s,
        (if update d e s a = t then (1 : R) else 0) = if d a = t then 1 else 0 := fun t d s ↦ by
      rw [update_of_ne (Ne.symm hea)]
    exact mul_sq_lt_mul_sq_iff hc (hφ _ (hinv _)) (hφ _ (hinv _))
      (ih h₁ h₁' (mem_erase.2 ⟨Ne.symm hea, ha⟩) (by rw [card_erase_of_mem heS, hn]; rfl))

/-- The asymmetry at a related pair, for weights that favour head-initial order. -/
private theorem sum_mul_sum_lt (hg : ∀ i s, 0 < g i s)
    (hg' : ∀ i, g i .headFinal ≤ g i .headInitial) (ha : a ∈ S)
    (hb : b ∈ S) (hab : r a b) (Z : HeadDirection → HeadDirection → R)
    (hZ : ∀ s t, Z s t =
      ∑ d, (if d b = t then if d a = s then 1 else 0 else 0) * fieldWeight r v g S d) :
    Z .headFinal .headFinal * Z .headFinal .headInitial <
      Z .headInitial .headInitial * Z .headInitial .headFinal := by
  induction hn : #S generalizing S g Z with
  | zero => simp [card_eq_zero.1 hn] at ha
  | succ n ih =>
  obtain ⟨e, heS, hl⟩ := hr.has_min (S : Set ι) ⟨a, ha⟩
  have hea : e ≠ a := fun h ↦ hl b hb (h ▸ hab)
  have ha' : a ∈ S.erase e := mem_erase.2 ⟨hea.symm, ha⟩
  have hinv : ∀ s (d : ι → HeadDirection) u,
      (if update d e u a = s then (1 : R) else 0) = if d a = s then 1 else 0 := fun s d u ↦ by
    rw [update_of_ne hea.symm]
  by_cases heb : e = b
  · subst heb
    have key := fun s t ↦ two_mul_sum_prescribed (r := r) (v := v) (g := g)
      (φ := fun d ↦ if d a = s then 1 else 0) (hinv s) hb hl t
    simp only [← hZ, filter_erase_eq_singleton hu ha hab hl hb, prod_singleton] at key
    have key' : ∀ s t, 2 * Z s t = g e t * (v s t * ∑ d, (if d a = s then 1 else 0) *
        fieldWeight r v g (S.erase e) d) := fun s t ↦ by
      rw [key, mul_sum (a := v s t)]
      refine congrArg _ (sum_congr rfl fun d _ ↦ ?_)
      split_ifs with h
      · rw [h]; ring
      · ring
    have h := marginal_lt hr hu hv hd hM hs he hm hg hg' ha'
    have hc := mul_pos (mul_pos (hg e .headFinal) (hg e .headInitial)) (hd .headInitial)
    have h₁ : 4 * (Z .headFinal .headFinal * Z .headFinal .headInitial) =
        (2 * Z .headFinal .headFinal) * (2 * Z .headFinal .headInitial) := by ring
    have h₂ : 4 * (Z .headInitial .headInitial * Z .headInitial .headFinal) =
        (2 * Z .headInitial .headInitial) * (2 * Z .headInitial .headFinal) := by ring
    rw [key', key', hs] at h₁
    rw [key', key'] at h₂
    have := mul_lt_mul_of_pos_left h hc
    linarith
  · obtain ⟨g₁, c, hc, h₁, h₁', hφ⟩ := exists_sum_erase hu hv hd hM hg hg' heS hl
    have hinv' : ∀ s t (d : ι → HeadDirection) u,
        (if update d e u b = t then if update d e u a = s then (1 : R) else 0 else 0) =
          if d b = t then if d a = s then 1 else 0 else 0 := fun s t d u ↦ by
      rw [update_of_ne hea.symm, update_of_ne (Ne.symm heb)]
    have IH := ih h₁ h₁' ha' (mem_erase.2 ⟨Ne.symm heb, hb⟩) _ (fun _ _ ↦ rfl)
      (by rw [card_erase_of_mem heS, hn]; rfl)
    have key := fun s t ↦ (hZ s t ▸ hφ _ (hinv' s t) :)
    have h₁ := congrArg₂ (· * ·) (key .headFinal .headFinal) (key .headFinal .headInitial)
    have h₂ := congrArg₂ (· * ·) (key .headInitial .headInitial) (key .headInitial .headFinal)
    have := mul_lt_mul_of_pos_left IH (pow_pos hc 2)
    linarith

end Induction

namespace DirectionPattern

variable {V : Type*} [Fintype V] [DecidableEq V]

section Preorder

variable [Preorder V] [DecidableRel (α := V) (· ⋖ ·)]

/-- The weight of a pattern under a valuation of the four orders of a head over a phrase: the
product of the valuation over the consecutive arcs of the tree. -/
def weight [CommMonoid R] (v : HeadDirection → HeadDirection → R) (d : DirectionPattern V) : R :=
  ∏ x ∈ consecutiveArcs V, v (d x.1) (d x.2)

/-- The weight that counts a factor `ε` for final over initial alone. -/
theorem weight_ite [CommMonoid R] (ε : R) (d : DirectionPattern V) :
    d.weight (fun s t ↦ if s = .headFinal ∧ t = .headInitial then ε else 1) =
      ε ^ #(d.finalOverInitial (consecutiveArcs V)) := by
  rw [weight, prod_ite, prod_const, prod_const_one, mul_one]
  rfl

/-- If a valuation is a factor `κ` for disharmony times one factor for each head, then the weight of
a pattern is a power of `κ`, counting its disharmonic pairs, times one factor for each arc. The
factor of an arc depends on the number of dependents of its dependent and on the number of heads
of its head. -/
theorem weight_eq_pow_mul_prod [CommMonoid R] {v : HeadDirection → HeadDirection → R} {κ : R}
    {a b : HeadDirection → R} (h : ∀ s t, v s t = a s * b t * if s = t then 1 else κ)
    (d : DirectionPattern V) :
    d.weight v = κ ^ #(d.disharmonic (consecutiveArcs V)) *
      ∏ p ∈ arcs V,
        (a (d p) ^ #{w | p.2 ⋖ w} * b (d p) ^ #{u | u ⋖ p.1}) := by
  have hκ : ∏ x ∈ consecutiveArcs V, (if d x.1 = d x.2 then 1 else κ) =
      κ ^ #(d.disharmonic (consecutiveArcs V)) := by
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    rfl
  simp only [weight, h]
  rw [prod_mul_distrib, prod_mul_distrib, hκ, prod_consecutiveArcs_fst fun p ↦ a (d p),
    prod_consecutiveArcs_snd fun p ↦ b (d p), prod_mul_distrib, mul_comm]

theorem sum_weight_swap [CommSemiring R] {v : HeadDirection → HeadDirection → R}
    (hv : ∀ top bottom, v top.swap bottom.swap = v top bottom) (p q : V × V)
    (s t : HeadDirection) :
    ∑ d : DirectionPattern V with d p = s.swap ∧ d q = t.swap, d.weight v =
      ∑ d : DirectionPattern V with d p = s ∧ d q = t, d.weight v := by
  refine sum_nbij' swap swap ?_ ?_ (fun d _ ↦ d.swap_swap) (fun d _ ↦ d.swap_swap) fun d _ ↦ ?_
  · simp [HeadDirection.swap_eq_iff_eq_swap]
  · simp +contextual
  · exact (prod_congr rfl fun x _ ↦ hv (d x.1) (d x.2)).symm

end Preorder

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {v : HeadDirection → HeadDirection → R}

/-- A preference for harmony bounds the product of the two disharmonic values. -/
theorem _root_.WordOrder.PrefersHarmony.mul_lt_sq (hv : PrefersHarmony v)
    (h₀ : 0 ≤ v .headFinal .headInitial) (h₁ : 0 ≤ v .headInitial .headFinal) :
    v .headInitial .headFinal * v .headFinal .headInitial < v .headInitial .headInitial ^ 2 := by
  rw [sq]
  exact mul_lt_mul'' (hv _ _ _ (by decide)) (hv _ _ _ (by decide)) h₁ h₀

/-- Let a valuation with equal harmonic values show a final-over-final effect, and let the product
of its disharmonic values be less than the square of the harmonic one. Weigh the patterns on a
tree by it and by factors `g` for the single dependencies, none of which favours head-final
order. Then at every pair of consecutive arcs the lower dependency is less often harmonic with the
upper one when it is head-final than when it is head-initial. -/
theorem sum_weight_mul_sum_weight_lt [PartialOrder V] [PredOrder V]
    [DecidableRel (α := V) (· ⋖ ·)] (h₀ : 0 ≤ v .headFinal .headInitial)
    (hp : 0 < v .headInitial .headInitial)
    (hs : v .headFinal .headFinal = v .headInitial .headInitial) (he : FinalOverFinalEffect v)
    (hm : v .headInitial .headFinal * v .headFinal .headInitial < v .headInitial .headInitial ^ 2)
    {g : V × V → HeadDirection → R} (hg : ∀ p s, 0 < g p s)
    (hg' : ∀ p, g p .headFinal ≤ g p .headInitial)
    {x : (V × V) × (V × V)} (hx : x ∈ consecutiveArcs V) :
    (∑ d : DirectionPattern V with d x.1 = .headFinal ∧ d x.2 = .headFinal,
          (∏ p, g p (d p)) * d.weight v) *
        ∑ d : DirectionPattern V with d x.1 = .headFinal ∧ d x.2 = .headInitial,
          (∏ p, g p (d p)) * d.weight v <
      (∑ d : DirectionPattern V with d x.1 = .headInitial ∧ d x.2 = .headInitial,
          (∏ p, g p (d p)) * d.weight v) *
        ∑ d : DirectionPattern V with d x.1 = .headInitial ∧ d x.2 = .headFinal,
          (∏ p, g p (d p)) * d.weight v := by
  let r : V × V → V × V → Prop := fun p q ↦ p ∈ arcs V ∧ q ∈ arcs V ∧ p.2 = q.1
  have : DecidableRel r := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
  have hw : ∀ d : DirectionPattern V, (∏ p, g p (d p)) * d.weight v =
      fieldWeight r v g univ d := fun d ↦ by
    rw [fieldWeight, prod_mul_distrib, weight]
    simp only [prod_filter]
    rw [← prod_product_right' univ univ fun q e ↦ if r q e then v (d q) (d e) else 1,
      ← prod_filter]
    refine congrArg _ (prod_congr ?_ fun _ _ ↦ rfl)
    ext y
    simp only [consecutiveArcs, mem_filter, mem_product, mem_univ, true_and, and_assoc, r]
  have hr : WellFounded fun x y ↦ r y x := by
    refine Subrelation.wf (fun {p q} h ↦ ?_) (InvImage.wf Prod.snd (wellFounded_gt (α := V)))
    exact (h.2.2 ▸ (mem_arcs.1 h.2.1).lt : q.2 < p.2)
  have hu : ∀ p q e, r p e → r q e → p = q := fun p q e hp hq ↦ by
    have h : p.2 = q.2 := hp.2.2.trans hq.2.2.symm
    exact Prod.ext ((mem_arcs.1 hp.1).pred_eq.symm.trans
      ((congrArg _ h).trans (mem_arcs.1 hq.1).pred_eq)) h
  have he' : v .headFinal .headInitial < v .headInitial .headFinal := he
  have hlt : v .headFinal .headInitial < v .headInitial .headInitial := by
    refine lt_of_pow_lt_pow_left₀ 2 hp.le (hm.trans_le' ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right he'.le h₀
  obtain ⟨hx₁, hx₂⟩ := mem_filter.1 hx
  obtain ⟨hx₁, hx₁'⟩ := mem_product.1 hx₁
  refine sum_mul_sum_lt (r := r) (v := v) (g := g) (S := univ) (a := x.1) (b := x.2)
    hr hu ?_ ?_ ?_ hs he' hm hg hg' (mem_univ _) (mem_univ _) ⟨hx₁, hx₁', hx₂⟩
    (fun s t ↦ ∑ d : DirectionPattern V with d x.1 = s ∧ d x.2 = t,
      (∏ p, g p (d p)) * d.weight v) fun s t ↦ ?_
  · rintro (_ | _) (_ | _)
    exacts [hp.le, h₀.trans he'.le, h₀, hs ▸ hp.le]
  · rintro (_ | _)
    exacts [hp, hs ▸ hp]
  · intro x y hx hy hxy
    rw [hs]
    nlinarith [mul_nonneg (sub_pos.2 hlt).le (sub_nonneg.2 hxy), mul_pos (sub_pos.2 he') hx]
  · rw [sum_filter]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [hw]
    by_cases h₁ : d x.1 = s <;> by_cases h₂ : d x.2 = t <;> simp [h₁, h₂]

end DirectionPattern

end WordOrder
