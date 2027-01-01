/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Preorder.Chain

import Mathlib.Tactic.LinearCombination

/-!
# Delannoy numbers and chains in a grid

The Delannoy number `D(n, k)` counts the paths from the corner `(0, 0)` of a grid to `(n, k)` by
steps `(1, 0)`, `(0, 1)`, and `(1, 1)`. The positions on such a path are a chain for the product
order that meets every row and every column, and every chain that meets them all arises in this way.
So `D(n, k)` is the number of such chains in the grid with `n + 1` rows and `k + 1` columns.

Without the condition on rows and columns the square grid with `n` rows has `2 ^ n` times as many
chains. Both numbers are sums over `i` of `(n.choose i) ^ 2` with a power of two, and the symmetry
of the binomial coefficients takes one sum to the other. The central numbers `D(n, n)` grow like
`(1 + √2) ^ (2 * n)`, up to a factor of at most `n + 1`.

## Main definitions

* `Nat.delannoy`: the Delannoy numbers, by recursion.
* `Finset.gridChains n k`: the chains in `range n ×ˢ range k`.
* `Finset.fullGridChains n k`: those that meet every row and every column.

## Main results

* `Nat.delannoy_eq_sum`: the Delannoy numbers as sums of products of binomial coefficients.
* `Finset.card_fullGridChains`: the Delannoy numbers count the chains that meet every row and every
  column.
* `Finset.card_gridChains_self`: the square grid has `2 ^ n` times as many chains as chains that
  meet every row and every column.
* `Nat.delannoy_self_le`, `Nat.le_delannoy_self`: the growth of the central Delannoy numbers.
-/

@[expose] public section

open Finset

/-! ### Delannoy numbers -/

/-- `∑ i, n.choose i * k.choose i * y ^ i`, which is the Delannoy number when `y = 2`. -/
private def chooseSum {R : Type*} [CommRing R] (y : R) (n k : ℕ) : R :=
  ∑ i ∈ range (n + 1), (n.choose i * k.choose i : ℕ) * y ^ i

section ChooseSum

variable {R : Type*} [CommRing R] (y : R)

private theorem chooseSum_eq_sum {n N : ℕ} (k : ℕ) (h : n ≤ N) :
    chooseSum y n k = ∑ i ∈ range (N + 1), (n.choose i * k.choose i : ℕ) * y ^ i := by
  refine sum_subset (range_mono (by omega)) fun i _ hi ↦ ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]
  simp

private theorem chooseSum_zero_left (k : ℕ) : chooseSum y 0 k = 1 := by simp [chooseSum]

private theorem chooseSum_zero_right (n : ℕ) : chooseSum y n 0 = 1 := by
  rw [chooseSum, sum_range_succ']
  simp

private theorem chooseSum_succ_succ (n k : ℕ) :
    chooseSum y (n + 1) (k + 1) + chooseSum y n k =
      chooseSum y n (k + 1) + chooseSum y (n + 1) k + y * chooseSum y n k := by
  have hy : y * chooseSum y n k =
      ∑ i ∈ range (n + 1), (n.choose i * k.choose i : ℕ) * y ^ (i + 1) := by
    rw [chooseSum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hy, chooseSum_eq_sum y k n.le_succ, chooseSum_eq_sum y (k + 1) n.le_succ, chooseSum,
    chooseSum,
    sum_range_succ' (n := n + 1), sum_range_succ' (n := n + 1), sum_range_succ' (n := n + 1),
    sum_range_succ' (n := n + 1)]
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right]
  have : ∀ a b c d e : R, a + d = b + c + e → a + 1 + (d + 1) = b + 1 + (c + 1) + e :=
    fun a b c d e h ↦ by linear_combination h
  push_cast
  simp only [pow_zero, mul_one]
  refine this _ _ _ _ _ ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

end ChooseSum

namespace Nat

/-- The Delannoy number: the number of lattice paths from `(0, 0)` to `(n, k)` by steps `(1, 0)`,
`(0, 1)`, and `(1, 1)`. -/
def delannoy : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | n + 1, k + 1 => delannoy n (k + 1) + delannoy (n + 1) k + delannoy n k

@[simp] theorem delannoy_zero_left (k : ℕ) : delannoy 0 k = 1 := by simp [delannoy]

@[simp] theorem delannoy_zero_right (n : ℕ) : delannoy n 0 = 1 := by cases n <;> simp [delannoy]

theorem delannoy_succ_succ (n k : ℕ) : delannoy (n + 1) (k + 1) =
    delannoy n (k + 1) + delannoy (n + 1) k + delannoy n k := by rw [delannoy]

private theorem cast_delannoy {R : Type*} [CommRing R] (n k : ℕ) :
    (delannoy n k : R) = chooseSum 2 n k := by
  induction n generalizing k with
  | zero => simp [chooseSum_zero_left]
  | succ n ih =>
    induction k with
    | zero => simp [chooseSum_zero_right]
    | succ k ih' =>
      rw [delannoy_succ_succ]
      push_cast
      rw [ih, ih', ih]
      linear_combination -chooseSum_succ_succ (2 : R) n k

theorem delannoy_eq_sum (n k : ℕ) :
    delannoy n k = ∑ i ∈ range (n + 1), n.choose i * k.choose i * 2 ^ i := by
  have := cast_delannoy (R := ℤ) n k
  rw [chooseSum] at this
  exact_mod_cast this

theorem delannoy_comm (n k : ℕ) : delannoy n k = delannoy k n := by
  have h (n k : ℕ) := (cast_delannoy (R := ℤ) n k).trans (chooseSum_eq_sum 2 k (n.le_add_right k))
  have := (h n k).trans ((sum_congr (by rw [Nat.add_comm n k]) fun i _ ↦ by
    rw [Nat.mul_comm]).trans (h k n).symm)
  exact_mod_cast this

/-! ### Growth of the central numbers -/

private theorem sum_choose_mul_sqrt_two (n : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * √2 ^ i = (1 + √2) ^ n := by
  rw [add_comm 1, add_pow]
  exact sum_congr rfl fun i _ ↦ by ring

private theorem cast_delannoy_self (n : ℕ) :
    (delannoy n n : ℝ) = ∑ i ∈ range (n + 1), ((n.choose i : ℝ) * √2 ^ i) ^ 2 := by
  rw [delannoy_eq_sum]
  push_cast
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, Real.sq_sqrt zero_le_two]
  ring

theorem delannoy_self_le (n : ℕ) : (delannoy n n : ℝ) ≤ ((1 + √2) ^ 2) ^ n := by
  rw [cast_delannoy_self, ← pow_mul, mul_comm, pow_mul, ← sum_choose_mul_sqrt_two]
  exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity

theorem le_delannoy_self (n : ℕ) : ((1 + √2) ^ 2) ^ n ≤ (n + 1) * (delannoy n n : ℝ) := by
  rw [cast_delannoy_self, ← pow_mul, mul_comm, pow_mul, ← sum_choose_mul_sqrt_two]
  simpa using sq_sum_le_card_mul_sum_sq (s := range (n + 1))
    (f := fun i ↦ (n.choose i : ℝ) * √2 ^ i)

end Nat

/-! ### Chains in a grid -/

namespace Finset

variable {n k : ℕ} {s : Finset (ℕ × ℕ)}

open Classical in
/-- The chains for the product order in the grid with `n` rows and `k` columns. -/
noncomputable def gridChains (n k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  {s ∈ (range n ×ˢ range k).powerset | IsChain (· ≤ ·) (s : Set (ℕ × ℕ))}

open Classical in
/-- The chains in the grid with `n` rows and `k` columns that meet every row and every column. -/
noncomputable def fullGridChains (n k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  {s ∈ gridChains n k | (∀ p < n, ∃ q, (p, q) ∈ s) ∧ ∀ q < k, ∃ p, (p, q) ∈ s}

theorem mem_gridChains : s ∈ gridChains n k ↔
    (∀ x ∈ s, x.1 < n ∧ x.2 < k) ∧ IsChain (· ≤ ·) (s : Set (ℕ × ℕ)) := by
  simp [gridChains, subset_iff]

theorem mem_fullGridChains : s ∈ fullGridChains n k ↔
    s ∈ gridChains n k ∧ (∀ p < n, ∃ q, (p, q) ∈ s) ∧ ∀ q < k, ∃ p, (p, q) ∈ s := by
  simp [fullGridChains]

@[simp] theorem gridChains_zero_left : gridChains 0 k = {∅} := by
  ext s
  rw [mem_gridChains, mem_singleton]
  exact ⟨fun h ↦ eq_empty_of_forall_notMem fun x hx ↦ (h.1 x hx).1.not_ge x.1.zero_le,
    by rintro rfl; simp⟩

@[simp] theorem gridChains_zero_right : gridChains n 0 = {∅} := by
  ext s
  rw [mem_gridChains, mem_singleton]
  exact ⟨fun h ↦ eq_empty_of_forall_notMem fun x hx ↦ (h.1 x hx).2.not_ge x.2.zero_le,
    by rintro rfl; simp⟩

/-- A chain without the last corner misses the last row or the last column. -/
private theorem mem_gridChains_succ_succ_and (h : (n, k) ∉ s) : s ∈ gridChains (n + 1) (k + 1) ↔
    s ∈ gridChains n (k + 1) ∪ gridChains (n + 1) k := by
  simp only [mem_union, mem_gridChains]
  constructor
  · rintro ⟨hb, hc⟩
    by_contra! hn
    obtain ⟨⟨p, q⟩, hx, hx'⟩ : ∃ x ∈ s, x.1 < n → k + 1 ≤ x.2 := by
      by_contra! h'
      exact hn.1 (fun x hx ↦ ⟨(h' x hx).1, (h' x hx).2⟩) hc
    obtain ⟨⟨p', q'⟩, hy, hy'⟩ : ∃ x ∈ s, x.1 < n + 1 → k ≤ x.2 := by
      by_contra! h'
      exact hn.2 (fun x hx ↦ ⟨(h' x hx).1, (h' x hx).2⟩) hc
    have h₁ := hb _ hx
    have h₂ := hb _ hy
    simp only at hx' hy' h₁ h₂
    obtain rfl : p = n := by
      by_contra hp
      have := hx' (by omega)
      omega
    obtain rfl : q' = k := by
      have := hy' h₂.1
      omega
    rcases hc.total hx hy with hle | hle
    · obtain rfl : p' = p := by have := hle.1; simp only at this; omega
      exact h hy
    · obtain rfl : q = q' := by have := hle.2; simp only at this; omega
      exact h hx
  · rintro (⟨hb, hc⟩ | ⟨hb, hc⟩) <;> exact ⟨fun x hx ↦ by have := hb x hx; omega, hc⟩

private theorem notMem_of_mem_union (h : s ∈ gridChains n (k + 1) ∪ gridChains (n + 1) k) :
    (n, k) ∉ s := fun hs ↦ by
  rw [mem_union, mem_gridChains, mem_gridChains] at h
  rcases h with h | h
  exacts [(h.1 _ hs).1.false, (h.1 _ hs).2.false]

private theorem insert_mem_gridChains (h : s ∈ gridChains (n + 1) (k + 1)) :
    insert (n, k) s ∈ gridChains (n + 1) (k + 1) := by
  rw [mem_gridChains] at h ⊢
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rcases mem_insert.1 hx with rfl | hx
    exacts [⟨n.lt_succ_self, k.lt_succ_self⟩, h.1 x hx]
  · rw [coe_insert]
    exact h.2.insert fun x hx _ ↦ .inr
      ⟨Nat.le_of_lt_succ (h.1 x hx).1, Nat.le_of_lt_succ (h.1 x hx).2⟩

private theorem erase_mem_gridChains (h : s ∈ gridChains n k) (x : ℕ × ℕ) :
    s.erase x ∈ gridChains n k := by
  rw [mem_gridChains] at h ⊢
  exact ⟨fun y hy ↦ h.1 y (mem_of_mem_erase hy), h.2.mono (by simp)⟩

private theorem gridChains_inter :
    gridChains n (k + 1) ∩ gridChains (n + 1) k = gridChains n k := by
  ext s
  simp only [mem_inter, mem_gridChains]
  exact ⟨fun ⟨h, h'⟩ ↦ ⟨fun x hx ↦ ⟨(h.1 x hx).1, (h'.1 x hx).2⟩, h.2⟩, fun h ↦
    ⟨⟨fun x hx ↦ by have := h.1 x hx; omega, h.2⟩, fun x hx ↦ by have := h.1 x hx; omega, h.2⟩⟩

private theorem injOn_insert_corner {S : Finset (Finset (ℕ × ℕ))}
    (h : S ⊆ gridChains n (k + 1) ∪ gridChains (n + 1) k) :
    Set.InjOn (insert (n, k)) (S : Set (Finset (ℕ × ℕ))) := fun s hs t ht hst ↦ by
  rw [← erase_insert (notMem_of_mem_union (h hs)), ← erase_insert (notMem_of_mem_union (h ht)), hst]

/-- A chain of the grid with one more row and one more column either misses the last row or the last
column, or adds the last corner to one that does. -/
theorem card_gridChains_succ_succ (n k : ℕ) :
    #(gridChains (n + 1) (k + 1)) + 2 * #(gridChains n k) =
      2 * #(gridChains n (k + 1)) + 2 * #(gridChains (n + 1) k) := by
  obtain ⟨A, hA⟩ : ∃ A, A = gridChains n (k + 1) ∪ gridChains (n + 1) k := ⟨_, rfl⟩
  have hsplit : gridChains (n + 1) (k + 1) = A ∪ A.image (insert (n, k)) := by
    ext s
    rw [mem_union, mem_image]
    constructor
    · intro hs
      by_cases h : (n, k) ∈ s
      · exact .inr ⟨s.erase (n, k), hA ▸ (mem_gridChains_succ_succ_and (by simp)).1
          (erase_mem_gridChains hs _), insert_erase h⟩
      · exact .inl (hA ▸ (mem_gridChains_succ_succ_and h).1 hs)
    · rintro (h | ⟨t, h, rfl⟩) <;> rw [hA] at h
      · exact (mem_gridChains_succ_succ_and (notMem_of_mem_union h)).2 h
      · exact insert_mem_gridChains ((mem_gridChains_succ_succ_and (notMem_of_mem_union h)).2 h)
  have hdisj : Disjoint A (A.image (insert (n, k))) := disjoint_left.2 fun s hs hs' ↦ by
    obtain ⟨t, -, rfl⟩ := mem_image.1 hs'
    exact notMem_of_mem_union (hA ▸ hs) (mem_insert_self _ _)
  have hcard := card_union_add_card_inter (gridChains n (k + 1)) (gridChains (n + 1) k)
  rw [gridChains_inter, ← hA] at hcard
  rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injOn (injOn_insert_corner hA.le)]
  omega

/-- The chains that meet every row and every column end in the last corner, and removing it may or
may not uncover the last row, and likewise the last column. -/
theorem card_fullGridChains_succ_succ (n k : ℕ) :
    #(fullGridChains (n + 1) (k + 1)) = #(fullGridChains n (k + 1)) +
      #(fullGridChains (n + 1) k) + #(fullGridChains n k) := by
  have h₁ : Disjoint (fullGridChains n (k + 1)) (fullGridChains (n + 1) k) :=
    disjoint_left.2 fun s hs hs' ↦ by
      rw [mem_fullGridChains, mem_gridChains] at hs hs'
      obtain ⟨q, hq⟩ := hs'.2.1 n n.lt_succ_self
      exact (hs.1.1 _ hq).1.false
  have h₂ : Disjoint (fullGridChains n (k + 1) ∪ fullGridChains (n + 1) k) (fullGridChains n k) :=
    disjoint_left.2 fun s hs hs' ↦ by
      rw [mem_union, mem_fullGridChains, mem_fullGridChains] at hs
      rw [mem_fullGridChains, mem_gridChains] at hs'
      rcases hs with hs | hs
      · obtain ⟨p, hp⟩ := hs.2.2 k k.lt_succ_self
        exact (hs'.1.1 _ hp).2.false
      · obtain ⟨q, hq⟩ := hs.2.1 n n.lt_succ_self
        exact (hs'.1.1 _ hq).1.false
  have hsub : fullGridChains n (k + 1) ∪ fullGridChains (n + 1) k ∪ fullGridChains n k ⊆
      gridChains n (k + 1) ∪ gridChains (n + 1) k := by
    intro s hs
    simp only [mem_union, mem_fullGridChains] at hs ⊢
    rcases hs with (hs | hs) | hs
    · exact .inl hs.1
    · exact .inr hs.1
    · rw [← gridChains_inter, mem_inter] at hs
      exact .inl hs.1.1
  rw [← card_union_of_disjoint h₁, ← card_union_of_disjoint h₂,
    ← card_image_of_injOn (injOn_insert_corner hsub)]
  congr 1
  ext s
  rw [mem_image]
  constructor
  · intro hs
    rw [mem_fullGridChains] at hs
    obtain ⟨hs, hr, hc⟩ := hs
    have hcorner : (n, k) ∈ s := by
      obtain ⟨q, hq⟩ := hr n n.lt_succ_self
      obtain ⟨p, hp⟩ := hc k k.lt_succ_self
      have hb := (mem_gridChains.1 hs).1
      have h₁ := hb _ hq
      have h₂ := hb _ hp
      rcases (mem_gridChains.1 hs).2.total hq hp with h | h
      · obtain rfl : p = n := by have := h.1; simp only at this h₂; omega
        exact hp
      · obtain rfl : q = k := by have := h.2; simp only at this h₁; omega
        exact hq
    refine ⟨s.erase (n, k), ?_, insert_erase hcorner⟩
    have hmem := (mem_gridChains_succ_succ_and (by simp)).1 (erase_mem_gridChains hs (n, k))
    have hr' : ∀ p < n, ∃ q, (p, q) ∈ s.erase (n, k) := fun p hp ↦
      (hr p (by omega)).imp fun q hq ↦ mem_erase.2 ⟨by simp; omega, hq⟩
    have hc' : ∀ q < k, ∃ p, (p, q) ∈ s.erase (n, k) := fun q hq ↦
      (hc q (by omega)).imp fun p hp ↦ mem_erase.2 ⟨by simp; omega, hp⟩
    by_cases hn : ∃ q, (n, q) ∈ s.erase (n, k)
    · have hmem : s.erase (n, k) ∈ gridChains (n + 1) k :=
        (mem_union.1 hmem).resolve_left fun h ↦ by
          obtain ⟨q, hq⟩ := hn
          exact ((mem_gridChains.1 h).1 _ hq).1.false
      refine mem_union_left _ (mem_union_right _ (mem_fullGridChains.2 ⟨hmem, fun p hp ↦ ?_, hc'⟩))
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      exacts [hr' p hp, hn]
    · have hb {p q : ℕ} (h : (p, q) ∈ s.erase (n, k)) : p < n :=
        (Nat.le_of_lt_succ ((mem_gridChains.1 hs).1 _ (mem_of_mem_erase h)).1).lt_of_ne
          fun he ↦ hn ⟨q, he ▸ h⟩
      have hmem' : s.erase (n, k) ∈ gridChains n (k + 1) := mem_gridChains.2
        ⟨fun x hx ↦ ⟨hb hx, ((mem_gridChains.1 hs).1 _ (mem_of_mem_erase hx)).2⟩,
          (mem_gridChains.1 (erase_mem_gridChains hs (n, k))).2⟩
      by_cases hk : ∃ p, (p, k) ∈ s.erase (n, k)
      · refine mem_union_left _ (mem_union_left _ (mem_fullGridChains.2
          ⟨hmem', hr', fun q hq ↦ ?_⟩))
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
        exacts [hc' q hq, hk]
      · refine mem_union_right _ (mem_fullGridChains.2 ⟨mem_gridChains.2 ⟨fun x hx ↦ ⟨hb hx, ?_⟩,
          (mem_gridChains.1 hmem').2⟩, hr', hc'⟩)
        exact (Nat.le_of_lt_succ ((mem_gridChains.1 hmem').1 _ hx).2).lt_of_ne
          fun he ↦ hk ⟨x.1, he ▸ hx⟩
  · rintro ⟨t, ht, rfl⟩
    refine mem_fullGridChains.2 ⟨insert_mem_gridChains
      ((mem_gridChains_succ_succ_and (notMem_of_mem_union (hsub ht))).2 (hsub ht)), ?_, ?_⟩
    · intro p hp
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · simp only [mem_union, mem_fullGridChains] at ht
        rcases ht with (ht | ht) | ht
        exacts [(ht.2.1 p hp).imp fun _ ↦ mem_insert_of_mem,
          (ht.2.1 p (by omega)).imp fun _ ↦ mem_insert_of_mem,
          (ht.2.1 p hp).imp fun _ ↦ mem_insert_of_mem]
      · exact ⟨k, mem_insert_self _ _⟩
    · intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · simp only [mem_union, mem_fullGridChains] at ht
        rcases ht with (ht | ht) | ht
        exacts [(ht.2.2 q (by omega)).imp fun _ ↦ mem_insert_of_mem,
          (ht.2.2 q hq).imp fun _ ↦ mem_insert_of_mem,
          (ht.2.2 q hq).imp fun _ ↦ mem_insert_of_mem]
      · exact ⟨n, mem_insert_self _ _⟩

@[simp] theorem card_fullGridChains_zero_zero : #(fullGridChains 0 0) = 1 := by
  simp [fullGridChains]

@[simp] theorem fullGridChains_zero_succ : fullGridChains 0 (k + 1) = ∅ := by
  ext s
  simp only [mem_fullGridChains, gridChains_zero_left, mem_singleton, notMem_empty, iff_false]
  rintro ⟨rfl, -, h⟩
  simpa using h 0 k.succ_pos

@[simp] theorem fullGridChains_succ_zero : fullGridChains (n + 1) 0 = ∅ := by
  ext s
  simp only [mem_fullGridChains, gridChains_zero_right, mem_singleton, notMem_empty, iff_false]
  rintro ⟨rfl, h, -⟩
  simpa using h 0 n.succ_pos

/-- The Delannoy numbers count the chains in a grid that meet every row and every column. -/
theorem card_fullGridChains (n k : ℕ) :
    #(fullGridChains (n + 1) (k + 1)) = Nat.delannoy n k := by
  induction n generalizing k with
  | zero =>
    induction k with
    | zero => simp [card_fullGridChains_succ_succ]
    | succ k ih => simpa [card_fullGridChains_succ_succ 0 (k + 1)] using ih
  | succ n ih =>
    induction k with
    | zero => simpa [card_fullGridChains_succ_succ (n + 1) 0] using ih 0
    | succ k ih' => rw [card_fullGridChains_succ_succ, ih, ih', ih, Nat.delannoy_succ_succ]

private theorem cast_card_gridChains (n k : ℕ) :
    (#(gridChains (n + 1) (k + 1)) : ℚ) = 2 ^ (n + k + 1) * chooseSum (1 / 2) n k := by
  have h (n k : ℕ) : (#(gridChains (n + 1) (k + 1)) : ℚ) + 2 * #(gridChains n k) =
      2 * #(gridChains n (k + 1)) + 2 * #(gridChains (n + 1) k) := by
    exact_mod_cast card_gridChains_succ_succ n k
  induction n generalizing k with
  | zero =>
    induction k with
    | zero =>
      have := h 0 0
      simp only [gridChains_zero_left, gridChains_zero_right, card_singleton] at this
      rw [chooseSum_zero_left]
      push_cast at this ⊢
      linarith
    | succ k ih =>
      have := h 0 (k + 1)
      simp only [gridChains_zero_left, card_singleton, ih, chooseSum_zero_left] at this
      rw [chooseSum_zero_left]
      push_cast at this ⊢
      linear_combination this
  | succ n ih =>
    induction k with
    | zero =>
      have := h (n + 1) 0
      simp only [gridChains_zero_right, card_singleton, ih, chooseSum_zero_right] at this
      rw [chooseSum_zero_right]
      push_cast at this ⊢
      linear_combination this
    | succ k ih' =>
      have := h (n + 1) (k + 1)
      rw [ih, ih', ih] at this
      linear_combination this - 2 ^ (n + k + 3) * chooseSum_succ_succ (1 / 2 : ℚ) n k

/-- The square grid with `n` rows has `2 ^ n` times as many chains as chains that meet every row and
every column. -/
theorem card_gridChains_self (n : ℕ) : #(gridChains n n) = 2 ^ n * #(fullGridChains n n) := by
  rcases n with _ | n
  · simp
  have h : (#(gridChains (n + 1) (n + 1)) : ℚ) =
      2 ^ (n + 1) * (#(fullGridChains (n + 1) (n + 1)) : ℚ) := by
    rw [cast_card_gridChains, card_fullGridChains, Nat.cast_delannoy, chooseSum, chooseSum,
      mul_sum, mul_sum, ← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi : i ≤ n := Nat.le_of_lt_succ (mem_range.1 hi)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show i + j + 1 - 1 - i = j by omega, Nat.choose_symm_add]
    have : (2 : ℚ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [show i + j + (i + j) + 1 = (i + j + 1) + i + j by omega, pow_add, pow_add _ _ i]
    linear_combination (2 ^ (i + j + 1) * 2 ^ i * (((i + j).choose j * (i + j).choose j : ℕ) : ℚ)) *
      this
  exact_mod_cast h

end Finset
