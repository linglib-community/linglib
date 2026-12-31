/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The greedy algorithm for submodular covers

Let `f` be a function from finite sets to the natural numbers such that adding an element to a set
increases `f` by at least as much as adding it to a larger set. Such a function is nondecreasing
and submodular. The submodular set covering problem asks for a smallest set on which `f` takes its
greatest value. For example, `f` may count the points covered by a collection of sets.

The greedy algorithm builds a set one element at a time, each time adding one that increases `f`
the most, and stops when none increases it. We show that it uses at most `harmonic n` times as many
elements as any set on which `f` is greatest, where `n` is the most that one element adds at the
start and `harmonic n` is `1 + 1/2 + ⋯ + 1/n`.

`[UPSTREAM]` candidate for `Mathlib/Combinatorics/`.

## Main definitions

* `Finset.HasDiminishingReturns`: adding an element to a set increases the function by at least as
  much as adding it to a larger set.
* `Finset.IsGreedy`: a sequence of elements each of which increases the function the most.

## Main results

* `Finset.IsGreedy.length_le`: the bound on the length of a greedy sequence.

## References

* [wolsey-1982]
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α] {f : Finset α → ℕ} {S T : Finset α} {l : List α}

/-- Adding an element to a set increases `f` by at least as much as adding it to a larger set. -/
@[expose] def HasDiminishingReturns (f : Finset α → ℕ) : Prop :=
  ∀ ⦃S T⦄, S ⊆ T → ∀ x, f (insert x T) + f S ≤ f (insert x S) + f T

/-- Starting from a set, each element of the list in turn increases `f`, and no other element
increases it more. -/
@[expose] def IsGreedy (f : Finset α → ℕ) : Finset α → List α → Prop
  | _, [] => True
  | S, x :: l => f S < f (insert x S) ∧ (∀ y, f (insert y S) ≤ f (insert x S)) ∧
      IsGreedy f (insert x S) l

theorem HasDiminishingReturns.le_insert (hf : HasDiminishingReturns f) (S : Finset α) (x : α) :
    f S ≤ f (insert x S) := by
  have := hf (subset_insert x S) x
  rw [insert_idem] at this
  omega

theorem HasDiminishingReturns.monotone (hf : HasDiminishingReturns f) : Monotone f := by
  intro S T h
  rw [← union_eq_left.2 h]
  clear h
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T _ ih => exact ih.trans (insert_union x T S ▸ hf.le_insert _ _)

theorem HasDiminishingReturns.union_le (hf : HasDiminishingReturns f) (S T : Finset α) :
    f (T ∪ S) ≤ f S + ∑ x ∈ T, (f (insert x S) - f S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    have := hf (subset_union_right (s₁ := T) (s₂ := S)) x
    have := hf.le_insert S x
    rw [sum_insert hx, insert_union]
    omega

private theorem HasDiminishingReturns.slack_nonneg (hf : HasDiminishingReturns f) (S T : Finset α) :
    (0 : ℚ) ≤ ∑ x ∈ T, ((f (insert x S) - f S : ℕ) : ℚ) - (f T - f S) := by
  have h2 : f T ≤ f (T ∪ S) := hf.monotone subset_union_left
  have : (f T : ℚ) ≤ f S + ∑ x ∈ T, ((f (insert x S) - f S : ℕ) : ℚ) := by
    rw [← Nat.cast_sum]; exact_mod_cast h2.trans (hf.union_le S T)
  linarith

private theorem sub_div_le_harmonic_sub {a b n : ℕ} (hba : b ≤ a) (ha : a ≤ n) :
    ((a : ℚ) - b) / n ≤ harmonic a - harmonic b := by
  induction a, hba using Nat.le_induction with
  | base => simp
  | succ a hba ih =>
    have h1 : (0 : ℚ) < a + 1 := by positivity
    have h2 : ((a : ℚ) + 1) ≤ n := by exact_mod_cast ha
    have h3 : (1 : ℚ) / n ≤ (a + 1 : ℚ)⁻¹ := by
      rw [← one_div]; exact one_div_le_one_div_of_le h1 h2
    have := ih (by omega)
    rw [harmonic_succ]
    push_cast
    have e : ((a : ℚ) + 1 - b) / n = (a - b) / n + 1 / n := by ring
    linarith

private theorem IsGreedy.length_le_aux (hf : HasDiminishingReturns f) (hT : ∀ U, f U ≤ f T) :
    ∀ (l : List α) (S : Finset α) (n : ℕ), 0 < n → (∀ x, f (insert x S) ≤ f S + n) →
      IsGreedy f S l → (l.length : ℚ) ≤ ∑ x ∈ T, harmonic (f (insert x S) - f S) -
        (∑ x ∈ T, ((f (insert x S) - f S : ℕ) : ℚ) - (f T - f S)) / n
  | [], S, n, hn, hb, _ => by
    have h : ∑ x ∈ T, ((f (insert x S) - f S : ℕ) : ℚ) / n ≤
        ∑ x ∈ T, harmonic (f (insert x S) - f S) := sum_le_sum fun x _ ↦ by
      simpa using sub_div_le_harmonic_sub (Nat.zero_le (f (insert x S) - f S))
        (Nat.sub_le_iff_le_add'.2 (hb x))
    have h0 : (0 : ℚ) ≤ (f T - f S) / n :=
      div_nonneg (sub_nonneg.2 (mod_cast hT S)) n.cast_nonneg
    rw [sub_div, sum_div, List.length_nil, Nat.cast_zero]
    linarith
  | x :: l, S, n, hn, hb, ⟨hlt, hmax, hl⟩ => by
    set k := f (insert x S) - f S with hk
    have hk0 : 0 < k := by omega
    have hkn : k ≤ n := by have := hb x; omega
    have ih := IsGreedy.length_le_aux hf hT l (insert x S) k hk0 (fun y ↦ by
      have := hf (subset_insert x S) y
      have := hmax y
      omega) hl
    have hstep : ∑ y ∈ T, (((f (insert y S) - f S : ℕ) : ℚ) -
        ((f (insert y (insert x S)) - f (insert x S) : ℕ) : ℚ)) / k ≤
        ∑ y ∈ T, (harmonic (f (insert y S) - f S) -
          harmonic (f (insert y (insert x S)) - f (insert x S))) := sum_le_sum fun y _ ↦ by
      refine sub_div_le_harmonic_sub ?_ (Nat.sub_le_sub_right (hmax y) _)
      have := hf (subset_insert x S) y
      omega
    have hslack := hf.slack_nonneg S T
    have hkc : (k : ℚ) = f (insert x S) - f S := by rw [hk, Nat.cast_sub hlt.le]
    have hkq : (0 : ℚ) < k := by exact_mod_cast hk0
    have hmono := div_le_div_of_nonneg_left hslack hkq (Nat.cast_le (α := ℚ).2 hkn)
    rw [← sum_div, sum_sub_distrib, sum_sub_distrib] at hstep
    have e : ∀ A B : ℚ, (A - B) / k + (B - (f T - f (insert x S))) / k
        - (A - (f T - f S)) / k = 1 := fun A B ↦ by
      rw [← add_div, ← sub_div, div_eq_one_iff_eq hkq.ne', hkc]; ring
    have := e (∑ y ∈ T, ((f (insert y S) - f S : ℕ) : ℚ))
      (∑ y ∈ T, ((f (insert y (insert x S)) - f (insert x S) : ℕ) : ℚ))
    rw [List.length_cons]; push_cast at *
    linarith

/-- If no set has a greater value than `T`, a greedy sequence has at most `#T * harmonic n`
elements, where `n` bounds what one element adds at the start. -/
theorem IsGreedy.length_le (hf : HasDiminishingReturns f) (h : IsGreedy f S l)
    (hT : ∀ U, f U ≤ f T) {n : ℕ} (hn : ∀ x, f (insert x S) ≤ f S + n) :
    (l.length : ℚ) ≤ #T * harmonic n := by
  have hm : Monotone harmonic := monotone_nat_of_le_succ fun k ↦ by
    rw [harmonic_succ, le_add_iff_nonneg_right]; positivity
  have h1 := IsGreedy.length_le_aux hf hT l S (n + 1) n.succ_pos (fun x ↦ (hn x).trans (by omega)) h
  have h2 : ∑ x ∈ T, harmonic (f (insert x S) - f S) ≤ #T • harmonic n :=
    sum_le_card_nsmul _ _ _ fun x _ ↦ hm (Nat.sub_le_iff_le_add'.2 (hn x))
  have h3 : (0 : ℚ) ≤ (∑ x ∈ T, ((f (insert x S) - f S : ℕ) : ℚ) - (f T - f S)) / (n + 1 : ℕ) :=
    div_nonneg (hf.slack_nonneg S T) (Nat.cast_nonneg _)
  rw [nsmul_eq_mul] at h2
  linarith

end Finset
