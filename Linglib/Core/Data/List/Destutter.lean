/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.Destutter
public import Mathlib.Order.Monotone.Basic

/-!
# Destuttering and appending lists

`List.destutter (· ≠ ·)` replaces each run of equal elements of a list by one element. The *merging
append* of two lists appends them and drops the head of the second when it repeats the last element
of the first, so that destuttering an append is the merging append of the destuttered lists. The
*run index* of a position is the number of changes before it, which is the position it has in the
destuttered list.

## Main definitions

* `List.mergeAppend`: append, with equal elements merged at the seam.
* `List.mergeOffset`, `List.mergeIdx`: where the second list, and each position, lands in the
  merging append.
* `List.runIdx`: the index of the run that contains a position.

## Main results

* `List.mergeAppend_assoc`: the merging append is associative.
* `List.destutter_ne_append`: destuttering an append.
* `List.IsChain.sublist_destutter_ne_iff`: destuttering keeps the sublists without adjacent repeats.
* `List.getElem?_destutter_runIdx`: the element at a position is at its run index in the destuttered
  list.
* `List.runIdx_append_left`, `List.runIdx_append_right`: the run indices of an append.

## Implementation notes

`[UPSTREAM]` candidate for `Mathlib/Data/List/Destutter.lean`.
-/

@[expose] public section

namespace List

variable {α : Type*}

/-! ### The head -/

section Head
variable (R : α → α → Prop) [DecidableRel R]

theorem head?_destutter' (a : α) (l : List α) : (l.destutter' R a).head? = some a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => by_cases h : R a b <;> simp [h, ih]

private theorem destutter'_eq_cons (a : α) (l : List α) : ∃ t, l.destutter' R a = a :: t :=
  ⟨_, (cons_head?_tail (head?_destutter' R a l)).symm⟩

theorem head?_destutter (l : List α) : (l.destutter R).head? = l.head? := by
  cases l <;> simp [destutter_cons', head?_destutter']

end Head

section Merge
variable [DecidableEq α]

/-! ### Merging at a seam

Appending with the seam merged drops the head of the second list when it repeats the last element of
the first. -/

/-- Append `ys` to `xs`, dropping the head of `ys` when it repeats the last element of `xs`. -/
def mergeAppend (xs ys : List α) : List α :=
  if xs.getLast? = ys.head? then xs ++ ys.tail else xs ++ ys

/-- The position at which `ys` starts in `mergeAppend xs ys`. -/
def mergeOffset (xs ys : List α) : ℕ :=
  if xs.getLast? = ys.head? then xs.length - 1 else xs.length

/-- The position in `mergeAppend xs ys` of position `p` of `xs ++ ys`. -/
def mergeIdx (xs ys : List α) (p : ℕ) : ℕ :=
  if p < xs.length then p else mergeOffset xs ys + (p - xs.length)

variable {xs ys zs : List α}

@[simp] theorem nil_mergeAppend (ys : List α) : mergeAppend [] ys = ys := by
  cases ys <;> simp [mergeAppend]

@[simp] theorem mergeAppend_nil (xs : List α) : mergeAppend xs [] = xs := by
  unfold mergeAppend
  split_ifs with h <;> simp_all

theorem prefix_mergeAppend (xs ys : List α) : xs <+: mergeAppend xs ys := by
  unfold mergeAppend
  split_ifs <;> exact prefix_append _ _

@[simp] theorem mergeOffset_nil_left (ys : List α) : mergeOffset [] ys = 0 := by
  unfold mergeOffset
  split_ifs <;> rfl

theorem length_mergeAppend (xs ys : List α) :
    (mergeAppend xs ys).length = mergeOffset xs ys + ys.length := by
  unfold mergeAppend mergeOffset
  split_ifs with h
  · rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> simp_all
    omega
  · simp

theorem getLast?_mergeAppend (hys : ys ≠ []) : (mergeAppend xs ys).getLast? = ys.getLast? := by
  obtain ⟨y, t, rfl⟩ := exists_cons_of_ne_nil hys
  unfold mergeAppend
  split_ifs with h
  · rcases t with _ | ⟨z, t⟩
    · simpa using h
    · exact getLast?_append_of_ne_nil _ (cons_ne_nil z t)
  · exact getLast?_append_of_ne_nil _ (cons_ne_nil y t)

theorem head?_mergeAppend (hxs : xs ≠ []) : (mergeAppend xs ys).head? = xs.head? := by
  unfold mergeAppend
  split_ifs <;> exact head?_append_of_ne_nil _ hxs

theorem reverse_mergeAppend (xs ys : List α) :
    (mergeAppend xs ys).reverse = mergeAppend ys.reverse xs.reverse := by
  unfold mergeAppend
  rw [getLast?_reverse, head?_reverse]
  by_cases h : xs.getLast? = ys.head?
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rcases xs.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> simp_all
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), reverse_append]

theorem mergeAppend_of_forall (h : ∀ a ∈ xs.getLast?, a ∉ ys.head?) :
    mergeAppend xs ys = xs ++ ys := by
  unfold mergeAppend
  split_ifs with hs
  · rcases ys with _ | ⟨y, ys⟩
    · rfl
    · exact absurd rfl (h y (by simp [hs]))
  · rfl

theorem mergeOffset_of_forall (h : ∀ a ∈ xs.getLast?, a ∉ ys.head?) :
    mergeOffset xs ys = xs.length := by
  have := length_mergeAppend xs ys
  rw [mergeAppend_of_forall h, length_append] at this
  omega

@[simp] theorem mergeAppend_toList_getLast? (xs : List α) :
    mergeAppend xs xs.getLast?.toList = xs := by
  rcases xs.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩ <;> simp [mergeAppend]

theorem drop_mergeAppend (xs ys : List α) :
    (mergeAppend xs ys).drop (xs.length - 1) = mergeAppend xs.getLast?.toList ys := by
  rcases xs.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩
  · simp
  · rw [concat_eq_append, mergeAppend, getLast?_concat, mergeAppend]
    simp only [Option.toList_some, getLast?_singleton]
    split_ifs <;> simp

theorem drop_length_sub_one_eq_toList (xs : List α) :
    xs.drop (xs.length - 1) = xs.getLast?.toList := by
  simpa using drop_mergeAppend xs []

theorem mergeOffset_eq_add (xs ys : List α) :
    mergeOffset xs ys = xs.length - 1 + mergeOffset xs.getLast?.toList ys := by
  rcases xs.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩
  · simp
  · rw [concat_eq_append, mergeOffset, getLast?_concat, mergeOffset]
    simp only [Option.toList_some, getLast?_singleton]
    split_ifs <;> simp

theorem mergeAppend_take_succ_drop {n : ℕ} (h : n < xs.length) :
    mergeAppend (xs.take (n + 1)) (xs.drop n) = xs := by
  rw [mergeAppend, ite_eq_left (by simp [getLast?_take, h]), tail_drop,
    take_append_drop]

theorem mergeOffset_take_succ_drop {n : ℕ} (h : n < xs.length) :
    mergeOffset (xs.take (n + 1)) (xs.drop n) = n := by
  rw [mergeOffset, ite_eq_left (by simp [getLast?_take, h]), length_take]
  omega

theorem mergeAppend_assoc (xs ys zs : List α) :
    mergeAppend (mergeAppend xs ys) zs = mergeAppend xs (mergeAppend ys zs) := by
  rcases eq_or_ne ys [] with rfl | hys
  · simp
  have hl := getLast?_mergeAppend (xs := xs) hys
  have hh := head?_mergeAppend (ys := zs) hys
  conv_lhs => rw [mergeAppend, hl]
  conv_rhs => rw [mergeAppend, hh]
  obtain ⟨y, t, rfl⟩ := exists_cons_of_ne_nil hys
  unfold mergeAppend
  split_ifs <;> simp

theorem drop_mergeOffset_mergeAppend (xs ys : List α) :
    (mergeAppend xs ys).drop (mergeOffset xs ys) = ys := by
  unfold mergeAppend mergeOffset
  split_ifs with h
  · rcases xs.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;> simp_all
  · simp

theorem mergeOffset_congr_right (h : ys.head? = zs.head?) :
    mergeOffset xs ys = mergeOffset xs zs := by
  simp [mergeOffset, h]

theorem mergeOffset_mergeAppend_right (hys : ys ≠ []) :
    mergeOffset xs (mergeAppend ys zs) = mergeOffset xs ys :=
  mergeOffset_congr_right (head?_mergeAppend hys)

theorem mergeOffset_mergeAppend_left (xs ys zs : List α) :
    mergeOffset (mergeAppend xs ys) zs =
      mergeOffset xs (mergeAppend ys zs) + mergeOffset ys zs := by
  rcases eq_or_ne ys [] with rfl | hys
  · simp
  have hpos := length_pos_iff.mpr hys
  rw [mergeOffset_mergeAppend_right hys]
  conv_lhs => rw [mergeOffset, getLast?_mergeAppend hys, length_mergeAppend]
  conv_rhs => arg 2; rw [mergeOffset]
  split_ifs <;> omega

theorem mergeIdx_of_lt {p : ℕ} (h : p < xs.length) : mergeIdx xs ys p = p := by
  simp [mergeIdx, h]

@[simp] theorem mergeIdx_length_add (a : ℕ) :
    mergeIdx xs ys (xs.length + a) = mergeOffset xs ys + a := by
  simp [mergeIdx]

theorem mergeIdx_monotone : Monotone (mergeIdx xs ys) := by
  intro p q hpq
  have : xs.length - 1 ≤ mergeOffset xs ys := by unfold mergeOffset; split_ifs <;> omega
  unfold mergeIdx
  split_ifs <;> omega

theorem mergeIdx_lt {p : ℕ} (h : p < xs.length + ys.length) :
    mergeIdx xs ys p < (mergeAppend xs ys).length := by
  rw [length_mergeAppend]
  unfold mergeIdx mergeOffset
  split_ifs with hp hc
  · have : ys ≠ [] := by rintro rfl; rcases xs with _ | ⟨x, xs⟩ <;> simp_all
    have := length_pos_iff.mpr this
    omega
  all_goals omega

theorem mergeAppend_cons_cons (x y : α) (xs ys : List α) :
    mergeAppend (x :: y :: xs) ys = x :: mergeAppend (y :: xs) ys := by
  unfold mergeAppend
  rw [getLast?_cons_cons]
  split_ifs <;> rfl

/-- Destuttering an append is the merging append of the destuttered lists. -/
theorem destutter_ne_append (xs ys : List α) :
    (xs ++ ys).destutter (· ≠ ·) =
      mergeAppend (xs.destutter (· ≠ ·)) (ys.destutter (· ≠ ·)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases xs with _ | ⟨y, xs⟩
    · rcases ys with _ | ⟨y, ys⟩
      · simp
      obtain ⟨t, ht⟩ := destutter'_eq_cons (· ≠ ·) y ys
      by_cases h : x = y
      · subst h
        simp [destutter_cons', ht, mergeAppend]
      · simp [destutter_cons', ht, mergeAppend, h]
    · obtain ⟨t, ht⟩ := destutter'_eq_cons (· ≠ ·) y xs
      simp only [cons_append, destutter_cons'] at ih
      rw [cons_append, cons_append, destutter_cons_cons, destutter_cons_cons]
      by_cases h : x = y
      · subst h
        simpa using ih
      · rw [ite_eq_left h, ite_eq_left h, ih, ht, mergeAppend_cons_cons]

/-- Merging equal elements at the seam leaves the destuttered list as it is. -/
theorem destutter_mergeAppend (xs ys : List α) :
    (mergeAppend xs ys).destutter (· ≠ ·) = (xs ++ ys).destutter (· ≠ ·) := by
  rw [mergeAppend]
  split_ifs with h
  · rcases xs.eq_nil_or_concat with rfl | ⟨l, a, rfl⟩ <;> rcases ys with _ | ⟨y, ys⟩
    · rfl
    · simp at h
    · simp at h
    · obtain rfl : a = y := by simpa using h
      simp only [concat_eq_append, append_assoc, singleton_append, tail_cons]
      rw [destutter_ne_append, destutter_ne_append l (a :: a :: ys), destutter_cons_cons]
      simp [destutter_cons']
  · rfl

protected theorem IsChain.destutter_ne_append (hx : xs.IsChain (· ≠ ·)) (hy : ys.IsChain (· ≠ ·)) :
    (xs ++ ys).destutter (· ≠ ·) = mergeAppend xs ys := by
  rw [destutter_ne_append, destutter_of_isChain _ _ hx, destutter_of_isChain _ _ hy]

/-- Destuttering keeps the sublists without adjacent repeats. -/
theorem IsChain.sublist_destutter_ne_iff (hx : xs.IsChain (· ≠ ·)) :
    xs.Sublist (ys.destutter (· ≠ ·)) ↔ xs.Sublist ys := by
  refine ⟨fun h ↦ h.trans (destutter_sublist _ _), fun h ↦ ?_⟩
  rcases ys with _ | ⟨y, ys⟩
  · simpa using h
  rw [destutter_cons']
  induction ys generalizing xs y with
  | nil => simpa using h
  | cons z ys ih =>
    by_cases hyz : y = z
    · subst hyz
      rw [destutter'_cons_neg _ (by simp)]
      refine ih hx y ?_
      rcases sublist_cons_iff.1 h with h | ⟨t, rfl, ht⟩
      · exact h
      rcases sublist_cons_iff.1 ht with ht | ⟨t, rfl, -⟩
      · exact ht.cons_cons _
      · exact absurd rfl (isChain_cons_cons.1 hx).1
    · rw [destutter'_cons_pos _ hyz]
      rcases sublist_cons_iff.1 h with h | ⟨t, rfl, ht⟩
      · exact (ih hx z h).cons _
      · exact (ih hx.tail z ht).cons_cons _

protected theorem IsChain.mergeAppend (hx : xs.IsChain (· ≠ ·)) (hy : ys.IsChain (· ≠ ·)) :
    (mergeAppend xs ys).IsChain (· ≠ ·) :=
  hx.destutter_ne_append hy ▸ isChain_destutter _ _

end Merge

/-! ### The run index -/

section RunIndex
variable [DecidableEq α] {xs : List α} {k : ℕ}

/-- The **run index** of position `k` in `xs` is the 0-based index of the run of
equal elements containing it, one less than the number of runs in `xs.take (k + 1)`. -/
def runIdx (xs : List α) (k : ℕ) : ℕ := ((xs.take (k + 1)).destutter (· ≠ ·)).length - 1

@[simp] theorem runIdx_nil (k : ℕ) : runIdx ([] : List α) k = 0 := rfl

@[simp] theorem runIdx_zero (xs : List α) : runIdx xs 0 = 0 := by
  cases xs <;> simp [runIdx]

@[simp] theorem runIdx_singleton (x : α) (k : ℕ) : runIdx [x] k = 0 := by simp [runIdx]

theorem runIdx_cons_cons_succ (x y : α) (xs : List α) (k : ℕ) :
    runIdx (x :: y :: xs) (k + 1) = runIdx (y :: xs) k + if x = y then 0 else 1 := by
  have h := length_pos_of_ne_nil (destutter'_ne_nil (xs.take k) (· ≠ ·) (a := y))
  simp only [runIdx, take_succ_cons, destutter_cons', destutter'_cons]
  split_ifs <;> first | omega | simp_all
  omega

theorem runIdx_monotone (xs : List α) : Monotone (runIdx xs) := by
  intro a b hab
  have hsub : ((xs.take (a + 1)).destutter (· ≠ ·)).Sublist (xs.take (b + 1)) :=
    (destutter_sublist _ _).trans (take_sublist_take_left (by omega))
  have := IsChain.length_le_length_destutter_ne hsub (isChain_destutter _ _)
  unfold runIdx
  omega

/-- Each element of a list is the element of the destuttered list at its run index. -/
theorem getElem?_destutter_runIdx (hk : k < xs.length) :
    (xs.destutter (· ≠ ·))[runIdx xs k]? = xs[k]? := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rcases xs with _ | ⟨y, xs⟩
    · obtain rfl : k = 0 := by simpa using hk
      simp
    rcases k with _ | k
    · rw [runIdx_zero, ← head?_eq_getElem?, destutter_cons', head?_destutter']
      rfl
    · have := ih (k := k) (by simpa using hk)
      rw [destutter_cons'] at this
      rw [runIdx_cons_cons_succ, destutter_cons_cons, getElem?_cons_succ]
      by_cases hxy : x = y
      · subst hxy
        simpa using this
      · simpa [hxy] using this

theorem runIdx_lt_length_destutter (xs : List α) (hk : k < xs.length) :
    runIdx xs k < (xs.destutter (· ≠ ·)).length := by
  have h := getElem?_destutter_runIdx hk
  rw [getElem?_eq_getElem hk] at h
  exact (getElem?_eq_some_iff.1 h).1

/-- The run index goes up by one where the element changes. -/
theorem runIdx_succ (h : k + 1 < xs.length) :
    runIdx xs (k + 1) = runIdx xs k + if xs[k] = xs[k + 1] then 0 else 1 := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    rcases xs with _ | ⟨y, xs⟩
    · simp at h
    rcases k with _ | k
    · simp [runIdx_cons_cons_succ]
    · have := ih (k := k) (by simpa using h)
      rw [runIdx_cons_cons_succ, runIdx_cons_cons_succ, this]
      simp only [getElem_cons_succ]
      omega

theorem exists_runIdx_eq {r : ℕ} (h : r < (xs.destutter (· ≠ ·)).length) :
    ∃ k < xs.length, runIdx xs k = r := by
  induction xs generalizing r with
  | nil => simp at h
  | cons x xs ih =>
    rcases xs with _ | ⟨y, xs⟩
    · exact ⟨0, by simp, by simp at h ⊢; omega⟩
    rcases r with _ | r
    · exact ⟨0, by simp, runIdx_zero _⟩
    rw [destutter_cons_cons] at h
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨k, hk, hr⟩ := ih (r := r + 1) (by simpa [destutter_cons'] using h)
      exact ⟨k + 1, by simpa using hk, by simpa [runIdx_cons_cons_succ] using hr⟩
    · obtain ⟨k, hk, hr⟩ := ih (r := r) (by simpa [destutter_cons', hxy] using h)
      exact ⟨k + 1, by simpa using hk, by simp [runIdx_cons_cons_succ, hxy, hr]⟩

theorem destutter_ne_replicate_succ (n : ℕ) (a : α) :
    (replicate (n + 1) a).destutter (· ≠ ·) = [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replicate_succ, replicate_succ, destutter_cons_cons]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    exact ih

@[simp] theorem runIdx_replicate (n : ℕ) (a : α) (k : ℕ) :
    runIdx (replicate n a) k = 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    rcases n with _ | n
    · simp
    · simpa [replicate_succ, runIdx_cons_cons_succ] using ih k

theorem IsChain.runIdx_eq (hc : xs.IsChain (· ≠ ·)) (h : k < xs.length) : runIdx xs k = k := by
  unfold runIdx
  rw [destutter_of_isChain _ _ (hc.take (k + 1)), length_take_of_le (by omega)]
  omega

/-! ### Run indices of an append -/

variable {ys : List α}

theorem runIdx_append_left (h : k < xs.length) : runIdx (xs ++ ys) k = runIdx xs k := by
  unfold runIdx
  rw [take_append_of_le_length (by omega)]

private theorem length_destutter_take_succ (hk : k < xs.length) :
    ((xs.take (k + 1)).destutter (· ≠ ·)).length = runIdx xs k + 1 := by
  have := runIdx_lt_length_destutter (xs.take (k + 1)) (k := k) (by simp; omega)
  have h : runIdx (xs.take (k + 1)) k = runIdx xs k := by simp [runIdx, take_take]
  unfold runIdx at *
  omega

theorem runIdx_append_right {a : ℕ} (ha : a < ys.length) :
    runIdx (xs ++ ys) (xs.length + a) =
      mergeOffset (xs.destutter (· ≠ ·)) (ys.destutter (· ≠ ·)) + runIdx ys a := by
  have h := length_destutter_take_succ (xs := xs ++ ys) (k := xs.length + a) (by simp; omega)
  have hhead : ((ys.take (a + 1)).destutter (· ≠ ·)).head? = (ys.destutter (· ≠ ·)).head? := by
    rw [head?_destutter, head?_destutter]
    cases ys <;> simp_all
  rw [show xs.length + a + 1 = xs.length + (a + 1) by omega, take_length_add_append,
    destutter_ne_append, length_mergeAppend, length_destutter_take_succ ha,
    mergeOffset_congr_right hhead] at h
  omega

theorem runIdx_mergeAppend_mergeIdx {p : ℕ} (hp : p < xs.length + ys.length) :
    runIdx (mergeAppend xs ys) (mergeIdx xs ys p) = runIdx (xs ++ ys) p := by
  rcases lt_or_ge p xs.length with h | h
  · obtain ⟨zs, hz⟩ := prefix_mergeAppend xs ys
    rw [mergeIdx_of_lt h, ← hz, runIdx_append_left h, runIdx_append_left h]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    have ha : a < ys.length := by omega
    have htake : (mergeAppend xs ys).take (mergeOffset xs ys + a + 1) =
        mergeAppend xs (ys.take (a + 1)) := by
      rcases ys with _ | ⟨y, ys⟩
      · simp at ha
      unfold mergeAppend mergeOffset
      simp only [head?_cons, take_succ_cons, tail_cons]
      split_ifs with hs
      · rcases xs.eq_nil_or_concat with rfl | ⟨l, b, rfl⟩
        · simp at hs
        · rw [show (l.concat b).length - 1 + a + 1 = (l.concat b).length + a by simp; omega,
            take_length_add_append]
      · rw [Nat.add_assoc, take_length_add_append, take_succ_cons]
    rw [mergeIdx_length_add, runIdx, runIdx, htake, destutter_mergeAppend, Nat.add_assoc,
      take_length_add_append]

theorem runIdx_destutter_runIdx (h : k < xs.length) :
    runIdx (xs.destutter (· ≠ ·)) (runIdx xs k) = runIdx xs k :=
  (isChain_destutter _ _).runIdx_eq (runIdx_lt_length_destutter xs h)

end RunIndex

end List
