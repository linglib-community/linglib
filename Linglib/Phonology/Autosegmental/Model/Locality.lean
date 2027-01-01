/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.Autosegmental.WithMerge.Basic
public import Linglib.Phonology.Autosegmental.Model.Basic
public import Linglib.Phonology.Autosegmental.Realization

/-!
# Locality of realizations

The realization of a string is the concatenation of the primitives of its symbols. Suppose that
every primitive has a node on each tier and that the concatenation merges nothing. Then the arcs
and lines of the realization join the primitives of one symbol or of two neighbouring symbols, so
that a connected graph on `k` nodes spans at most `k` symbols. A graph contained in the
realization of `u ++ x ++ v`, with `k - 1` or more symbols in `x`, is therefore contained in that
of `u ++ x` or in that of `x ++ v`.

## Main results

* `Autosegmental.AR.isContained_prod_map_append_append`: a `k`-factor of the realization of a
  string around `k - 1` or more symbols is contained in the realization of one side with them.
* `Autosegmental.AR.WithMerge.isContained_realize_append_append`: the same under merging
  concatenation, if the concatenation merges nothing.

## References

* [jardine-2019]
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Function

namespace Autosegmental.AR

variable {ι : Type u} {τ : ι → Type v} {S : Type*}

section

variable (g : S → AR τ) (i : ι) (w : List S)

/-- The index of the symbol of `w` whose primitive holds position `p` of tier `i`. -/
private def symbolIdx (p : ℕ) : ℕ :=
  Nat.findGreatest (fun N ↦ tierOffset g i w N ≤ p) w.length

variable {g i w} {p q N : ℕ}

private theorem le_symbolIdx_iff (hN : N ≤ w.length) :
    N ≤ symbolIdx g i w p ↔ tierOffset g i w N ≤ p := by
  refine ⟨fun h ↦ (tierOffset_mono g i w h).trans ?_,
    Nat.le_findGreatest (P := fun N ↦ tierOffset g i w N ≤ p) hN⟩
  exact Nat.findGreatest_spec (P := fun N ↦ tierOffset g i w N ≤ p) (Nat.zero_le _) (by simp)

private theorem symbolIdx_lt (hp : p < ((w.map g).prod.word i).length) :
    symbolIdx g i w p < w.length := by
  by_contra h
  have := (le_symbolIdx_iff le_rfl).1 (not_lt.1 h)
  rw [tierOffset_length] at this
  omega

private theorem symbolIdx_succ_le (hg : ∀ s i, (g s).word i ≠ [])
    (hp : p + 1 < ((w.map g).prod.word i).length) :
    symbolIdx g i w (p + 1) ≤ symbolIdx g i w p + 1 := by
  by_contra! h
  have hlt := symbolIdx_lt hp
  have h₁ := (le_symbolIdx_iff hlt.le).1 le_rfl
  have h₂ := tierOffset_add_length_le g i w h (by omega)
  have h₃ := List.length_pos_iff.2 (hg w[symbolIdx g i w p + 1] i)
  have := (le_symbolIdx_iff (g := g) (i := i) (p := p) (by omega)).2
    (show tierOffset g i w (symbolIdx g i w p + 1) ≤ p by omega)
  omega

private theorem symbolIdx_le_succ : symbolIdx g i w p ≤ symbolIdx g i w (p + 1) :=
  (le_symbolIdx_iff (Nat.findGreatest_le _)).2 <|
    ((le_symbolIdx_iff (Nat.findGreatest_le _)).1 le_rfl).trans p.le_succ

private theorem symbolIdx_eq (hN : N < w.length) (h₁ : tierOffset g i w N ≤ p)
    (h₂ : p < tierOffset g i w N + ((g w[N]).word i).length) : symbolIdx g i w p = N := by
  refine le_antisymm (Nat.lt_succ_iff.1 (not_le.1 fun h ↦ ?_)) ((le_symbolIdx_iff hN.le).2 h₁)
  have := (le_symbolIdx_iff (Nat.succ_le_of_lt hN)).1 h
  rw [Nat.succ_eq_add_one, tierOffset_succ g i w hN] at this
  omega

private theorem symbolIdx_eq_of_link {j : ι} (h : (w.map g).prod.Link i j p q) :
    symbolIdx g i w p = symbolIdx g j w q := by
  obtain ⟨N, hN, hp, hq, h⟩ := (link_prod_map g i j w p q).1 h
  have := h.lt_left
  have := h.lt_right
  rw [symbolIdx_eq hN hp (by omega), symbolIdx_eq hN hq (by omega)]

private theorem symbolIdx_le_of_adj {j : ι} (hg : ∀ s i, (g s).word i ≠ [])
    (hp : p < ((w.map g).prod.word i).length) (hq : q < ((w.map g).prod.word j).length)
    (h : (i = j ∧ (q = p + 1 ∨ p = q + 1)) ∨ (w.map g).prod.Link i j p q) :
    symbolIdx g i w p ≤ symbolIdx g j w q + 1 := by
  rcases h with ⟨rfl, rfl | rfl⟩ | h
  · exact symbolIdx_le_succ.trans (Nat.le_succ _)
  · exact symbolIdx_succ_le hg hp
  · exact (symbolIdx_eq_of_link h).le.trans (Nat.le_succ _)

private theorem tierOffset_append (u x : List S) :
    tierOffset g i (u ++ x) u.length = ((u.map g).prod.word i).length := by
  rw [← tierOffset_length]
  simp [tierOffset]

/-- A `k`-factor of the realization of a string around `k - 1` or more symbols is contained in the
realization of one side with them. -/
theorem isContained_prod_map_append_append (hg : ∀ s i, (g s).word i ≠ []) {k : ℕ}
    {f : (language τ).Factor k} {u x v : List S} (hx : k ≤ x.length + 1)
    (h : (language τ).IsContained (Fin f.n) ((u ++ x ++ v).map g).prod.Model) :
    (language τ).IsContained (Fin f.n) ((u ++ x).map g).prod.Model ∨
      (language τ).IsContained (Fin f.n) ((x ++ v).map g).prod.Model := by
  obtain ⟨X, hX⟩ : ∃ X, X = ((u ++ x ++ v).map g).prod := ⟨_, rfl⟩
  rw [← hX] at h
  obtain ⟨φ, hφ⟩ := h
  let r (a : Fin f.n) : X.Pos := φ a
  have hspan := f.le_add_of_forall_adj (fun a ↦ symbolIdx g (r a).1 (u ++ x ++ v) (r a).2)
    fun a b hab ↦ symbolIdx_le_of_adj hg (hX ▸ (r a).2.2) (hX ▸ (r b).2.2)
      (hX ▸ of_adj_gaifman φ hab)
  by_cases hA : ∀ a, symbolIdx g (r a).1 (u ++ x ++ v) (r a).2 < (u ++ x).length
  · obtain rfl : X = ((u ++ x).map g).prod * (v.map g).prod := by simp [hX, mul_assoc]
    refine .inl (isContained_of_mul_of_lt φ hφ fun a ↦ ?_)
    rw [← tierOffset_append (u ++ x) v]
    exact not_le.1 fun h ↦ (hA a).not_ge ((le_symbolIdx_iff (by simp)).2 h)
  · obtain ⟨b, hb⟩ := by simpa only [not_forall, not_lt] using hA
    obtain rfl : X = (u.map g).prod * ((x ++ v).map g).prod := by simp [hX]
    refine .inr (isContained_of_mul_of_le φ hφ fun a ↦ ?_)
    rw [← tierOffset_append u (x ++ v), ← List.append_assoc]
    refine (le_symbolIdx_iff (by simp)).1 ?_
    have := hspan b a
    rw [List.length_append] at hb
    change u.length ≤ symbolIdx g (r a).1 _ (r a).2
    change symbolIdx g (r b).1 _ _ ≤ symbolIdx g (r a).1 _ _ + _ at this
    change u.length + x.length ≤ symbolIdx g (r b).1 _ _ at hb
    omega

end

/-! ### Merging concatenation -/

namespace WithMerge

variable {M : Set ι} [DecidablePred (· ∈ M)] [∀ i, DecidableEq (τ i)]

theorem isContained_ofMerge_mul_right (X Y : WithMerge M τ) :
    (language τ).IsContained X.ofMerge.Model (X * Y).ofMerge.Model := by
  refine isContained_iff_exists_offset.2
    ⟨0, fun i ↦ ?_, fun i j p q h ↦ link_ofMerge_mul.2 (.inl h)⟩
  by_cases hi : i ∈ M
  · simpa [hi] using List.prefix_mergeAppend _ _
  · simp [hi]

theorem isContained_ofMerge_mul_left (X Y : WithMerge M τ) :
    (language τ).IsContained Y.ofMerge.Model (X * Y).ofMerge.Model := by
  refine isContained_iff_exists_offset.2 ⟨offset X Y, fun i ↦ ?_, fun i j p q h ↦
    link_ofMerge_mul.2 (.inr ⟨p, q, h, Nat.add_comm .., Nat.add_comm ..⟩)⟩
  by_cases hi : i ∈ M <;> simp [hi, List.drop_mergeOffset_mergeAppend]

variable {g : S → AR τ}

theorem isContained_realize_append_right (u v : List S) :
    (language τ).IsContained (realize M g u).Model (realize M g (u ++ v)).Model := by
  rw [realize, realize, List.map_append, List.prod_append]
  exact isContained_ofMerge_mul_right _ _

theorem isContained_realize_append_left (u v : List S) :
    (language τ).IsContained (realize M g v).Model (realize M g (u ++ v)).Model := by
  rw [realize, realize, List.map_append, List.prod_append]
  exact isContained_ofMerge_mul_left _ _

/-- A `k`-factor of the realization of a string around `k - 1` or more symbols is contained in the
realization of one side with them, if the concatenation of the primitives merges nothing. -/
theorem isContained_realize_append_append (hg : ∀ s i, (g s).word i ≠ [])
    (hgm : ∀ s, ∀ m ∈ M, (g s).IsCleanAt m) {k : ℕ} {f : (language τ).Factor k} {u x v : List S}
    (hx : k ≤ x.length + 1) (hc : ∀ m ∈ M, ((u ++ x ++ v).map g).prod.IsCleanAt m)
    (h : (language τ).IsContained (Fin f.n) (realize M g (u ++ x ++ v)).Model) :
    (language τ).IsContained (Fin f.n) (realize M g (u ++ x)).Model ∨
      (language τ).IsContained (Fin f.n) (realize M g (x ++ v)).Model := by
  have hl : ∀ m ∈ M, ((u ++ x).map g).prod.IsCleanAt m := fun m hm ↦
    List.IsChain.left_of_append (l₂ := (v.map g).prod.word m) <| by
      simpa [IsCleanAt, OCP.IsClean, word_prod] using hc m hm
  have hr : ∀ m ∈ M, ((x ++ v).map g).prod.IsCleanAt m := fun m hm ↦
    List.IsChain.right_of_append (l₁ := (u.map g).prod.word m) <| by
      simpa [IsCleanAt, OCP.IsClean, word_prod] using hc m hm
  rw [realize_eq_prod_map hgm hc] at h
  rw [realize_eq_prod_map hgm hl, realize_eq_prod_map hgm hr]
  exact isContained_prod_map_append_append hg hx h

end WithMerge

end Autosegmental.AR
