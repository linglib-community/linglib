/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Star.Basic
public import Linglib.Phonology.Autosegmental.Graph
public import Linglib.Phonology.Autosegmental.Merge

/-!
# Mirror images of autosegmental representations

The mirror image of a representation reads the word of every tier backwards and moves its lines
along. It reverses concatenations, and merging concatenations as well, so it is the star operation
of both monoids, as reversal is of the free monoid. The mirror image of a graph turns its arcs
around, and a representation contains a graph exactly when its mirror image contains the mirror
image of the graph.

## Main definitions

* `AR.instStarMul`, `AR.WithMerge.instStarMul`: the mirror image of a representation, as `star`.
* `Graph.reverse`: the graph with its arcs turned around.

## Main results

* `AR.noCrossing_star`: the mirror image obeys the No-Crossing Constraint exactly when the
  representation does.
* `AR.WithMerge.star_realize`: the mirror image of a realization is the realization of the reversed
  string by the mirror images of the primitives.
* `Graph.isContained_reverse_star_iff`: containment of a graph is containment of its mirror image
  in the mirror image.

## References

* [jardine-heinz-2015]
* [jardine-2017]
-/

@[expose] public section

namespace Autosegmental

variable {ι : Type*} {τ : ι → Type*}

namespace AR

variable {X Y : AR τ}

/-- The mirror image of a representation. -/
instance : Star (AR τ) where
  star X := X.map (fun i ↦ (X.word i).reverse) (fun i p ↦ (X.word i).length - 1 - p)
    fun i p hp ↦ by rw [List.length_reverse]; omega

@[simp] theorem word_star (i : ι) : (star X).word i = (X.word i).reverse := rfl

theorem link_star {i j : ι} {r s : ℕ} : (star X).Link i j r s ↔
    r < (X.word i).length ∧ s < (X.word j).length ∧
      X.Link i j ((X.word i).length - 1 - r) ((X.word j).length - 1 - s) := by
  refine link_map.trans ⟨?_, fun ⟨hr, hs, h⟩ ↦ ⟨_, _, h, by omega, by omega⟩⟩
  rintro ⟨p, q, h, rfl, rfl⟩
  have hp := h.lt_left
  have hq := h.lt_right
  refine ⟨by omega, by omega, ?_⟩
  rwa [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)]

instance instStarMul : StarMul (AR τ) where
  star_involutive X := ext (funext fun i ↦ List.reverse_reverse _) fun i j p q ↦ by
    simp only [link_star, word_star, List.length_reverse]
    constructor
    · rintro ⟨hp, hq, -, -, h⟩
      rwa [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)] at h
    · intro h
      have hp := h.lt_left
      have hq := h.lt_right
      refine ⟨hp, hq, by omega, by omega, ?_⟩
      rwa [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)]
  star_mul X Y := ext (funext fun i ↦ List.reverse_append) fun i j p q ↦ by
    simp only [link_star, link_mul, word_mul, word_star, List.length_append, List.length_reverse]
    constructor
    · rintro ⟨hp, hq, h | ⟨hp', hq', h⟩⟩
      · have := h.lt_left
        have := h.lt_right
        exact .inr ⟨by omega, by omega, by omega, by omega, by convert h using 1 <;> omega⟩
      · have := h.lt_left
        have := h.lt_right
        exact .inl ⟨by omega, by omega, by convert h using 1 <;> omega⟩
    · rintro (⟨hp, hq, h⟩ | ⟨hp', hq', hp, hq, h⟩)
      · exact ⟨by omega, by omega, .inr ⟨by omega, by omega, by convert h using 1 <;> omega⟩⟩
      · exact ⟨by omega, by omega, .inl (by convert h using 1 <;> omega)⟩

theorem NoCrossing.star (h : X.NoCrossing) : (star X).NoCrossing := fun i j ↦
  isChain_lines_iff.2 fun p q p' q' h₁ h₂ hlt ↦ by
    obtain ⟨hp, hq, h₁⟩ := link_star.1 h₁
    obtain ⟨hp', hq', h₂⟩ := link_star.1 h₂
    have := isChain_lines_iff.1 (h i j) h₂ h₁ (by omega)
    omega

@[simp] theorem noCrossing_star : (Star.star X).NoCrossing ↔ X.NoCrossing :=
  ⟨fun h ↦ star_star X ▸ h.star, .star⟩

/-! ### Merging concatenation -/

namespace WithMerge

variable {m : ι}

instance : Star (WithMerge m τ) := ⟨fun X ↦ toMerge (star (ofMerge X))⟩

@[simp] theorem ofMerge_star (X : WithMerge m τ) : ofMerge (star X) = star (ofMerge X) := rfl

variable [DecidableEq ι] [DecidableEq (τ m)]

theorem length_word_ofMerge_mul (X Y : WithMerge m τ) (i : ι) :
    ((ofMerge (X * Y)).word i).length = offset X Y i + ((ofMerge Y).word i).length := by
  rcases eq_or_ne i m with rfl | hi
  · simp [offset, OCP.length_mergeAppend]
  · simp [offset, hi]

theorem word_star_mul (X Y : WithMerge m τ) (i : ι) :
    ((ofMerge (X * Y)).word i).reverse = (ofMerge (star Y * star X)).word i := by
  rcases eq_or_ne i m with rfl | hi
  · simp [OCP.reverse_mergeAppend]
  · simp [hi]

instance instStarMul : StarMul (WithMerge m τ) where
  star_involutive X := ofMerge_injective (star_star (ofMerge X))
  star_mul X Y := ofMerge_injective <| ext (funext (word_star_mul X Y)) fun i j p q ↦ by
    have hL (k : ι) := length_word_ofMerge_mul X Y k
    have hR (k : ι) : ((ofMerge (X * Y)).word k).length =
        offset (star Y) (star X) k + ((ofMerge X).word k).length := by
      rw [← List.length_reverse, word_star_mul, length_word_ofMerge_mul]
      simp
    have hLi := hL i
    have hLj := hL j
    have hRi := hR i
    have hRj := hR j
    simp only [ofMerge_star, link_star, link_ofMerge_mul]
    constructor
    · rintro ⟨hp, hq, h | ⟨a, b, h, ha, hb⟩⟩
      · have := h.lt_left
        have := h.lt_right
        exact .inr ⟨p - offset (star Y) (star X) i, q - offset (star Y) (star X) j,
          ⟨by omega, by omega, by convert h using 1 <;> omega⟩, by omega, by omega⟩
      · have := h.lt_left
        have := h.lt_right
        exact .inl ⟨by omega, by omega, by convert h using 1 <;> omega⟩
    · rintro (⟨hp, hq, h⟩ | ⟨a, b, ⟨ha, hb, h⟩, rfl, rfl⟩)
      · exact ⟨by omega, by omega, .inr ⟨_, _, h, by omega, by omega⟩⟩
      · exact ⟨by omega, by omega, .inl (by convert h using 1 <;> omega)⟩

theorem star_realize {S : Type*} (g : S → AR τ) (w : List S) :
    star (realize m g w) = realize m (fun s ↦ star (g s)) w.reverse := by
  suffices star (w.map fun s ↦ (toMerge (g s) : WithMerge m τ)).prod =
      (w.reverse.map fun s ↦ toMerge (star (g s))).prod from congrArg ofMerge this
  induction w with
  | nil => simp
  | cons s w ih => simp [star_mul, ih]; rfl

end WithMerge

end AR

/-! ### Graphs -/

namespace Graph

variable {k : ℕ} (G : Graph τ k) {X : AR τ}

/-- The mirror image of a graph, its arcs turned around. -/
def reverse : Graph τ k where
  n := G.n
  n_le := G.n_le
  label := G.label
  arcs := G.arcs.map Prod.swap
  lines := G.lines
  preconnected := G.preconnected.mono fun x y h ↦ by
    rw [SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨h.1, ?_⟩
    have (x y : Fin G.n) : (x, y) ∈ G.arcs.map Prod.swap ↔ (y, x) ∈ G.arcs := by simp
    simp only [List.mem_append, this] at h ⊢
    tauto

theorem reverse_reverse : G.reverse.reverse = G := by
  simp [reverse]

theorem IsPlacement.reverse {p : Fin G.n → ℕ} (h : G.IsPlacement X p) :
    G.reverse.IsPlacement (star X) fun x ↦ (X.word (G.label x).1).length - 1 - p x := by
  have hlt (x : Fin G.n) := (List.getElem?_eq_some_iff.1 (h.getElem?_eq x)).1
  have hlabel (x : Fin G.n) : (X.word (G.label x).1).reverse[(X.word (G.label x).1).length - 1 -
      p x]? = some (G.label x).2 := by
    have := hlt x
    rw [List.getElem?_reverse (by omega), Nat.sub_sub_self (by omega)]
    exact h.getElem?_eq x
  have hsucc (e : Fin G.n × Fin G.n) (he : e ∈ G.arcs.map Prod.swap) :
      (G.label e.1).1 = (G.label e.2).1 ∧ (X.word (G.label e.2).1).length - 1 - p e.2 =
        (X.word (G.label e.1).1).length - 1 - p e.1 + 1 := by
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    obtain ⟨h₁, h₂⟩ := h.succ e he'
    have := hlt e.2
    simp only [Prod.fst_swap, Prod.snd_swap]
    refine ⟨h₁.symm, ?_⟩
    rw [h₁]
    omega
  have hlink (e : Fin G.n × Fin G.n) (he : e ∈ G.lines) :
      (star X).Link (G.label e.1).1 (G.label e.2).1 ((X.word (G.label e.1).1).length - 1 - p e.1)
        ((X.word (G.label e.2).1).length - 1 - p e.2) := by
    have h₁ := hlt e.1
    have h₂ := hlt e.2
    refine AR.link_star.2 ⟨by omega, by omega, ?_⟩
    rw [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)]
    exact h.link e he
  exact ⟨hlabel, hsucc, hlink⟩

theorem isContained_reverse_star (h : (language τ).IsContained (Fin G.factor.n) X.Model) :
    (language τ).IsContained (Fin G.reverse.factor.n) (star X).Model := by
  obtain ⟨p, hp, hinj⟩ := G.isContained_factor_iff.1 h
  refine G.reverse.isContained_factor_iff.2 ⟨_, hp.reverse, fun x y hxy ↦ hinj ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
  have hx := (List.getElem?_eq_some_iff.1 (hp.getElem?_eq x)).1
  have hy := (List.getElem?_eq_some_iff.1 (hp.getElem?_eq y)).1
  change (G.label x).1 = (G.label y).1 at h₁
  refine Prod.ext h₁ ?_
  change (X.word (G.label x).1).length - 1 - p x = (X.word (G.label y).1).length - 1 - p y at h₂
  change p x = p y
  rw [h₁] at h₂ hx
  omega

/-- A representation contains a graph exactly when its mirror image contains the mirror image of
the graph. -/
theorem isContained_reverse_star_iff :
    (language τ).IsContained (Fin G.reverse.factor.n) (star X).Model ↔
      (language τ).IsContained (Fin G.factor.n) X.Model := by
  refine ⟨fun h ↦ ?_, G.isContained_reverse_star⟩
  have := G.reverse.isContained_reverse_star h
  rwa [star_star, reverse_reverse] at this

end Graph

end Autosegmental
