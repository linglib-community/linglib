/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Linglib.Phonology.Autosegmental.Factorization
public import Linglib.Phonology.Autosegmental.TwoTier

/-!
# Yli-Jyrä (2015): Three Equivalent Codes for Autosegmental Representations

A symbol of an autosegmental graph with no line is an *isolate*. If isolates on different tiers are
not ordered, no code of the graphs as strings is both compositional and invertible. A graph *with
Inertia* also orders its isolates, and concatenation keeps that order.

An *embracement* is a connected component together with the isolates between its symbols, or a lone
isolate. A graph with Inertia is a sequence of embracements in exactly one way, so these graphs are
the free monoid on the embracements. The *visual code* writes each embracement as a string over a
finite alphabet. Its letters are a symbol linked to the next symbol of the other tier, an isolate
inside an embracement, a lone isolate, and a pair of symbols linked to each other. Every code word
ends in a letter of one of the last two kinds, which occur nowhere else in it, so a string divides
into code words in at most one way. The visual code is therefore compositional and invertible.

## Implementation notes

* An embracement is defined as an irreducible element of the monoid of graphs that obeys the
  No-Crossing Constraint. That these are the lone isolates and the components with the isolates
  between their symbols is the content of the bijection with the code words.
* Inertia is a total order on all isolates of a graph. What is recorded here is the order of the
  tiers of the lone isolates. The labels are read from the graph, and the place of an isolate inside
  an embracement is fixed by the lines around it, except that the order of two such isolates on
  different tiers is the one the visual code can write.
* The code words are an inductive type, built leftwards from the root of a component.

## TODO

The components are trees, and the visual code is related to a Polish code and to a symmetric bracket
code by finite-state bijections. Neither result is formalized.

## References

* [yli-jyra-2015]
-/

@[expose] public section

open Autosegmental Tier

namespace YliJyra2015

variable {τ : Tier → Type*} {X Y Z : AR τ} {i j : Tier}

/-! ### Embracements -/

theorem isCut_iff_of_ne (hij : i ≠ j) {c : Tier → ℕ} :
    X.IsCut c ↔ ∀ ⦃p q⦄, X.Link i j p q → (p < c i ↔ q < c j) := by
  refine ⟨fun h _ _ hl ↦ h hl, fun h k l p q hl ↦ ?_⟩
  rcases Tier.eq_or_eq_of_ne hij k with rfl | rfl <;>
    rcases Tier.eq_or_eq_of_ne hij l with rfl | rfl
  exacts [absurd rfl hl.ne, h hl, (h hl.symm).symm, absurd rfl hl.ne]

variable (τ) in
/-- An embracement: a well-formed graph that is not a concatenation of two others. -/
abbrev Embracement := {X : AR τ // X.NoCrossing ∧ Irreducible X}

/-- The graph with no lines and the word `w` on the single tier `i`. -/
def single (i : Tier) (w : List (τ i)) : AR τ := .ofWords (Function.update (fun _ ↦ []) i w)

@[simp] theorem word_single_self (w : List (τ i)) : (single i w).word i = w := by simp [single]

@[simp] theorem word_single_of_ne (hij : i ≠ j) (w : List (τ i)) : (single i w).word j = [] := by
  simp [single, hij.symm]

@[simp] theorem not_link_single (w : List (τ i)) (k l : Tier) (p q : ℕ) :
    ¬ (single i w).Link k l p q := AR.not_link_ofWords _ k l p q

theorem link_single_mul (hij : i ≠ j) {w : List (τ i)} {p q : ℕ} :
    (single i w * Z).Link i j p q ↔ w.length ≤ p ∧ Z.Link i j (p - w.length) q := by
  simp [AR.link_mul, hij]

/-- `Z` with the symbols `a :: as` put before the word of tier `i`, and a line from `a` to the first
symbol of the other tier. -/
def extend (i : Tier) (a : τ i) (as : List (τ i)) (Z : AR τ) : AR τ :=
  .fromRel (single i (a :: as) * Z).word fun k l p q ↦
    p = 0 ∧ q = 0 ∨ (single i (a :: as) * Z).Link k l p q

section Extend

variable {a : τ i} {as : List (τ i)}

theorem word_extend_self : (extend i a as Z).word i = a :: as ++ Z.word i := by simp [extend]

theorem word_extend_of_ne (hij : i ≠ j) : (extend i a as Z).word j = Z.word j := by
  simp [extend, hij]

theorem link_extend (hij : i ≠ j) (hZ : Z.Link i j 0 0) {p q : ℕ} :
    (extend i a as Z).Link i j p q ↔
      p = 0 ∧ q = 0 ∨ as.length + 1 ≤ p ∧ Z.Link i j (p - (as.length + 1)) q := by
  have h (p q : ℕ) := link_single_mul (Z := Z) hij (w := a :: as) (p := p) (q := q)
  rw [List.length_cons] at h
  rw [← h, extend, AR.link_fromRel]
  constructor
  · rintro ⟨-, -, -, h | (h | h)⟩
    exacts [h, .inl h.symm, .inr h.symm]
  · rintro (⟨rfl, rfl⟩ | h)
    · exact ⟨hij, by simp, by simpa [hij] using hZ.lt_right, .inl (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hij, h.lt_left, h.lt_right, .inl (.inr h)⟩

theorem noCrossing_extend (hij : i ≠ j) (hZ : Z.Link i j 0 0) :
    (extend i a as Z).NoCrossing ↔ Z.NoCrossing := by
  simp only [AR.noCrossing_iff_of_ne hij, link_extend hij hZ]
  constructor
  · intro h p q p' q' h₁ h₂ hlt
    exact h (p := p + (as.length + 1)) (p' := p' + (as.length + 1)) (.inr ⟨by omega, by simpa⟩)
      (.inr ⟨by omega, by simpa⟩) (by omega)
  · rintro h p q p' q' (⟨rfl, rfl⟩ | ⟨h₁, h₁'⟩) (⟨rfl, rfl⟩ | ⟨h₂, h₂'⟩) hlt
    exacts [le_rfl, Nat.zero_le _, by omega, h h₁' h₂' (by omega)]

theorem irreducible_extend (hij : i ≠ j) (hZ : Z.Link i j 0 0) :
    Irreducible (extend i a as Z) ↔ Irreducible Z := by
  have hZi := hZ.lt_left
  have hZj := hZ.lt_right
  have hall (P : Tier → Prop) : (∀ k, P k) ↔ P i ∧ P j :=
    ⟨fun h ↦ ⟨h i, h j⟩, fun h k ↦ (Tier.eq_or_eq_of_ne hij k).elim (· ▸ h.1) (· ▸ h.2)⟩
  rw [AR.irreducible_iff_isCut, AR.irreducible_iff_isCut]
  have h1 : extend i a as Z ≠ 1 := fun h ↦ by simpa [word_extend_self] using AR.eq_one_iff.1 h i
  have h2 : Z ≠ 1 := fun h ↦ by simp [AR.eq_one_iff.1 h i] at hZi
  simp only [h1, h2, ne_eq, not_false_eq_true, true_and, hall, isCut_iff_of_ne hij,
    link_extend hij hZ, word_extend_self, word_extend_of_ne hij, List.length_append,
    List.length_cons]
  constructor
  · intro h c hc hle
    have h00 := hc hZ
    by_cases h0 : c i = 0
    · exact .inl ⟨h0, by omega⟩
    have := h (Function.update c i (c i + (as.length + 1))) (by
      simp only [Function.update_self, Function.update_of_ne hij.symm]
      rintro p q (⟨rfl, rfl⟩ | ⟨hp, hl⟩)
      · omega
      · rw [← hc hl]; omega) (by
      simp only [Function.update_self, Function.update_of_ne hij.symm]; omega)
    simp only [Function.update_self, Function.update_of_ne hij.symm] at this
    omega
  · intro h c hc hle
    have h00 := hc (.inl ⟨rfl, rfl⟩)
    by_cases h0 : c i = 0
    · exact .inl ⟨h0, by omega⟩
    have h01 := hc (.inr ⟨le_rfl, by simpa using hZ⟩)
    have := h (Function.update c i (c i - (as.length + 1))) (by
      simp only [Function.update_self, Function.update_of_ne hij.symm]
      intro p q hl
      rw [← hc (.inr ⟨Nat.le_add_left _ p, by simpa using hl⟩)]; omega) (by
      simp only [Function.update_self, Function.update_of_ne hij.symm]; omega)
    simp only [Function.update_self, Function.update_of_ne hij.symm] at this
    omega

end Extend

/-! ### Code words -/

/-- The code words of the embracements that have a line. `root t v` is a tone and a vowel linked to
each other, and `node i a as w` puts before `w` a symbol `a` of tier `i`, linked to the next symbol
of the other tier, and isolates `as`. -/
inductive Tree (τ : Tier → Type*)
  | root (t : τ upper) (v : τ lower)
  | node (i : Tier) (a : τ i) (as : List (τ i)) (w : Tree τ)

namespace Tree

/-- The graph of a code word. -/
def graph : Tree τ → AR τ
  | root t v => .fromRel (fun | upper => [t] | lower => [v]) fun _ _ _ _ ↦ True
  | node i a as w => extend i a as w.graph

theorem link_graph (w : Tree τ) (hij : i ≠ j) : w.graph.Link i j 0 0 := by
  induction w generalizing i j with
  | root t v => cases i <;> cases j <;> simp_all [graph]
  | node k a as w ih =>
    rcases Tier.eq_or_eq_of_ne hij k with rfl | rfl
    · exact (link_extend hij (ih hij)).2 (.inl ⟨rfl, rfl⟩)
    · exact ((link_extend hij.symm (ih hij.symm)).2 (.inl ⟨rfl, rfl⟩)).symm

theorem length_root (t : τ upper) (v : τ lower) (k : Tier) :
    ((root t v).graph.word k).length = 1 := by cases k <;> rfl

theorem noCrossing_graph (w : Tree τ) : w.graph.NoCrossing := by
  induction w with
  | root t v => exact AR.noCrossing_of_length_lower_le_one (by simp [graph])
  | node i a as w ih =>
    obtain ⟨j, hij⟩ := exists_ne i
    exact (noCrossing_extend hij.symm (w.link_graph hij.symm)).2 ih

theorem irreducible_graph (w : Tree τ) : Irreducible w.graph := by
  induction w with
  | root t v =>
    refine AR.irreducible_iff_isCut.2 ⟨fun h ↦ ?_, fun c hc hle ↦ ?_⟩
    · simpa [length_root] using congrArg List.length (AR.eq_one_iff.1 h upper)
    · simp only [length_root] at hle ⊢
      have := hc ((root t v).link_graph (i := upper) (j := lower) nofun)
      have := hle upper
      have := hle lower
      by_cases h : c upper = 0
      · exact .inl fun k ↦ by cases k <;> omega
      · exact .inr fun k ↦ by cases k <;> omega
  | node i a as w ih =>
    obtain ⟨j, hij⟩ := exists_ne i
    exact (irreducible_extend hij.symm (w.link_graph hij.symm)).2 ih

theorem link_node (hij : i ≠ j) {a : τ i} {as : List (τ i)} {w : Tree τ} {p : ℕ} (hp : 0 < p) :
    (node i a as w).graph.Link i j p 0 → as.length + 1 ≤ p := fun h ↦
  (((link_extend hij (w.link_graph hij)).1 h).resolve_left (by omega)).1

theorem link_node_self (hij : i ≠ j) {a : τ i} {as : List (τ i)} {w : Tree τ} :
    (node i a as w).graph.Link i j (as.length + 1) 0 :=
  (link_extend hij (w.link_graph hij)).2 (.inr ⟨le_rfl, by simpa using w.link_graph hij⟩)

theorem graph_injective : Function.Injective (graph (τ := τ)) := by
  intro w w' h
  induction w generalizing w' with
  | root t v =>
    cases w' with
    | root t' v' =>
      have hu := congrFun (congrArg AR.word h) upper
      have hl := congrFun (congrArg AR.word h) lower
      simp only [graph, AR.word_fromRel, List.cons.injEq, and_true] at hu hl
      rw [hu, hl]
    | node i a as w =>
      obtain ⟨j, hij⟩ := exists_ne i
      have := (h ▸ link_node_self hij.symm : (root t v).graph.Link i j (as.length + 1) 0).lt_left
      rw [length_root] at this
      omega
  | node i a as w ih =>
    obtain ⟨j, hji⟩ := exists_ne i
    have hij := hji.symm
    cases w' with
    | root t' v' =>
      have := (h ▸ link_node_self hij : (root t' v').graph.Link i j (as.length + 1) 0).lt_left
      rw [length_root] at this
      omega
    | node i' a' as' w' =>
      rcases Tier.eq_or_eq_of_ne hij i' with rfl | rfl
      · have h₁ := link_node hij (Nat.succ_pos _) (h ▸ link_node_self hij (a := a) (w := w))
        have h₂ := link_node hij (Nat.succ_pos _) (h ▸ link_node_self hij (a := a') (w := w'))
        have hlen : as.length = as'.length := by omega
        have hwi := congrFun (congrArg AR.word h) i'
        have hwj := congrFun (congrArg AR.word h) j
        simp only [graph, word_extend_self, word_extend_of_ne hij] at hwi hwj
        obtain ⟨hw₁, hw₂⟩ := List.append_inj hwi (by simpa using hlen)
        obtain ⟨rfl, rfl⟩ := List.cons.inj hw₁
        rw [ih (AR.ext_of_ne hij (funext fun k ↦ ?_) fun p q ↦ ?_)]
        · rcases Tier.eq_or_eq_of_ne hij k with rfl | rfl <;> assumption
        · have := link_extend hij (w.link_graph hij) (a := a) (as := as)
            (p := p + (as.length + 1)) (q := q)
          have h' := link_extend hij (w'.link_graph hij) (a := a) (as := as)
            (p := p + (as.length + 1)) (q := q)
          simp only [graph] at h
          rw [h, h'] at this
          simpa using this.symm
      · have h₁ := link_node_self hij (a := a) (as := as) (w := w)
        have h₂ := (h ▸ link_node_self hji (a := a') (as := as') (w := w') :
          (node i a as w).graph.Link i' i (as'.length + 1) 0).symm
        have := (AR.noCrossing_iff_of_ne hij).1 (noCrossing_graph _) h₂ h₁ (Nat.succ_pos _)
        omega

theorem exists_graph_eq (hX : X.NoCrossing) (hirr : Irreducible X)
    (h0 : X.Link upper lower 0 0) : ∃ w : Tree τ, w.graph = X := by
  induction hn : (X.word upper).length + (X.word lower).length using Nat.strong_induction_on
    generalizing X with
  | _ n ih =>
  have h0' {i j : Tier} (hij : i ≠ j) : X.Link i j 0 0 := by
    cases i <;> cases j
    exacts [absurd rfl hij, h0, h0.symm, absurd rfl hij]
  by_cases hc : ∃ i j p, i ≠ j ∧ 0 < p ∧ X.Link i j p 0
  · obtain ⟨i, j, hij, hp⟩ : ∃ i j, i ≠ j ∧ ∃ p, 0 < p ∧ X.Link i j p 0 := by
      obtain ⟨i, j, p, hij, hp⟩ := hc
      exact ⟨i, j, hij, p, hp⟩
    classical
    obtain ⟨hpos, hl⟩ := Nat.find_spec hp
    have hmin {m : ℕ} (hm : m < Nat.find hp) (h : X.Link i j m 0) : m = 0 := by
      by_contra h'
      exact Nat.find_min hp hm ⟨by omega, h⟩
    generalize Nat.find hp = p at hpos hl hmin
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hpos
    rw [zero_add] at hl hmin
    obtain ⟨a, u, hu⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.1 (h0' hij).lt_left)
    have hlt := hl.lt_left
    rw [hu, List.length_cons] at hlt
    set Z := X.drop (Function.update (fun _ ↦ 0) i (m + 1)) with hZdef
    have hZl (p q : ℕ) : Z.Link i j p q ↔ X.Link i j (m + 1 + p) q := by
      rw [hZdef, AR.link_drop]; simp [hij.symm]
    have hZ0 : Z.Link i j 0 0 := (hZl 0 0).2 hl
    have hlen : (u.take m).length = m := by rw [List.length_take]; omega
    have hXZ : extend i a (u.take m) Z = X := by
      refine AR.ext_of_ne hij (funext fun k ↦ ?_) fun p q ↦ ?_
      · rcases Tier.eq_or_eq_of_ne hij k with rfl | rfl
        · simp [word_extend_self, hZdef, hu]
        · simp [word_extend_of_ne hij, hZdef, hij.symm]
      · rw [link_extend hij hZ0, hlen, hZl]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨hp, h⟩)
          · exact h0' hij
          · rwa [Nat.add_sub_cancel' hp] at h
        · intro h
          by_cases hp : m + 1 ≤ p
          · exact .inr ⟨hp, by rwa [Nat.add_sub_cancel' hp]⟩
          · obtain rfl : q = 0 := Nat.le_zero.1 ((AR.noCrossing_iff_of_ne hij).1 hX h hl (by omega))
            exact .inl ⟨hmin (by omega) h, rfl⟩
    have hZ0' : Z.Link upper lower 0 0 := by
      cases i <;> cases j
      exacts [absurd rfl hij, hZ0, hZ0.symm, absurd rfl hij]
    obtain ⟨w, hw⟩ := ih ((Z.word upper).length + (Z.word lower).length) (by
      have hi : (Z.word i).length < (X.word i).length := by
        simp [hZdef, hu]
      have hj : (Z.word j).length = (X.word j).length := by simp [hZdef, hij.symm]
      cases i <;> cases j
      exacts [absurd rfl hij, by omega, by omega, absurd rfl hij])
      ((noCrossing_extend hij hZ0).1 (hXZ ▸ hX)) ((irreducible_extend hij hZ0).1 (hXZ ▸ hirr))
      hZ0' rfl
    exact ⟨node i a (u.take m) w, by rw [graph, hw, hXZ]⟩
  · push Not at hc
    have hcut : X.IsCut fun _ ↦ 1 := fun i j p q h ↦ by
      have h₁ := hc i j p h.ne
      have h₂ := hc j i q h.ne.symm
      constructor <;> intro hlt <;> beta_reduce at hlt ⊢
      · obtain rfl : p = 0 := by omega
        by_contra hq
        exact h₂ (by omega) h.symm
      · obtain rfl : q = 0 := by omega
        by_contra hp
        exact h₁ (by omega) h
    have hlen := ((AR.irreducible_iff_isCut.1 hirr).2 _ hcut fun i ↦ by
      obtain ⟨j, hij⟩ := exists_ne i
      exact (h0' hij.symm).lt_left).resolve_left fun h ↦ one_ne_zero (h upper)
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 (hlen upper).symm
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.1 (hlen lower).symm
    refine ⟨root t v, AR.ext_of_upper_lower (by simp [graph, ht]) (by simp [graph, hv])
      fun p q ↦ ?_⟩
    constructor <;> intro h
    · have := h.lt_left
      have := h.lt_right
      rw [length_root] at *
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact h0
    · have := h.lt_left
      have := h.lt_right
      rw [← hlen] at *
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact (root t v).link_graph nofun

end Tree

variable (τ) in
/-- The code words: the lone isolates, and the trees. -/
inductive Codeword
  | isolate (i : Tier) (a : τ i)
  | tree (w : Tree τ)

namespace Codeword

/-- The embracement of a code word. -/
def graph : Codeword τ → AR τ
  | isolate i a => single i [a]
  | tree w => w.graph

theorem irreducible_single (a : τ i) : Irreducible (single i [a]) := by
  refine AR.irreducible_iff_isCut.2 ⟨fun h ↦ ?_, fun c _ hle ↦ ?_⟩
  · simpa using AR.eq_one_iff.1 h i
  · have h {k : Tier} (hk : i ≠ k) : c k = 0 := by simpa [hk] using hle k
    have hi := hle i
    rw [word_single_self, List.length_singleton] at hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with hi | hi
    · exact .inl fun k ↦ if hk : i = k then hk ▸ hi else h hk
    · exact .inr fun k ↦ if hk : i = k then by subst hk; simpa using hi else by simp [hk, h hk]

theorem exists_single_eq (hX : X.NoCrossing) (hirr : Irreducible X)
    (h0 : ¬ X.Link upper lower 0 0) : ∃ i a, single i [a] = X := by
  have h0' {i j : Tier} (hij : i ≠ j) : ¬ X.Link i j 0 0 := by
    cases i <;> cases j
    exacts [absurd rfl hij, h0, fun h ↦ h0 h.symm, absurd rfl hij]
  suffices ∃ i j, i ≠ j ∧ X.word i ≠ [] ∧ ∀ q, ¬ X.Link i j 0 q by
    obtain ⟨i, j, hij, hi, hl⟩ := this
    have hcut : X.IsCut (Function.update (fun _ ↦ 0) i 1) := (isCut_iff_of_ne hij).2 fun p q h ↦ by
      have : p ≠ 0 := fun hp ↦ hl q (hp ▸ h)
      simpa [hij.symm] using this
    have hpos := List.length_pos_iff.2 hi
    have hfull := ((AR.irreducible_iff_isCut.1 hirr).2 _ hcut fun k ↦ by
      rcases Tier.eq_or_eq_of_ne hij k with rfl | rfl <;> simp [hij.symm]; omega).resolve_left
        fun h ↦ by simpa using h i
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (by simpa using (hfull i).symm)
    have hj : X.word j = [] := 
      List.length_eq_zero_iff.1 (by simpa [hij.symm] using (hfull j).symm)
    refine ⟨i, a, AR.ext_of_ne hij (funext fun k ↦ ?_) fun p q ↦
      iff_of_false (not_link_single _ _ _ _ _) fun h ↦ by simpa [hj] using h.lt_right⟩
    rcases Tier.eq_or_eq_of_ne hij k with rfl | rfl <;> simp [*]
  by_contra! h
  have hne : ∃ i, X.word i ≠ [] := by
    by_contra! h'
    exact hirr.ne_one (AR.eq_one_iff.2 h')
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨q, hq⟩ := h i j hji.symm hi
  obtain ⟨p, hp⟩ := h j i hji (List.length_pos_iff.1 (by have := hq.lt_right; omega))
  have hq0 : q ≠ 0 := fun h ↦ h0' hji.symm (h ▸ hq)
  have hp0 : p ≠ 0 := fun h ↦ h0' hji (h ▸ hp)
  have := (AR.noCrossing_iff_of_ne hji.symm).1 hX hq hp.symm (by omega)
  omega

/-- The code words are in bijection with the embracements. -/
noncomputable def embracementEquiv : Codeword τ ≃ Embracement τ :=
  .ofBijective (fun w ↦ ⟨w.graph, by
    cases w with
    | isolate i a => exact ⟨AR.noCrossing_ofWords _, irreducible_single a⟩
    | tree w => exact ⟨w.noCrossing_graph, w.irreducible_graph⟩⟩) <| by
  constructor
  · intro w w' h
    replace h : w.graph = w'.graph := congrArg Subtype.val h
    cases w with
    | isolate i a =>
      cases w' with
      | isolate i' a' =>
        by_cases hi : i = i'
        · subst hi
          have := congrFun (congrArg AR.word h) i
          simp only [graph, word_single_self, List.cons.injEq, and_true] at this
          rw [this]
        · have := congrFun (congrArg AR.word h) i
          simp [graph, Ne.symm hi] at this
      | tree w' =>
        have := w'.link_graph (i := upper) (j := lower) nofun
        rw [show w'.graph = single i [a] from h.symm] at this
        exact absurd this (not_link_single _ _ _ _ _)
    | tree w =>
      cases w' with
      | isolate i' a' =>
        have := w.link_graph (i := upper) (j := lower) nofun
        rw [show w.graph = single i' [a'] from h] at this
        exact absurd this (not_link_single _ _ _ _ _)
      | tree w' => rw [Tree.graph_injective h]
  · rintro ⟨X, hX, hirr⟩
    by_cases h0 : X.Link upper lower 0 0
    · obtain ⟨w, rfl⟩ := Tree.exists_graph_eq hX hirr h0
      exact ⟨tree w, rfl⟩
    · obtain ⟨i, a, rfl⟩ := exists_single_eq hX hirr h0
      exact ⟨isolate i a, rfl⟩

@[simp] theorem coe_embracementEquiv (w : Codeword τ) : (embracementEquiv w : AR τ) = w.graph := rfl

end Codeword

/-! ### Graphs with Inertia -/

/-- The tier of an embracement that is a lone isolate, as a word of length one, and the empty word
for any other embracement. -/
def isolateTier (X : AR τ) : FreeMonoid Tier :=
  if X.word lower = [] then .of upper else if X.word upper = [] then .of lower else 1

variable (τ) in
/-- The graph of a sequence of embracements. -/
def graphHom : FreeMonoid (Embracement τ) →* AR.NoCrossing.submonoid τ :=
  FreeMonoid.lift fun X ↦ ⟨X.1, X.2.1⟩

variable (τ) in
/-- The graph of a sequence of embracements, and the order of the tiers of its isolates that no
component embraces. -/
def inertialGraph : FreeMonoid (Embracement τ) →* AR.NoCrossing.submonoid τ × FreeMonoid Tier :=
  (graphHom τ).prod (FreeMonoid.lift fun X ↦ isolateTier X.1)

/-- Corollary 1: a graph and the order of its isolates determine the sequence of embracements. -/
theorem inertialGraph_injective : Function.Injective (inertialGraph τ) := by
  intro l l' h
  induction l using FreeMonoid.inductionOn' generalizing l' with
  | one =>
    induction l' using FreeMonoid.inductionOn' with
    | one => rfl
    | of_mul X l' _ =>
      have := congrArg (fun x ↦ (x.1 : AR τ)) h
      simp only [inertialGraph, graphHom, Submonoid.coe_mul, Submonoid.coe_one,
        map_one, map_mul, MonoidHom.prod_apply, Prod.fst_one, Prod.fst_mul,
        FreeMonoid.lift_eval_of] at this
      exact absurd (IsUnit.of_mul_eq_one _ this.symm) X.2.2.not_isUnit
  | of_mul X l ih =>
    induction l' using FreeMonoid.inductionOn' with
    | one =>
      have := congrArg (fun x ↦ (x.1 : AR τ)) h
      simp only [inertialGraph, graphHom, Submonoid.coe_mul, Submonoid.coe_one,
        map_one, map_mul, MonoidHom.prod_apply, Prod.fst_one, Prod.fst_mul,
        FreeMonoid.lift_eval_of] at this
      exact absurd (IsUnit.of_mul_eq_one _ this) X.2.2.not_isUnit
    | of_mul X' l' _ =>
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      simp only [inertialGraph, graphHom, map_mul, MonoidHom.prod_apply, Prod.fst_mul, Prod.snd_mul,
        FreeMonoid.lift_eval_of] at h₁ h₂
      obtain rfl : X = X' := by
        refine Subtype.ext ((AR.eq_or_disjoint_support_of_mul_eq_mul X.2.2 X'.2.2
          (congrArg Subtype.val h₁)).resolve_right
          fun hd ↦ ?_)
        have hne (Y : Embracement τ) : Y.1.word upper ≠ [] ∨ Y.1.word lower ≠ [] := by
          by_contra! h'
          exact Y.2.2.ne_one (AR.eq_one_iff.2 fun k ↦ by cases k; exacts [h'.1, h'.2])
        have hu : X.1.word upper ≠ [] → ¬ X'.1.word upper ≠ [] := fun h ↦ Set.disjoint_left.1 hd h
        have hl : X.1.word lower ≠ [] → ¬ X'.1.word lower ≠ [] := fun h ↦ Set.disjoint_left.1 hd h
        have := hne X
        have := hne X'
        replace h₂ := congrArg (fun w ↦ (FreeMonoid.toList w).head?) h₂
        by_cases h₃ : X.1.word lower = [] <;> by_cases h₄ : X'.1.word lower = [] <;>
          by_cases h₅ : X.1.word upper = [] <;> by_cases h₆ : X'.1.word upper = [] <;>
          simp_all [isolateTier]
      rw [ih (Prod.ext (mul_left_cancel h₁) (mul_left_cancel h₂))]

/-- Every well-formed graph is a concatenation of embracements. -/
theorem graphHom_surjective : Function.Surjective (graphHom τ) := by
  rintro ⟨X, hX⟩
  obtain ⟨l, hl, rfl⟩ := X.exists_list_prod_eq
  lift l to List (Embracement τ) using fun Y hY ↦ ⟨AR.noCrossing_prod_iff.1 hX Y hY, hl Y hY⟩
  refine ⟨.ofList l, Subtype.ext ?_⟩
  rw [graphHom, FreeMonoid.lift_ofList, Submonoid.coe_list_prod, List.map_map]
  rfl

/-! ### The visual code -/

variable (τ) in
/-- The alphabet of the visual code. A letter shows a symbol, and whether it has a line to the next
symbol of the other tier. -/
inductive Letter
  /-- `\\T` and `/V`: a symbol linked to the next symbol of the other tier. -/
  | linked (i : Tier) (a : τ i)
  /-- `-T` and `-V`: an isolate inside an embracement. -/
  | embraced (i : Tier) (a : τ i)
  /-- `.T` and `.V`: a lone isolate. -/
  | isolate (i : Tier) (a : τ i)
  /-- `|VT`: two symbols linked to each other, the root of a component. -/
  | root (t : τ upper) (v : τ lower)

instance [∀ i, Finite (τ i)] : Finite (Letter τ) :=
  .of_surjective (α := ((Σ i, τ i) ⊕ (Σ i, τ i)) ⊕ ((Σ i, τ i) ⊕ (τ upper × τ lower)))
    (Sum.elim (Sum.elim (fun x ↦ .linked x.1 x.2) fun x ↦ .embraced x.1 x.2)
      (Sum.elim (fun x ↦ .isolate x.1 x.2) fun x ↦ .root x.1 x.2)) fun
    | .linked i a => ⟨.inl (.inl ⟨i, a⟩), rfl⟩
    | .embraced i a => ⟨.inl (.inr ⟨i, a⟩), rfl⟩
    | .isolate i a => ⟨.inr (.inl ⟨i, a⟩), rfl⟩
    | .root t v => ⟨.inr (.inr (t, v)), rfl⟩

/-- The string of a tree. -/
def Tree.string : Tree τ → List (Letter τ)
  | root t v => [.root t v]
  | node i a as w => .linked i a :: (as.map (.embraced i) ++ w.string)

/-- The string of a code word. -/
def Codeword.string : Codeword τ → List (Letter τ)
  | isolate i a => [.isolate i a]
  | tree w => w.string

theorem Tree.string_eq_cons (w : Tree τ) : ∃ x s, w.string = x :: s ∧
    (∀ i a, x ≠ .embraced i a) ∧ ∀ i a, x ≠ .isolate i a := by
  cases w <;> exact ⟨_, _, rfl, nofun, nofun⟩

theorem map_embraced_append_inj {as as' : List (τ i)} {s s' : List (Letter τ)}
    (hs : ∀ a, s.head? ≠ some (.embraced i a)) (hs' : ∀ a, s'.head? ≠ some (.embraced i a))
    (h : as.map (.embraced i) ++ s = as'.map (.embraced i) ++ s') : as = as' ∧ s = s' := by
  induction as generalizing as' with
  | nil =>
    cases as' with
    | nil => exact ⟨rfl, h⟩
    | cons a as' => exact absurd (congrArg List.head? h) (hs a)
  | cons a as ih =>
    cases as' with
    | nil => exact absurd (congrArg List.head? h.symm) (hs' a)
    | cons a' as' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Letter.embraced.injEq, heq_eq_eq,
        true_and] at h
      obtain ⟨rfl, h⟩ := h
      exact (ih h).imp_left (congrArg _)

theorem Tree.string_append_inj {w w' : Tree τ} {s s' : List (Letter τ)}
    (h : w.string ++ s = w'.string ++ s') : w = w' ∧ s = s' := by
  induction w generalizing w' with
  | root t v => cases w' <;> simp_all [string]
  | node i a as w ih =>
    cases w' with
    | root t v => simp [string] at h
    | node i' a' as' w' =>
      simp only [string, List.cons_append, List.cons.injEq, Letter.linked.injEq,
        List.append_assoc] at h
      obtain ⟨⟨rfl, ha⟩, h⟩ := h
      obtain rfl := eq_of_heq ha
      have hhead (w : Tree τ) (s : List (Letter τ)) (b : τ i) :
          (w.string ++ s).head? ≠ some (.embraced i b) := by
        obtain ⟨x, u, hu, hx, -⟩ := w.string_eq_cons
        simpa [hu] using hx i b
      obtain ⟨rfl, h'⟩ := map_embraced_append_inj (hhead w s) (hhead w' s') h
      obtain ⟨rfl, rfl⟩ := ih h'
      exact ⟨rfl, rfl⟩

theorem Codeword.string_append_inj {w w' : Codeword τ} {s s' : List (Letter τ)}
    (h : w.string ++ s = w'.string ++ s') : w = w' ∧ s = s' := by
  cases w with
  | isolate i a =>
    cases w' with
    | isolate i' a' =>
      simp only [string, List.cons_append, List.nil_append, List.cons.injEq,
        Letter.isolate.injEq] at h
      obtain ⟨⟨rfl, ha⟩, h⟩ := h
      exact ⟨by rw [eq_of_heq ha], h⟩
    | tree w' =>
      obtain ⟨x, u, hu, -, hx⟩ := w'.string_eq_cons
      simp only [string, hu, List.cons_append, List.cons.injEq] at h
      exact absurd h.1.symm (hx i a)
  | tree w =>
    cases w' with
    | isolate i a =>
      obtain ⟨x, u, hu, -, hx⟩ := w.string_eq_cons
      simp only [string, hu, List.cons_append, List.cons.injEq] at h
      exact absurd h.1 (hx i a)
    | tree w' => exact (Tree.string_append_inj h).imp_left (congrArg _)

theorem Codeword.string_injective : Function.Injective (string (τ := τ)) := fun w w' h ↦
  (string_append_inj (s := []) (s' := []) (by rw [h])).1

/-- Theorem 4: the strings of the code words are a code. -/
theorem isUniquelyDecodable_range_string :
    InformationTheory.IsUniquelyDecodable (Set.range (Codeword.string (τ := τ))) := by
  refine InformationTheory.IsPrefixFree.isUniquelyDecodable ?_ ?_
  · rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ ⟨t, ht⟩
    rw [(Codeword.string_append_inj (s' := []) (ht.trans (List.append_nil _).symm)).1]
  · rintro ⟨w, hw⟩
    cases w with
    | isolate i a => simp [Codeword.string] at hw
    | tree w =>
      obtain ⟨x, u, hu, -⟩ := w.string_eq_cons
      simp [Codeword.string, hu] at hw

variable (τ) in
/-- The visual code of a sequence of embracements. -/
noncomputable def visualCode : FreeMonoid (Embracement τ) →* FreeMonoid (Letter τ) :=
  FreeMonoid.lift fun X ↦ .ofList (Codeword.embracementEquiv.symm X).string

/-- The visual code of graphs with Inertia is compositional and invertible. -/
theorem visualCode_injective : Function.Injective (visualCode τ) := by
  let g (X : Embracement τ) := (Codeword.embracementEquiv.symm X).string
  have hg : Function.Injective g :=
    Codeword.string_injective.comp Codeword.embracementEquiv.symm.injective
  have hv (l : FreeMonoid (Embracement τ)) :
      (visualCode τ l).toList = (l.toList.map g).flatten := by
    induction l using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul X l ih =>
      rw [map_mul, FreeMonoid.toList_mul, ih, FreeMonoid.toList_of_mul]
      rfl
  intro l l' h
  refine FreeMonoid.toListEquiv.injective (List.map_injective_iff.2 hg ?_)
  refine isUniquelyDecodable_range_string _ _ ?_ ?_ (by
    change (l.toList.map g).flatten = (l'.toList.map g).flatten
    rw [← hv, ← hv, h]) <;>
  · simp only [List.mem_map]
    rintro _ ⟨X, -, rfl⟩
    exact ⟨_, rfl⟩

/-! ### An example -/

/-- The code words of the graph (2), with each symbol named by its place in the string. -/
def ex2 : List (Codeword (TwoTier ℕ ℕ)) :=
  [.tree (.node upper 1 [] (.node upper 2 [] (.root 3 3))),
    .tree (.node lower 4 [5] (.root 6 6)),
    .isolate lower 7,
    .tree (.node upper 8 [] (.node lower 9 [] (.root 10 10))),
    .isolate upper 11]

theorem string_ex2 : ex2.flatMap Codeword.string =
    [.linked upper 1, .linked upper 2, .root 3 3, .linked lower 4, .embraced lower 5, .root 6 6,
      .isolate lower 7, .linked upper 8, .linked lower 9, .root 10 10, .isolate upper 11] := rfl

/-- The words and the lines of the graph (2), from its string. -/
theorem graph_ex2 : (ex2.map Codeword.graph).prod =
    .ofLines [1, 2, 3, 6, 8, 10, 11] [3, 4, 5, 6, 7, 9, 10]
      {(0, 0), (1, 0), (2, 0), (3, 1), (3, 3), (4, 5), (5, 5), (5, 6)} := by
  decide

end YliJyra2015
