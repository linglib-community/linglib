/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.SuccPred.Tree
public import Linglib.Phonology.Autosegmental.Dominance
public import Mathlib.Data.List.Sigma

/-!
# Hierarchical representations

The tiers of a representation often form a tree, with the timing slots at the root and each
other tier hanging from one tier above it: a melody over its slots, the planes of a multiplanar
representation around their slots, the class nodes and features of a feature geometry under the
root node. The tiers are then ordered from the root down, so that a tier hangs from the tier it
covers, and the slots are the least tier. The children of a token are the tokens it is linked to
on the tiers hanging from its own, and a token dominates those it reaches by descending lines. What
a slot dominates on a tier is found one line at a time: the tokens it dominates on the tier above,
followed by the lines between the two tiers.

The melody of a slot on a tier lists the labels of the tokens of the tier that the slot
dominates, in the order of the tier. It is the part of the tier's melody that the slot bears. A
concatenation bears at each slot the melody of the factor the slot belongs to. When each token
has at most one line to each tier hanging from its own, a slot dominates at most one token on
each tier and bears at most one label there.

## Main definitions

* `AR.children`: the tokens a token is linked to on the tiers hanging from its own.
* `AR.melody`: the labels a slot bears on a tier.
* `AR.IsFunctional`: each token has at most one line to each tier hanging from its own.

## Main results

* `AR.dom_root_iff_exists_link`: what a slot dominates on a tier, from the tier above.
* `AR.IsFunctional.eq_of_dom`: in a functional representation, a slot dominates at most one token
  on each tier.
* `AR.melody_mul_left`, `AR.melody_mul_right`: the melodies of a concatenation.

## References

* [mccarthy-1981]
* [sagey-1986]
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} [PartialOrder ι]

section Dom

variable (X : AR τ)

/-- Each token has at most one line to each tier hanging from its own. -/
def IsFunctional : Prop :=
  ∀ ⦃i j p q q'⦄, i ⋖ j → X.Link i j p q → X.Link i j p q' → q = q'

variable {X}

/-! ### Dominance -/

section OrderBot

variable [OrderBot ι]

/-- Nothing but a slot itself leads to it by descending lines. -/
theorem Dom.eq_of_root {v : ι × ℕ} {q : ℕ} (h : X.Dom (· ⋖ ·) v (⊥, q)) :
    v = (⊥, q) := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨u, -, hc⟩
  · exact h.symm
  · exact absurd hc.1.lt not_lt_bot

theorem dom_root_root_iff {k q : ℕ} : X.Dom (· ⋖ ·) (⊥, k) (⊥, q) ↔ q = k :=
  ⟨fun h ↦ (congrArg Prod.snd h.eq_of_root).symm, fun h ↦ h ▸ .refl⟩

/-- A slot dominates the tokens of a tier that are linked to the tokens it dominates on the tier
above. -/
theorem dom_root_iff_exists_link [PredOrder ι] {j : ι} (hj : j ≠ ⊥) {k q : ℕ} :
    X.Dom (· ⋖ ·) (⊥, k) (j, q) ↔
      ∃ p, X.Dom (· ⋖ ·) (⊥, k) (Order.pred j, p) ∧ X.Link (Order.pred j) j p q := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with he | ⟨⟨i, p⟩, hu, hc⟩
    · exact absurd (congrArg Prod.fst he) hj
    · obtain ⟨hij, hl⟩ := hc
      obtain rfl : Order.pred j = i := hij.pred_eq
      exact ⟨p, hu, hl⟩
  · rintro ⟨p, hp, hl⟩
    exact hp.tail ⟨Order.pred_covBy_of_ne_bot hj, hl⟩

omit [OrderBot ι] in
theorem IsFunctional.eq_of_down (h : X.IsFunctional) {v : ι × ℕ} {j : ι} {q q' : ℕ}
    (hq : X.Down (· ⋖ ·) v (j, q)) (hq' : X.Down (· ⋖ ·) v (j, q')) : q = q' := by
  exact h hq.1 hq.2 hq'.2

/-- A slot dominates at most one token on each tier. -/
theorem IsFunctional.eq_of_dom [PredOrder ι] (h : X.IsFunctional) {k : ℕ} {v v' : ι × ℕ}
    (hv : X.Dom (· ⋖ ·) (⊥, k) v) (hv' : X.Dom (· ⋖ ·) (⊥, k) v')
    (he : v.1 = v'.1) : v = v' := by
  induction hv generalizing v' with
  | refl =>
    obtain rfl | ⟨u, -, hc⟩ := Relation.ReflTransGen.cases_tail hv'
    exacts [rfl, absurd (he ▸ hc.1.lt) not_lt_bot]
  | @tail u w hu hc ih =>
    obtain rfl | ⟨u', hu', hc'⟩ := Relation.ReflTransGen.cases_tail hv'
    · exact absurd (he ▸ hc.1.lt) not_lt_bot
    · obtain ⟨j, q⟩ := w
      obtain ⟨j', q'⟩ := v'
      obtain rfl : j = j' := he
      obtain rfl : u = u' := ih hu' (hc.1.pred_eq.symm.trans hc'.1.pred_eq)
      rw [h.eq_of_down hc hc']

end OrderBot

/-! ### Children -/

variable [Fintype ι] [DecidableEq ι] [DecidableRel ((· ⋖ ·) : ι → ι → Prop)]

variable (X) in
/-- The tokens a token is linked to on the tiers hanging from its own. -/
def children (v : ι × ℕ) : Finset (ι × ℕ) :=
  Finset.univ.biUnion fun j ↦
    if v.1 ⋖ j then
      ((X.lines v.1 j).filter (·.1 = v.2)).image fun x ↦ (j, x.2)
    else ∅

theorem mem_children {v : ι × ℕ} {j : ι} {q : ℕ} :
    (j, q) ∈ X.children v ↔ v.1 ⋖ j ∧ X.Link v.1 j v.2 q := by
  simp only [children, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j', h⟩
    split_ifs at h with hc
    · obtain ⟨⟨x₁, x₂⟩, hx, he⟩ := Finset.mem_image.1 h
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.1 hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain rfl : x₁ = v.2 := hx₂
      exact ⟨hc, hx₁⟩
    · simp at h
  · rintro ⟨hc, hl⟩
    refine ⟨j, ?_⟩
    rw [ite_eq_left hc]
    exact Finset.mem_image.2 ⟨(v.2, q), Finset.mem_filter.2 ⟨hl, rfl⟩, rfl⟩

theorem down_covBy_iff {v w : ι × ℕ} : X.Down (· ⋖ ·) v w ↔ w ∈ X.children v :=
  mem_children.symm

/-! ### Melodies -/

variable [OrderBot ι]

variable (X) in
/-- The melody associated with slot `k` on tier `j`: the labels of the tokens of the tier that
the slot dominates, in the order of the tier. The melody of the whole tier is `X.word j`. -/
def melody (k : ℕ) (j : ι) : List (τ j) :=
  ((X.word j).zipIdx.filter fun x ↦ X.Dom (· ⋖ ·) (⊥, k) (j, x.2)).map Prod.fst

/-- A slot bears a label on a tier when it dominates a token of the tier with that label. -/
theorem mem_melody_iff_exists_dom {k : ℕ} {j : ι} {b : τ j} :
    b ∈ X.melody k j ↔ ∃ q, X.Dom (· ⋖ ·) (⊥, k) (j, q) ∧ (X.word j)[q]? = some b := by
  simp only [melody, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?,
    decide_eq_true_eq, Prod.exists, exists_and_right, exists_eq_right]
  exact exists_congr fun q ↦ and_comm

/-- With at most one line from each token to each lower tier, a slot bears at most one label on
each tier. -/
theorem IsFunctional.length_melody_le_one [PredOrder ι] (h : X.IsFunctional) (k : ℕ) (j : ι) :
    (X.melody k j).length ≤ 1 := by
  have hnd : (((X.word j).zipIdx.filter
      fun x ↦ X.Dom (· ⋖ ·) (⊥, k) (j, x.2)).map Prod.snd).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map Prod.snd) (List.nodup_zipIdx_map_snd _)
  rw [melody, List.length_map, ← List.length_map (f := Prod.snd),
    ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_one.2 fun q hq q' hq' ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
  obtain ⟨x', hx', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq')
  have hd := of_decide_eq_true (List.mem_filter.1 hx).2
  have hd' := of_decide_eq_true (List.mem_filter.1 hx').2
  exact (Prod.mk.inj (h.eq_of_dom hd hd' rfl)).2

/-- A slot past the end of the slots bears no label. -/
theorem notMem_melody_of_length_le {k : ℕ} (hk : (X.word ⊥).length ≤ k) {j : ι} {b : τ j} :
    b ∉ X.melody k j := by
  intro h
  obtain ⟨q, hq, hb⟩ := mem_melody_iff_exists_dom.1 h
  by_cases hj : ⊥ = j
  · subst hj
    obtain rfl := dom_root_root_iff.1 hq
    exact absurd (List.getElem?_eq_some_iff.1 hb).1 (not_lt.2 hk)
  · exact absurd (hq.lt_length_left fun h ↦ hj (congrArg Prod.fst h)) (not_lt.2 hk)

/-- A slot past the end of the slots bears no melody. -/
theorem melody_eq_nil_of_length_le {k : ℕ} (hk : (X.word ⊥).length ≤ k) (j : ι) :
    X.melody k j = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ ↦ notMem_melody_of_length_le hk

end Dom

/-! ### Concatenation -/

section Mul

variable [OrderBot ι] (X Y : AR τ)

theorem dom_root_mul_right_iff {j : ι} {k q : ℕ} :
    (X * Y).Dom (· ⋖ ·) (⊥, (X.word ⊥).length + k) (j, q) ↔
      (X.word j).length ≤ q ∧ Y.Dom (· ⋖ ·) (⊥, k) (j, q - (X.word j).length) := by
  refine (dom_mul_right X Y (v := (⊥, k))).trans ⟨?_, fun ⟨hle, h⟩ ↦
    ⟨_, h, by rw [Nat.add_sub_cancel' hle]⟩⟩
  rintro ⟨⟨j', q'⟩, h, he⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨Nat.le_add_right _ _, by rwa [Nat.add_sub_cancel_left]⟩

variable {X Y} {j : ι} {k : ℕ} {b : τ j}

variable [Fintype ι] [DecidableEq ι] [DecidableRel ((· ⋖ ·) : ι → ι → Prop)]

/-- A concatenation bears at a slot of its left factor the melody that factor does. -/
theorem melody_mul_left (hk : k < (X.word ⊥).length) :
    (X * Y).melody k j = X.melody k j := by
  have hdom (q : ℕ) : (X * Y).Dom (· ⋖ ·) (⊥, k) (j, q) ↔
      X.Dom (· ⋖ ·) (⊥, k) (j, q) :=
    dom_mul_left X Y (v := (⊥, k)) hk
  have h₁ : ((X.word j).zipIdx.filter fun x ↦ (X * Y).Dom (· ⋖ ·) (⊥, k) (j, x.2)) =
      (X.word j).zipIdx.filter fun x ↦ X.Dom (· ⋖ ·) (⊥, k) (j, x.2) :=
    List.filter_congr fun x _ ↦ decide_eq_decide.2 (hdom x.2)
  have h₂ : (((Y.word j).zipIdx (0 + (X.word j).length)).filter
      fun x ↦ (X * Y).Dom (· ⋖ ·) (⊥, k) (j, x.2)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx hd ↦ by
      have h1 := List.le_snd_of_mem_zipIdx hx
      have h2 : x.2 < (X.word j).length :=
        ((hdom x.2).1 (of_decide_eq_true hd)).lt_length_right hk
      omega
  rw [melody, melody, word_mul, List.zipIdx_append, List.filter_append, h₁, h₂, List.append_nil]

/-- A concatenation bears at a slot of its right factor the melody that factor does. -/
theorem melody_mul_right :
    (X * Y).melody (k + (X.word ⊥).length) j = Y.melody k j := by
  have hdom (q : ℕ) : (X * Y).Dom (· ⋖ ·) (⊥, k + (X.word ⊥).length) (j, q) ↔
      (X.word j).length ≤ q ∧ Y.Dom (· ⋖ ·) (⊥, k) (j, q - (X.word j).length) := by
    rw [Nat.add_comm]
    exact dom_root_mul_right_iff X Y
  have h₁ : ((X.word j).zipIdx.filter
      fun x ↦ (X * Y).Dom (· ⋖ ·) (⊥, k + (X.word ⊥).length) (j, x.2)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx hd' ↦ by
      have h1 := List.snd_lt_of_mem_zipIdx hx
      have h2 := ((hdom x.2).1 (of_decide_eq_true hd')).1
      omega
  have hz : (Y.word j).zipIdx (0 + (X.word j).length) =
      (Y.word j).zipIdx.map (Prod.map id (· + (X.word j).length)) := by
    rw [List.map_snd_add_zipIdx_eq_zipIdx, Nat.zero_add, Nat.add_zero]
  have h₂ : (((Y.word j).zipIdx.map (Prod.map id (· + (X.word j).length))).filter
      fun x ↦ (X * Y).Dom (· ⋖ ·) (⊥, k + (X.word ⊥).length) (j, x.2)).map Prod.fst =
      ((Y.word j).zipIdx.filter fun x ↦ Y.Dom (· ⋖ ·) (⊥, k) (j, x.2)).map Prod.fst := by
    rw [List.filter_map, List.map_map]
    have hf : List.filter ((fun x : τ j × ℕ ↦
          decide ((X * Y).Dom (· ⋖ ·) (⊥, k + (X.word ⊥).length) (j, x.2))) ∘
          Prod.map id (· + (X.word j).length)) (Y.word j).zipIdx =
        List.filter (fun x ↦ decide (Y.Dom (· ⋖ ·) (⊥, k) (j, x.2))) (Y.word j).zipIdx :=
      List.filter_congr fun x _ ↦ decide_eq_decide.2 (by
        show (X * Y).Dom (· ⋖ ·) (⊥, _) (j, x.2 + (X.word j).length) ↔ _
        rw [hdom, Nat.add_sub_cancel]
        exact and_iff_right (Nat.le_add_left _ _))
    rw [hf]
    exact List.map_congr_left fun x _ ↦ rfl
  rw [melody, melody, word_mul, List.zipIdx_append, List.filter_append, h₁, List.nil_append, hz, h₂]

end Mul

/-! ### Relabelling -/

section MapRange

variable [OrderBot ι] [Fintype ι] [DecidableEq ι] [DecidableRel ((· ⋖ ·) : ι → ι → Prop)]
  {τ' : ι → Type*} (g : ∀ i, τ i → τ' i) (X : AR τ)

/-- The melody of a slot of a relabelling is its melody mapped by `g`. -/
theorem melody_mapRange (k : ℕ) (j : ι) :
    (X.mapRange g).melody k j = (X.melody k j).map (g j) := by
  simp [melody, List.zipIdx_map, List.filter_map, Function.comp_def]

end MapRange

end Autosegmental.AR
