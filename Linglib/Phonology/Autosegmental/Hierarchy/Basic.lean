/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.SuccPred.Tree
public import Linglib.Phonology.Autosegmental.Map
public import Mathlib.Data.List.Sigma
public import Mathlib.Logic.Relation

/-!
# Hierarchical representations

The tiers of a representation often form a tree, with the timing slots at the root and each
other tier hanging from one tier above it: a melody over its slots, the planes of a multiplanar
representation around their slots, the class nodes and features of a feature geometry under the
root node. For a tree of tiers, the children of a token are the tokens it is linked to on the
tiers hanging from its own, and a token dominates those it reaches by descending lines. What a
slot dominates on a tier is found one line at a time: the tokens it dominates on the tier above,
followed by the lines between the two tiers.

The melody of a slot on a tier lists the labels of the tokens of the tier that the slot
dominates, in the order of the tier. It is the part of the tier's melody that the slot bears. A
concatenation bears at each slot the melody of the factor the slot belongs to. When each token
has at most one line to each tier hanging from its own, a slot dominates at most one token on
each tier and bears at most one label there.

## Main definitions

* `AR.children`: the tokens a token is linked to on the tiers hanging from its own.
* `AR.Dom`: descending lines lead from one token to another.
* `AR.melody`: the labels a slot bears on a tier.
* `AR.IsFunctional`: each token has at most one line to each tier hanging from its own.

## Main results

* `AR.dom_root_iff_exists_link`: what a slot dominates on a tier, from the tier above.
* `AR.IsFunctional.eq_of_dom`: in a functional representation, a slot dominates at most one token
  on each tier.
* `AR.melody_mul_left`, `AR.melody_mul_right`: the melodies of a concatenation.

## Implementation notes

Domination is decided by the search `AR.descendants`, which follows at most as many lines as there
are tiers.

## TODO

* The graph of a tree of tiers is acyclic, so by `AR.noCrossing_iff_hasIntervalOrder_of_isAcyclic`
  a representation whose lines run along it obeys the No-Crossing Constraint exactly when it has
  an interval order.

## References

* [mccarthy-1981]
* [sagey-1986]
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} [Fintype ι] [DecidableEq ι] (T : ParentTree ι)

section Dom

variable (X : AR τ)

/-- The tokens a token is linked to on the tiers hanging from its own. -/
def children (v : ι × ℕ) : Finset (ι × ℕ) :=
  Finset.univ.biUnion fun j ↦
    if T.parent j = v.1 ∧ j ≠ T.root then
      ((X.lines v.1 j).filter (·.1 = v.2)).image fun x ↦ (j, x.2)
    else ∅

/-- Each token has at most one line to each tier hanging from its own. -/
def IsFunctional : Prop :=
  ∀ ⦃j p q q'⦄, j ≠ T.root → X.Link (T.parent j) j p q → X.Link (T.parent j) j p q' → q = q'

/-- Descending lines lead from the token `v` to the token `w`. -/
def Dom (v w : ι × ℕ) : Prop := Relation.ReflTransGen (fun v w ↦ w ∈ X.children T v) v w

/-- The tokens a token reaches through at most `d` descending lines. -/
def descendants : ℕ → ι × ℕ → Finset (ι × ℕ)
  | 0, v => {v}
  | d + 1, v => insert v ((X.children T v).biUnion (descendants d))

variable {T X}

theorem mem_children {v : ι × ℕ} {j : ι} {q : ℕ} :
    (j, q) ∈ X.children T v ↔ T.parent j = v.1 ∧ j ≠ T.root ∧ X.Link v.1 j v.2 q := by
  simp only [children, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j', h⟩
    split_ifs at h with hc
    · obtain ⟨⟨x₁, x₂⟩, hx, he⟩ := Finset.mem_image.1 h
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.1 hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain rfl : x₁ = v.2 := hx₂
      exact ⟨hc.1, hc.2, hx₁⟩
    · simp at h
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨j, ?_⟩
    split_ifs with hc
    · exact Finset.mem_image.2 ⟨(v.2, q), Finset.mem_filter.2 ⟨h₃, rfl⟩, rfl⟩
    · exact absurd ⟨h₁, h₂⟩ hc

/-! ### Domination -/

private theorem mem_descendants_self (d : ℕ) (v : ι × ℕ) : v ∈ X.descendants T d v := by
  cases d <;> simp [descendants]

private theorem descendants_subset_succ (d : ℕ) (v : ι × ℕ) :
    X.descendants T d v ⊆ X.descendants T (d + 1) v := by
  induction d generalizing v with
  | zero => simp [descendants]
  | succ d ih =>
    rw [descendants, descendants]
    exact Finset.insert_subset_insert _ (Finset.biUnion_mono fun c _ ↦ ih c)

private theorem descendants_mono {d d' : ℕ} (h : d ≤ d') (v : ι × ℕ) :
    X.descendants T d v ⊆ X.descendants T d' v := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (descendants_subset_succ _ v)

/-- A child of a token reached in `d` descending lines is reached in `d + 1`. -/
private theorem mem_descendants_succ_of_mem_children {d : ℕ} {v u u' : ι × ℕ}
    (hu : u ∈ X.descendants T d v) (hu' : u' ∈ X.children T u) :
    u' ∈ X.descendants T (d + 1) v := by
  induction d generalizing v with
  | zero =>
    obtain rfl : u = v := by simpa [descendants] using hu
    rw [descendants]
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨u', hu', mem_descendants_self 0 u'⟩)
  | succ d ih =>
    rw [descendants, Finset.mem_insert, Finset.mem_biUnion] at hu
    rw [descendants]
    obtain rfl | ⟨c, hc, hu⟩ := hu
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨u', hu', mem_descendants_self _ u'⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨c, hc, ih hu⟩)

theorem depth_of_mem_children {v w : ι × ℕ} (h : w ∈ X.children T v) :
    T.depth w.1 = T.depth v.1 + 1 := by
  obtain ⟨j, q⟩ := w
  obtain ⟨hp, hr, -⟩ := mem_children.1 h
  rw [T.depth_eq_depth_parent_add_one hr, hp]

theorem Dom.eq_or_depth_lt {v w : ι × ℕ} (h : X.Dom T v w) : v = w ∨ T.depth v.1 < T.depth w.1 := by
  induction h with
  | refl => exact .inl rfl
  | tail _ hc ih =>
    have := depth_of_mem_children hc
    rcases ih with rfl | ih <;> right <;> omega

private theorem Dom.mem_descendants {v w : ι × ℕ} (h : X.Dom T v w) :
    w ∈ X.descendants T (T.depth w.1 - T.depth v.1) v := by
  induction h with
  | refl => simp [descendants]
  | @tail b c hd hc ih =>
    have h1 := depth_of_mem_children hc
    have h2 : T.depth c.1 - T.depth v.1 = (T.depth b.1 - T.depth v.1) + 1 := by
      rcases Dom.eq_or_depth_lt (T := T) (X := X) hd with rfl | h2 <;> omega
    rw [h2]
    exact mem_descendants_succ_of_mem_children ih hc

private theorem dom_of_mem_descendants :
    ∀ (d : ℕ) {v w : ι × ℕ}, w ∈ X.descendants T d v → X.Dom T v w
  | 0, v, w, h => by
    obtain rfl : w = v := by simpa [descendants] using h
    exact .refl
  | d + 1, v, w, h => by
    rw [descendants, Finset.mem_insert, Finset.mem_biUnion] at h
    obtain rfl | ⟨c, hc, h⟩ := h
    · exact .refl
    · exact .head hc (dom_of_mem_descendants d h)

/-- Domination is decided by the tokens reached in as many steps as there are tiers. -/
theorem dom_iff_mem_descendants {v w : ι × ℕ} :
    X.Dom T v w ↔ w ∈ X.descendants T (Fintype.card ι) v :=
  ⟨fun h ↦ descendants_mono (by have := T.depth_lt_card w.1; omega) _ h.mem_descendants,
    dom_of_mem_descendants _⟩

instance {v w : ι × ℕ} : Decidable (X.Dom T v w) := decidable_of_iff _ dom_iff_mem_descendants.symm

/-- Nothing but a slot itself leads to it by descending lines. -/
theorem Dom.eq_of_root {v : ι × ℕ} {q : ℕ} (h : X.Dom T v (T.root, q)) : v = (T.root, q) := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨u, -, hc⟩
  · exact h.symm
  · exact absurd rfl (mem_children.1 hc).2.1

theorem dom_root_root_iff {k q : ℕ} : X.Dom T (T.root, k) (T.root, q) ↔ q = k :=
  ⟨fun h ↦ (congrArg Prod.snd h.eq_of_root).symm, fun h ↦ h ▸ .refl⟩

/-- A slot dominates the tokens of a tier that are linked to the tokens it dominates on the tier
above. -/
theorem dom_root_iff_exists_link {j : ι} (hj : j ≠ T.root) {k q : ℕ} :
    X.Dom T (T.root, k) (j, q) ↔
      ∃ p, X.Dom T (T.root, k) (T.parent j, p) ∧ X.Link (T.parent j) j p q := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with he | ⟨⟨i, p⟩, hu, hc⟩
    · exact absurd (congrArg Prod.fst he) hj
    · obtain ⟨rfl, -, hl⟩ := mem_children.1 hc
      exact ⟨p, hu, hl⟩
  · rintro ⟨p, hp, hl⟩
    exact hp.tail (mem_children.2 ⟨rfl, hj, hl⟩)

/-- The tokens a token of the representation dominates are tokens of the representation. -/
theorem Dom.lt_length_right {v w : ι × ℕ} (h : X.Dom T v w) (hv : v.2 < (X.word v.1).length) :
    w.2 < (X.word w.1).length := by
  induction h with
  | refl => exact hv
  | tail _ hc _ => exact (mem_children.1 hc).2.2.lt_right

/-- A token that dominates a token of another tier is a token of the representation. -/
theorem Dom.lt_length_left {v w : ι × ℕ} (h : X.Dom T v w) (hne : v.1 ≠ w.1) :
    v.2 < (X.word v.1).length := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨u, hc, -⟩
  · exact absurd rfl hne
  · exact (mem_children.1 hc).2.2.lt_left

/-! ### Melodies -/

variable (T X) in
/-- The melody associated with slot `k` on tier `j`: the labels of the tokens of the tier that
the slot dominates, in the order of the tier. The melody of the whole tier is `X.word j`. -/
def melody (k : ℕ) (j : ι) : List (τ j) :=
  ((X.word j).zipIdx.filter fun x ↦ X.Dom T (T.root, k) (j, x.2)).map Prod.fst

/-- A slot bears a label on a tier when it dominates a token of the tier with that label. -/
theorem mem_melody_iff_exists_dom {k : ℕ} {j : ι} {b : τ j} :
    b ∈ X.melody T k j ↔ ∃ q, X.Dom T (T.root, k) (j, q) ∧ (X.word j)[q]? = some b := by
  simp only [melody, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?,
    decide_eq_true_eq, Prod.exists, exists_and_right, exists_eq_right]
  exact exists_congr fun q ↦ and_comm

theorem IsFunctional.eq_of_mem_children (h : X.IsFunctional T) {v : ι × ℕ} {j : ι} {q q' : ℕ}
    (hq : (j, q) ∈ X.children T v) (hq' : (j, q') ∈ X.children T v) : q = q' := by
  obtain ⟨-, hr, hl⟩ := mem_children.1 hq
  obtain ⟨hp, -, hl'⟩ := mem_children.1 hq'
  obtain ⟨i, p⟩ := v
  obtain rfl : T.parent j = i := hp
  exact h hr hl hl'

/-- A slot dominates at most one token on each tier. -/
theorem IsFunctional.eq_of_dom (h : X.IsFunctional T) {k : ℕ} {v v' : ι × ℕ}
    (hv : X.Dom T (T.root, k) v) (hv' : X.Dom T (T.root, k) v') (he : v.1 = v'.1) : v = v' := by
  induction hv generalizing v' with
  | refl =>
    rcases Relation.ReflTransGen.cases_tail hv' with rfl | ⟨u, -, hc⟩
    · rfl
    · obtain ⟨j, q⟩ := v'
      exact absurd he.symm (mem_children.1 hc).2.1
  | @tail u w hu hc ih =>
    obtain ⟨j, q⟩ := w
    obtain ⟨hp, hr, -⟩ := mem_children.1 hc
    rcases Relation.ReflTransGen.cases_tail hv' with rfl | ⟨u', hu', hc'⟩
    · exact absurd he hr
    · obtain ⟨j', q'⟩ := v'
      obtain rfl : j = j' := he
      obtain rfl : u = u' := ih hu' (hp.symm.trans (mem_children.1 hc').1)
      rw [h.eq_of_mem_children hc hc']

/-- With at most one line from each token to each lower tier, a slot bears at most one label on
each tier. -/
theorem IsFunctional.length_melody_le_one (h : X.IsFunctional T) (k : ℕ) (j : ι) :
    (X.melody T k j).length ≤ 1 := by
  have hnd : (((X.word j).zipIdx.filter fun x ↦ X.Dom T (T.root, k) (j, x.2)).map Prod.snd).Nodup :=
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
theorem notMem_melody_of_length_le {k : ℕ} (hk : (X.word T.root).length ≤ k) {j : ι} {b : τ j} :
    b ∉ X.melody T k j := by
  intro h
  obtain ⟨q, hq, hb⟩ := mem_melody_iff_exists_dom.1 h
  by_cases hj : T.root = j
  · subst hj
    obtain rfl := dom_root_root_iff.1 hq
    exact absurd (List.getElem?_eq_some_iff.1 hb).1 (not_lt.2 hk)
  · exact absurd (hq.lt_length_left hj) (not_lt.2 hk)

/-- A slot past the end of the slots bears no melody. -/
theorem melody_eq_nil_of_length_le {k : ℕ} (hk : (X.word T.root).length ≤ k) (j : ι) :
    X.melody T k j = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun _ ↦ notMem_melody_of_length_le hk

end Dom

/-! ### Concatenation -/

section Mul

variable {T} (X Y : AR τ)

theorem children_mul_left {v : ι × ℕ} (hv : v.2 < (X.word v.1).length) :
    (X * Y).children T v = X.children T v := by
  ext ⟨j, q⟩
  simp only [mem_children, link_mul]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_iff_left fun h ↦ not_le.2 hv h.1

/-- A token of the left factor dominates in a concatenation what it dominates in that factor. -/
theorem dom_mul_left {v w : ι × ℕ} (hv : v.2 < (X.word v.1).length) :
    (X * Y).Dom T v w ↔ X.Dom T v w := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | tail _ hc ih =>
    refine ih.tail ?_
    first
    | rwa [children_mul_left X Y (ih.lt_length_right hv)] at hc
    | rwa [children_mul_left X Y (Dom.lt_length_right ‹_› hv)]

theorem children_mul_right (v : ι × ℕ) :
    (X * Y).children T (v.1, (X.word v.1).length + v.2) =
      (Y.children T v).image fun u ↦ (u.1, (X.word u.1).length + u.2) := by
  ext ⟨j, q⟩
  simp only [mem_children, link_mul, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨h₁, h₂, h | ⟨-, hq, h⟩⟩
    · exact absurd h.lt_left (by omega)
    · exact ⟨j, q - (X.word j).length, ⟨h₁, h₂, by simpa using h⟩, rfl, by omega⟩
  · rintro ⟨j', q', ⟨h₁, h₂, h⟩, rfl, rfl⟩
    exact ⟨h₁, h₂, .inr ⟨by omega, by omega, by simpa using h⟩⟩

/-- A token of the right factor dominates in a concatenation the tokens it dominates in that
factor, each shifted past the word of the left factor on its tier. -/
theorem dom_mul_right {v w : ι × ℕ} :
    (X * Y).Dom T (v.1, (X.word v.1).length + v.2) w ↔
      ∃ u, Y.Dom T v u ∧ (u.1, (X.word u.1).length + u.2) = w := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨v, .refl, rfl⟩
    | tail _ hc ih =>
      obtain ⟨u, hu, rfl⟩ := ih
      rw [children_mul_right] at hc
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hc
      exact ⟨u', hu.tail hu', rfl⟩
  · rintro ⟨u, hu, rfl⟩
    induction hu with
    | refl => exact .refl
    | tail _ hc ih =>
      refine ih.tail ?_
      rw [children_mul_right]
      exact Finset.mem_image_of_mem _ hc

theorem dom_root_mul_right_iff {j : ι} {k q : ℕ} :
    (X * Y).Dom T (T.root, (X.word T.root).length + k) (j, q) ↔
      (X.word j).length ≤ q ∧ Y.Dom T (T.root, k) (j, q - (X.word j).length) := by
  refine (dom_mul_right X Y (v := (T.root, k))).trans ⟨?_, fun ⟨hle, h⟩ ↦
    ⟨_, h, by rw [Nat.add_sub_cancel' hle]⟩⟩
  rintro ⟨⟨j', q'⟩, h, he⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨Nat.le_add_right _ _, by rwa [Nat.add_sub_cancel_left]⟩

variable {X Y} {j : ι} {k : ℕ} {b : τ j}

/-- A concatenation bears at a slot of its left factor the melody that factor does. -/
theorem melody_mul_left (hk : k < (X.word T.root).length) :
    (X * Y).melody T k j = X.melody T k j := by
  have hdom (q : ℕ) : (X * Y).Dom T (T.root, k) (j, q) ↔ X.Dom T (T.root, k) (j, q) :=
    dom_mul_left X Y (v := (T.root, k)) hk
  have h₁ : ((X.word j).zipIdx.filter fun x ↦ (X * Y).Dom T (T.root, k) (j, x.2)) =
      (X.word j).zipIdx.filter fun x ↦ X.Dom T (T.root, k) (j, x.2) :=
    List.filter_congr fun x _ ↦ decide_eq_decide.2 (hdom x.2)
  have h₂ : (((Y.word j).zipIdx (0 + (X.word j).length)).filter
      fun x ↦ (X * Y).Dom T (T.root, k) (j, x.2)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx hd ↦ by
      have h1 := List.le_snd_of_mem_zipIdx hx
      have h2 : x.2 < (X.word j).length := 
        ((hdom x.2).1 (of_decide_eq_true hd)).lt_length_right hk
      omega
  rw [melody, melody, word_mul, List.zipIdx_append, List.filter_append, h₁, h₂, List.append_nil]

/-- A concatenation bears at a slot of its right factor the melody that factor does. -/
theorem melody_mul_right :
    (X * Y).melody T (k + (X.word T.root).length) j = Y.melody T k j := by
  have hdom (q : ℕ) : (X * Y).Dom T (T.root, k + (X.word T.root).length) (j, q) ↔
      (X.word j).length ≤ q ∧ Y.Dom T (T.root, k) (j, q - (X.word j).length) := by
    rw [Nat.add_comm]
    exact dom_root_mul_right_iff X Y
  have h₁ : ((X.word j).zipIdx.filter
      fun x ↦ (X * Y).Dom T (T.root, k + (X.word T.root).length) (j, x.2)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx hd' ↦ by
      have h1 := List.snd_lt_of_mem_zipIdx hx
      have h2 := ((hdom x.2).1 (of_decide_eq_true hd')).1
      omega
  have hz : (Y.word j).zipIdx (0 + (X.word j).length) =
      (Y.word j).zipIdx.map (Prod.map id (· + (X.word j).length)) := by
    rw [List.map_snd_add_zipIdx_eq_zipIdx, Nat.zero_add, Nat.add_zero]
  have h₂ : (((Y.word j).zipIdx.map (Prod.map id (· + (X.word j).length))).filter
      fun x ↦ (X * Y).Dom T (T.root, k + (X.word T.root).length) (j, x.2)).map Prod.fst =
      ((Y.word j).zipIdx.filter fun x ↦ Y.Dom T (T.root, k) (j, x.2)).map Prod.fst := by
    rw [List.filter_map, List.map_map]
    have hf : List.filter ((fun x : τ j × ℕ ↦
          decide ((X * Y).Dom T (T.root, k + (X.word T.root).length) (j, x.2))) ∘
          Prod.map id (· + (X.word j).length)) (Y.word j).zipIdx =
        List.filter (fun x ↦ decide (Y.Dom T (T.root, k) (j, x.2))) (Y.word j).zipIdx :=
      List.filter_congr fun x _ ↦ decide_eq_decide.2 (by
        show (X * Y).Dom T (T.root, _) (j, x.2 + (X.word j).length) ↔ _
        rw [hdom, Nat.add_sub_cancel]
        exact and_iff_right (Nat.le_add_left _ _))
    rw [hf]
    exact List.map_congr_left fun x _ ↦ rfl
  rw [melody, melody, word_mul, List.zipIdx_append, List.filter_append, h₁, List.nil_append, hz, h₂]

end Mul

/-! ### Relabelling -/

section MapRange

variable {τ' : ι → Type*} (g : ∀ i, τ i → τ' i) (X : AR τ)

@[simp] theorem children_mapRange (v : ι × ℕ) :
    (X.mapRange g).children T v = X.children T v := rfl

@[simp] theorem dom_mapRange {v w : ι × ℕ} : (X.mapRange g).Dom T v w ↔ X.Dom T v w := .rfl

/-- The melody of a slot of a relabelling is its melody mapped by `g`. -/
theorem melody_mapRange (k : ℕ) (j : ι) :
    (X.mapRange g).melody T k j = (X.melody T k j).map (g j) := by
  simp [melody, List.zipIdx_map, List.filter_map, Function.comp_def]

end MapRange

end Autosegmental.AR
