/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.DependencyGrammar.Basic
public import Linglib.Syntax.WordOrder.Projectivity
import Mathlib.Data.Finset.Sort

/-!
# Stemmas

A *stemma* is a drawing of a dependency tree. In the stemmas of this file the drawing keeps the
order of the words: a head word has its dependents to its left and to its right, each attached by a
relation and each the head of a stemma of its own. Reading a stemma from left to right gives its
sentence.

This file defines stemmas and the dependency graph of a stemma on the positions of its sentence,
in which the head of each word is the word it hangs from. That graph is a tree rooted at the
position of the stemma's head, and it is projective. Conversely, every projective tree, with its
relations and its words, is the graph of exactly one stemma. Stemmas in this sense are therefore the
projective trees.

## Main definitions

* `DependencyGrammar.Stemma`: the stemmas with relations in `L` and words in `W`.
* `Stemma.yield`: the sentence a stemma spells out.
* `Stemma.toGraph`, `Stemma.root`: the dependency graph on the positions of the sentence, and
  the position of the stemma's head.
* `Stemma.equivProjectiveTree`: the correspondence between stemmas and projective trees.

## Main results

* `Stemma.isArborescence_toGraph`, `Stemma.isProjective_toGraph`: the graph of a stemma is a
  projective tree.
* `Stemma.existsUnique_toGraph_eq`: every projective tree is the graph of exactly one stemma.

## Implementation notes

Tesnière's stemma shows the structural order of a sentence, which he keeps apart from the linear
order of its words, so it does not place a dependent before or after its head. A stemma here fixes
both orders.

The graph records, for each position, the position of its head and the relation to it
(`Stemma.heads`), so no position has two heads by construction.

The converse is stated for a tree on any finite linear order, whose positions a unique order
isomorphism numbers. The dependents of a head on one side of it tile that side of its yield with
their own yields, which gives the lists of dependents.

## References

* [tesniere-1959]
* [de-marneffe-nivre-2019]
-/

@[expose] public section

namespace DependencyGrammar

/-- A stemma is a head word with its dependents to its left and to its right, in order, each
attached by a relation in `L` and heading a stemma of its own, the words being of type `W`. -/
inductive Stemma (L W : Type*) where
  | node (head : W) (left right : List (L × Stemma L W))

namespace Stemma

variable {L W : Type*}

/-- The stemma of a word with no dependents. -/
abbrev leaf (w : W) : Stemma L W := node w [] []

mutual

/-- The sentence a stemma spells out: its left dependents, its head, its right dependents. -/
def yield : Stemma L W → List W
  | node w l r => yieldDeps l ++ w :: yieldDeps r

/-- The words a list of dependents spells out. -/
def yieldDeps : List (L × Stemma L W) → List W
  | [] => []
  | (_, d) :: ds => yield d ++ yieldDeps ds

end

mutual

/-- The number of words of a stemma. -/
def size : Stemma L W → ℕ
  | node _ l r => sizeDeps l + 1 + sizeDeps r

/-- The number of words of a list of dependents. -/
def sizeDeps : List (L × Stemma L W) → ℕ
  | [] => 0
  | (_, d) :: ds => size d + sizeDeps ds

end

/-- The position of a stemma's head in its sentence. -/
def headIndex : Stemma L W → ℕ
  | node _ l _ => sizeDeps l

mutual

/-- The head and relation of each word of a stemma laid out from position `o`, the head word's
being `up`. -/
def heads (o : ℕ) (up : Option (ℕ × L)) : Stemma L W → List (Option (ℕ × L))
  | node _ l r =>
    let h := o + sizeDeps l
    headsDeps h o l ++ up :: headsDeps h (h + 1) r

/-- The head and relation of each word of a list of dependents of the head at `h`, laid out from
position `o`. -/
def headsDeps (h o : ℕ) : List (L × Stemma L W) → List (Option (ℕ × L))
  | [] => []
  | (rel, d) :: ds => heads o (some (h, rel)) d ++ headsDeps h (o + size d) ds

end

mutual

theorem length_yield : ∀ s : Stemma L W, s.yield.length = s.size
  | node _ l r => by simp [yield, size, length_yieldDeps l, length_yieldDeps r]; omega

theorem length_yieldDeps : ∀ ds : List (L × Stemma L W), (yieldDeps ds).length = sizeDeps ds
  | [] => rfl
  | (_, d) :: ds => by simp [yieldDeps, sizeDeps, length_yield d, length_yieldDeps ds]

end

theorem headIndex_lt_size (s : Stemma L W) : s.headIndex < s.size := by
  cases s; simp only [headIndex, size]; omega

/-- A stemma has at least one word. -/
instance (s : Stemma L W) : NeZero s.size := ⟨by cases s; simp [size]⟩

/-- The word at each position of a stemma's sentence. -/
def word (s : Stemma L W) (v : Fin s.size) : W :=
  s.yield[v.val]'(by rw [length_yield]; exact v.isLt)

/-- The position of a stemma's head in its sentence. -/
def root (s : Stemma L W) : Fin s.size := ⟨s.headIndex, s.headIndex_lt_size⟩

/-- The dependency graph on the positions of a stemma's sentence: an arc from each word's head to
the word, labelled with its relation. -/
def toGraph (s : Stemma L W) : DependencyGraph L (Fin s.size) :=
  ⟨fun v w ↦ ((s.heads 0 none)[w.val]?.bind id).bind fun p ↦
    if p.1 = v.val then some p.2 else none⟩

mutual

theorem length_heads : ∀ (s : Stemma L W) (o : ℕ) (up : Option (ℕ × L)),
    (s.heads o up).length = s.size
  | node _ l r, o, up => by
    simp only [heads, size, List.length_append, List.length_cons, length_headsDeps l _ o,
      length_headsDeps r _ (o + sizeDeps l + 1)]
    omega

theorem length_headsDeps : ∀ (ds : List (L × Stemma L W)) (h o : ℕ),
    (headsDeps h o ds).length = sizeDeps ds
  | [], _, _ => rfl
  | (rel, d) :: ds, h, o => by
    simp only [headsDeps, sizeDeps, List.length_append, length_heads d o (some (h, rel)),
      length_headsDeps ds h (o + size d)]

end

theorem getElem?_heads_headIndex (s : Stemma L W) (o : ℕ) (up : Option (ℕ × L)) :
    (s.heads o up)[s.headIndex]? = some up := by
  cases s with
  | node w l r =>
    simp [heads, headIndex, length_headsDeps]

theorem toGraph_adj {s : Stemma L W} {v w : Fin s.size} :
    s.toGraph.unlabelled.Adj v w ↔ ∃ r, (s.heads 0 none)[w.val]? = some (some (v.val, r)) := by
  simp only [DependencyGraph.unlabelled_adj, toGraph]
  rcases h : (s.heads 0 none)[w.val]? with _ | _ | ⟨u, r⟩ <;> simp

/-! ### Tree-hood and projectivity -/

section Layout

open Relation

/-- `v` is the head recorded for `w` in the head list `H`. -/
private def HeadIn (H : List (Option (ℕ × L))) (v w : ℕ) : Prop :=
  ∃ r, H[w]? = some (some (v, r))

/-- `xs` occurs in `H` from position `o`. -/
private def Occurs {α : Type*} (H : List α) (o : ℕ) (xs : List α) : Prop :=
  ∀ i, i < xs.length → H[o + i]? = xs[i]?

private theorem occurs_append {α : Type*} {H xs ys : List α} {o : ℕ} :
    Occurs H o (xs ++ ys) ↔ Occurs H o xs ∧ Occurs H (o + xs.length) ys := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hx, hy⟩ i hi ↦ ?_⟩
  · rw [h i (by simp; omega), List.getElem?_append_left hi]
  · rw [Nat.add_assoc, h (xs.length + i) (by simp; omega),
      List.getElem?_append_right (by omega)]
    simp
  · obtain hi' | hi' := Nat.lt_or_ge i xs.length
    · rw [hx i hi', List.getElem?_append_left hi']
    · have := hy (i - xs.length) (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_sub_cancel' hi', ← List.getElem?_append_right hi'] at this

private theorem occurs_cons {α : Type*} {H xs : List α} {x : α} {o : ℕ} :
    Occurs H o (x :: xs) ↔ H[o]? = some x ∧ Occurs H (o + 1) xs := by
  refine ⟨fun h ↦ ⟨by simpa using h 0 (by simp), fun i hi ↦ ?_⟩, fun ⟨hx, h⟩ i hi ↦ ?_⟩
  · rw [Nat.add_assoc, Nat.add_comm 1 i, h (i + 1) (by simp; omega)]
    simp
  · cases i with
    | zero => simpa using hx
    | succ i =>
      rw [← Nat.add_assoc, Nat.add_right_comm, h i (by simpa using hi)]
      simp

variable (H : List (Option (ℕ × L)))

mutual

/-- Laid out from `o`, a stemma's head dominates its block, and every arc into the block other
than the head's stays inside the block, its head dominating every position it spans. -/
private theorem layout : ∀ (s : Stemma L W) (o : ℕ) (up : Option (ℕ × L)),
    Occurs H o (s.heads o up) →
      (∀ p, o ≤ p → p < o + s.size → ReflTransGen (HeadIn H) (o + s.headIndex) p) ∧
      ∀ v w, o ≤ w → w < o + s.size → w ≠ o + s.headIndex → HeadIn H v w →
        o ≤ v ∧ v < o + s.size ∧
          ∀ p, (v ≤ p ∧ p ≤ w ∨ w ≤ p ∧ p ≤ v) → ReflTransGen (HeadIn H) v p
  | node _ l r, o, up, hocc => by
    simp only [heads] at hocc
    obtain ⟨hl, hrest⟩ := occurs_append.1 hocc
    rw [length_headsDeps] at hrest
    obtain ⟨-, hr⟩ := occurs_cons.1 hrest
    have Ql := layoutDeps l (o + sizeDeps l) o hl
    have Qr := layoutDeps r (o + sizeDeps l) (o + sizeDeps l + 1) hr
    simp only [size, headIndex]
    have hA : ∀ p, o ≤ p → p < o + (sizeDeps l + 1 + sizeDeps r) →
        ReflTransGen (HeadIn H) (o + sizeDeps l) p := by
      intro p hp₁ hp₂
      rcases lt_trichotomy p (o + sizeDeps l) with hp | rfl | hp
      · exact Ql.1 p hp₁ hp
      · exact .refl
      · exact Qr.1 p (by omega) (by omega)
    refine ⟨hA, fun v w hw₁ hw₂ hne hvw ↦ ?_⟩
    rcases Nat.lt_or_gt_of_ne hne with hw | hw
    · rcases Ql.2 v w hw₁ hw hvw with rfl | ⟨hv₁, hv₂, h⟩
      · exact ⟨by omega, by omega, fun p hp ↦ hA p (by omega) (by omega)⟩
      · exact ⟨hv₁, by omega, h⟩
    · rcases Qr.2 v w (by omega) (by omega) hvw with rfl | ⟨hv₁, hv₂, h⟩
      · exact ⟨by omega, by omega, fun p hp ↦ hA p (by omega) (by omega)⟩
      · exact ⟨by omega, by omega, h⟩

/-- Laid out from `o` under the head at `h`, a list of dependents is dominated by `h`, and every
arc into its block comes from `h` or stays inside the block, its head dominating every position
it spans. -/
private theorem layoutDeps : ∀ (ds : List (L × Stemma L W)) (h o : ℕ),
    Occurs H o (headsDeps h o ds) →
      (∀ p, o ≤ p → p < o + sizeDeps ds → ReflTransGen (HeadIn H) h p) ∧
      ∀ v w, o ≤ w → w < o + sizeDeps ds → HeadIn H v w →
        v = h ∨ (o ≤ v ∧ v < o + sizeDeps ds ∧
          ∀ p, (v ≤ p ∧ p ≤ w ∨ w ≤ p ∧ p ≤ v) → ReflTransGen (HeadIn H) v p)
  | [], _, o, _ => by
    simp only [sizeDeps]
    exact ⟨fun p hp₁ hp₂ ↦ by omega, fun v w hw₁ hw₂ ↦ by omega⟩
  | (rel, d) :: ds, h, o, hocc => by
    simp only [headsDeps] at hocc
    obtain ⟨hd, hds⟩ := occurs_append.1 hocc
    rw [length_heads] at hds
    have P := layout d o (some (h, rel)) hd
    have Q := layoutDeps ds h (o + size d) hds
    have hhead : H[o + d.headIndex]? = some (some (h, rel)) := by
      rw [hd d.headIndex (by rw [length_heads]; exact d.headIndex_lt_size),
        getElem?_heads_headIndex]
    simp only [sizeDeps]
    refine ⟨fun p hp₁ hp₂ ↦ ?_, fun v w hw₁ hw₂ hvw ↦ ?_⟩
    · by_cases hp : p < o + size d
      · exact .head ⟨rel, hhead⟩ (P.1 p hp₁ hp)
      · exact Q.1 p (by omega) (by omega)
    · by_cases hw : w < o + size d
      · by_cases he : w = o + d.headIndex
        · obtain ⟨r, hr⟩ := hvw
          rw [he, hhead] at hr
          exact .inl (by simp at hr; exact hr.1.symm)
        · obtain ⟨hv₁, hv₂, hreach⟩ := P.2 v w hw₁ hw he hvw
          exact .inr ⟨hv₁, by omega, hreach⟩
      · rcases Q.2 v w (by omega) (by omega) hvw with rfl | ⟨hv₁, hv₂, hreach⟩
        · exact .inl rfl
        · exact .inr ⟨by omega, by omega, hreach⟩

end

private theorem reachable_of_reflTransGen {s : Stemma L W} {a b : ℕ} (ha : a < s.size)
    (h : ReflTransGen (HeadIn (s.heads 0 none)) a b) :
    ∃ hb : b < s.size, s.toGraph.unlabelled.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | refl => exact ⟨ha, .refl⟩
  | tail _ hcb ih =>
    obtain ⟨hc, hd⟩ := ih
    obtain ⟨r, hr⟩ := hcb
    obtain ⟨hb, -⟩ := List.getElem?_eq_some_iff.1 hr
    rw [length_heads] at hb
    exact ⟨hb, hd.tail (toGraph_adj.2 ⟨r, hr⟩)⟩

private theorem occurs_self {α : Type*} (H : List α) : Occurs H 0 H := fun _ _ ↦ by simp

private theorem not_adj_root {s : Stemma L W} {v : Fin s.size} :
    ¬ s.toGraph.unlabelled.Adj v s.root :=
  fun hv ↦ by
    obtain ⟨r, hr⟩ := toGraph_adj.1 hv
    simp [root, getElem?_heads_headIndex] at hr

/-- The graph of a stemma is an arborescence rooted at the stemma's head. -/
theorem isArborescence_toGraph (s : Stemma L W) : s.toGraph.unlabelled.IsArborescence s.root := by
  refine Digraph.isArborescence_iff_leftUnique_adj.2
    ⟨fun u v w hu hv ↦ ?_, fun _ ↦ not_adj_root, fun v ↦ ?_⟩
  · obtain ⟨r, hr⟩ := toGraph_adj.1 hu
    obtain ⟨r', hr'⟩ := toGraph_adj.1 hv
    rw [hr] at hr'
    simp only [Option.some.injEq, Prod.mk.injEq] at hr'
    exact Fin.ext hr'.1
  · have := (layout _ s 0 none (occurs_self _)).1 v (Nat.zero_le _) (by simp)
    rw [Nat.zero_add] at this
    exact (reachable_of_reflTransGen s.headIndex_lt_size this).2

/-- The graph of a stemma is projective. -/
theorem isProjective_toGraph (s : Stemma L W) : s.toGraph.unlabelled.IsProjective := by
  refine (Digraph.isProjective_iff_forall_adj _).2 fun h d hhd p hp ↦ ?_
  obtain ⟨r, hr⟩ := toGraph_adj.1 hhd
  have hne : d.val ≠ 0 + s.headIndex := fun he ↦ not_adj_root (s := s) (v := h) <| by
    rw [Nat.zero_add] at he
    have : d = s.root := Fin.ext he
    exact this ▸ hhd
  obtain ⟨-, -, hreach⟩ :=
    (layout _ s 0 none (occurs_self _)).2 h d (Nat.zero_le _) (by simp) hne ⟨r, hr⟩
  have hp' : h.val ≤ p.val ∧ p.val ≤ d.val ∨ d.val ≤ p.val ∧ p.val ≤ h.val := by
    rcases Set.mem_uIcc.1 hp with hp | hp
    exacts [.inl hp, .inr hp]
  exact (reachable_of_reflTransGen h.isLt (hreach p hp')).2

end Layout

/-! ### The stemma of a projective tree -/

section Converse

open Relation

variable {H : List (Option (ℕ × L))} {U : List W}

private theorem HeadIn.leftUnique : Relator.LeftUnique (HeadIn H) := by
  rintro a b c ⟨r, h⟩ ⟨r', h'⟩
  rw [h] at h'
  simpa using congrArg (Option.map (Option.map Prod.fst)) h'

/-- Of the dependents of one head, at most one dominates a given word. -/
private theorem dependent_unique (hac : ∀ ⦃v w⦄, HeadIn H v w → ¬ ReflTransGen (HeadIn H) w v)
    {h x y p : ℕ} (hx : HeadIn H h x) (hy : HeadIn H h y) (hxp : ReflTransGen (HeadIn H) x p)
    (hyp : ReflTransGen (HeadIn H) y p) : x = y := by
  have key : ∀ {x y}, HeadIn H h x → HeadIn H h y → ReflTransGen (HeadIn H) x y → x = y :=
    fun hx hy hxy ↦ by
      obtain e | ⟨z, hxz, hzy⟩ := ReflTransGen.cases_tail hxy
      · exact e.symm
      · exact absurd (HeadIn.leftUnique hzy hy ▸ hxz) (hac hx)
  rw [← reflTransGen_swap] at hxp hyp
  have hU : Relator.RightUnique (Function.swap (HeadIn H)) :=
    fun _ _ _ h₁ h₂ ↦ HeadIn.leftUnique h₁ h₂
  obtain h | h := ReflTransGen.total_of_right_unique hU hxp hyp
  · exact (key hy hx (reflTransGen_swap.1 h)).symm
  · exact key hx hy (reflTransGen_swap.1 h)

/-- A convex set of numbers in `[c, d)` that contains `c` is `[c, e)` for some `e`. -/
private theorem exists_block {P : ℕ → Prop} {c d : ℕ} (hc : P c)
    (hP : ∀ p, P p → c ≤ p ∧ p < d) (hconv : ∀ x y, P x → P y → ∀ z, x ≤ z → z ≤ y → P z) :
    ∃ e, c < e ∧ e ≤ d ∧ ∀ p, P p ↔ c ≤ p ∧ p < e := by
  classical
  have hd : ∃ e, c ≤ e ∧ ¬ P e := ⟨d, (hP c hc).2.le, fun h ↦ (hP d h).2.false⟩
  obtain ⟨h₁, h₂⟩ := Nat.find_spec hd
  refine ⟨Nat.find hd, lt_of_le_of_ne h₁ fun h ↦ h₂ (h ▸ hc),
    Nat.find_min' hd ⟨(hP c hc).2.le, fun h ↦ (hP d h).2.false⟩, fun p ↦ ⟨fun hp ↦ ?_, ?_⟩⟩
  · exact ⟨(hP p hp).1, lt_of_not_ge fun h ↦ h₂ (hconv c p hc hp _ h₁ h)⟩
  · rintro ⟨hp₁, hp₂⟩
    exact by_contra fun h ↦ Nat.find_min hd hp₂ ⟨hp₁, h⟩

/-- The yields of some dependents of `h` that tile `[c, d)` are laid out by a list of dependents,
given a stemma for each. -/
private theorem exists_deps
    (hac : ∀ ⦃v w⦄, HeadIn H v w → ¬ ReflTransGen (HeadIn H) w v)
    (hpr : ∀ v x y, ReflTransGen (HeadIn H) v x → ReflTransGen (HeadIn H) v y →
      ∀ z, x ≤ z → z ≤ y → ReflTransGen (HeadIn H) v z)
    {h c d : ℕ}
    (ih : ∀ w, HeadIn H h w → ∀ a b, (∀ p, ReflTransGen (HeadIn H) w p ↔ a ≤ p ∧ p < b) →
      c ≤ a → b ≤ d → ∃ s : Stemma L W, a + s.size = b ∧ a + s.headIndex = w ∧
        (∀ up, H[w]? = some up → Occurs H a (s.heads a up)) ∧ Occurs U a s.yield)
    (hcd : c ≤ d) (ht : ∀ x, c ≤ x → x < d → ∃ w, HeadIn H h w ∧ ReflTransGen (HeadIn H) w x ∧
      ∀ p, ReflTransGen (HeadIn H) w p → c ≤ p ∧ p < d) :
    ∃ ds : List (L × Stemma L W), c + sizeDeps ds = d ∧ Occurs H c (headsDeps h c ds) ∧
      Occurs U c (yieldDeps ds) := by
  induction hk : d - c using Nat.strong_induction_on generalizing c with
  | _ k IH =>
  obtain rfl | hlt := hcd.eq_or_lt
  · exact ⟨[], by simp [sizeDeps], by simp [headsDeps, Occurs], by simp [yieldDeps, Occurs]⟩
  obtain ⟨w, hw, hwc, hwd⟩ := ht c le_rfl hlt
  obtain ⟨e, hce, hed, he⟩ := exists_block hwc hwd (hpr w)
  obtain ⟨s, hs, hroot, hH, hU⟩ := ih w hw c e he le_rfl hed
  obtain ⟨ds, hds, hdH, hdU⟩ := IH (d - e) (by omega)
    (fun w hw a b hab ha hb ↦ ih w hw a b hab (by omega) hb) hed (fun x hx₁ hx₂ ↦ by
      obtain ⟨w', hw', hx, hd'⟩ := ht x (by omega) hx₂
      refine ⟨w', hw', hx, fun p hp ↦ ⟨?_, (hd' p hp).2⟩⟩
      by_contra hpe
      obtain rfl := dependent_unique hac hw hw' ((he p).2 ⟨(hd' p hp).1, by omega⟩) hp
      have := ((he x).1 hx).2
      omega) rfl
  obtain ⟨r, hr⟩ := hw
  refine ⟨(r, s) :: ds, by simp only [sizeDeps]; omega, ?_, ?_⟩
  · rw [headsDeps, occurs_append, length_heads, hs]
    exact ⟨hH _ hr, hdH⟩
  · rw [yieldDeps, occurs_append, length_yield, hs]
    exact ⟨hU, hdU⟩

/-- Every word whose yield is the block `[a, b)` heads a stemma laid out on that block. -/
private theorem exists_stemma
    (hac : ∀ ⦃v w⦄, HeadIn H v w → ¬ ReflTransGen (HeadIn H) w v)
    (hpr : ∀ v x y, ReflTransGen (HeadIn H) v x → ReflTransGen (HeadIn H) v y →
      ∀ z, x ≤ z → z ≤ y → ReflTransGen (HeadIn H) v z)
    (hU : ∀ v, v < H.length → v < U.length) {v a b : ℕ}
    (hv : v < H.length) (hb : ∀ p, ReflTransGen (HeadIn H) v p ↔ a ≤ p ∧ p < b) :
    ∃ s : Stemma L W, a + s.size = b ∧ a + s.headIndex = v ∧
      (∀ up, H[v]? = some up → Occurs H a (s.heads a up)) ∧ Occurs U a s.yield := by
  induction hk : b - a using Nat.strong_induction_on generalizing v a b with
  | _ k IH =>
  obtain ⟨hav, hvb⟩ := (hb v).1 .refl
  have ih : ∀ c d, a ≤ c → d ≤ b → d - c < b - a → ∀ w, HeadIn H v w → ∀ a' b',
      (∀ p, ReflTransGen (HeadIn H) w p ↔ a' ≤ p ∧ p < b') → c ≤ a' → b' ≤ d →
      ∃ s : Stemma L W, a' + s.size = b' ∧ a' + s.headIndex = w ∧
        (∀ up, H[w]? = some up → Occurs H a' (s.heads a' up)) ∧ Occurs U a' s.yield :=
    fun c d _ _ _ w ⟨r, hr⟩ a' b' hab _ _ ↦
      IH (b' - a') (by omega) (List.getElem?_eq_some_iff.1 hr).1 hab rfl
  have tile : ∀ x, a ≤ x → x < b → x ≠ v → ∃ w, HeadIn H v w ∧ ReflTransGen (HeadIn H) w x ∧
      ∀ p, ReflTransGen (HeadIn H) w p → a ≤ p ∧ p < b ∧ (p < v ↔ x < v) ∧ p ≠ v := by
    intro x hx₁ hx₂ hne
    obtain e | ⟨w, hvw, hwx⟩ := ReflTransGen.cases_head ((hb x).2 ⟨hx₁, hx₂⟩)
    · exact absurd e.symm hne
    refine ⟨w, hvw, hwx, fun p hp ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := (hb p).1 (.head hvw hp)
    have hpv : p ≠ v := fun h ↦ hac hvw (h ▸ hp)
    refine ⟨h₁, h₂, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, hpv⟩ <;> by_contra hlt
    · exact hac hvw (hpr w p x hp hwx v h.le (by omega))
    · exact hac hvw (hpr w x p hwx hp v h.le (by omega))
  obtain ⟨l, hl, hlH, hlU⟩ := exists_deps (U := U) hac hpr (ih a v le_rfl hvb.le (by omega)) hav
    fun x hx₁ hx₂ ↦ by
      obtain ⟨w, hw, hwx, h⟩ := tile x hx₁ (by omega) hx₂.ne
      exact ⟨w, hw, hwx, fun p hp ↦ by have := h p hp; omega⟩
  obtain ⟨r, hr, hrH, hrU⟩ := exists_deps (U := U) hac hpr
    (ih (v + 1) b (by omega) le_rfl (by omega)) hvb
    fun x hx₁ hx₂ ↦ by
      obtain ⟨w, hw, hwx, h⟩ := tile x (by omega) hx₂ (by omega)
      exact ⟨w, hw, hwx, fun p hp ↦ by have := h p hp; omega⟩
  refine ⟨node (U[v]'(hU v hv)) l r, by simp only [size]; omega, hl, fun up hup ↦ ?_, ?_⟩
  · rw [heads, hl, occurs_append, length_headsDeps, hl, occurs_cons]
    exact ⟨hlH, hup, hrH⟩
  · rw [yield, occurs_append, length_yieldDeps, hl, occurs_cons]
    exact ⟨hlU, List.getElem?_eq_getElem _, hrU⟩

/-- The first of two lists of dependents laid out at one place has no smaller first block. -/
private theorem size_le_of_occurs
    (hac : ∀ ⦃v w⦄, HeadIn H v w → ¬ ReflTransGen (HeadIn H) w v)
    {h o : ℕ} {rel rel' : L} {d d' : Stemma L W}
    {ds ds' : List (L × Stemma L W)} (hds : Occurs H o (headsDeps h o ((rel, d) :: ds)))
    (hds' : Occurs H o (headsDeps h o ((rel', d') :: ds')))
    (hsize : sizeDeps ((rel, d) :: ds) = sizeDeps ((rel', d') :: ds'))
    (hroot : d.headIndex = d'.headIndex) : d'.size ≤ d.size := by
  by_contra hlt
  simp only [headsDeps, occurs_append, length_heads] at hds hds'
  cases ds with
  | nil => simp only [sizeDeps] at hsize; omega
  | cons e es =>
    obtain ⟨rel₂, d₂⟩ := e
    have h₂ := hds.2
    simp only [headsDeps, occurs_append, length_heads] at h₂
    have hd := hds.1 d.headIndex (by rw [length_heads]; exact d.headIndex_lt_size)
    have hd₂ := h₂.1 d₂.headIndex (by rw [length_heads]; exact d₂.headIndex_lt_size)
    rw [getElem?_heads_headIndex] at hd hd₂
    have hpos := d₂.headIndex_lt_size
    have := dependent_unique hac ⟨_, hd⟩ ⟨_, hd₂⟩
      (hroot ▸ (layout H d' o _ hds'.1).1 (o + d.size) (by omega) (by omega))
      ((layout H d₂ _ _ h₂.1).1 (o + d.size) le_rfl (by omega))
    have := d.headIndex_lt_size
    omega

mutual

/-- At most one stemma is laid out on a block with a given head. -/
private theorem eq_of_occurs : ∀ (s s' : Stemma L W) (o : ℕ) (up up' : Option (ℕ × L)),
    (∀ ⦃v w⦄, HeadIn H v w → ¬ ReflTransGen (HeadIn H) w v) →
    Occurs H o (s.heads o up) → Occurs H o (s'.heads o up') → Occurs U o s.yield →
      Occurs U o s'.yield → s.size = s'.size → s.headIndex = s'.headIndex → s = s'
  | node w l r, node w' l' r', o, up, up', hac, h, h', hU, hU', hs, hi => by
    simp only [headIndex] at hi
    simp only [size] at hs
    simp only [heads, yield, occurs_append, occurs_cons, length_headsDeps, length_yieldDeps,
      ← hi] at h h' hU hU'
    obtain rfl := deps_eq_of_occurs l l' _ o hac h.1 h'.1 hU.1 hU'.1 hi
    obtain rfl := deps_eq_of_occurs r r' _ _ hac h.2.2 h'.2.2 hU.2.2 hU'.2.2 (by omega)
    obtain rfl : w = w' := Option.some.inj (hU.2.1.symm.trans hU'.2.1)
    rfl

private theorem deps_eq_of_occurs : ∀ (ds ds' : List (L × Stemma L W)) (h o : ℕ),
    (∀ ⦃v w⦄, HeadIn H v w → ¬ ReflTransGen (HeadIn H) w v) →
    Occurs H o (headsDeps h o ds) → Occurs H o (headsDeps h o ds') → Occurs U o (yieldDeps ds) →
      Occurs U o (yieldDeps ds') → sizeDeps ds = sizeDeps ds' → ds = ds'
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], (_, d) :: _, _, _, _, _, _, _, _, hs => by
    have := d.headIndex_lt_size
    simp only [sizeDeps] at hs; omega
  | (_, d) :: _, [], _, _, _, _, _, _, _, hs => by
    have := d.headIndex_lt_size
    simp only [sizeDeps] at hs; omega
  | (rel, d) :: ds, (rel', d') :: ds', h, o, hac, hH, hH', hU, hU', hs => by
    have k := hH
    have k' := hH'
    simp only [headsDeps, occurs_append, length_heads] at k k'
    simp only [yieldDeps, occurs_append, length_yield] at hU hU'
    have hlt := d.headIndex_lt_size
    have hlt' := d'.headIndex_lt_size
    have hd := k.1 d.headIndex (by rwa [length_heads])
    have hd' := k'.1 d'.headIndex (by rwa [length_heads])
    rw [getElem?_heads_headIndex] at hd hd'
    have hroot : d.headIndex = d'.headIndex := by
      have := dependent_unique hac ⟨_, hd⟩ ⟨_, hd'⟩
        ((layout H d o _ k.1).1 o le_rfl (by omega)) ((layout H d' o _ k'.1).1 o le_rfl (by omega))
      omega
    have hsize := (size_le_of_occurs hac hH' hH hs.symm hroot.symm).antisymm
      (size_le_of_occurs hac hH hH' hs hroot)
    obtain rfl := eq_of_occurs d d' o _ _ hac k.1 k'.1 hU.1 hU'.1 hsize hroot
    obtain rfl : rel = rel' := by simpa [hd] using hd'
    simp only [sizeDeps] at hs
    rw [deps_eq_of_occurs ds ds' h _ hac k.2 k'.2 hU.2 hU'.2 (by omega)]

end

/-- `H` records the head and relation of each word of `g`. -/
private def Records {n : ℕ} (H : List (Option (ℕ × L))) (g : DependencyGraph L (Fin n)) : Prop :=
  H.length = n ∧ ∀ (v : ℕ) (w : Fin n) (r : L),
    H[w.val]? = some (some (v, r)) ↔ ∃ hv : v < n, g.label ⟨v, hv⟩ w = some r

private theorem records_heads (s : Stemma L W) : Records (s.heads 0 none) s.toGraph := by
  refine ⟨length_heads s 0 none, fun v w r ↦ ⟨fun h ↦ ?_, fun ⟨hv, h⟩ ↦ ?_⟩⟩
  · have hne : w.val ≠ 0 + s.headIndex := fun e ↦ by
      rw [e, Nat.zero_add, getElem?_heads_headIndex] at h
      simp at h
    have hv := ((layout _ s 0 none (occurs_self _)).2 v w (Nat.zero_le _) (by simp) hne ⟨r, h⟩).2.1
    exact ⟨by simpa using hv, by simp [toGraph, h]⟩
  · simp only [toGraph] at h
    rcases h' : (s.heads 0 none)[w.val]? with _ | _ | ⟨u, r'⟩ <;> simp_all

private theorem Records.unique {n : ℕ} {H H' : List (Option (ℕ × L))}
    {g : DependencyGraph L (Fin n)} (h : Records H g) (h' : Records H' g) : H = H' := by
  refine List.ext_getElem (h.1.trans h'.1.symm) fun i hi hi' ↦ Option.ext fun ⟨v, r⟩ ↦ ?_
  have := (h.2 v ⟨i, h.1 ▸ hi⟩ r).trans (h'.2 v ⟨i, h.1 ▸ hi⟩ r).symm
  simpa [hi, hi'] using this

private theorem exists_records {n : ℕ} {g : DependencyGraph L (Fin n)}
    (hU : Relator.LeftUnique g.unlabelled.Adj) : ∃ H, Records H g := by
  have (w : Fin n) : ∃ c : Option (ℕ × L), ∀ v r,
      c = some (v, r) ↔ ∃ hv : v < n, g.label ⟨v, hv⟩ w = some r := by
    by_cases h : ∃ v, g.unlabelled.Adj v w
    · obtain ⟨v, hv⟩ := h
      obtain ⟨r, hr⟩ := DependencyGraph.adj_iff_exists_label.1 hv
      refine ⟨some (v, r), fun v' r' ↦ ⟨fun e ↦ ?_, fun ⟨hv', h'⟩ ↦ ?_⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨v.isLt, hr⟩
      · obtain rfl := hU hv (DependencyGraph.adj_iff_exists_label.2 ⟨r', h'⟩)
        rw [hr] at h'
        rw [Option.some.inj h']
    · exact ⟨none, fun v r ↦ ⟨fun e ↦ (by simp at e), fun ⟨hv, h'⟩ ↦
        (h ⟨_, DependencyGraph.adj_iff_exists_label.2 ⟨r, h'⟩⟩).elim⟩⟩
  choose c hc using this
  exact ⟨List.ofFn c, by simp, fun v w r ↦ by simp [hc]⟩

section Records

variable {n : ℕ} {g : DependencyGraph L (Fin n)}

private theorem Records.headIn_iff (h : Records H g) {v w : Fin n} :
    HeadIn H v w ↔ g.unlabelled.Adj v w := by
  simp only [HeadIn, h.2, DependencyGraph.adj_iff_exists_label, Fin.eta, Fin.is_lt,
    exists_true_left]

private theorem Records.lt (h : Records H g) {v w : ℕ} (hvw : HeadIn H v w) : v < n ∧ w < n := by
  obtain ⟨r, hr⟩ := hvw
  have hw := h.1 ▸ (List.getElem?_eq_some_iff.1 hr).1
  exact ⟨((h.2 v ⟨w, hw⟩ r).1 hr).1, hw⟩

private theorem Records.reflTransGen_iff (h : Records H g) (v : Fin n) {p : ℕ} :
    ReflTransGen (HeadIn H) v p ↔ ∃ hp : p < n, g.unlabelled.Reachable v ⟨p, hp⟩ := by
  refine ⟨fun hv ↦ ?_, fun ⟨hp, hv⟩ ↦ ?_⟩
  · induction hv with
    | refl => exact ⟨v.isLt, .refl⟩
    | tail _ hbc ih =>
      obtain ⟨hb, ih⟩ := ih
      obtain ⟨-, hc⟩ := h.lt hbc
      exact ⟨hc, ih.tail ((h.headIn_iff (v := ⟨_, hb⟩) (w := ⟨_, hc⟩)).1 hbc)⟩
  · exact ReflTransGen.lift Fin.val (fun _ _ ↦ h.headIn_iff.2) _ _ hv

private theorem Records.acyclic (h : Records H g) (hB : g.unlabelled.IsBranching) ⦃v w : ℕ⦄
    (hvw : HeadIn H v w) : ¬ ReflTransGen (HeadIn H) w v := fun hwv ↦ by
  obtain ⟨hv, hw⟩ := h.lt hvw
  obtain ⟨_, hwv⟩ := (h.reflTransGen_iff ⟨w, hw⟩).1 hwv
  exact hB.not_reachable_of_adj ((h.headIn_iff (v := ⟨v, hv⟩) (w := ⟨w, hw⟩)).1 hvw) hwv

end Records

private theorem val_orderIso {m n : ℕ} (e : Fin m ≃o Fin n) (i : Fin m) : (e i).val = i.val := by
  obtain rfl : m = n := by simpa using Fintype.card_congr e.toEquiv
  rw [Subsingleton.elim e (OrderIso.refl _), OrderIso.refl_apply]

/-- A stemma is determined by its graph and its words. -/
theorem ext_of_toGraph {s s' : Stemma L W} (e : Fin s.size ≃o Fin s'.size)
    (hg : s.toGraph = s'.toGraph.comap e) (hw : s.word = s'.word ∘ e) : s = s' := by
  have hs : s.size = s'.size := by simpa using Fintype.card_congr e.toEquiv
  have hrec' : Records (s'.heads 0 none) s.toGraph := by
    refine ⟨(length_heads s' 0 none).trans hs.symm, fun v w r ↦ ?_⟩
    rw [← val_orderIso e w, (records_heads s').2, hg]
    refine ⟨fun ⟨hv, h⟩ ↦ ⟨hs ▸ hv, ?_⟩, fun ⟨hv, h⟩ ↦ ⟨hs ▸ hv, ?_⟩⟩
    · rwa [DependencyGraph.label_comap, show e ⟨v, hs ▸ hv⟩ = ⟨v, hv⟩ from
        Fin.ext (val_orderIso e _)]
    · rwa [DependencyGraph.label_comap, show e ⟨v, hv⟩ = ⟨v, hs ▸ hv⟩ from
        Fin.ext (val_orderIso e _)] at h
  have hroot : s.headIndex = s'.headIndex := by
    have h := s'.isArborescence_toGraph.comap e.toEquiv
    have := s.isArborescence_toGraph.root_unique (r' := e.symm s'.root)
      (by rw [hg, DependencyGraph.unlabelled_comap]; exact h)
    simpa [root, val_orderIso] using congrArg Fin.val this
  have hyield : s.yield = s'.yield := by
    refine List.ext_getElem (by simp [length_yield, hs]) fun i hi hi' ↦ ?_
    rw [length_yield] at hi
    simpa [word, val_orderIso] using congrFun hw ⟨i, hi⟩
  refine eq_of_occurs (H := s.heads 0 none) (U := s.yield) s s' 0 none none
    ((records_heads s).acyclic s.isArborescence_toGraph.toIsBranching) (occurs_self _) ?_
    (occurs_self _) ?_ hs hroot
  · rw [(records_heads s).unique hrec']
    exact occurs_self _
  · rw [hyield]
    exact occurs_self _

private theorem exists_toGraph_eq {n : ℕ} {g : DependencyGraph L (Fin n)} {r : Fin n}
    (hA : g.unlabelled.IsArborescence r) (hP : g.unlabelled.IsProjective) (u : Fin n → W) :
    ∃ s : Stemma L W, ∃ e : Fin s.size ≃o Fin n, s.toGraph = g.comap e ∧ s.word = u ∘ e := by
  obtain ⟨H, hH⟩ := exists_records hA.leftUnique_adj
  have hpr : ∀ v x y, ReflTransGen (HeadIn H) v x → ReflTransGen (HeadIn H) v y →
      ∀ z, x ≤ z → z ≤ y → ReflTransGen (HeadIn H) v z := by
    intro v x y hx hy z hxz hzy
    obtain rfl | ⟨w, hvw, -⟩ := ReflTransGen.cases_head hx
    · obtain rfl | ⟨w, hvw, -⟩ := ReflTransGen.cases_head hy
      · exact le_antisymm hzy hxz ▸ .refl
      · obtain ⟨hv, -⟩ := hH.lt hvw
        obtain ⟨hy', hy⟩ := (hH.reflTransGen_iff ⟨v, hv⟩).1 hy
        exact (hH.reflTransGen_iff ⟨v, hv⟩).2 ⟨by omega,
          (hP ⟨v, hv⟩).out .refl hy ⟨Fin.mk_le_mk.2 hxz, Fin.mk_le_mk.2 hzy⟩⟩
    · obtain ⟨hv, -⟩ := hH.lt hvw
      obtain ⟨hx', hx⟩ := (hH.reflTransGen_iff ⟨v, hv⟩).1 hx
      obtain ⟨hy', hy⟩ := (hH.reflTransGen_iff ⟨v, hv⟩).1 hy
      exact (hH.reflTransGen_iff ⟨v, hv⟩).2 ⟨by omega,
        (hP ⟨v, hv⟩).out hx hy ⟨Fin.mk_le_mk.2 hxz, Fin.mk_le_mk.2 hzy⟩⟩
  obtain ⟨s, hs, -, hocc, hU⟩ := exists_stemma (U := List.ofFn u) (a := 0) (b := n)
    (hH.acyclic hA.toIsBranching) hpr (by simp [hH.1])
    (r.isLt.trans_eq hH.1.symm) fun p ↦ by
      rw [hH.reflTransGen_iff]
      exact ⟨fun ⟨hp, _⟩ ↦ ⟨Nat.zero_le _, hp⟩, fun ⟨_, hp⟩ ↦ ⟨hp, hA.reachable _⟩⟩
  rw [Nat.zero_add] at hs
  have hr : H[r.val]? = some none := by
    obtain ⟨c, hc⟩ : ∃ c, H[r.val]? = some c :=
      ⟨_, List.getElem?_eq_getElem (r.isLt.trans_eq hH.1.symm)⟩
    obtain _ | ⟨v, l⟩ := c
    · exact hc
    · obtain ⟨hv, h⟩ := (hH.2 v r l).1 hc
      exact (hA.not_adj_root _ (DependencyGraph.adj_iff_exists_label.2 ⟨l, h⟩)).elim
  have hHs : H = s.heads 0 none := List.ext_getElem? fun i ↦ by
    by_cases hi : i < s.size
    · simpa using hocc none hr i (by rwa [length_heads])
    · rw [List.getElem?_eq_none (by rw [hH.1]; omega),
        List.getElem?_eq_none (by rw [length_heads]; omega)]
  refine ⟨s, Fin.castOrderIso hs, ?_, funext fun i ↦ ?_⟩
  · ext v w l
    have h : H[w.val]? = some (some (v.val, l)) ↔ s.toGraph.label v w = some l := by
      rw [hHs, (records_heads s).2]; simp
    exact h.symm.trans <| (hH.2 v (Fin.cast hs w) l).trans
      ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.isLt.trans_eq hs, h⟩⟩
  · have h := hU i (by rw [length_yield]; exact i.isLt)
    have hi : i.val < n := hs ▸ i.isLt
    have h' : s.yield[i.val]'(by rw [length_yield]; exact i.isLt) = u ⟨i, hi⟩ := by
      simpa [hi, length_yield] using h.symm
    exact h'

/-- Every projective tree is the graph of exactly one stemma. -/
theorem existsUnique_toGraph_eq {V : Type*} [Fintype V] [LinearOrder V] {g : DependencyGraph L V}
    {r : V} (hA : g.unlabelled.IsArborescence r) (hP : g.unlabelled.IsProjective) (u : V → W) :
    ∃! s : Stemma L W, ∃ e : Fin s.size ≃o V, s.toGraph = g.comap e ∧ s.word = u ∘ e := by
  let e₀ := Fintype.orderIsoFinOfCardEq V rfl
  obtain ⟨s, e, hg, hw⟩ := exists_toGraph_eq (g := g.comap e₀) (hA.comap e₀.toEquiv)
    (hP.comap e₀) (u ∘ e₀)
  refine ⟨s, ⟨e.trans e₀, hg, hw⟩, fun s' ⟨e', hg', hw'⟩ ↦
    ext_of_toGraph (e'.trans (e.trans e₀).symm) ?_ ?_⟩
  · rw [hg', hg]
    ext; simp
  · rw [hw', hw]
    ext; simp

/-- Stemmas are the projective trees on the positions of a sentence, with their relations and the
words of the sentence. -/
noncomputable def equivProjectiveTree :
    Stemma L W ≃ {T : Σ n, DependencyGraph L (Fin n) × (Fin n → W) //
      (∃ r, T.2.1.unlabelled.IsArborescence r) ∧ T.2.1.unlabelled.IsProjective} :=
  Equiv.ofBijective
    (fun s ↦ ⟨⟨s.size, s.toGraph, s.word⟩, ⟨s.root, s.isArborescence_toGraph⟩,
      s.isProjective_toGraph⟩) <| by
    refine ⟨fun s s' h ↦ ?_, fun ⟨⟨n, g, u⟩, ⟨r, hA⟩, hP⟩ ↦ ?_⟩
    · have key : ∀ T T' : Σ n, DependencyGraph L (Fin n) × (Fin n → W), T = T' →
          ∃ e : Fin T.1 ≃o Fin T'.1, T.2.1 = T'.2.1.comap e ∧ T.2.2 = T'.2.2 ∘ e := by
        rintro T _ rfl
        exact ⟨.refl _, rfl, rfl⟩
      obtain ⟨e, hg, hw⟩ := key _ _ (congrArg Subtype.val h)
      exact ext_of_toGraph e hg hw
    · obtain ⟨s, e, hg, hw⟩ := exists_toGraph_eq hA hP u
      refine ⟨s, Subtype.ext ?_⟩
      obtain rfl : s.size = n := by simpa using Fintype.card_congr e.toEquiv
      rw [Subsingleton.elim e (OrderIso.refl _)] at hg hw
      simp only [hg, hw]
      rfl

@[simp] theorem coe_equivProjectiveTree (s : Stemma L W) :
    (equivProjectiveTree s : Σ n, DependencyGraph L (Fin n) × (Fin n → W)) =
      ⟨s.size, s.toGraph, s.word⟩ := rfl

end Converse

end Stemma

end DependencyGrammar
