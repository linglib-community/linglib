/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.Hom.FinSum
public import Linglib.Syntax.DependencyGrammar.Basic
public import Linglib.Syntax.WordOrder.TreeletOrder
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Stemmas

A *stemma* is a drawing of a dependency tree. In the stemmas of this file the drawing keeps the
order of the words: a head word has its dependents to its left and to its right, each attached by a
relation and each the head of a stemma of its own. Reading a stemma from left to right gives its
sentence.

The positions of a stemma are the positions of its left dependents, then that of its head, then
those of its right dependents, and the positions of a list of dependents are those of its members
in turn. They form a linear order, a lexicographic sum over the drawing, and the phrase of each
dependent is a block of it.

This file defines the dependency graph of a stemma on its positions, in which the head of each word
is the word it hangs from. That graph is a tree rooted at the position of the stemma's head, and it
is projective. Conversely, every projective tree, with its relations and its words, is the graph of
exactly one stemma. Stemmas in this sense are therefore the projective trees.

A stemma can also be read as a tree together with an order of each head and its dependents. The
stemmas that draw a given tree correspond to the orders of its treelets, and a tree in which `v`
has `deg v` dependents has `∏ v, (deg v + 1)!` of them.

## Main definitions

* `DependencyGrammar.Stemma`: the stemmas with relations in `L` and words in `W`.
* `Stemma.Pos`, `Stemma.word`: the positions of a stemma and the word at each.
* `Stemma.toGraph`, `Stemma.root`: the dependency graph on the positions, and the position of the
  stemma's head.
* `Stemma.orderIsoFin`: the numbering of the positions from left to right.
* `Stemma.equivProjectiveTree`: the correspondence between stemmas and projective trees.
* `Stemma.equivTreeletOrder`: the correspondence between the stemmas of a tree and the orders of
  its treelets.

## Main results

* `Stemma.isArborescence_toGraph`, `Stemma.isProjective_toGraph`: the graph of a stemma is a
  projective tree.
* `Stemma.existsUnique_toGraph_eq`: every projective tree is the graph of exactly one stemma.
* `Stemma.card_toGraph_eq_comap`: the number of stemmas of a tree.

## Implementation notes

Tesnière's stemma shows the structural order of a sentence, which he keeps apart from the linear
order of its words, so it does not place a dependent before or after its head. A stemma here fixes
both orders.

A definition by recursion on stemmas comes with a companion for lists of dependents. The graph of a
list of dependents has the further vertex `none`, the word they depend on, which has no position
among theirs. The two steps of the recursion are operations on dependency graphs, one that puts a
head between its dependents and one that puts a dependent before the others.

## References

* [tesniere-1959]
* [de-marneffe-nivre-2019]
-/

@[expose] public section

open Function Relation Set Sum WordOrder

namespace DependencyGrammar

/-! ### Two operations on dependency graphs -/

namespace DependencyGraph

variable {L α β : Type*}

/-- The graph of a head with left dependents `g` and right dependents `h`, the vertex `none` of each
being the head. -/
def glue (g : DependencyGraph L (Option α)) (h : DependencyGraph L (Option β)) :
    DependencyGraph L (α ⊕ₗ Fin 1 ⊕ₗ β) where
  label
    | inlₗ a, inlₗ b => g.label (some a) (some b)
    | inrₗ (inlₗ _), inlₗ b => g.label none (some b)
    | inrₗ (inlₗ _), inrₗ (inrₗ b) => h.label none (some b)
    | inrₗ (inrₗ a), inrₗ (inrₗ b) => h.label (some a) (some b)
    | _, _ => none

/-- The graph of a dependent `g` with root `r` and relation `rel` followed by the dependents `h`,
the vertex `none` being the head of all of them. -/
def cons [DecidableEq α] (rel : L) (r : α) (g : DependencyGraph L α)
    (h : DependencyGraph L (Option β)) : DependencyGraph L (Option (α ⊕ₗ β)) where
  label
    | some (inlₗ a), some (inlₗ b) => g.label a b
    | none, some (inlₗ b) => if b = r then some rel else none
    | some (inrₗ a), some (inrₗ b) => h.label (some a) (some b)
    | none, some (inrₗ b) => h.label none (some b)
    | _, _ => none

section

variable [LinearOrder α] [LinearOrder β]

private theorem ordConnected_range_inl : (range (toLex ∘ inl : α → α ⊕ₗ β)).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ (z | z) hz
  exacts [⟨z, rfl⟩, (Lex.not_inr_le_inl hz.2).elim]

private theorem ordConnected_range_inr : (range (toLex ∘ inr : β → α ⊕ₗ β)).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ (z | z) hz
  exacts [(Lex.not_inr_le_inl hz.1).elim, ⟨z, rfl⟩]

end

section Glue

variable {g : DependencyGraph L (Option α)} {h : DependencyGraph L (Option β)}

theorem reachable_glue_left (hg : g.unlabelled.IsArborescence none) {x y : Option α}
    (hxy : g.unlabelled.Reachable x y) :
    (g.glue h).unlabelled.Reachable (x.elim (inrₗ (inlₗ 0)) inlₗ) (y.elim (inrₗ (inlₗ 0)) inlₗ) :=
  ReflTransGen.lift (p := (g.glue h).unlabelled.Adj) (fun x ↦ x.elim (inrₗ (inlₗ 0)) inlₗ)
    (fun a b hab ↦ by
    rcases b with _ | b
    · exact (hg.not_adj_root _ hab).elim
    · cases a <;> exact hab) _ _ hxy

theorem reachable_glue_right (hh : h.unlabelled.IsArborescence none) {x y : Option β}
    (hxy : h.unlabelled.Reachable x y) :
    (g.glue h).unlabelled.Reachable (x.elim (inrₗ (inlₗ 0)) fun b ↦ inrₗ (inrₗ b))
      (y.elim (inrₗ (inlₗ 0)) fun b ↦ inrₗ (inrₗ b)) :=
  ReflTransGen.lift (p := (g.glue h).unlabelled.Adj)
    (fun x ↦ x.elim (inrₗ (inlₗ 0)) fun b ↦ inrₗ (inrₗ b)) (fun a b hab ↦ by
    rcases b with _ | b
    · exact (hh.not_adj_root _ hab).elim
    · cases a <;> exact hab) _ _ hxy

theorem glue_adj_inl {v : α ⊕ₗ Fin 1 ⊕ₗ β} {w : α} (hv : (g.glue h).unlabelled.Adj v (inlₗ w)) :
    ∃ x : Option α, x.elim (inrₗ (inlₗ 0)) inlₗ = v ∧ g.unlabelled.Adj x (some w) :=
  match v, hv with
  | inlₗ v, hv => ⟨some v, rfl, hv⟩
  | inrₗ (inlₗ 0), hv => ⟨none, rfl, hv⟩

theorem glue_adj_inr {v : α ⊕ₗ Fin 1 ⊕ₗ β} {w : β}
    (hv : (g.glue h).unlabelled.Adj v (inrₗ (inrₗ w))) :
    ∃ x : Option β, x.elim (inrₗ (inlₗ 0)) (fun b ↦ inrₗ (inrₗ b)) = v ∧
      h.unlabelled.Adj x (some w) :=
  match v, hv with
  | inrₗ (inrₗ v), hv => ⟨some v, rfl, hv⟩
  | inrₗ (inlₗ 0), hv => ⟨none, rfl, hv⟩

theorem not_glue_adj_root {v : α ⊕ₗ Fin 1 ⊕ₗ β} {i : Fin 1} :
    ¬ (g.glue h).unlabelled.Adj v (inrₗ (inlₗ i)) := by
  rcases v with v | v | v <;> exact fun h ↦ nomatch h

theorem isArborescence_glue (hg : g.unlabelled.IsArborescence none)
    (hh : h.unlabelled.IsArborescence none) :
    (g.glue h).unlabelled.IsArborescence (inrₗ (inlₗ 0)) := by
  refine Digraph.isArborescence_iff_leftUnique_adj.2 ⟨fun u v w hu hv ↦ ?_,
    fun v ↦ not_glue_adj_root, fun v ↦ ?_⟩
  · rcases w with w | w | w
    · obtain ⟨x, rfl, hx⟩ := glue_adj_inl hu
      obtain ⟨y, rfl, hy⟩ := glue_adj_inl hv
      rw [hg.leftUnique_adj hx hy]
    · exact (not_glue_adj_root hv).elim
    · obtain ⟨x, rfl, hx⟩ := glue_adj_inr hu
      obtain ⟨y, rfl, hy⟩ := glue_adj_inr hv
      rw [hh.leftUnique_adj hx hy]
  · rcases v with v | v | v
    · exact reachable_glue_left hg (hg.reachable (some v))
    · rw [Subsingleton.elim v 0]; exact .refl
    · exact reachable_glue_right hh (hh.reachable (some v))

theorem isProjective_glue [LinearOrder α] [LinearOrder β] (hg : g.unlabelled.IsArborescence none)
    (hh : h.unlabelled.IsArborescence none) (hg' : (g.comap some).unlabelled.IsProjective)
    (hh' : (h.comap some).unlabelled.IsProjective) : (g.glue h).unlabelled.IsProjective := by
  refine (Digraph.isProjective_iff_forall_adj _).2 fun v w hvw z hz ↦ ?_
  rcases v with v | v | v
  · rcases w with w | w | w
    · exact Digraph.IsProjective.reachable_of_comap (g.glue h).unlabelled (toLex ∘ inl) hg'
        Lex.inl_strictMono ordConnected_range_inl hvw hz
    all_goals cases hvw
  · rw [Subsingleton.elim v 0]
    exact (isArborescence_glue hg hh).reachable z
  · rcases w with w | w | w
    iterate 2 cases hvw
    refine Digraph.IsProjective.reachable_of_comap (g.glue h).unlabelled
      ((toLex ∘ inr) ∘ (toLex ∘ inr)) hh' (Lex.inr_strictMono.comp Lex.inr_strictMono) ⟨?_⟩ hvw hz
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ (z | z | z) hz
    exacts [(Lex.not_inr_le_inl hz.1).elim,
      (Lex.not_inr_le_inl (Lex.inr_le_inr_iff.1 hz.1)).elim, ⟨z, rfl⟩]

end Glue

section Cons

variable {rel : L} {r : α} {g : DependencyGraph L α} {h : DependencyGraph L (Option β)}

theorem isProjective_cons [LinearOrder α] [LinearOrder β]
    (hg' : g.unlabelled.IsProjective) (hh' : (h.comap some).unlabelled.IsProjective) :
    ((cons rel r g h).comap some).unlabelled.IsProjective := by
  refine (Digraph.isProjective_iff_forall_adj _).2 fun v w hvw z hz ↦ ?_
  rcases v with v | v <;> rcases w with w | w
  · exact Digraph.IsProjective.reachable_of_comap ((cons rel r g h).comap some).unlabelled
      (toLex ∘ inl) hg' Lex.inl_strictMono ordConnected_range_inl hvw hz
  · cases hvw
  · cases hvw
  · exact Digraph.IsProjective.reachable_of_comap ((cons rel r g h).comap some).unlabelled
      (toLex ∘ inr) hh' Lex.inr_strictMono ordConnected_range_inr hvw hz

variable [DecidableEq α]

theorem reachable_cons_left {x y : α} (hxy : g.unlabelled.Reachable x y) :
    (cons rel r g h).unlabelled.Reachable (some (inlₗ x)) (some (inlₗ y)) :=
  ReflTransGen.lift (p := (cons rel r g h).unlabelled.Adj) (fun x ↦ some (inlₗ x))
    (fun _ _ hab ↦ hab) _ _ hxy

theorem reachable_cons_right (hh : h.unlabelled.IsArborescence none) {x y : Option β}
    (hxy : h.unlabelled.Reachable x y) :
    (cons rel r g h).unlabelled.Reachable (x.map inrₗ) (y.map inrₗ) :=
  ReflTransGen.lift (p := (cons rel r g h).unlabelled.Adj) (Option.map inrₗ) (fun a b hab ↦ by
    rcases b with _ | b
    · exact (hh.not_adj_root _ hab).elim
    · cases a <;> exact hab) _ _ hxy

theorem cons_adj_none_inl {a : α} :
    (cons rel r g h).unlabelled.Adj none (some (inlₗ a)) ↔ a = r := by
  change (if a = r then some rel else none).isSome ↔ _
  split_ifs <;> simp [*]

theorem cons_adj_inr {v : Option (α ⊕ₗ β)} {w : β}
    (hv : (cons rel r g h).unlabelled.Adj v (some (inrₗ w))) :
    ∃ x : Option β, x.map inrₗ = v ∧ h.unlabelled.Adj x (some w) :=
  match v, hv with
  | some (inrₗ v), hv => ⟨some v, rfl, hv⟩
  | none, hv => ⟨none, rfl, hv⟩

theorem isArborescence_cons (hg : g.unlabelled.IsArborescence r)
    (hh : h.unlabelled.IsArborescence none) :
    (cons rel r g h).unlabelled.IsArborescence none := by
  refine Digraph.isArborescence_iff_leftUnique_adj.2 ⟨fun u v w hu hv ↦ ?_, fun v hv ↦ ?_,
    fun v ↦ ?_⟩
  · rcases w with _ | w | w
    · rcases v with _ | v | v <;> cases hv
    · rcases u with _ | u | u <;> rcases v with _ | v | v <;> first
        | rfl
        | cases hu
        | cases hv
        | exact (hg.not_adj_root _ (cons_adj_none_inl.1 hu ▸ hv)).elim
        | exact (hg.not_adj_root _ (cons_adj_none_inl.1 hv ▸ hu)).elim
        | exact congrArg (fun i ↦ some (inlₗ i)) (hg.leftUnique_adj hu hv)
    · obtain ⟨x, rfl, hx⟩ := cons_adj_inr hu
      obtain ⟨y, rfl, hy⟩ := cons_adj_inr hv
      rw [hh.leftUnique_adj hx hy]
  · rcases v with _ | v | v <;> cases hv
  · rcases v with _ | v | v
    · exact .refl
    · exact .head (cons_adj_none_inl.2 rfl) (reachable_cons_left (hg.reachable v))
    · exact reachable_cons_right hh (hh.reachable (some v))

end Cons

end DependencyGraph

/-! ### Stemmas and their positions -/

/-- A stemma is a head word with its dependents to its left and to its right, in order, each
attached by a relation in `L` and heading a stemma of its own, the words being of type `W`. -/
inductive Stemma (L W : Type*) where
  | node (head : W) (left right : List (L × Stemma L W))

namespace Stemma

open DependencyGraph

variable {L W : Type*}

/-- The stemma of a word with no dependents. -/
abbrev leaf (w : W) : Stemma L W := node w [] []

mutual

/-- The positions of a stemma: those of its left dependents, its head, those of its right
dependents. -/
def Pos : Stemma L W → Type
  | node _ l r => PosDeps l ⊕ₗ Fin 1 ⊕ₗ PosDeps r

/-- The positions of a list of dependents, those of each in turn. -/
def PosDeps : List (L × Stemma L W) → Type
  | [] => Fin 0
  | (_, d) :: ds => Pos d ⊕ₗ PosDeps ds

end

mutual

/-- The positions of a stemma, from left to right. -/
@[instance_reducible] def linearOrder : (s : Stemma L W) → LinearOrder s.Pos
  | node _ l r => @Sum.Lex.linearOrder _ _ (linearOrderDeps l)
      (@Sum.Lex.linearOrder _ _ _ (linearOrderDeps r))

/-- The positions of a list of dependents, from left to right. -/
@[instance_reducible] def linearOrderDeps :
    (ds : List (L × Stemma L W)) → LinearOrder (PosDeps ds)
  | [] => inferInstanceAs (LinearOrder (Fin 0))
  | (_, d) :: ds => @Sum.Lex.linearOrder _ _ (linearOrder d) (linearOrderDeps ds)

end

attribute [instance] linearOrder linearOrderDeps

/-- The position of a stemma's head. -/
def root : (s : Stemma L W) → s.Pos
  | node _ _ _ => inrₗ (inlₗ 0)

mutual

/-- The word at each position of a stemma. -/
def word : (s : Stemma L W) → s.Pos → W
  | node w l r => fun
    | inlₗ p => wordDeps l p
    | inrₗ (inlₗ _) => w
    | inrₗ (inrₗ p) => wordDeps r p

/-- The word at each position of a list of dependents. -/
def wordDeps : (ds : List (L × Stemma L W)) → PosDeps ds → W
  | [] => Fin.elim0
  | (_, d) :: ds => fun
    | inlₗ p => word d p
    | inrₗ p => wordDeps ds p

end

mutual

/-- The dependency graph on the positions of a stemma: an arc from each word's head to the word,
labelled with its relation. -/
def toGraph : (s : Stemma L W) → DependencyGraph L s.Pos
  | node _ l r => (toGraphDeps l).glue (toGraphDeps r)

/-- The dependency graph of a list of dependents, `none` being the word they depend on. -/
def toGraphDeps : (ds : List (L × Stemma L W)) → DependencyGraph L (Option (PosDeps ds))
  | [] => ⟨fun _ _ ↦ none⟩
  | (rel, d) :: ds => .cons rel d.root d.toGraph (toGraphDeps ds)

end

mutual

/-- The number of words of a stemma. -/
def size : Stemma L W → ℕ
  | node _ l r => sizeDeps l + (1 + sizeDeps r)

/-- The number of words of a list of dependents. -/
def sizeDeps : List (L × Stemma L W) → ℕ
  | [] => 0
  | (_, d) :: ds => size d + sizeDeps ds

end

mutual

/-- The numbering of the positions of a stemma from left to right. -/
def orderIsoFin : (s : Stemma L W) → s.Pos ≃o Fin s.size
  | node _ l r => by
    with_unfolding_all exact
      (OrderIso.sumLexCongr (orderIsoFinDeps l) ((OrderIso.sumLexCongr
      (.refl _) (orderIsoFinDeps r)).trans (Fin.sumLexOrderIso _ _))).trans (Fin.sumLexOrderIso _ _)

/-- The numbering of the positions of a list of dependents from left to right. -/
def orderIsoFinDeps : (ds : List (L × Stemma L W)) → PosDeps ds ≃o Fin (sizeDeps ds)
  | [] => by with_unfolding_all exact OrderIso.refl (Fin 0)
  | (_, d) :: ds => by with_unfolding_all exact
      (OrderIso.sumLexCongr (orderIsoFin d) (orderIsoFinDeps ds)).trans (Fin.sumLexOrderIso _ _)

end

instance : (s : Stemma L W) → NeZero s.size
  | node _ _ _ => ⟨by simp only [size]; omega⟩

instance (s : Stemma L W) : Fintype s.Pos := .ofEquiv _ s.orderIsoFin.symm.toEquiv

/-! ### The graph of a stemma is a projective tree -/

mutual

/-- The graph of a stemma is a tree rooted at the position of the stemma's head. -/
theorem isArborescence_toGraph : ∀ s : Stemma L W, s.toGraph.unlabelled.IsArborescence s.root
  | node _ l r => isArborescence_glue (isArborescence_toGraphDeps l)
      (isArborescence_toGraphDeps r)

theorem isArborescence_toGraphDeps :
    ∀ ds : List (L × Stemma L W), (toGraphDeps ds).unlabelled.IsArborescence none
  | [] => Digraph.isArborescence_iff_leftUnique_adj.2 ⟨fun _ _ _ h ↦ (nomatch h),
      fun _ h ↦ (nomatch h), fun | none => ReflTransGen.refl | some v => Fin.elim0 v⟩
  | (_, d) :: ds => isArborescence_cons (isArborescence_toGraph d)
      (isArborescence_toGraphDeps ds)

end

mutual

/-- The graph of a stemma is projective. -/
theorem isProjective_toGraph : ∀ s : Stemma L W, s.toGraph.unlabelled.IsProjective
  | node _ l r => isProjective_glue (isArborescence_toGraphDeps l)
      (isArborescence_toGraphDeps r) (isProjective_toGraphDeps l) (isProjective_toGraphDeps r)

theorem isProjective_toGraphDeps :
    ∀ ds : List (L × Stemma L W), ((toGraphDeps ds).comap some).unlabelled.IsProjective
  | [] => fun v ↦ v.elim0
  | (_, d) :: ds => isProjective_cons (isProjective_toGraph d) (isProjective_toGraphDeps ds)

end

/-! ### Every projective tree is the graph of exactly one stemma

The dependents of a word `h` on one side of it, and those that remain once the first of them is
taken away with its phrase, occupy a set of vertices that no arc enters or leaves except from `h`.
Such a set holds exactly one list of dependents, by induction on its size: the first dependent is
the least dependent of `h` in it, and that word's phrase divides at the word itself. -/

section Blocks

/-- A set of vertices below `h` that arcs enter only from `h`, and that no arc leaves. -/
private structure IsBlock {V : Type*} (G : Digraph V) (h : V) (S : Set V) : Prop where
  notMem : h ∉ S
  reachable ⦃x⦄ : x ∈ S → G.Reachable h x
  mem_iff ⦃x y⦄ : G.Adj x y → x ≠ h → (x ∈ S ↔ y ∈ S)

variable {V : Type*} {G : Digraph V} {a h x y : V} {S : Set V}

private theorem IsBlock.exists_child (hS : IsBlock G h S) (hx : x ∈ S) :
    ∃ c ∈ S, G.Adj h c ∧ G.Reachable c x := by
  have := hS.reachable hx
  induction this with
  | refl => exact (hS.notMem hx).elim
  | @tail b x hb hbx ih =>
    by_cases e : b = h
    · exact ⟨x, hx, e ▸ hbx, .refl⟩
    · obtain ⟨c, hc, hhc, hcb⟩ := ih ((hS.mem_iff hbx e).2 hx)
      exact ⟨c, hc, hhc, hcb.tail hbx⟩

private theorem IsBlock.reachSet_subset (hS : IsBlock G h S) (haS : a ∈ S) :
    G.reachSet a ⊆ S := fun x hx ↦ by
  induction hx with
  | refl => exact haS
  | tail hb hbx ih => exact (hS.mem_iff hbx fun e ↦ hS.notMem (e ▸ ih)).1 ih

private theorem IsBlock.diff (hB : G.IsBranching) (hS : IsBlock G h S) (ha : G.Adj h a) :
    IsBlock G h (S \ G.reachSet a) where
  notMem h' := hS.notMem h'.1
  reachable _ h' := hS.reachable h'.1
  mem_iff x y hxy hne := by
    refine and_congr (hS.mem_iff hxy hne) (not_congr ⟨fun hx ↦ hx.tail hxy, fun hy ↦ ?_⟩)
    refine hB.reachable_of_reachable_of_adj hy ?_ hxy
    rintro rfl
    exact hne (hB.leftUnique_adj hxy ha)

variable [LinearOrder V] (hB : G.IsBranching) (hP : G.IsProjective)
include hB hP

/-- An arc below `a` stays on one side of `a`. -/
private theorem notMem_uIcc_of_adj (hx : G.Reachable a x) (hne : x ≠ a) (hxy : G.Adj x y) :
    a ∉ uIcc x y := fun h ↦
  hne (hB.reachable_antisymm (hP.reachable_of_mem_uIcc hxy h) hx)

omit [LinearOrder V] hP in
/-- The part of the phrase of `a` that lies in `T` is a block when no arc below `a` crosses the
boundary of `T`. -/
private theorem isBlock_inter {T : Set V} (ha : a ∉ T)
    (hT : ∀ ⦃x y⦄, G.Reachable a x → x ≠ a → G.Adj x y → (x ∈ T ↔ y ∈ T)) :
    IsBlock G a (G.reachSet a ∩ T) where
  notMem h := ha h.2
  reachable _ h := h.1
  mem_iff x y hxy hne := by
    by_cases hx : G.Reachable a x
    · exact and_congr (iff_of_true hx (hx.tail hxy)) (hT hx hne hxy)
    · exact iff_of_false (fun h ↦ hx h.1) fun h ↦ hx
        (hB.reachable_of_reachable_of_adj h.1 (fun e ↦ ha (e ▸ h.2)) hxy)

private theorem isBlock_left (a : V) : IsBlock G a (G.reachSet a ∩ Iio a) :=
  isBlock_inter hB (lt_irrefl a) fun x y hx hne hxy ↦ by
    have := notMem_uIcc_of_adj hB hP hx hne hxy
    grind [mem_uIcc]

private theorem isBlock_right (a : V) : IsBlock G a (G.reachSet a ∩ Ioi a) :=
  isBlock_inter hB (lt_irrefl a) fun x y hx hne hxy ↦ by
    have := notMem_uIcc_of_adj hB hP hx hne hxy
    grind [mem_uIcc]

/-- The phrase of the first dependent in a block comes before the rest of the block. -/
private theorem IsBlock.lt (hS : IsBlock G h S) (ha : G.Adj h a)
    (hmin : ∀ c ∈ S, G.Adj h c → a ≤ c) (hx : G.Reachable a x) (hy : y ∈ S)
    (hay : ¬ G.Reachable a y) : x < y := by
  obtain ⟨c, hc, hhc, hcy⟩ := hS.exists_child hy
  have hac : a < c := lt_of_le_of_ne (hmin c hc hhc) fun e ↦ hay (e ▸ hcy)
  have hya : a < y := by
    by_contra h'
    have : G.Reachable c a := (hP c).out hcy .refl ⟨not_lt.1 h', hac.le⟩
    exact Set.disjoint_left.1 (hB.disjoint_reachSet_of_adj ha hhc hac.ne) .refl this
  by_contra h'
  exact hay ((hP a).out .refl hx ⟨hya.le, not_lt.1 h'⟩)

end Blocks

section Existence

variable {V : Type*} {g : DependencyGraph L V} {u : V → W} {a h : V} {S : Set V}
  {rel : L} {w : W} {s : Stemma L W} {l r ds : List (L × Stemma L W)}

private theorem toGraphDeps_eq {f : PosDeps ds → V} (hB : g.unlabelled.IsBranching)
    (hf : ∀ p, g.unlabelled.Reachable h (f p))
    (H : ∀ x y, (toGraphDeps ds).label x (some y) = g.label (x.elim h f) (f y)) :
    toGraphDeps ds = g.comap fun x ↦ x.elim h f := by
  ext1
  funext x y
  rcases y with _ | y
  · rw [label_eq_none_iff.2 ((isArborescence_toGraphDeps ds).not_adj_root x), eq_comm, label_comap,
      label_eq_none_iff]
    rcases x with _ | x
    exacts [hB.not_adj_self, fun h' ↦ hB.not_reachable_of_adj h' (hf x)]
  · exact H x y

private theorem reachable_map {f : s.Pos → V} (hg : s.toGraph = g.comap f) (p : s.Pos) :
    g.unlabelled.Reachable (f s.root) (f p) :=
  ReflTransGen.lift f (fun p q hpq ↦ by rw [hg] at hpq; exact hpq) _ _
    ((isArborescence_toGraph s).reachable p)

variable [LinearOrder V]

/-- `s` draws the part of `g` on `S`, with the words `u`. -/
private def Fits (g : DependencyGraph L V) (u : V → W) (s : Stemma L W) (S : Set V) : Prop :=
  ∃ f : s.Pos → V, StrictMono f ∧ range f = S ∧ s.toGraph = g.comap f ∧ s.word = u ∘ f

/-- `ds` draws the part of `g` on `S` as dependents of `h`, with the words `u`. -/
private def FitsDeps (g : DependencyGraph L V) (u : V → W) (ds : List (L × Stemma L W)) (h : V)
    (S : Set V) : Prop :=
  ∃ f : PosDeps ds → V, StrictMono f ∧ range f = S ∧
    toGraphDeps ds = g.comap (fun x ↦ x.elim h f) ∧ wordDeps ds = u ∘ f

private theorem fits_node (hB : g.unlabelled.IsBranching) (hP : g.unlabelled.IsProjective) :
    Fits g u (node w l r) (g.unlabelled.reachSet a) ↔ u a = w ∧
      FitsDeps g u l a (g.unlabelled.reachSet a ∩ Iio a) ∧
      FitsDeps g u r a (g.unlabelled.reachSet a ∩ Ioi a) := by
  constructor
  · rintro ⟨f, hf, hr, hg, hw⟩
    have hmem p : g.unlabelled.Reachable a (f p) := hr.subset (mem_range_self p)
    have hlab p q : (node w l r).toGraph.label p q = g.label (f p) (f q) := by rw [hg]; rfl
    obtain rfl : f (inrₗ (inlₗ 0)) = a := by
      obtain ⟨p, hp⟩ := hr.superset (.refl : g.unlabelled.Reachable a a)
      exact hB.reachable_antisymm (hp ▸ reachable_map hg p) (hmem _)
    refine ⟨(congrFun hw _).symm, ⟨fun p ↦ f (inlₗ p), hf.comp Lex.inl_strictMono, ?_,
      toGraphDeps_eq hB (fun p ↦ hmem _) ?_, funext fun p ↦ congrFun hw (inlₗ p)⟩,
      ⟨fun p ↦ f (inrₗ (inrₗ p)), hf.comp (Lex.inr_strictMono.comp Lex.inr_strictMono), ?_,
      toGraphDeps_eq hB (fun p ↦ hmem _) ?_, funext fun p ↦ congrFun hw (inrₗ (inrₗ p))⟩⟩
    · rw [← hr]
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨mem_range_self _, hf (Lex.inl_lt_inr _ _)⟩
      · rintro ⟨⟨p | p | p, rfl⟩, hp⟩
        exacts [⟨p, rfl⟩, (hp.ne (by rw [Subsingleton.elim p 0]; rfl)).elim,
          (Lex.not_inr_lt_inl (Lex.inr_lt_inr_iff.1 (hf.lt_iff_lt.1 hp))).elim]
    · rintro (_ | x) y
      exacts [hlab (inrₗ (inlₗ 0)) (inlₗ y), hlab (inlₗ x) (inlₗ y)]
    · rw [← hr]
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨mem_range_self _, hf (Lex.inr_strictMono (Lex.inl_lt_inr _ _))⟩
      · rintro ⟨⟨p | p | p, rfl⟩, hp⟩
        exacts [(Lex.not_inr_lt_inl (hf.lt_iff_lt.1 hp)).elim,
          (hp.ne (by rw [Subsingleton.elim p 0]; rfl)).elim, ⟨p, rfl⟩]
    · rintro (_ | x) y
      exacts [hlab (inrₗ (inlₗ 0)) (inrₗ (inrₗ y)), hlab (inrₗ (inrₗ x)) (inrₗ (inrₗ y))]
  · rintro ⟨rfl, ⟨fl, hfl, hrl, hgl, hwl⟩, ⟨fr, hfr, hrr, hgr, hwr⟩⟩
    have hl p := hrl.subset (mem_range_self p)
    have hr p := hrr.subset (mem_range_self p)
    have cross {x y} (hx : g.unlabelled.Reachable a x) (hne : x ≠ a) (h : a ∈ uIcc x y) :
        none = g.label x y :=
      (label_eq_none_iff.2 fun hxy ↦ notMem_uIcc_of_adj hB hP hx hne hxy h).symm
    have up {x} (hx : g.unlabelled.Reachable a x) : none = g.label x a :=
      (label_eq_none_iff.2 fun hxa ↦ hB.not_reachable_of_adj hxa hx).symm
    refine ⟨fun | inlₗ p => fl p | inrₗ (inlₗ _) => a | inrₗ (inrₗ p) => fr p, ?_, ?_, ?_, ?_⟩
    · rintro (x | x | x) (y | y | y) hxy
      · exact hfl (Lex.inl_lt_inl_iff.1 hxy)
      · exact (hl x).2
      · exact (hl x).2.trans (hr y).2
      · exact (Lex.not_inr_lt_inl hxy).elim
      · exact (hxy.ne (by rw [Subsingleton.elim x y])).elim
      · exact (hr y).2
      · exact (Lex.not_inr_lt_inl hxy).elim
      · exact (Lex.not_inr_lt_inl (Lex.inr_lt_inr_iff.1 hxy)).elim
      · exact hfr (Lex.inr_lt_inr_iff.1 (Lex.inr_lt_inr_iff.1 hxy))
    · ext x
      constructor
      · rintro ⟨p | p | p, rfl⟩
        exacts [(hl p).1, .refl, (hr p).1]
      · intro hx
        rcases lt_trichotomy x a with h | rfl | h
        · obtain ⟨p, rfl⟩ := hrl.superset ⟨hx, h⟩
          exact ⟨inlₗ p, rfl⟩
        · exact ⟨inrₗ (inlₗ 0), rfl⟩
        · obtain ⟨p, rfl⟩ := hrr.superset ⟨hx, h⟩
          exact ⟨inrₗ (inrₗ p), rfl⟩
    · have hl' x y := congrFun₂ (congrArg label hgl) x (some y)
      have hr' x y := congrFun₂ (congrArg label hgr) x (some y)
      ext1
      funext x y
      rcases x with x | x | x <;> rcases y with y | y | y
      · exact hl' (some x) y
      · exact up (hl x).1
      · exact cross (hl x).1 (hl x).2.ne (mem_uIcc_of_le (hl x).2.le (hr y).2.le)
      · exact hl' none y
      · exact up .refl
      · exact hr' none y
      · exact cross (hr x).1 (hr x).2.ne' (mem_uIcc_of_ge (hl y).2.le (hr x).2.le)
      · exact up (hr x).1
      · exact hr' (some x) y
    · funext x
      rcases x with x | x | x
      exacts [congrFun hwl x, rfl, congrFun hwr x]

private theorem fits_cons (hB : g.unlabelled.IsBranching) (hP : g.unlabelled.IsProjective)
    (hS : IsBlock g.unlabelled h S) (ha : a ∈ S) (hha : g.unlabelled.Adj h a)
    (hmin : ∀ c ∈ S, g.unlabelled.Adj h c → a ≤ c) :
    FitsDeps g u ((rel, s) :: ds) h S ↔ g.label h a = some rel ∧
      Fits g u s (g.unlabelled.reachSet a) ∧ FitsDeps g u ds h (S \ g.unlabelled.reachSet a) := by
  constructor
  · rintro ⟨f, hf, rfl, hg, hw⟩
    have hmem p : g.unlabelled.Reachable h (f p) := hS.reachable (mem_range_self p)
    have hlab p q : (toGraphDeps ((rel, s) :: ds)).label p q =
        g.label (p.elim h f) (q.elim h f) := by rw [hg]; rfl
    have hroot : g.label h (f (inlₗ s.root)) = some rel :=
      (hlab none (some (inlₗ s.root))).symm.trans (ite_eq_left rfl)
    obtain rfl : f (inlₗ s.root) = a := by
      obtain ⟨q | q, rfl⟩ := ha
      · have : (toGraphDeps ((rel, s) :: ds)).unlabelled.Adj none (some (inlₗ q)) := by
          rw [hg]; exact hha
        exact congrArg (fun q ↦ f (inlₗ q)) (cons_adj_none_inl.1 this).symm
      · exact ((hf (Lex.inl_lt_inr s.root q)).not_ge
          (hmin _ (mem_range_self _) (by simp [hroot]))).elim
    have hsg : s.toGraph = g.comap fun p ↦ f (inlₗ p) := by
      ext1
      funext x y
      exact hlab (some (inlₗ x)) (some (inlₗ y))
    have hyield : range (fun p ↦ f (inlₗ p)) = g.unlabelled.reachSet (f (inlₗ s.root)) := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact reachable_map hsg p
      · intro hx
        induction hx with
        | refl => exact ⟨_, rfl⟩
        | @tail b c _ hbc ih =>
          obtain ⟨p, rfl⟩ := ih
          obtain ⟨q | q, rfl⟩ :=
            (hS.mem_iff hbc fun e ↦ hS.notMem (e ▸ mem_range_self _)).1 (mem_range_self _)
          · exact ⟨q, rfl⟩
          · have := hlab (some (inlₗ p)) (some (inrₗ q))
            exact (label_eq_none_iff.1 this.symm hbc).elim
    refine ⟨hroot,
      ⟨_, hf.comp Lex.inl_strictMono, hyield, hsg, funext fun p ↦ congrFun hw (inlₗ p)⟩,
      ⟨fun p ↦ f (inrₗ p), hf.comp Lex.inr_strictMono, ?_, toGraphDeps_eq hB (fun p ↦ hmem _) ?_,
        funext fun p ↦ congrFun hw (inrₗ p)⟩⟩
    · rw [← hyield]
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨mem_range_self _, fun ⟨q, hq⟩ ↦ (hf (Lex.inl_lt_inr q p)).ne hq⟩
      · rintro ⟨⟨p | p, rfl⟩, hp⟩
        exacts [(hp ⟨p, rfl⟩).elim, ⟨p, rfl⟩]
    · rintro (_ | x) y
      exacts [hlab none (some (inrₗ y)), hlab (some (inrₗ x)) (some (inrₗ y))]
  · rintro ⟨hrel, ⟨fs, hfs, hrs, hgs, hws⟩, ⟨fd, hfd, hrd, hgd, hwd⟩⟩
    have hs p : g.unlabelled.Reachable a (fs p) := hrs.subset (mem_range_self p)
    have hd p := hrd.subset (mem_range_self p)
    have hsub := hS.reachSet_subset ha
    have hroot : fs s.root = a := by
      obtain ⟨p, hp⟩ := hrs.superset (.refl : g.unlabelled.Reachable a a)
      exact hB.reachable_antisymm (hp ▸ reachable_map hgs p) (hs _)
    refine ⟨fun | inlₗ p => fs p | inrₗ p => fd p, ?_, ?_, toGraphDeps_eq hB ?_ ?_, ?_⟩
    · rintro (x | x) (y | y) hxy
      · exact hfs (Lex.inl_lt_inl_iff.1 hxy)
      · exact hS.lt hB hP hha hmin (hs x) (hd y).1 (hd y).2
      · exact (Lex.not_inr_lt_inl hxy).elim
      · exact hfd (Lex.inr_lt_inr_iff.1 hxy)
    · ext x
      constructor
      · rintro ⟨p | p, rfl⟩
        exacts [hsub (hs p), (hd p).1]
      · intro hx
        by_cases h : g.unlabelled.Reachable a x
        · obtain ⟨p, rfl⟩ := hrs.superset h
          exact ⟨inlₗ p, rfl⟩
        · obtain ⟨p, rfl⟩ := hrd.superset ⟨hx, h⟩
          exact ⟨inrₗ p, rfl⟩
    · rintro (p | p)
      exacts [hS.reachable (hsub (hs p)), hS.reachable (hd p).1]
    · have hd' x y := congrFun₂ (congrArg label hgd) x (some y)
      rintro (_ | x | x) (y | y)
      · change (if y = s.root then some rel else none) = g.label h (fs y)
        split_ifs with e
        · rw [e, hroot, hrel]
        · refine (label_eq_none_iff.2 fun h' ↦ ?_).symm
          have hne : a ≠ fs y := fun h'' ↦ e (hfs.injective (h''.symm.trans hroot.symm))
          exact hB.not_reachable_of_adj hha (hB.reachable_of_reachable_of_adj (hs y) hne h')
      · exact hd' none y
      · exact congrFun₂ (congrArg label hgs) x y
      · exact (label_eq_none_iff.2 fun h' ↦ (hd y).2 ((hs x).tail h')).symm
      · exact (label_eq_none_iff.2 fun h' ↦ (((hS.diff hB hha).mem_iff h'
          fun e ↦ hS.notMem (e ▸ (hd x).1)).1 (hd x)).2 (hs y)).symm
      · exact hd' (some x) y
    · funext x
      rcases x with x | x
      exacts [congrFun hws x, congrFun hwd x]

private theorem fitsDeps_nil (hB : g.unlabelled.IsBranching) : FitsDeps g u [] h ∅ :=
  ⟨Fin.elim0, fun x ↦ x.elim0, range_eq_empty_iff.2 ⟨fun x ↦ Fin.elim0 x⟩,
    toGraphDeps_eq hB (fun x ↦ x.elim0) fun _ y ↦ y.elim0, funext fun x ↦ x.elim0⟩

private theorem fitsDeps_empty (hds : FitsDeps g u ds h S) : ds = [] ↔ S = ∅ := by
  obtain ⟨f, -, rfl, -⟩ := hds
  rw [range_eq_empty_iff]
  rcases ds with _ | ⟨⟨_, d⟩, _⟩
  · exact iff_of_true rfl ⟨fun x ↦ Fin.elim0 x⟩
  · exact iff_of_false (by simp) fun h ↦ h.false (inlₗ d.root)

private theorem existsUnique_fits_of (hB : g.unlabelled.IsBranching)
    (hP : g.unlabelled.IsProjective)
    (hl : ∃! ds, FitsDeps g u ds a (g.unlabelled.reachSet a ∩ Iio a))
    (hr : ∃! ds, FitsDeps g u ds a (g.unlabelled.reachSet a ∩ Ioi a)) :
    ∃! s, Fits g u s (g.unlabelled.reachSet a) := by
  obtain ⟨l, hl, hl'⟩ := hl
  obtain ⟨r, hr, hr'⟩ := hr
  refine ⟨node (u a) l r, (fits_node hB hP).2 ⟨rfl, hl, hr⟩, ?_⟩
  rintro ⟨w, l', r'⟩ h
  obtain ⟨rfl, h₁, h₂⟩ := (fits_node hB hP).1 h
  rw [hl' _ h₁, hr' _ h₂]

private theorem existsUnique_fitsDeps [Finite V] (hB : g.unlabelled.IsBranching)
    (hP : g.unlabelled.IsProjective) (hS : IsBlock g.unlabelled h S) :
    ∃! ds, FitsDeps g u ds h S := by
  induction S using WellFoundedLT.induction generalizing h with
  | _ S ih
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨[], fitsDeps_nil hB, fun ds hds ↦ (fitsDeps_empty hds).2 rfl⟩
  · obtain ⟨a, ⟨ha, hha⟩, hmin⟩ := Set.exists_min_image {c ∈ S | g.unlabelled.Adj h c} id
      (Set.toFinite _) ((hS.exists_child hx).imp fun c hc ↦ ⟨hc.1, hc.2.1⟩)
    have hsub := hS.reachSet_subset ha
    have hstep {rel : L} {s : Stemma L W} {ds} :=
      fits_cons (u := u) (rel := rel) (s := s) (ds := ds) hB hP hS ha hha fun c hc h' ↦ hmin c
        ⟨hc, h'⟩
    obtain ⟨s, hs, hs'⟩ := existsUnique_fits_of (u := u) hB hP
      (ih _ ⟨inter_subset_left.trans hsub, fun h ↦ lt_irrefl a (h ha).2⟩ (isBlock_left hB hP a))
      (ih _ ⟨inter_subset_left.trans hsub, fun h ↦ lt_irrefl a (h ha).2⟩ (isBlock_right hB hP a))
    obtain ⟨ds, hds, hds'⟩ := ih _
      ⟨sdiff_subset, fun h ↦ (h ha).2 (Digraph.mem_reachSet.2 .refl)⟩ (hS.diff hB hha)
    obtain ⟨rel, hrel⟩ := adj_iff_exists_label.1 hha
    refine ⟨(rel, s) :: ds, hstep.2 ⟨hrel, hs, hds⟩, ?_⟩
    rintro (_ | ⟨⟨rel', s'⟩, ds'⟩) h'
    · exact absurd hx ((fitsDeps_empty h').1 rfl ▸ notMem_empty x)
    · obtain ⟨h₁, h₂, h₃⟩ := hstep.1 h'
      rw [hs' _ h₂, hds' _ h₃, Option.some.inj (h₁.symm.trans hrel)]

/-- Every projective tree on a finite linear order, with its relations and its words, is the graph
of exactly one stemma. -/
theorem existsUnique_toGraph_eq [Finite V] {r : V} (hA : g.unlabelled.IsArborescence r)
    (hP : g.unlabelled.IsProjective) (u : V → W) :
    ∃! s : Stemma L W, ∃ e : s.Pos ≃o V, s.toGraph = g.comap e ∧ s.word = u ∘ e := by
  have key : ∀ s, Fits g u s (g.unlabelled.reachSet r) ↔
      ∃ e : s.Pos ≃o V, s.toGraph = g.comap e ∧ s.word = u ∘ e := fun s ↦
    ⟨fun ⟨f, hf, hr, h⟩ ↦ ⟨hf.orderIsoOfSurjective f fun x ↦ hr.superset (hA.reachable x), h⟩,
      fun ⟨e, h⟩ ↦ ⟨e, e.strictMono, e.surjective.range_eq.trans
        (eq_univ_of_forall hA.reachable).symm, h⟩⟩
  simpa only [key] using existsUnique_fits_of (u := u) hA.toIsBranching hP
    (existsUnique_fitsDeps hA.toIsBranching hP (isBlock_left hA.toIsBranching hP r))
    (existsUnique_fitsDeps hA.toIsBranching hP (isBlock_right hA.toIsBranching hP r))

end Existence

/-- Stemmas are the projective trees: a stemma corresponds to its dependency graph and its words, on
the positions numbered from left to right. -/
noncomputable def equivProjectiveTree : Stemma L W ≃
    {t : Σ n, DependencyGraph L (Fin n) × (Fin n → W) //
      (∃ r, t.2.1.unlabelled.IsArborescence r) ∧ t.2.1.unlabelled.IsProjective} :=
  .ofBijective
    (fun s ↦ ⟨⟨s.size, s.toGraph.comap s.orderIsoFin.symm, s.word ∘ s.orderIsoFin.symm⟩,
      ⟨_, s.isArborescence_toGraph.comap s.orderIsoFin.symm.toEquiv⟩,
      s.isProjective_toGraph.comap s.orderIsoFin.symm⟩) <| by
    refine ⟨fun s t h ↦ ?_, fun ⟨⟨n, g, w⟩, ⟨r, hA⟩, hP⟩ ↦ ?_⟩
    · let IsOf (s : Stemma L W) (t : Σ n, DependencyGraph L (Fin n) × (Fin n → W)) : Prop :=
        ∃ e : s.Pos ≃o Fin t.1, s.toGraph = t.2.1.comap e ∧ s.word = t.2.2 ∘ e
      have key (s : Stemma L W) :
          IsOf s ⟨s.size, s.toGraph.comap s.orderIsoFin.symm, s.word ∘ s.orderIsoFin.symm⟩ :=
        ⟨s.orderIsoFin, by ext; simp, by ext; simp⟩
      exact (existsUnique_toGraph_eq (g := t.toGraph.comap t.orderIsoFin.symm)
        (t.isArborescence_toGraph.comap t.orderIsoFin.symm.toEquiv)
        (t.isProjective_toGraph.comap t.orderIsoFin.symm) (t.word ∘ t.orderIsoFin.symm)).unique
        ((congrArg (IsOf s) (congrArg Subtype.val h)).mp (key s)) (key t)
    · obtain ⟨s, ⟨e, hg, hw⟩, -⟩ := existsUnique_toGraph_eq hA hP w
      obtain rfl : s.size = n := Fin.equiv_iff_eq.1 ⟨s.orderIsoFin.symm.toEquiv.trans e.toEquiv⟩
      obtain rfl : s.orderIsoFin = e := Subsingleton.elim _ _
      refine ⟨s, Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)))⟩ <;> ext <;> simp [*]

@[simp] theorem coe_equivProjectiveTree (s : Stemma L W) :
    (equivProjectiveTree s : Σ n, DependencyGraph L (Fin n) × (Fin n → W)) =
      ⟨s.size, s.toGraph.comap s.orderIsoFin.symm, s.word ∘ s.orderIsoFin.symm⟩ := rfl

/-! ### The stemmas of a tree

A stemma of a tree `g` is a stemma whose words are the vertices of `g`, each once, and whose arcs
are those of `g`. -/

section Tree

variable {V : Type*} [Fintype V] {g : DependencyGraph L V} {r : V} {n : ℕ}

/-- The stemmas of a tree are its projective arrangements. -/
noncomputable def equivProjectiveArrangement (hn : Fintype.card V = n)
    (hg : g.unlabelled.IsArborescence r) :
    {s : Stemma L V // Bijective s.word ∧ s.toGraph = g.comap s.word} ≃
      {σ : Arrangement V n // (g.unlabelled.comap σ.symm).IsProjective} :=
  have key (σ : Arrangement V n) (hσ : (g.unlabelled.comap σ.symm).IsProjective) :
      ∃! s : Stemma L V, ∃ e : s.Pos ≃o Fin n,
        s.toGraph = (g.comap σ.symm).comap e ∧ s.word = σ.symm ∘ e :=
    existsUnique_toGraph_eq (g := g.comap σ.symm) (hg.comap σ.symm) hσ σ.symm
  let e (s : {s : Stemma L V // Bijective s.word ∧ s.toGraph = g.comap s.word}) :
      s.1.Pos ≃o Fin n :=
    (Fintype.orderIsoFinOfCardEq _ ((Fintype.card_of_bijective s.2.1).trans hn)).symm
  let arr (s : {s : Stemma L V // Bijective s.word ∧ s.toGraph = g.comap s.word}) :
      Arrangement V n := ((e s).symm.toEquiv.trans (.ofBijective _ s.2.1)).symm
  have harr s : (g.unlabelled.comap (arr s).symm).IsProjective := by
    have := (isProjective_toGraph s.1).comap (e s).symm
    rw [s.2.2] at this
    exact this
  let inv (σ : {σ : Arrangement V n // (g.unlabelled.comap σ.symm).IsProjective}) :
      {s : Stemma L V // Bijective s.word ∧ s.toGraph = g.comap s.word} :=
    ⟨(key σ.1 σ.2).choose, by
      obtain ⟨e, he, hw⟩ := (key σ.1 σ.2).choose_spec.1
      rw [hw]
      exact ⟨σ.1.symm.bijective.comp e.bijective, he⟩⟩
  { toFun s := ⟨arr s, harr s⟩
    invFun := inv
    left_inv s := Subtype.ext <| (key _ (harr s)).unique (key _ (harr s)).choose_spec.1
      ⟨e s, s.2.2.trans (congrArg g.comap (by ext; simp [arr])), by ext; simp [arr]⟩
    right_inv σ := Subtype.ext <| Equiv.symm_bijective.injective <| Equiv.ext fun i ↦ by
      obtain ⟨e', -, hw⟩ := (key σ.1 σ.2).choose_spec.1
      have he : e (inv σ) = e' := Subsingleton.elim _ _
      change (inv σ).1.word ((e (inv σ)).symm i) = _
      rw [he]
      exact (congrFun hw _).trans (congrArg σ.1.symm (e'.apply_symm_apply i)) }

variable [DecidableEq V]

/-- The stemmas of a tree are the orders of its treelets: a stemma is a tree with an order of each
head and its dependents. -/
noncomputable def equivTreeletOrder (hg : g.unlabelled.IsArborescence r) :
    {s : Stemma L V // Bijective s.word ∧ s.toGraph = g.comap s.word} ≃
      TreeletOrder g.unlabelled :=
  (equivProjectiveArrangement rfl hg).trans (projectiveEquivTreeletOrder rfl hg.toIsBranching)

/-- A tree has `∏ v, (deg v + 1)!` stemmas, where `deg v` is the number of dependents of `v`. -/
theorem card_toGraph_eq_comap (hg : g.unlabelled.IsArborescence r) :
    Nat.card {s : Stemma L V // Bijective s.word ∧ s.toGraph = g.comap s.word} =
      ∏ v, ((g.unlabelled.outNeighborFinset v).card + 1).factorial :=
  (Nat.card_congr (equivProjectiveArrangement rfl hg)).trans
    (card_projective_of_isArborescence rfl hg)

end Tree

end Stemma

end DependencyGrammar
