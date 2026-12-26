/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.Hom.Lex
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
among theirs. Both steps of the recursion join two rooted graphs at their root: a head joins its
left dependents to its right ones, and a list of dependents joins its first member, hung from the
word they depend on, to the rest.

## References

* [tesniere-1959]
* [de-marneffe-nivre-2019]
-/

@[expose] public section

open Function Relation Set Sum WordOrder

namespace DependencyGrammar

/-! ### Joining rooted graphs -/

namespace DependencyGraph

variable {L V α β : Type*}

/-- The rooted graphs `g` and `h` joined at their root, the vertex `none` of each. -/
def wedge (g : DependencyGraph L (Option α)) (h : DependencyGraph L (Option β)) :
    DependencyGraph L (Option (α ⊕ β)) where
  label
    | none, some (inl b) => g.label none (some b)
    | some (inl a), some (inl b) => g.label (some a) (some b)
    | none, some (inr b) => h.label none (some b)
    | some (inr a), some (inr b) => h.label (some a) (some b)
    | _, _ => none

/-- The graph `g` hung from a new root `none`, an arc to `r` with relation `rel`. -/
def plant [DecidableEq α] (rel : L) (r : α) (g : DependencyGraph L α) :
    DependencyGraph L (Option α) where
  label
    | none, some b => if b = r then some rel else none
    | some a, some b => g.label a b
    | _, none => none

/-- The root of a wedge placed between its two halves. -/
def middle : α ⊕ₗ Fin 1 ⊕ₗ β ≃ Option (α ⊕ β) where
  toFun
    | inlₗ a => some (inl a)
    | inrₗ (inlₗ _) => none
    | inrₗ (inrₗ b) => some (inr b)
  invFun
    | none => inrₗ (inlₗ 0)
    | some (inl a) => inlₗ a
    | some (inr b) => inrₗ (inrₗ b)
  left_inv := by rintro (a | i | b) <;> first | rfl | rw [Subsingleton.elim i 0]; rfl
  right_inv := by rintro (_ | a | b) <;> rfl

theorem comap_equiv_eq_comap_iff {γ δ : Type*} {g : DependencyGraph L γ} {G : DependencyGraph L V}
    (e : δ ≃ γ) {f : δ → V} : g.comap e = G.comap f ↔ g = G.comap (f ∘ e.symm) := by
  constructor <;> intro h
  · rw [← comap_comap, ← h, comap_comap, e.self_comp_symm, comap_id]
  · rw [h, comap_comap, Function.comp_assoc, e.symm_comp_self, comp_id]

section Wedge

variable {g : DependencyGraph L (Option α)} {h : DependencyGraph L (Option β)}

theorem isArborescence_wedge (hg : g.unlabelled.IsArborescence none)
    (hh : h.unlabelled.IsArborescence none) : (g.wedge h).unlabelled.IsArborescence none := by
  have hl {v w} (H : (g.wedge h).unlabelled.Adj v (some (inl w))) :
      ∃ x, x.map inl = v ∧ g.unlabelled.Adj x (some w) :=
    match v, H with | none, H => ⟨none, rfl, H⟩ | some (inl a), H => ⟨some a, rfl, H⟩
  have hr {v w} (H : (g.wedge h).unlabelled.Adj v (some (inr w))) :
      ∃ x, x.map inr = v ∧ h.unlabelled.Adj x (some w) :=
    match v, H with | none, H => ⟨none, rfl, H⟩ | some (inr a), H => ⟨some a, rfl, H⟩
  have h0 v : ¬ (g.wedge h).unlabelled.Adj v none := by
    rcases v with _ | v | v <;> exact fun H ↦ nomatch H
  refine Digraph.isArborescence_iff_leftUnique_adj.2 ⟨fun u v w hu hv ↦ ?_, h0, ?_⟩
  · rcases w with _ | w | w
    · exact (h0 _ hu).elim
    · obtain ⟨⟨x, rfl, hx⟩, y, rfl, hy⟩ := And.intro (hl hu) (hl hv)
      rw [hg.leftUnique_adj hx hy]
    · obtain ⟨⟨x, rfl, hx⟩, y, rfl, hy⟩ := And.intro (hr hu) (hr hv)
      rw [hh.leftUnique_adj hx hy]
  · rintro (_ | v | v)
    · exact .refl
    · exact ReflTransGen.lift (p := (g.wedge h).unlabelled.Adj) (Option.map inl)
        (by rintro (_ | a) (_ | b) H <;> first | exact H | exact (hg.not_adj_root _ H).elim) _ _
        (hg.reachable (some v))
    · exact ReflTransGen.lift (p := (g.wedge h).unlabelled.Adj) (Option.map inr)
        (by rintro (_ | a) (_ | b) H <;> first | exact H | exact (hh.not_adj_root _ H).elim) _ _
        (hh.reachable (some v))

/-- A graph is a wedge when its two halves are and no arc runs between them. -/
theorem wedge_eq_comap_iff {G : DependencyGraph L V} {f : Option (α ⊕ β) → V}
    (hg : g.unlabelled.IsArborescence none) (hh : h.unlabelled.IsArborescence none)
    (hf : ∀ x, ¬ G.unlabelled.Adj (f x) (f none)) :
    g.wedge h = G.comap f ↔
      g = G.comap (fun x ↦ x.elim (f none) fun a ↦ f (some (inl a))) ∧
      h = G.comap (fun x ↦ x.elim (f none) fun b ↦ f (some (inr b))) ∧
      ∀ a b, ¬ G.unlabelled.Adj (f (some (inl a))) (f (some (inr b))) ∧
        ¬ G.unlabelled.Adj (f (some (inr b))) (f (some (inl a))) := by
  have hg0 x := label_eq_none_iff.2 (hg.not_adj_root x)
  have hh0 x := label_eq_none_iff.2 (hh.not_adj_root x)
  simp only [← label_eq_none_iff, Option.forall, Sum.forall] at hf hg0 hh0 ⊢
  simp only [DependencyGraph.ext_iff, funext_iff, Option.forall, Sum.forall, label_comap, wedge,
    Option.elim, hf, hg0, hh0, forall_and, eq_comm (a := none)]
  tauto

theorem isProjective_wedge [LinearOrder α] [LinearOrder β]
    (hg : (g.comap some).unlabelled.IsProjective) (hh : (h.comap some).unlabelled.IsProjective) :
    ((g.wedge h).comap (some ∘ ofLex : α ⊕ₗ β → _)).unlabelled.IsProjective := by
  set G := ((g.wedge h).comap (some ∘ ofLex : α ⊕ₗ β → _)).unlabelled
  refine (Digraph.isProjective_iff_forall_adj _).2 fun v w hvw z hz ↦ ?_
  rcases v with v | v <;> rcases w with w | w <;> try cases hvw
  · exact Digraph.IsProjective.reachable_of_comap G (fun a ↦ inlₗ a) hg Lex.inl_strictMono
      Lex.ordConnected_range_inl hvw hz
  · exact Digraph.IsProjective.reachable_of_comap G (fun b ↦ inrₗ b) hh Lex.inr_strictMono
      Lex.ordConnected_range_inr hvw hz

theorem isProjective_wedge_middle [LinearOrder α] [LinearOrder β]
    (hg : g.unlabelled.IsArborescence none) (hh : h.unlabelled.IsArborescence none)
    (hg' : (g.comap some).unlabelled.IsProjective) (hh' : (h.comap some).unlabelled.IsProjective) :
    ((g.wedge h).comap middle).unlabelled.IsProjective := by
  set G := ((g.wedge h).comap middle).unlabelled
  refine (Digraph.isProjective_iff_forall_adj _).2 fun v w hvw z hz ↦ ?_
  rcases v with v | v | v
  · rcases w with w | w | w <;> try cases hvw
    exact Digraph.IsProjective.reachable_of_comap G (fun a ↦ inlₗ a) hg' Lex.inl_strictMono
      Lex.ordConnected_range_inl hvw hz
  · rw [Subsingleton.elim v 0]
    exact ((isArborescence_wedge hg hh).comap middle).reachable z
  · rcases w with w | w | w <;> try cases hvw
    refine Digraph.IsProjective.reachable_of_comap G (fun b ↦ inrₗ (inrₗ b)) hh'
      (Lex.inr_strictMono.comp Lex.inr_strictMono) ⟨?_⟩ hvw hz
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ (z | z | z) hz
    exacts [(Lex.not_inr_le_inl hz.1).elim,
      (Lex.not_inr_le_inl (Lex.inr_le_inr_iff.1 hz.1)).elim, ⟨z, rfl⟩]

end Wedge

section Plant

variable [DecidableEq α] {rel : L} {r : α} {g : DependencyGraph L α}

theorem plant_adj_none {b : α} : (plant rel r g).unlabelled.Adj none (some b) ↔ b = r := by
  change (if b = r then some rel else none).isSome ↔ _
  split_ifs <;> simp [*]

theorem isArborescence_plant (hg : g.unlabelled.IsArborescence r) :
    (plant rel r g).unlabelled.IsArborescence none := by
  refine Digraph.isArborescence_iff_leftUnique_adj.2 ⟨fun u v w hu hv ↦ ?_, fun v H ↦ ?_, ?_⟩
  · cases w with
    | none => cases u <;> cases hu
    | some w =>
      cases u <;> cases v
      · rfl
      · exact (hg.not_adj_root _ (plant_adj_none.1 hu ▸ hv)).elim
      · exact (hg.not_adj_root _ (plant_adj_none.1 hv ▸ hu)).elim
      · exact congrArg some (hg.leftUnique_adj hu hv)
  · cases v <;> cases H
  · rintro (_ | v)
    · exact .refl
    · exact .head (plant_adj_none.2 rfl)
        (ReflTransGen.lift (p := (plant rel r g).unlabelled.Adj) some (fun _ _ H ↦ H) _ _
          (hg.reachable v))

theorem plant_eq_comap_iff {G : DependencyGraph L V} {h : V} {f : α → V}
    (hh : ¬ G.unlabelled.Adj h h) (hf : ∀ a, ¬ G.unlabelled.Adj (f a) h) :
    plant rel r g = G.comap (fun x ↦ x.elim h f) ↔
      G.label h (f r) = some rel ∧ (∀ a, G.unlabelled.Adj h (f a) → a = r) ∧ g = G.comap f := by
  simp only [← label_eq_none_iff] at hh hf
  simp only [DependencyGraph.ext_iff, funext_iff, Option.forall, label_comap, plant, Option.elim,
    hh, hf, unlabelled_adj, Option.isSome_iff_ne_none]
  constructor
  · rintro ⟨⟨-, H⟩, H'⟩
    exact ⟨by simpa using (H r).symm, fun a ↦ by grind [H a], fun x ↦ (H' x).2⟩
  · rintro ⟨hr, hu, H⟩
    exact ⟨⟨trivial, fun a ↦ by grind [hu a]⟩, fun x ↦ ⟨trivial, H x⟩⟩

end Plant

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
@[reducible] def Pos : Stemma L W → Type
  | node _ l r => PosDeps l ⊕ₗ Fin 1 ⊕ₗ PosDeps r

/-- The positions of a list of dependents, those of each in turn. -/
@[reducible] def PosDeps : List (L × Stemma L W) → Type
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
  | node _ l r => ((toGraphDeps l).wedge (toGraphDeps r)).comap middle

/-- The dependency graph of a list of dependents, `none` being the word they depend on. -/
def toGraphDeps : (ds : List (L × Stemma L W)) → DependencyGraph L (Option (PosDeps ds))
  | [] => ⟨fun _ _ ↦ none⟩
  | (rel, d) :: ds =>
    ((d.toGraph.plant rel d.root).wedge (toGraphDeps ds)).comap (Equiv.optionCongr ofLex)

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
  | node _ l r =>
      (OrderIso.sumLexCongr (orderIsoFinDeps l) ((OrderIso.sumLexCongr
      (.refl _) (orderIsoFinDeps r)).trans (Fin.sumLexOrderIso _ _))).trans (Fin.sumLexOrderIso _ _)

/-- The numbering of the positions of a list of dependents from left to right. -/
def orderIsoFinDeps : (ds : List (L × Stemma L W)) → PosDeps ds ≃o Fin (sizeDeps ds)
  | [] => .refl (Fin 0)
  | (_, d) :: ds =>
      (OrderIso.sumLexCongr (orderIsoFin d) (orderIsoFinDeps ds)).trans (Fin.sumLexOrderIso _ _)

end

instance : (s : Stemma L W) → NeZero s.size
  | node _ _ _ => ⟨by simp only [size]; omega⟩

instance (s : Stemma L W) : Fintype s.Pos := .ofEquiv _ s.orderIsoFin.symm.toEquiv

/-! ### The graph of a stemma is a projective tree -/

mutual

/-- The graph of a stemma is a tree rooted at the position of the stemma's head. -/
theorem isArborescence_toGraph : ∀ s : Stemma L W, s.toGraph.unlabelled.IsArborescence s.root
  | node _ l r => (isArborescence_wedge (isArborescence_toGraphDeps l)
      (isArborescence_toGraphDeps r)).comap middle

theorem isArborescence_toGraphDeps :
    ∀ ds : List (L × Stemma L W), (toGraphDeps ds).unlabelled.IsArborescence none
  | [] => Digraph.isArborescence_iff_leftUnique_adj.2 ⟨fun _ _ _ h ↦ (nomatch h),
      fun _ h ↦ (nomatch h), fun | none => ReflTransGen.refl | some v => Fin.elim0 v⟩
  | (_, d) :: ds => (isArborescence_wedge (isArborescence_plant (isArborescence_toGraph d))
      (isArborescence_toGraphDeps ds)).comap (Equiv.optionCongr ofLex)

end

mutual

/-- The graph of a stemma is projective. -/
theorem isProjective_toGraph : ∀ s : Stemma L W, s.toGraph.unlabelled.IsProjective
  | node _ l r => isProjective_wedge_middle (isArborescence_toGraphDeps l)
      (isArborescence_toGraphDeps r) (isProjective_toGraphDeps l) (isProjective_toGraphDeps r)

theorem isProjective_toGraphDeps :
    ∀ ds : List (L × Stemma L W), ((toGraphDeps ds).comap some).unlabelled.IsProjective
  | [] => fun v ↦ v.elim0
  | (_, d) :: ds => isProjective_wedge (isProjective_toGraph d) (isProjective_toGraphDeps ds)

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

private theorem toGraph_node_eq_comap_iff {f : (node w l r).Pos → V}
    (hf : ∀ p, ¬ g.unlabelled.Adj (f p) (f (inrₗ (inlₗ 0)))) :
    (node w l r).toGraph = g.comap f ↔
      toGraphDeps l = g.comap (fun x ↦ x.elim (f (inrₗ (inlₗ 0))) fun p ↦ f (inlₗ p)) ∧
      toGraphDeps r = g.comap (fun x ↦ x.elim (f (inrₗ (inlₗ 0))) fun p ↦ f (inrₗ (inrₗ p))) ∧
      ∀ p q, ¬ g.unlabelled.Adj (f (inlₗ p)) (f (inrₗ (inrₗ q))) ∧
        ¬ g.unlabelled.Adj (f (inrₗ (inrₗ q))) (f (inlₗ p)) := by
  refine (comap_equiv_eq_comap_iff middle).trans ((wedge_eq_comap_iff
    (isArborescence_toGraphDeps l) (isArborescence_toGraphDeps r)
    fun x ↦ hf (middle.symm x)).trans .rfl)

private theorem toGraphDeps_cons_eq_comap_iff {f : PosDeps ((rel, s) :: ds) → V}
    (hh : ¬ g.unlabelled.Adj h h) (hf : ∀ p, ¬ g.unlabelled.Adj (f p) h) :
    toGraphDeps ((rel, s) :: ds) = g.comap (fun x ↦ x.elim h f) ↔
      (g.label h (f (inlₗ s.root)) = some rel ∧
        (∀ p, g.unlabelled.Adj h (f (inlₗ p)) → p = s.root) ∧
        s.toGraph = g.comap fun p ↦ f (inlₗ p)) ∧
      toGraphDeps ds = g.comap (fun x ↦ x.elim h fun p ↦ f (inrₗ p)) ∧
      ∀ p q, ¬ g.unlabelled.Adj (f (inlₗ p)) (f (inrₗ q)) ∧
        ¬ g.unlabelled.Adj (f (inrₗ q)) (f (inlₗ p)) := by
  rw [← plant_eq_comap_iff hh fun p ↦ hf (inlₗ p)]
  refine (comap_equiv_eq_comap_iff (Equiv.optionCongr ofLex)).trans ((wedge_eq_comap_iff
    (isArborescence_plant (isArborescence_toGraph s)) (isArborescence_toGraphDeps ds)
    ?_).trans .rfl)
  rintro (_ | p)
  exacts [hh, hf _]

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
    obtain rfl : f (inrₗ (inlₗ 0)) = a := by
      obtain ⟨p, hp⟩ := hr.superset (.refl : g.unlabelled.Reachable a a)
      exact hB.reachable_antisymm (hp ▸ reachable_map hg p) (hmem _)
    obtain ⟨hgl, hgr, -⟩ :=
      (toGraph_node_eq_comap_iff fun p h ↦ hB.not_reachable_of_adj h (hmem p)).1 hg
    obtain ⟨hfl, hf', hlt⟩ := Lex.strictMono_iff.1 hf
    obtain ⟨-, hfr, hgt⟩ := Lex.strictMono_iff.1 hf'
    have hlt p := hlt p (inlₗ 0)
    have hgt p := hgt 0 p
    refine ⟨(congrFun hw _).symm, ⟨_, hfl, ?_, hgl, funext fun p ↦ congrFun hw (inlₗ p)⟩,
      ⟨_, hfr, ?_, hgr, funext fun p ↦ congrFun hw (inrₗ (inrₗ p))⟩⟩ <;>
    · rw [← hr, Lex.range_eq, Lex.range_eq, range_unique (ι := Fin 1), Fin.default_eq_zero]
      ext x
      grind
  · rintro ⟨rfl, ⟨fl, hfl, hrl, hgl, hwl⟩, ⟨fr, hfr, hrr, hgr, hwr⟩⟩
    have hl p := hrl.subset (mem_range_self p)
    have hr p := hrr.subset (mem_range_self p)
    let f : (node (u a) l r).Pos → V := fun
      | inlₗ p => fl p
      | inrₗ (inlₗ _) => a
      | inrₗ (inrₗ p) => fr p
    have hran : range f = g.unlabelled.reachSet a := by
      rw [Lex.range_eq, Lex.range_eq, range_unique (ι := Fin 1)]
      change range fl ∪ ({a} ∪ range fr) = _
      rw [hrl, hrr]
      ext x
      have : g.unlabelled.Reachable a a := .refl
      grind [Digraph.mem_reachSet]
    have hmem p : g.unlabelled.Reachable a (f p) := hran.subset (mem_range_self p)
    refine ⟨f, Lex.strictMono_iff.2 ⟨hfl, Lex.strictMono_iff.2 ⟨Subsingleton.strictMono _, hfr,
      fun _ p ↦ (hr p).2⟩, ?_⟩, hran, (toGraph_node_eq_comap_iff fun p h ↦
        hB.not_reachable_of_adj h (hmem p)).2 ⟨hgl, hgr, fun p q ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩, ?_⟩
    · rintro p (q | q)
      exacts [(hl p).2, (hl p).2.trans (hr q).2]
    · exact notMem_uIcc_of_adj hB hP (hl p).1 (hl p).2.ne h
        (mem_uIcc_of_le (hl p).2.le (hr q).2.le)
    · exact notMem_uIcc_of_adj hB hP (hr q).1 (hr q).2.ne' h
        (mem_uIcc_of_ge (hl p).2.le (hr q).2.le)
    · funext x
      rcases x with x | x | x
      exacts [congrFun hwl x, rfl, congrFun hwr x]

private theorem fits_cons (hB : g.unlabelled.IsBranching) (hP : g.unlabelled.IsProjective)
    (hS : IsBlock g.unlabelled h S) (ha : a ∈ S) (hha : g.unlabelled.Adj h a)
    (hmin : ∀ c ∈ S, g.unlabelled.Adj h c → a ≤ c) :
    FitsDeps g u ((rel, s) :: ds) h S ↔ g.label h a = some rel ∧
      Fits g u s (g.unlabelled.reachSet a) ∧ FitsDeps g u ds h (S \ g.unlabelled.reachSet a) := by
  have hiff {f : PosDeps ((rel, s) :: ds) → V} (hf : ∀ p, f p ∈ S) :=
    toGraphDeps_cons_eq_comap_iff (g := g) hB.not_adj_self
      fun p h' ↦ hB.not_reachable_of_adj h' (hS.reachable (hf p))
  constructor
  · rintro ⟨f, hf, rfl, hg, hw⟩
    obtain ⟨⟨hrel, hu, hgs⟩, hgd, hno⟩ := (hiff mem_range_self).1 hg
    obtain ⟨hfs, hfd, hlt⟩ := Lex.strictMono_iff.1 hf
    obtain rfl : f (inlₗ s.root) = a := by
      obtain ⟨q | q, rfl⟩ := ha
      · exact congrArg (fun q ↦ f (inlₗ q)) (hu q hha).symm
      · exact ((hlt s.root q).not_ge (hmin _ (mem_range_self _) (by simp [hrel]))).elim
    have hyield : range (fun p ↦ f (inlₗ p)) = g.unlabelled.reachSet (f (inlₗ s.root)) := by
      refine subset_antisymm (range_subset_iff.2 (reachable_map hgs)) fun x hx ↦ ?_
      induction hx with
      | refl => exact mem_range_self _
      | tail _ hbc ih =>
        obtain ⟨p, rfl⟩ := ih
        obtain ⟨q | q, rfl⟩ :=
          (hS.mem_iff hbc fun e ↦ hS.notMem (e ▸ mem_range_self _)).1 (mem_range_self _)
        exacts [⟨q, rfl⟩, ((hno p q).1 hbc).elim]
    refine ⟨hrel, ⟨_, hfs, hyield, hgs, funext fun p ↦ congrFun hw (inlₗ p)⟩,
      ⟨_, hfd, ?_, hgd, funext fun p ↦ congrFun hw (inrₗ p)⟩⟩
    rw [← hyield, Lex.range_eq]
    have hne p q := (hlt p q).ne
    ext x
    grind
  · rintro ⟨hrel, ⟨fs, hfs, hrs, hgs, hws⟩, ⟨fd, hfd, hrd, hgd, hwd⟩⟩
    have hs p : g.unlabelled.Reachable a (fs p) := hrs.subset (mem_range_self p)
    have hd p := hrd.subset (mem_range_self p)
    obtain rfl : fs s.root = a := by
      obtain ⟨p, hp⟩ := hrs.superset (.refl : g.unlabelled.Reachable a a)
      exact hB.reachable_antisymm (hp ▸ reachable_map hgs p) (hs _)
    let f : PosDeps ((rel, s) :: ds) → V := fun | inlₗ p => fs p | inrₗ p => fd p
    have hran : range f = S := by
      rw [Lex.range_eq]
      change range fs ∪ range fd = S
      rw [hrs, hrd, union_sdiff_cancel (hS.reachSet_subset ha)]
    refine ⟨f, Lex.strictMono_iff.2 ⟨hfs, hfd, fun p q ↦ hS.lt hB hP hha hmin (hs p) (hd q).1
      (hd q).2⟩, hran, (hiff fun p ↦ hran.subset (mem_range_self p)).2 ⟨⟨hrel, fun p hp ↦ ?_, hgs⟩,
        hgd, fun p q ↦ ⟨fun h' ↦ (hd q).2 ((hs p).tail h'), fun h' ↦ ?_⟩⟩, ?_⟩
    · by_contra e
      exact hB.not_reachable_of_adj hha (hB.reachable_of_reachable_of_adj (hs p)
        (fun h' ↦ e (hfs.injective h').symm) hp)
    · exact (((hS.diff hB hha).mem_iff h' fun e ↦ hS.notMem (e ▸ (hd q).1)).1 (hd q)).2 (hs p)
    · funext x
      rcases x with x | x
      exacts [congrFun hws x, congrFun hwd x]

private theorem fitsDeps_nil (hB : g.unlabelled.IsBranching) : FitsDeps g u [] h ∅ := by
  refine ⟨Fin.elim0, fun x ↦ x.elim0, range_eq_empty_iff.2 ⟨fun x ↦ Fin.elim0 x⟩, ?_,
    funext fun x ↦ x.elim0⟩
  ext1; funext x y
  rcases x with _ | x <;> rcases y with _ | y
  exacts [(label_eq_none_iff.2 hB.not_adj_self).symm, y.elim0, x.elim0, x.elim0]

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
  have hdraws s : ∃ e' : s.1.Pos ≃o Fin n,
      s.1.toGraph = (g.comap (arr s).symm).comap e' ∧ s.1.word = (arr s).symm ∘ e' :=
    ⟨e s, s.2.2.trans (congrArg g.comap (by ext; simp [arr])), by ext; simp [arr]⟩
  .ofBijective (fun s ↦ ⟨arr s, harr s⟩) <| by
    refine ⟨fun s t h ↦ Subtype.ext ?_, fun σ ↦ ?_⟩
    · have h : arr s = arr t := congrArg Subtype.val h
      exact (key _ (harr t)).unique (h ▸ hdraws s) (hdraws t)
    · obtain ⟨s, ⟨e', hg, hw⟩, -⟩ := key σ.1 σ.2
      let t : {s : Stemma L V // Bijective s.word ∧ s.toGraph = g.comap s.word} :=
        ⟨s, hw ▸ σ.1.symm.bijective.comp e'.bijective, hw ▸ hg⟩
      refine ⟨t, Subtype.ext <| Equiv.symm_bijective.injective <| Equiv.ext fun i ↦ ?_⟩
      have he : e t = e' := Subsingleton.elim _ _
      change s.word ((e t).symm i) = _
      rw [he, hw, Function.comp_apply, e'.apply_symm_apply]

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
