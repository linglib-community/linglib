/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Nat

/-!
# Rose trees

A rose tree over `α` is a root carrying a value in `α` with an ordered list of child subtrees, the
n-ary counterpart of mathlib's `BinaryTree`. A leaf is `node a []`. We define the fold of a rose
tree, and from it relabelling, the number of nodes, the frontier and the height.

## Main definitions

* `RoseTree`: rose trees, with `RoseTree.value` and `RoseTree.children` at the root.
* `RoseTree.rec'`: induction with a hypothesis for every child.
* `RoseTree.fold`: the catamorphism.
* `RoseTree.map`: relabelling.
* `RoseTree.numNodes`, `RoseTree.numLeaves`, `RoseTree.height`: the counts.
* `RoseTree.leafList`: the frontier, the values of the leaves from left to right.

## Implementation notes

The children are a `List`, not a function on `Fin n` as they would be in a `WType`, so that trees
are written as literals and compute. The type is therefore nested, its recursor takes one motive for
trees and one for lists of trees, and `DecidableEq` cannot be derived. Functions that recurse on the
children are defined mutually with their version for lists, which a lemma then restates by `List.map`.
-/

@[expose] public section


/-- A rose tree has a root `value : α` and an ordered list of child subtrees. A leaf is
`node a []`. -/
inductive RoseTree (α : Type*) where
  | node (value : α) (children : List (RoseTree α))
  deriving Repr

compile_inductive% RoseTree

namespace RoseTree

variable {α : Type*} {β : Type*} {γ : Type*}

/-! ### Projections -/

/-- The value at the root. -/
def value : RoseTree α → α
  | .node a _ => a

/-- The ordered list of child subtrees at the root. -/
def children : RoseTree α → List (RoseTree α)
  | .node _ cs => cs

@[simp] theorem value_node (a : α) (cs : List (RoseTree α)) : (node a cs).value = a := rfl

@[simp] theorem children_node (a : α) (cs : List (RoseTree α)) :
    (node a cs).children = cs := rfl

/-- A leaf is a root with no children. -/
abbrev leaf (a : α) : RoseTree α := .node a []

instance [Inhabited α] : Inhabited (RoseTree α) := ⟨leaf default⟩

/-! ### Decidable equality -/

section DecidableEq
variable [DecidableEq α]

mutual

/-- Equality of trees is decided at the roots and then on the lists of children. -/
protected def decEq : (t s : RoseTree α) → Decidable (t = s)
  | node a cs, node b ds =>
    haveI := RoseTree.decEqList cs ds
    decidable_of_iff (a = b ∧ cs = ds) (by simp)

/-- Equality of lists of trees is decided entry by entry. -/
protected def decEqList : (cs ds : List (RoseTree α)) → Decidable (cs = ds)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by simp)
  | _ :: _, [] => isFalse (by simp)
  | c :: cs, d :: ds =>
    haveI := RoseTree.decEq c d
    haveI := RoseTree.decEqList cs ds
    decidable_of_iff (c = d ∧ cs = ds) (by simp)

end

instance instDecidableEq : DecidableEq (RoseTree α) := RoseTree.decEq

end DecidableEq

/-! ### The recursion principle -/

/-- Induction on a rose tree proves `motive t` for all `t` from `motive (node a cs)` given
`motive c` for every child `c ∈ cs`. -/
@[elab_as_elim, induction_eliminator]
def rec' {motive : RoseTree α → Sort*}
    (node : ∀ (a : α) (cs : List (RoseTree α)),
      (∀ c ∈ cs, motive c) → motive (RoseTree.node a cs)) :
    ∀ t, motive t
  | .node a cs => node a cs fun c _ ↦ rec' node c

/-! ### Catamorphism

The operations below are folds, and their equations at a node come from `fold_node`. -/

mutual
/-- The catamorphism replaces each `node a cs` by `f a (folded children)`. -/
def fold (f : α → List β → β) : RoseTree α → β
  | .node a cs => f a (foldList f cs)
/-- `foldList` folds across a list of children. -/
def foldList (f : α → List β → β) : List (RoseTree α) → List β
  | [] => []
  | c :: cs => fold f c :: foldList f cs
end

theorem foldList_eq (f : α → List β → β) (cs : List (RoseTree α)) :
    foldList f cs = cs.map (fold f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [show foldList f (c :: cs) = fold f c :: foldList f cs from rfl,
      ih, List.map_cons]

@[simp] theorem fold_node (f : α → List β → β) (a : α) (cs : List (RoseTree α)) :
    fold f (node a cs) = f a (cs.map (fold f)) := by
  rw [show fold f (node a cs) = f a (foldList f cs) from rfl, foldList_eq]

theorem fold_hom (h : β → γ) {f : α → List β → β} {g : α → List γ → γ}
    (hfg : ∀ a ps, h (f a ps) = g a (ps.map h)) (t : RoseTree α) :
    h (fold f t) = fold g t := by
  induction t with
  | node a cs ih =>
    rw [fold_node, fold_node, hfg, List.map_map]
    exact congrArg (g a) (List.map_congr_left fun c hc ↦ ih c hc)

/-- Folding with the constructor rebuilds the tree. -/
@[simp] theorem fold_node_eq_self (t : RoseTree α) : fold node t = t := by
  induction t with
  | node a cs ih => rw [fold_node, List.map_congr_left ih, List.map_id']

/-! ### Functoriality -/

/-- Relabel every node by `f`, preserving shape. -/
def map (f : α → β) : RoseTree α → RoseTree β :=
  fold fun a cs ↦ RoseTree.node (f a) cs

@[simp] theorem map_node (f : α → β) (a : α) (cs : List (RoseTree α)) :
    map f (node a cs) = node (f a) (cs.map (map f)) := by
  simp only [map, fold_node]

@[simp] theorem map_id (t : RoseTree α) : map id t = t := fold_node_eq_self t

theorem map_map (g : β → γ) (f : α → β) (t : RoseTree α) : map g (map f t) = map (g ∘ f) t :=
  fold_hom (map g) (fun a ps ↦ map_node g (f a) ps) t

@[simp] theorem value_map (f : α → β) (t : RoseTree α) : (map f t).value = f t.value := by
  cases t; simp

@[simp] theorem children_map (f : α → β) (t : RoseTree α) :
    (map f t).children = t.children.map (map f) := by
  cases t; simp

theorem map_injective {f : α → β} (hf : Function.Injective f) : Function.Injective (map f) := by
  cases isEmpty_or_nonempty α with
  | inl h => exact fun t _ _ ↦ (h.false t.value).elim
  | inr _ =>
    obtain ⟨g, hg⟩ := hf.hasLeftInverse
    exact Function.LeftInverse.injective (g := map g) fun t ↦ by
      rw [map_map, hg.comp_eq_id, map_id]

/-! ### The number of nodes -/

/-- The number of nodes. A leaf counts as `1`. -/
def numNodes : RoseTree α → ℕ :=
  fold fun _ ns ↦ ns.sum + 1

@[simp] theorem numNodes_node (a : α) (cs : List (RoseTree α)) :
    numNodes (node a cs) = (cs.map numNodes).sum + 1 := by
  simp only [numNodes, fold_node]

theorem numNodes_pos (t : RoseTree α) : 0 < numNodes t := by
  cases t with
  | node a cs => rw [numNodes_node]; omega

@[simp] theorem numNodes_map (f : α → β) (t : RoseTree α) : (map f t).numNodes = t.numNodes :=
  fold_hom numNodes (fun a ps ↦ numNodes_node (f a) ps) t

/-! ### The frontier -/

/-- The ordered frontier lists the leaf values from left to right. -/
def leafList : RoseTree α → List α :=
  fold fun a ls ↦ match ls with
    | [] => [a]
    | ls => ls.flatten

@[simp] theorem leafList_leaf (a : α) : leafList (node a []) = [a] := by
  simp only [leafList, fold_node, List.map_nil]

theorem leafList_node_of_ne_nil (a : α) {cs : List (RoseTree α)} (h : cs ≠ []) :
    leafList (node a cs) = (cs.map leafList).flatten := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil h
  simp only [leafList, fold_node, List.map_cons]

@[simp] theorem leafList_node_cons (a : α) (c : RoseTree α) (cs : List (RoseTree α)) :
    leafList (node a (c :: cs)) = ((c :: cs).map leafList).flatten :=
  leafList_node_of_ne_nil a (List.cons_ne_nil c cs)

/-- A partial map of the frontier of a branching node is read off the children. -/
theorem filterMap_leafList_node_of_ne_nil (f : α → Option β) (a : α) {cs : List (RoseTree α)}
    (h : cs ≠ []) :
    (leafList (node a cs)).filterMap f = (cs.map fun c ↦ c.leafList.filterMap f).flatten := by
  rw [leafList_node_of_ne_nil a h, List.filterMap_flatten, List.map_map]
  rfl

/-- A partial map undefined at the label of the root does not tell a leaf from a branching
node. -/
theorem filterMap_leafList_node_of_eq_none {f : α → Option β} {a : α} (ha : f a = none)
    (cs : List (RoseTree α)) :
    (leafList (node a cs)).filterMap f = (cs.map fun c ↦ c.leafList.filterMap f).flatten := by
  rcases eq_or_ne cs [] with rfl | h
  · simp [ha]
  · exact filterMap_leafList_node_of_ne_nil f a h

theorem leafList_ne_nil (t : RoseTree α) : t.leafList ≠ [] := by
  induction t with
  | node a cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [leafList_node_cons]
      exact List.flatten_ne_nil_iff.2 ⟨c.leafList, List.mem_map_of_mem (List.mem_cons_self ..),
        ih c (List.mem_cons_self ..)⟩

/-- The number of leaves is the length of the frontier. A single leaf counts as `1`. -/
def numLeaves (t : RoseTree α) : ℕ := t.leafList.length

theorem length_leafList (t : RoseTree α) : t.leafList.length = t.numLeaves := rfl

theorem numLeaves_pos (t : RoseTree α) : 0 < numLeaves t :=
  List.length_pos_iff.2 t.leafList_ne_nil

theorem numLeaves_node_of_ne_nil (a : α) {cs : List (RoseTree α)} (h : cs ≠ []) :
    numLeaves (node a cs) = (cs.map numLeaves).sum := by
  rw [numLeaves, leafList_node_of_ne_nil a h, List.length_flatten, List.map_map]
  rfl

@[simp] theorem numLeaves_node (a : α) (cs : List (RoseTree α)) :
    numLeaves (node a cs) = max 1 (cs.map numLeaves).sum := by
  rcases cs with _ | ⟨c, cs⟩
  · rfl
  · rw [numLeaves_node_of_ne_nil a (List.cons_ne_nil c cs), List.map_cons, List.sum_cons]
    have := numLeaves_pos c
    omega

@[simp] theorem leafList_map (f : α → β) (t : RoseTree α) :
    (map f t).leafList = t.leafList.map f := by
  induction t with
  | node a cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [map_node, List.map_cons, leafList_node_cons, List.map_flatten, List.map_map]
      exact congrArg List.flatten (congrArg₂ _ (ih c (List.mem_cons_self ..))
        (List.map_congr_left fun d hd ↦ ih d (List.mem_cons_of_mem _ hd)))

@[simp] theorem numLeaves_map (f : α → β) (t : RoseTree α) : (map f t).numLeaves = t.numLeaves := by
  rw [numLeaves, leafList_map, List.length_map, numLeaves]

/-! ### Height -/

/-- The height is the number of nodes on a longest path from the root to a leaf, so a leaf has
height `1`. This is the convention of `BinaryTree.height`, where `nil` has height `0`. -/
def height : RoseTree α → ℕ :=
  fold fun _ hs ↦ hs.foldr max 0 + 1

@[simp] theorem height_node (a : α) (cs : List (RoseTree α)) :
    height (node a cs) = (cs.map height).foldr max 0 + 1 := by
  simp only [height, fold_node]

theorem height_pos (t : RoseTree α) : 0 < t.height := by
  cases t with
  | node a cs => rw [height_node]; exact Nat.succ_pos _

theorem height_lt_of_mem {t c : RoseTree α} (h : c ∈ t.children) : c.height < t.height := by
  cases t with
  | node a cs =>
    rw [children_node] at h
    rw [height_node]
    exact Nat.lt_succ_of_le (List.le_max_of_le (l := cs.map height) (List.mem_map_of_mem h) le_rfl)

theorem exists_mem_children_height_add_one {t : RoseTree α} (h : 1 < t.height) :
    ∃ c ∈ t.children, c.height + 1 = t.height := by
  cases t with
  | node a cs =>
    rw [height_node] at h ⊢
    have hcs : cs ≠ [] := by rintro rfl; simp at h
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.maximum_mem
      (List.foldr_max_of_ne_nil (l := cs.map height) (by simpa using hcs)).symm)
    exact ⟨c, hc, by rw [hce]; rfl⟩

@[simp] theorem height_map (f : α → β) (t : RoseTree α) : (map f t).height = t.height :=
  fold_hom height (fun a ps ↦ height_node (f a) ps) t

end RoseTree
