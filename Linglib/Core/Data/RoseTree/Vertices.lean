/-
Copyright (c) 2026 The Linglib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linglib contributors
-/
module

public import Linglib.Core.Data.RoseTree.SubtreeAt
public import Mathlib.Data.List.Nodup

/-!
# The addresses of a rose tree

The nodes of a rose tree are listed in preorder, a node before its daughters and the daughters from
left to right. Each node is listed with its Gorn address and the subtree at it. The addresses in
the list increase lexicographically, so no address occurs twice.

The leaves are the listed nodes without daughters. In the order of the list each leaf precedes the
next, and forgetting their addresses leaves the frontier of the tree.

## Main definitions

* `RoseTree.positionedSubtrees`: the subtrees with their addresses, in preorder.
* `RoseTree.vertices`: the addresses in preorder.
* `RoseTree.addressOf?`: the address of the first subtree equal to a given tree.
* `RoseTree.positionedLeaves`: the leaves with their addresses, from left to right.

## Main results

* `RoseTree.mem_positionedSubtrees`: the listed pairs are the subtrees with their addresses.
* `RoseTree.pairwise_lt_vertices`: the addresses in preorder increase lexicographically.
* `RoseTree.pairwise_precedes_positionedLeaves`: each leaf precedes the leaves after it.
-/

@[expose] public section

namespace RoseTree

variable {α : Type*}

/-! ### Enumerating the addresses -/

/-- The address with its first index raised by one. It is the address that a node of a forest has
once a tree is added in front of the forest. -/
def _root_.GornAddress.succHead (p : GornAddress) : GornAddress :=
  ⟨p.toList.modifyHead (· + 1)⟩

@[simp] theorem _root_.GornAddress.succHead_of_mul (i : ℕ) (p : GornAddress) :
    (GornAddress.of i * p).succHead = .of (i + 1) * p := rfl

mutual
/-- `positionedSubtrees t` lists the subtrees of `t` with their addresses in preorder, the root
first. -/
def positionedSubtrees : RoseTree α → List (GornAddress × RoseTree α)
  | t@(node _ cs) => (1, t) :: positionedSubtreesList cs
/-- `positionedSubtreesList cs` lists the subtrees of the trees of the forest `cs`, each address
starting with the index of its tree. -/
def positionedSubtreesList : List (RoseTree α) → List (GornAddress × RoseTree α)
  | [] => []
  | c :: cs => (positionedSubtrees c).map (Prod.map (.of 0 * ·) id) ++
      (positionedSubtreesList cs).map (Prod.map GornAddress.succHead id)
end

@[simp] theorem positionedSubtrees_node (a : α) (cs : List (RoseTree α)) :
    positionedSubtrees (node a cs) = (1, node a cs) :: positionedSubtreesList cs := by
  rw [positionedSubtrees]

@[simp] theorem positionedSubtreesList_nil :
    positionedSubtreesList ([] : List (RoseTree α)) = [] := by
  rw [positionedSubtreesList]

@[simp] theorem positionedSubtreesList_cons (c : RoseTree α) (cs : List (RoseTree α)) :
    positionedSubtreesList (c :: cs) = (positionedSubtrees c).map (Prod.map (.of 0 * ·) id) ++
      (positionedSubtreesList cs).map (Prod.map GornAddress.succHead id) := by
  rw [positionedSubtreesList]

/-- `vertices t` lists the positions of `t` in preorder, the root first. -/
def vertices (t : RoseTree α) : List GornAddress := t.positionedSubtrees.map Prod.fst

/-- `verticesList cs` lists the positions of the trees of the forest `cs`, each starting with
the index of its tree. -/
def verticesList (cs : List (RoseTree α)) : List GornAddress :=
  (positionedSubtreesList cs).map Prod.fst

@[simp] theorem vertices_node (a : α) (cs : List (RoseTree α)) :
    vertices (node a cs) = 1 :: verticesList cs := by
  rw [vertices, positionedSubtrees_node, List.map_cons, verticesList]

@[simp] theorem verticesList_nil : verticesList ([] : List (RoseTree α)) = [] := by
  rw [verticesList, positionedSubtreesList_nil, List.map_nil]

@[simp] theorem verticesList_cons (c : RoseTree α) (cs : List (RoseTree α)) :
    verticesList (c :: cs) =
      (vertices c).map (.of 0 * ·) ++ (verticesList cs).map GornAddress.succHead := by
  simp only [verticesList, vertices, positionedSubtreesList_cons, List.map_append, List.map_map]
  rfl

theorem mem_positionedSubtreesList {cs : List (RoseTree α)} {p : GornAddress} {s : RoseTree α} :
    (p, s) ∈ positionedSubtreesList cs ↔
      ∃ j q c, p = .of j * q ∧ cs[j]? = some c ∧ (q, s) ∈ positionedSubtrees c := by
  induction cs generalizing p with
  | nil => simp
  | cons c cs ih =>
    simp only [positionedSubtreesList_cons, List.mem_append, List.mem_map, Prod.exists,
      Prod.map_apply, id_eq, Prod.mk.injEq]
    constructor
    · rintro (⟨q, _, hq, rfl, rfl⟩ | ⟨p', _, hp', rfl, rfl⟩)
      · exact ⟨0, q, c, rfl, rfl, hq⟩
      · obtain ⟨j, q, d, rfl, hd, hq⟩ := ih.mp hp'
        exact ⟨j + 1, q, d, rfl, hd, hq⟩
    · rintro ⟨_ | j, q, d, rfl, hd, hq⟩
      · exact .inl ⟨q, s, Option.some.inj hd ▸ hq, rfl, rfl⟩
      · exact .inr ⟨.of j * q, s, ih.mpr ⟨j, q, d, rfl, hd, hq⟩, rfl, rfl⟩

/-- The listed pairs are exactly the subtrees with their addresses. -/
theorem mem_positionedSubtrees {t s : RoseTree α} {p : GornAddress} :
    (p, s) ∈ t.positionedSubtrees ↔ t[p]? = some s := by
  induction t generalizing p with
  | node a cs ih =>
    obtain rfl | ⟨j, q, rfl⟩ := p.eq_one_or_exists_of_mul
    · simp [mem_positionedSubtreesList, eq_comm]
    · simp only [positionedSubtrees_node, List.mem_cons, Prod.mk.injEq,
        GornAddress.of_mul_ne_one, false_and, false_or, mem_positionedSubtreesList,
        GornAddress.of_mul_inj, getElem?_of_mul, children_node, Option.bind_eq_some_iff]
      constructor
      · rintro ⟨_, _, c, ⟨rfl, rfl⟩, hc, hq⟩
        exact ⟨c, hc, (ih c (List.mem_of_getElem? hc)).mp hq⟩
      · rintro ⟨c, hc, h⟩
        exact ⟨j, q, c, ⟨rfl, rfl⟩, hc, (ih c (List.mem_of_getElem? hc)).mpr h⟩

mutual
/-- Forgetting the addresses leaves the subtrees. -/
theorem map_snd_positionedSubtrees :
    ∀ t : RoseTree α, t.positionedSubtrees.map Prod.snd = t.subtrees
  | node a cs => by
    rw [positionedSubtrees_node, List.map_cons, map_snd_positionedSubtreesList cs, subtrees_node]
theorem map_snd_positionedSubtreesList : ∀ cs : List (RoseTree α),
    (positionedSubtreesList cs).map Prod.snd = cs.flatMap subtrees
  | [] => by simp
  | c :: cs => by
    rw [positionedSubtreesList_cons, List.map_append, List.map_map, List.map_map,
      List.flatMap_cons, ← map_snd_positionedSubtrees c, ← map_snd_positionedSubtreesList cs]
    rfl
end

theorem exists_of_mul_of_mem_verticesList {cs : List (RoseTree α)} {p : GornAddress}
    (hp : p ∈ verticesList cs) : ∃ j q, p = .of j * q := by
  obtain ⟨⟨p, s⟩, h, rfl⟩ := List.mem_map.1 hp
  obtain ⟨j, q, -, rfl, -⟩ := mem_positionedSubtreesList.1 h
  exact ⟨j, q, rfl⟩

/-- The addresses listed by `vertices t` are exactly the addresses inside `t`. -/
theorem mem_vertices {t : RoseTree α} {p : GornAddress} :
    p ∈ t.vertices ↔ t[p]?.isSome := by
  simp [vertices, mem_positionedSubtrees, Option.isSome_iff_exists]

/-- The subtrees at the listed addresses are the listed subtrees. -/
theorem filterMap_getElem?_vertices (t : RoseTree α) :
    t.vertices.filterMap (t[·]?) = t.subtrees := by
  rw [vertices, List.filterMap_map, ← map_snd_positionedSubtrees, ← List.filterMap_eq_map]
  exact List.filterMap_congr rfl fun ⟨p, s⟩ h ↦ mem_positionedSubtrees.1 h

mutual
/-- The addresses in preorder increase lexicographically. -/
theorem pairwise_lt_vertices :
    ∀ t : RoseTree α, t.vertices.Pairwise fun p q ↦ p.toList < q.toList
  | node _ cs => by
    rw [vertices_node, List.pairwise_cons]
    refine ⟨fun p hp ↦ ?_, pairwise_lt_verticesList cs⟩
    obtain ⟨j, q, rfl⟩ := exists_of_mul_of_mem_verticesList hp
    exact List.nil_lt_cons _ _
theorem pairwise_lt_verticesList :
    ∀ cs : List (RoseTree α), (verticesList cs).Pairwise fun p q ↦ p.toList < q.toList
  | [] => List.Pairwise.nil
  | c :: cs => by
    rw [verticesList_cons, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨(pairwise_lt_vertices c).imp fun h ↦ List.cons_lt_cons_iff.2 (.inr ⟨rfl, h⟩),
      (pairwise_lt_verticesList cs).imp_of_mem fun hp hq h ↦ ?_, ?_⟩
    · obtain ⟨j, p, rfl⟩ := exists_of_mul_of_mem_verticesList hp
      obtain ⟨k, q, rfl⟩ := exists_of_mul_of_mem_verticesList hq
      change j :: p.toList < k :: q.toList at h
      change (j + 1) :: p.toList < (k + 1) :: q.toList
      simpa [List.cons_lt_cons_iff] using h
    · simp only [List.mem_map]
      rintro _ ⟨p, -, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨j, q, rfl⟩ := exists_of_mul_of_mem_verticesList hq
      exact List.cons_lt_cons_iff.2 (.inl (Nat.succ_pos j))
end

theorem nodup_vertices (t : RoseTree α) : t.vertices.Nodup :=
  (pairwise_lt_vertices t).imp fun {_ _} h e ↦ by subst e; exact lt_irrefl _ h

/-- The address of the first subtree of `t`, in preorder, equal to `s`. -/
def addressOf? [DecidableEq α] (t s : RoseTree α) : Option GornAddress :=
  (t.positionedSubtrees.find? (·.2 = s)).map (·.1)

theorem getElem?_of_addressOf? [DecidableEq α] {t s : RoseTree α} {p : GornAddress}
    (h : t.addressOf? s = some p) : t[p]? = some s := by
  obtain ⟨⟨q, s'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain rfl : s' = s := by simpa using List.find?_some hf
  exact mem_positionedSubtrees.mp (List.mem_of_find?_eq_some hf)

/-! ### The leaves with their addresses -/

/-- `positionedLeaves t` lists the leaves of `t` from left to right, each with its address. -/
def positionedLeaves (t : RoseTree α) : List (GornAddress × α) :=
  (t.positionedSubtrees.filter (·.2.children.isEmpty)).map (Prod.map id value)

/-- Forgetting the addresses leaves the frontier. -/
theorem map_snd_positionedLeaves (t : RoseTree α) :
    t.positionedLeaves.map Prod.snd = t.leafList := by
  rw [leafList_eq_map_filter_subtrees, ← map_snd_positionedSubtrees, List.filter_map,
    positionedLeaves, List.map_map, List.map_map]
  rfl

/-- The listed addresses are exactly the addresses of the leaves. -/
theorem mem_positionedLeaves {t : RoseTree α} {p : GornAddress} {a : α} :
    (p, a) ∈ t.positionedLeaves ↔ t[p]? = some (leaf a) := by
  simp only [positionedLeaves, List.mem_map, List.mem_filter, Prod.exists, mem_positionedSubtrees]
  refine ⟨?_, fun h ↦ ⟨p, leaf a, ⟨h, rfl⟩, rfl⟩⟩
  rintro ⟨q, ⟨b, _ | _⟩, ⟨h, hc⟩, h'⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact h
  · simp at hc

/-- The leaf addresses, in the order of the frontier, ascend in precedence. -/
theorem pairwise_precedes_positionedLeaves (t : RoseTree α) :
    t.positionedLeaves.Pairwise fun x y ↦ x.1.Precedes y.1 := by
  have hlt : t.positionedLeaves.Pairwise fun x y ↦ x.1.toList < y.1.toList :=
    List.pairwise_map.2 ((List.pairwise_map (R := fun p q : GornAddress ↦ p.toList < q.toList)
      (f := Prod.fst)).1 t.pairwise_lt_vertices |>.filter _)
  refine hlt.imp_of_mem fun {x y} hx hy h ↦
    GornAddress.precedes_iff_lt_and_not_le.2 ⟨h, fun hle ↦ ?_⟩
  -- an address below a leaf is the address of that leaf
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  obtain ⟨r, rfl⟩ := GornAddress.le_iff_exists_mul.1 hle
  have hy := mem_positionedLeaves.1 hy
  rw [getElem?_mul, mem_positionedLeaves.1 hx] at hy
  obtain rfl | ⟨i, r, rfl⟩ := r.eq_one_or_exists_of_mul
  · simp at h
  · simp [leaf] at hy

end RoseTree
