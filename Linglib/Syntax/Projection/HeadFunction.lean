/-
Copyright (c) 2027 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Projection.Basic
public import Mathlib.Order.Atoms.Finite

/-!
# Head functions on trees

A *head function* on a tree sends a node to the leaf that heads it. A leaf heads itself, and where
the head of a node lies below one of the nodes it dominates, it is the head of that node too. The
definition is due to Marcolli, Chomsky, and Berwick.

The daughter of a node that dominates its head is its head daughter. The head of a node is then
what following head daughters leads to, and a maximal projection is a node that shares its head
with no node above it. A choice of one head daughter for every node that is not a leaf comes from
exactly one head function.

## Main definitions

* `PhraseStructure.IsHeadFunction`: a head function on a tree.
* `PhraseStructure.HeadDaughter`: the daughter that dominates the head of its mother.

## Main results

* `PhraseStructure.IsHeadFunction.mem_iff`: the head of a node is the leaf its head daughters lead
  to.
* `PhraseStructure.IsHeadFunction.isMaximalProjection_iff`: a maximal projection shares its head
  with no node above it.
* `PhraseStructure.existsUnique_isHeadFunction`: a choice of head daughters comes from exactly one
  head function.

## Implementation notes

The order has the root as its least element. A head function is partial, with values in `Option`,
so that a tree may have nodes without a head. It is defined on leaves as well, which spares the
statements a case distinction.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace PhraseStructure

open Order

variable {α : Type*} [PartialOrder α] {h : α → Option α} {l m d v w : α}

/-- Definition 1.13.3: a head function sends a node to a leaf it dominates, its head, which also
heads every node between the two. -/
structure IsHeadFunction (h : α → Option α) : Prop where
  /-- A leaf heads itself. -/
  eq_some_of_isMax : ∀ {v}, IsMax v → h v = some v
  /-- A head is a leaf. -/
  isMax : ∀ {v l}, l ∈ h v → IsMax l
  /-- A node dominates its head. -/
  le : ∀ {v l}, l ∈ h v → v ≤ l
  /-- The head of a node heads the nodes between them. -/
  mem_of_le_of_le : ∀ {w v l}, l ∈ h w → w ≤ v → v ≤ l → l ∈ h v

/-- The head daughter of a node is the daughter that dominates its head. -/
def HeadDaughter (h : α → Option α) (m d : α) : Prop := m ⋖ d ∧ ∃ l ∈ h m, d ≤ l

theorem HeadDaughter.covBy (hd : HeadDaughter h m d) : m ⋖ d := hd.1

/-- A node has at most one head daughter. -/
theorem headDaughter_rightUnique [IsForestOrder α] : Relator.RightUnique (HeadDaughter h) := by
  rintro m d e ⟨hd, l, hl, hdl⟩ ⟨he, l', hl', hel⟩
  obtain rfl := Option.mem_unique hl hl'
  exact IsForestOrder.eq_of_covBy_of_le hd he hdl hel

namespace IsHeadFunction

/-- The head of a node is the leaf its head daughters lead to. -/
theorem mem_iff [IsForestOrder α] [Finite α] (hh : IsHeadFunction h) :
    l ∈ h v ↔ IsLexicalHeadOf (HeadDaughter h) l v ∧ IsMax l := by
  have key {v l} (hl : l ∈ h v) : IsLexicalHeadOf (HeadDaughter h) l v := by
    refine ⟨?_, fun d hd ↦ (hh.isMax hl).not_lt hd.covBy.lt⟩
    induction v using WellFoundedGT.induction with | ind v ih
    rcases (hh.le hl).eq_or_lt with rfl | hvl
    · exact Relation.ReflTransGen.refl
    · obtain ⟨d, hd, hdl⟩ := exists_covBy_le_of_lt hvl
      exact .head ⟨hd, l, hl, hdl⟩ (ih d hd.lt (hh.mem_of_le_of_le hl hd.le hdl))
  refine ⟨fun hl ↦ ⟨key hl, hh.isMax hl⟩, fun ⟨⟨hp, _⟩, hl⟩ ↦ ?_⟩
  rcases isProjectionOf_iff_eq_or.1 hp with rfl | ⟨d, ⟨hd, l', hl', -⟩, hdl⟩
  · exact hh.eq_some_of_isMax hl
  · have hmin : IsMinimalProjection (HeadDaughter h) l := fun d hd ↦ hl.not_lt hd.covBy.lt
    exact (key hl').unique headDaughter_rightUnique ⟨hp, hmin⟩ ▸ hl'

/-- A maximal projection shares its head with no node above it. -/
theorem isMaximalProjection_iff [Finite α] (hh : IsHeadFunction h) :
    IsMaximalProjection (HeadDaughter h) v ↔ ∀ w < v, ∀ l ∈ h v, l ∉ h w := by
  refine ⟨fun hv w hwv l hl hw ↦ ?_, fun H m ⟨hm, l, hl, hvl⟩ ↦
    H m hm.lt l (hh.mem_of_le_of_le hl hm.le hvl) hl⟩
  obtain ⟨m, hwm, hm⟩ := exists_le_covBy_of_lt hwv
  exact hv m ⟨hm, l, hh.mem_of_le_of_le hw hwm (hm.le.trans (hh.le hl)), hh.le hl⟩

end IsHeadFunction

/-- A choice of one head daughter for every node that is not a leaf comes from exactly one head
function. -/
theorem existsUnique_isHeadFunction [IsForestOrder α] [Finite α] {H : α → α → Prop}
    (hH : ∀ m d, H m d → m ⋖ d) (hU : Relator.RightUnique H)
    (hend : ∀ m, ¬ IsMax m → ∃ d, H m d) :
    ∃! h : α → Option α, IsHeadFunction h ∧ HeadDaughter h = H := by
  have ex (v) : ∃ l, IsMax l ∧ IsProjectionOf H l v := by
    induction v using WellFoundedGT.induction with | ind v ih
    by_cases hv : IsMax v
    · exact ⟨v, hv, .refl _⟩
    · obtain ⟨d, hd⟩ := hend v hv
      obtain ⟨l, hl, hp⟩ := ih d (hH _ _ hd).lt
      exact ⟨l, hl, .head hd hp⟩
  choose f hmax hproj using ex
  have hlex (v) : IsLexicalHeadOf H (f v) v :=
    ⟨hproj v, fun d hd ↦ (hmax v).not_lt (hH _ _ hd).lt⟩
  have hle (v) : v ≤ f v := (hproj v).le hH
  have heq {v w} (hp : IsProjectionOf H (f w) v) : f w = f v :=
    IsLexicalHeadOf.unique hU ⟨hp, (hlex w).2⟩ (hlex v)
  have hdaughter : HeadDaughter (fun v ↦ some (f v)) = H := by
    funext m d
    refine propext ⟨fun ⟨hd, l, hl, hdl⟩ ↦ ?_, fun hd ↦ ⟨hH _ _ hd, f m, rfl, ?_⟩⟩
    · obtain rfl := Option.some.inj hl
      obtain ⟨e, he⟩ := hend m (not_isMax_of_lt hd.lt)
      have hem : f e = f m := heq (.head he (hproj e))
      exact IsForestOrder.eq_of_covBy_of_le hd (hH _ _ he) hdl (hem ▸ hle e) ▸ he
    · exact (heq (.head hd (hproj d)) : f d = f m) ▸ hle d
  refine ⟨fun v ↦ some (f v), ⟨⟨fun {v} hv ↦ congrArg some (hv.eq_of_le (hle v)).symm, ?_, ?_, ?_⟩,
    hdaughter⟩, fun g ⟨hg, hgH⟩ ↦ funext fun v ↦ hg.mem_iff.2 ⟨hgH ▸ hlex v, hmax v⟩⟩
  · rintro v _ ⟨⟩; exact hmax v
  · rintro v _ ⟨⟩; exact hle v
  · rintro w v _ ⟨⟩ hwv hv
    exact congrArg some (heq ((hproj w).of_le_of_le hH hwv hv)).symm

end PhraseStructure
