/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.Multiset.Bind
public import Mathlib.Logic.Relation
public import Linglib.Syntax.Minimalist.SyntacticObject.Term

/-!
# Merge on workspaces

A workspace is a finite collection of syntactic objects in which an object may be repeated, a
forest of binary unordered trees. Merge acts on workspaces. External Merge replaces two members
`x` and `y` by `x * y`, and Internal Merge replaces a member `T` by `x * T`, for `x` an accessible
term of `T`.

Neither operation changes an object already built: every term of the workspace is still a term
afterwards. External Merge lowers the number of members by one, adds one term, and keeps the
leaves, and the workspaces it forms from some items are exactly those whose leaves are those items.
Internal Merge keeps the number of members and adds to the leaves.

## Main definitions

* `Minimalist.Workspace`: the workspaces on some leaves.
* `Minimalist.Workspace.ExternalMerge`, `Minimalist.Workspace.InternalMerge`: one step of Merge.

## Main results

* `Minimalist.Workspace.ExternalMerge.terms_le`, `Minimalist.Workspace.InternalMerge.terms_le`:
  Merge keeps every term.
* `Minimalist.Workspace.reflTransGen_externalMerge_iff`: External Merge forms a workspace from
  some items exactly when they are its leaves.

## Implementation notes

Marcolli, Chomsky, and Berwick define Merge by a coproduct that extracts accessible terms and
cancels the deeper copy, and here the two operations are relations between workspaces. Internal
Merge keeps the lower occurrence of the raised term as a copy, so the terms of that copy are
counted among the terms of the workspace. The object formed with the lower occurrence removed is
`x * R` for `R` a remnant of `T`, and it has as many terms as `T`.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

open Relation SyntacticObject

variable {α : Type*}

/-- The workspaces on the leaves `α`, the multisets of syntactic objects. -/
abbrev Workspace (α : Type*) := Multiset (SyntacticObject α)

namespace Workspace

variable {U V W : Workspace α}

/-- The terms of the members of a workspace, with multiplicity. -/
def terms (W : Workspace α) : Multiset (SyntacticObject α) := W.bind SyntacticObject.terms

/-- The leaves of the members of a workspace, with multiplicity. -/
def leaves (W : Workspace α) : Multiset α := W.bind SyntacticObject.leaves

@[simp] theorem terms_cons (x : SyntacticObject α) (W : Workspace α) :
    terms (x ::ₘ W) = x.terms + W.terms := Multiset.cons_bind ..

@[simp] theorem leaves_cons (x : SyntacticObject α) (W : Workspace α) :
    leaves (x ::ₘ W) = x.leaves + W.leaves := Multiset.cons_bind ..

@[simp] theorem leaves_map_leaf (s : Multiset α) : leaves (s.map leaf) = s := by
  simpa [leaves, Multiset.bind_map] using Multiset.bind_singleton s id

/-- External Merge replaces two members of a workspace by their Merge. -/
inductive ExternalMerge : Workspace α → Workspace α → Prop
  | merge (W : Workspace α) (x y : SyntacticObject α) :
    ExternalMerge (x ::ₘ y ::ₘ W) ((x * y) ::ₘ W)

/-- Internal Merge replaces a member of a workspace by its Merge with one of its accessible
terms. -/
inductive InternalMerge : Workspace α → Workspace α → Prop
  | merge (W : Workspace α) {x T : SyntacticObject α} (h : x < T) :
    InternalMerge (T ::ₘ W) ((x * T) ::ₘ W)

/-! ### External Merge -/

namespace ExternalMerge

theorem card_add_one (h : ExternalMerge V W) : W.card + 1 = V.card := by
  cases h; simp

theorem terms_le (h : ExternalMerge V W) : V.terms ≤ W.terms := by
  cases h
  simp only [terms_cons, terms_mul, Multiset.cons_add, add_assoc]
  exact Multiset.le_cons_self _ _

theorem card_terms (h : ExternalMerge V W) : W.terms.card = V.terms.card + 1 := by
  cases h; simp [add_assoc]

theorem leaves_eq (h : ExternalMerge V W) : W.leaves = V.leaves := by
  cases h; simp [add_assoc]

theorem cons (x : SyntacticObject α) (h : ExternalMerge V W) :
    ExternalMerge (x ::ₘ V) (x ::ₘ W) := by
  cases h with
  | merge W y z =>
    rw [Multiset.cons_swap x y, Multiset.cons_swap x z, Multiset.cons_swap x (y * z)]
    exact .merge _ y z

end ExternalMerge

private theorem reflTransGen_map_leaf_add (x : SyntacticObject α) (W : Workspace α) :
    ReflTransGen ExternalMerge (x.leaves.map leaf + W) (x ::ₘ W) := by
  induction x using FreeCommMagma.inductionOn generalizing W with
  | of a => simpa using ReflTransGen.refl
  | mul l r hl hr =>
    rw [leaves_mul, Multiset.map_add, add_assoc]
    have h := hr (l ::ₘ W)
    rw [Multiset.add_cons, Multiset.cons_swap] at h
    exact ((hl _).trans h).tail (.merge W l r)

/-- External Merge forms a workspace from some items exactly when they are its leaves. -/
theorem reflTransGen_externalMerge_iff {s : Multiset α} :
    ReflTransGen ExternalMerge (s.map leaf) W ↔ W.leaves = s := by
  constructor
  · intro h
    induction h with
    | refl => exact leaves_map_leaf s
    | tail _ h ih => exact h.leaves_eq.trans ih
  · rintro rfl
    induction W using Multiset.induction_on with
    | empty => exact .refl
    | cons x W ih =>
      rw [leaves_cons, Multiset.map_add]
      exact (reflTransGen_map_leaf_add x _).trans (ih.lift (x ::ₘ ·) fun _ _ ↦ .cons x)

/-! ### Internal Merge -/

namespace InternalMerge

theorem card_eq (h : InternalMerge V W) : W.card = V.card := by
  cases h; simp

theorem terms_le (h : InternalMerge V W) : V.terms ≤ W.terms := by
  cases h
  simp only [terms_cons, terms_mul]
  exact add_le_add_left ((Multiset.le_add_left _ _).trans (Multiset.le_cons_self _ _)) _

theorem leaves_lt (h : InternalMerge V W) : V.leaves < W.leaves := by
  cases h with
  | @merge W x T _ =>
    simp only [leaves_cons, leaves_mul, add_assoc]
    exact lt_add_of_pos_left _ (Multiset.card_pos.1 (card_leaves_pos x)).bot_lt

end InternalMerge

end Workspace

end Minimalist
