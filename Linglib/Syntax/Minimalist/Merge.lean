/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Logic.Relation
public import Linglib.Core.Algebra.Group.WithOne
public import Linglib.Syntax.Minimalist.SyntacticObject.Term

/-!
# Merge on workspaces

A workspace is a finite collection of syntactic objects in which an object may be repeated, a
forest of binary unordered trees. Merge acts on workspaces. It takes two objects out of a
workspace, adds the object they form, and keeps what is left. Each of the two is either a whole
member or an accessible term of a member.

What can be taken out of an object is described by its cuts. A cut is the object with some of its
vertices marked, no one below another, each mark a leaf that carries the term found there. What is
left of the object depends on what a removed term leaves in its place, which is a parameter `ρ`
here. If it leaves nothing, its sister replaces their mother. It may also leave a trace, or a copy
of itself, and with copies the object is left as it was. In each case what is left is the image of
the cut under a homomorphism, the one that sends a mark on `x` to `ρ x`.

For every `ρ`, one application of Merge is External Merge, of two members, or Sideward Merge, which
removes at least one accessible term. Internal Merge, of an accessible term with what is left of
its member, takes two steps. The term is first taken out, and the two are then merged as members.
Merge keeps the leaves of a workspace when a removed term leaves nothing, and keeps every term when
it leaves a copy.

## Main definitions

* `Minimalist.Workspace`: the workspaces on some leaves.
* `Minimalist.Residue`: what a removed term leaves in its place, with the cases
  `Minimalist.Residue.deletion`, `Minimalist.Residue.trace`, and `Minimalist.Residue.copy`.
* `Minimalist.Cut`: an object with some of its vertices marked.
* `Minimalist.Cut.whole`, `Minimalist.Cut.removed`, `Minimalist.Cut.remainder`: the object cut, the
  terms removed, and what is left.
* `Minimalist.SyntacticObject.IsCut`, `Minimalist.Workspace.IsCut`: what is left of an object, or of
  a workspace, when some accessible terms are removed.
* `Minimalist.Workspace.MergeStep`: one application of Merge, with the accessible terms it removes.
* `Minimalist.Workspace.ExternalMerge`, `Minimalist.Workspace.InternalMerge`,
  `Minimalist.Workspace.SidewardMerge`: the cases of Merge.

## Main results

* `Minimalist.Cut.eq_remainder`: a homomorphism that keeps the unmarked leaves is the remainder for
  some residue.
* `Minimalist.SyntacticObject.isCut_deletion_singleton_iff`,
  `Minimalist.SyntacticObject.isCut_copy_singleton_iff`: removing one term leaves its remnant under
  deletion, and the whole object with copies.
* `Minimalist.Workspace.exists_mergeStep_iff`: one application of Merge is External Merge or
  Sideward Merge.
* `Minimalist.Workspace.InternalMerge.exists_isCut_externalMerge`: Internal Merge is the removal of
  a term followed by External Merge.
* `Minimalist.Workspace.MergeStep.leaves_eq`: Merge keeps the leaves under deletion.
* `Minimalist.Workspace.MergeStep.terms_le`: Merge keeps every term with copies.
* `Minimalist.Workspace.reflTransGen_externalMerge_iff`: External Merge forms a workspace from
  some items exactly when they are its leaves.

## Implementation notes

Which residue is the right one is contested. Marcolli, Chomsky, and Berwick define Merge with
deletion, and use traces, which they do not count among the leaves, at the interface with meaning.
Under the copy theory of movement the lower occurrence stays, and accounts of reconstruction such as
Keine and Bhatt's depend on it. The definitions here take the residue as an argument with no
default, and an account says which one it uses.

Marcolli, Chomsky, and Berwick define Merge by a coproduct, the formal sum of the cuts of a
workspace, and compose it with the Merge of the two objects removed. Merge applies the coproduct
once, so the relation between a workspace and its cuts is enough to state it, and multiplicities
are not recorded. They have a third version, in which the mother of a removed term stays with one
daughter. It has no counterpart here, where an object is a leaf or the Merge of two.

What is left of an object is an element of `WithOne (SyntacticObject α)`, with `1` for nothing, so
that `1 * y = y` says that a sister replaces its mother. A residue applies to accessible terms
only. A whole member that merges leaves nothing behind, and a member that is cut leaves something.

## References

* [marcolli-chomsky-berwick-2025]
* [keine-bhatt-2025]
-/

@[expose] public section

namespace Minimalist

open Relation

variable {α : Type*}

/-- The workspaces on the leaves `α`, the multisets of syntactic objects. -/
abbrev Workspace (α : Type*) := Multiset (SyntacticObject α)

private theorem add_eq_singleton {γ : Type*} {s t : Multiset γ} {a : γ} (h : s + t = {a}) :
    s = 0 ∧ t = {a} ∨ s = {a} ∧ t = 0 := by
  have hc := congrArg Multiset.card h
  rw [Multiset.card_add, Multiset.card_singleton] at hc
  obtain h0 | h0 : s.card = 0 ∨ t.card = 0 := by omega
  all_goals obtain rfl := Multiset.card_eq_zero.1 h0; simp_all

private theorem add_eq_pair {γ : Type*} {s t : Multiset γ} {a b : γ} (h : s + t = {a, b}) :
    s = 0 ∧ t = {a, b} ∨ s = {a, b} ∧ t = 0 ∨ s = {a} ∧ t = {b} ∨ s = {b} ∧ t = {a} := by
  have hc := congrArg Multiset.card h
  rw [Multiset.card_add, Multiset.card_pair] at hc
  obtain h0 | h1 | h0 : s.card = 0 ∨ s.card = 1 ∨ t.card = 0 := by omega
  · obtain rfl := Multiset.card_eq_zero.1 h0
    exact .inl ⟨rfl, by simpa using h⟩
  · obtain ⟨c, rfl⟩ := Multiset.card_eq_one.1 h1
    obtain ⟨d, rfl⟩ := Multiset.card_eq_one.1 (show t.card = 1 by omega)
    rcases Multiset.cons_eq_cons.1 (show c ::ₘ {d} = a ::ₘ {b} from h) with
      ⟨rfl, hd⟩ | ⟨_, u, h₁, h₂⟩
    · exact .inr (.inr (.inl ⟨rfl, hd⟩))
    · obtain rfl : u = 0 := by simpa using congrArg Multiset.card h₁
      obtain rfl := Multiset.singleton_inj.1 h₁
      obtain rfl := Multiset.singleton_inj.1 h₂
      exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  · obtain rfl := Multiset.card_eq_zero.1 h0
    exact .inr (.inl ⟨by simpa using h, rfl⟩)

private theorem add_eq_zero_iff {γ : Type*} {s t : Multiset γ} : s + t = 0 ↔ s = 0 ∧ t = 0 := by
  simp [← Multiset.card_eq_zero]

/-! ### Terms and leaves of a workspace -/

namespace Workspace

/-- The terms of the members of a workspace, with multiplicity. -/
def terms (W : Workspace α) : Multiset (SyntacticObject α) := W.bind SyntacticObject.terms

/-- The leaves of the members of a workspace, with multiplicity. -/
def leaves (W : Workspace α) : Multiset α := W.bind SyntacticObject.leaves

@[simp] theorem terms_zero : terms (0 : Workspace α) = 0 := rfl

@[simp] theorem terms_cons (x : SyntacticObject α) (W : Workspace α) :
    terms (x ::ₘ W) = x.terms + W.terms := Multiset.cons_bind ..

@[simp] theorem leaves_zero : leaves (0 : Workspace α) = 0 := rfl

@[simp] theorem leaves_cons (x : SyntacticObject α) (W : Workspace α) :
    leaves (x ::ₘ W) = x.leaves + W.leaves := Multiset.cons_bind ..

@[simp] theorem leaves_singleton (x : SyntacticObject α) : leaves {x} = x.leaves :=
  Multiset.singleton_bind ..

@[simp] theorem leaves_add (V W : Workspace α) : leaves (V + W) = V.leaves + W.leaves :=
  Multiset.add_bind ..

@[simp] theorem leaves_map_leaf (s : Multiset α) :
    leaves (s.map SyntacticObject.leaf) = s := by
  simpa [leaves, Multiset.bind_map] using Multiset.bind_singleton s id

@[simp] theorem leaves_eq_zero {W : Workspace α} : W.leaves = 0 ↔ W = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  induction W using Multiset.induction_on with
  | empty => rfl
  | cons x W _ =>
    have := x.card_leaves_pos
    have := congrArg Multiset.card h
    rw [leaves_cons, Multiset.card_add, Multiset.card_zero] at this
    omega

theorem card_le_card_terms (W : Workspace α) : W.card ≤ W.terms.card := by
  induction W using Multiset.induction_on with
  | empty => exact le_rfl
  | cons x W ih =>
    have := Multiset.card_pos_iff_exists_mem.2 ⟨x, x.self_mem_terms⟩
    rw [terms_cons, Multiset.card_add, Multiset.card_cons]
    omega

/-- A forest with `n` leaves and `k` trees has `2 n - k` vertices. -/
theorem card_terms_add_card (W : Workspace α) : W.terms.card + W.card = 2 * W.leaves.card := by
  induction W using Multiset.induction_on with
  | empty => rfl
  | cons x W ih =>
    have := x.card_terms_add_one
    simp only [terms_cons, leaves_cons, Multiset.card_add, Multiset.card_cons]
    omega

end Workspace

/-! ### Residues -/

/-- A residue says what each term leaves in its place when it is removed, with `1` for nothing. -/
abbrev Residue (α : Type*) := SyntacticObject α → WithOne (SyntacticObject α)

namespace Residue

/-- A removed term leaves nothing. -/
def deletion : Residue α := fun _ ↦ 1

/-- A removed term leaves the trace `t`, one of the leaves. -/
def trace (t : α) : Residue α := fun _ ↦ (SyntacticObject.leaf t : SyntacticObject α)

/-- A removed term leaves a copy of itself. -/
def copy : Residue α := fun x ↦ x

@[simp] theorem deletion_apply (x : SyntacticObject α) : deletion x = 1 := rfl

@[simp] theorem trace_apply (t : α) (x : SyntacticObject α) :
    trace t x = (SyntacticObject.leaf t : SyntacticObject α) := rfl

@[simp] theorem copy_apply (x : SyntacticObject α) : copy x = x := rfl

/-- The leaves of what a term leaves in its place. -/
def leaves (ρ : Residue α) (x : SyntacticObject α) : Multiset α :=
  (WithOne.lift SyntacticObject.leavesHom (ρ x)).toAdd

@[simp] theorem leaves_deletion (x : SyntacticObject α) : deletion.leaves x = 0 := rfl

@[simp] theorem leaves_trace (t : α) (x : SyntacticObject α) : (trace t).leaves x = {t} := rfl

@[simp] theorem leaves_copy (x : SyntacticObject α) : copy.leaves x = x.leaves := rfl

theorem leaves_eq_zero_iff {ρ : Residue α} {x : SyntacticObject α} :
    ρ.leaves x = 0 ↔ ρ x = 1 := by
  unfold leaves
  cases ρ x using WithOne.cases_on with
  | one => simp
  | coe y =>
    have := y.card_leaves_pos
    simpa using Multiset.card_pos.1 this

end Residue

/-! ### Cuts -/

/-- A cut of an object is the object with some of its vertices marked, each marked vertex a leaf
that carries the term found there. -/
abbrev Cut (α : Type*) := SyntacticObject (α ⊕ SyntacticObject α)

namespace Cut

open SyntacticObject

variable {ρ : Residue α} {u v : Cut α} {x : SyntacticObject α}

/-- The mark on a vertex where `x` is found. -/
abbrev mark (x : SyntacticObject α) : Cut α := SyntacticObject.leaf (.inr x)

/-- The object that is cut. -/
def whole : Cut α →ₙ* SyntacticObject α := FreeCommMagma.lift (Sum.elim SyntacticObject.leaf id)

/-- What is left of the object when each marked term leaves its residue. -/
def remainder (ρ : Residue α) : Cut α →ₙ* WithOne (SyntacticObject α) :=
  FreeCommMagma.lift
    (Sum.elim (fun a ↦ ((SyntacticObject.leaf a : SyntacticObject α) : WithOne _)) ρ)

/-- The marked terms, with multiplicity. -/
def removed (u : Cut α) : Workspace α := u.leaves.filterMap Sum.getRight?

@[simp] theorem whole_inl (a : α) : whole (FreeCommMagma.of (.inl a)) = FreeCommMagma.of a := rfl

@[simp] theorem whole_inr (x : SyntacticObject α) : whole (FreeCommMagma.of (.inr x)) = x := rfl

@[simp] theorem remainder_inl (a : α) :
    remainder ρ (FreeCommMagma.of (.inl a)) = (FreeCommMagma.of a : SyntacticObject α) := rfl

@[simp] theorem remainder_inr (x : SyntacticObject α) :
    remainder ρ (FreeCommMagma.of (.inr x)) = ρ x := rfl

@[simp] theorem removed_inl (a : α) : removed (FreeCommMagma.of (.inl a)) = 0 := rfl

@[simp] theorem removed_inr (x : SyntacticObject α) :
    removed (FreeCommMagma.of (.inr x)) = {x} := rfl

@[simp] theorem removed_mul (u v : Cut α) : removed (u * v) = removed u + removed v := by
  simp [removed, Multiset.filterMap_add]

/-- A homomorphism that keeps the unmarked leaves is the remainder for some residue. -/
theorem eq_remainder (f : Cut α →ₙ* WithOne (SyntacticObject α))
    (hf : ∀ a, f (SyntacticObject.leaf (.inl a)) = (SyntacticObject.leaf a : SyntacticObject α)) :
    f = remainder fun x ↦ f (mark x) := by
  ext u
  rcases u with a | x
  · exact hf a
  · rfl

/-- With copies, what is left is the whole object. -/
@[simp] theorem remainder_copy (u : Cut α) : remainder .copy u = whole u := by
  induction u using FreeCommMagma.inductionOn with
  | of a => cases a <;> rfl
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv, WithOne.coe_mul]

theorem remainder_of_removed_eq_zero (h : removed u = 0) : remainder ρ u = whole u := by
  induction u using FreeCommMagma.inductionOn with
  | of a =>
    cases a with
    | inl a => rfl
    | inr x => simp at h
  | mul u v hu hv =>
    obtain ⟨h₁, h₂⟩ := add_eq_zero_iff.1 ((removed_mul u v).symm.trans h)
    rw [map_mul, map_mul, hu h₁, hv h₂, WithOne.coe_mul]

/-- The cut of an object that marks nothing. -/
def none : SyntacticObject α →ₙ* Cut α := FreeCommMagma.map .inl

@[simp] theorem whole_none (x : SyntacticObject α) : whole (none x) = x := by
  induction x using FreeCommMagma.inductionOn with
  | of a => rfl
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

@[simp] theorem removed_none (x : SyntacticObject α) : removed (none x) = 0 := by
  induction x using FreeCommMagma.inductionOn with
  | of a => rfl
  | mul x y hx hy => rw [map_mul, removed_mul, hx, hy, add_zero]

@[simp] theorem remainder_none (x : SyntacticObject α) : remainder ρ (none x) = x := by
  rw [remainder_of_removed_eq_zero (removed_none x), whole_none]

theorem none_ne_mark (x y : SyntacticObject α) : none x ≠ mark y := fun h ↦ by
  simpa using congrArg removed h

theorem mul_ne_mark (u v : Cut α) (x : SyntacticObject α) : u * v ≠ mark x := fun h ↦ by
  have := congrArg (fun w : Cut α ↦ w.leaves.card) h
  have := u.card_leaves_pos
  have := v.card_leaves_pos
  simp only [leaves_mul, leaves_of, Multiset.card_add, Multiset.card_singleton] at *
  omega

/-- The leaves of the object and of the residues are those of the removed terms and of what is
left. -/
theorem leaves_whole_add (ρ : Residue α) (u : Cut α) :
    (whole u).leaves + (u.removed.map ρ.leaves).sum =
      u.removed.leaves + (WithOne.lift leavesHom (remainder ρ u)).toAdd := by
  induction u using FreeCommMagma.inductionOn with
  | of a => cases a <;> simp [Residue.leaves]
  | mul u v hu hv =>
    rw [map_mul, map_mul, map_mul, toAdd_mul, leaves_mul, removed_mul, Multiset.map_add,
      Multiset.sum_add, Workspace.leaves_add, add_add_add_comm, hu, hv, add_add_add_comm]

/-- A cut with one mark has it at the root or on a term with a remnant. -/
theorem eq_mark_or_isRemnant (h : u.removed = {x}) :
    u = mark x ∨ ∃ R : SyntacticObject α, remainder .deletion u = R ∧ IsRemnant x (whole u) R := by
  induction u using FreeCommMagma.inductionOn with
  | of a =>
    cases a with
    | inl a => simp at h
    | inr y => exact .inl (by rw [Multiset.singleton_inj.1 h])
  | mul u v hu hv =>
    right
    rcases add_eq_singleton ((removed_mul u v).symm.trans h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [mul_comm, map_mul, map_mul, remainder_of_removed_eq_zero h₁]
      rcases hv h₂ with rfl | ⟨R, hR, hr⟩
      · exact ⟨whole u, one_mul _, .sister _⟩
      · exact ⟨R * whole u, by rw [hR, WithOne.coe_mul], .mul _ hr⟩
    · rw [map_mul, map_mul, remainder_of_removed_eq_zero h₂]
      rcases hu h₁ with rfl | ⟨R, hR, hr⟩
      · exact ⟨whole v, one_mul _, .sister _⟩
      · exact ⟨R * whole v, by rw [hR, WithOne.coe_mul], .mul _ hr⟩

end Cut

namespace SyntacticObject

variable {ρ : Residue α} {F : Workspace α} {x T R : SyntacticObject α}

/-- `IsCut ρ F T R` says that `R` is what is left of `T` when its accessible terms `F`, at disjoint
vertices, are removed and leave their residues. -/
def IsCut (ρ : Residue α) (F : Workspace α) (T R : SyntacticObject α) : Prop :=
  ∃ u : Cut α, (∀ y, u ≠ .mark y) ∧ u.removed = F ∧ u.whole = T ∧ u.remainder ρ = R

@[simp] theorem isCut_zero_iff : IsCut ρ 0 T R ↔ R = T := by
  constructor
  · rintro ⟨u, _, hu, rfl, hR⟩
    exact (WithOne.coe_inj.1 ((Cut.remainder_of_removed_eq_zero hu).symm.trans hR)).symm
  · rintro rfl
    exact ⟨.none R, Cut.none_ne_mark R, Cut.removed_none R, Cut.whole_none R, Cut.remainder_none R⟩

/-- Under deletion, removing one term leaves a remnant. -/
@[simp] theorem isCut_deletion_singleton_iff : IsCut .deletion {x} T R ↔ IsRemnant x T R := by
  constructor
  · rintro ⟨u, hu, hx, rfl, hR⟩
    obtain ⟨S, hS, h⟩ := (Cut.eq_mark_or_isRemnant hx).resolve_left (hu x)
    rwa [← WithOne.coe_inj.1 (hS.symm.trans hR)]
  · intro h
    induction h with
    | sister y => exact ⟨.mark x * .none y, Cut.mul_ne_mark _ _, by simp, by simp, by simp⟩
    | mul y _ ih =>
      obtain ⟨u, _, hx, hT, hR⟩ := ih
      exact ⟨u * .none y, Cut.mul_ne_mark _ _, by simp [hx], by simp [hT], by simp [hR]⟩

/-- With copies, removing one term leaves the object as it was. -/
@[simp] theorem isCut_copy_singleton_iff : IsCut .copy {x} T R ↔ x < T ∧ R = T := by
  constructor
  · rintro ⟨u, hu, hx, rfl, hR⟩
    obtain ⟨S, _, h⟩ := (Cut.eq_mark_or_isRemnant hx).resolve_left (hu x)
    exact ⟨h.lt, (WithOne.coe_inj.1 ((Cut.remainder_copy u).symm.trans hR)).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨S, h⟩ := exists_isRemnant_iff.2 h
    obtain ⟨u, hu, hx, hT, _⟩ := isCut_deletion_singleton_iff.2 h
    exact ⟨u, hu, hx, hT, by rw [Cut.remainder_copy, hT]⟩

namespace IsCut

theorem leaves_add (h : IsCut ρ F T R) :
    T.leaves + (F.map ρ.leaves).sum = F.leaves + R.leaves := by
  obtain ⟨u, _, rfl, rfl, hR⟩ := h
  rw [Cut.leaves_whole_add, hR]
  rfl

/-- Deletion keeps the leaves. -/
theorem leaves_eq (h : IsCut .deletion F T R) : T.leaves = F.leaves + R.leaves := by
  simpa using h.leaves_add

/-- With copies, an object is left as it was. -/
theorem eq_of_copy (h : IsCut .copy F T R) : R = T := by
  obtain ⟨u, _, _, rfl, hR⟩ := h
  exact (WithOne.coe_inj.1 ((Cut.remainder_copy u).symm.trans hR)).symm

end IsCut

end SyntacticObject

namespace Workspace

open SyntacticObject

variable {ρ : Residue α} {E V W R : Workspace α} {x y : SyntacticObject α}

/-- `IsCut ρ E W R` says that `R` is what is left of `W` when the accessible terms `E` of its
members are removed and leave their residues. -/
inductive IsCut (ρ : Residue α) : Workspace α → Workspace α → Workspace α → Prop
  | zero : IsCut ρ 0 0 0
  | cons {F E W R : Workspace α} {T S : SyntacticObject α} :
    SyntacticObject.IsCut ρ F T S → IsCut ρ E W R → IsCut ρ (F + E) (T ::ₘ W) (S ::ₘ R)

namespace IsCut

theorem refl (W : Workspace α) : IsCut ρ 0 W W := by
  induction W using Multiset.induction_on with
  | empty => exact .zero
  | cons x W ih => simpa using cons (SyntacticObject.isCut_zero_iff.2 rfl) ih

theorem card_eq (h : IsCut ρ E W R) : R.card = W.card := by
  induction h <;> simp_all

/-- Deletion keeps the leaves. -/
theorem leaves_eq (h : IsCut .deletion E W R) : W.leaves = E.leaves + R.leaves := by
  induction h with
  | zero => rfl
  | cons h _ ih => rw [leaves_cons, leaves_cons, leaves_add, ih, h.leaves_eq, add_add_add_comm]

/-- With copies, a workspace is left as it was. -/
theorem eq_of_copy (h : IsCut .copy E W R) : R = W := by
  induction h with
  | zero => rfl
  | cons h _ ih => rw [ih, h.eq_of_copy]

end IsCut

@[simp] theorem isCut_zero_iff : IsCut ρ 0 W R ↔ R = W := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact .refl R⟩
  generalize hE : (0 : Workspace α) = E at h
  induction h with
  | zero => rfl
  | cons h _ ih =>
    obtain ⟨rfl, rfl⟩ := add_eq_zero_iff.1 hE.symm
    rw [ih rfl, SyntacticObject.isCut_zero_iff.1 h]

/-- One term is removed from a workspace by removing it from one member. -/
theorem isCut_singleton_iff : IsCut ρ {x} W R ↔
    ∃ (T S : SyntacticObject α) (U : Workspace α),
      SyntacticObject.IsCut ρ {x} T S ∧ W = T ::ₘ U ∧ R = S ::ₘ U := by
  constructor
  · intro h
    generalize hE : ({x} : Workspace α) = E at h
    induction h with
    | zero => simp at hE
    | @cons F E W R T S h h' ih =>
      rcases add_eq_singleton hE.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨T', S', U, hr, rfl, rfl⟩ := ih rfl
        rw [SyntacticObject.isCut_zero_iff.1 h]
        exact ⟨T', S', T ::ₘ U, hr, Multiset.cons_swap .., Multiset.cons_swap ..⟩
      · rw [isCut_zero_iff.1 h']
        exact ⟨T, S, W, h, rfl, rfl⟩
  · rintro ⟨T, S, U, h, rfl, rfl⟩
    simpa using IsCut.cons h (.refl U)

/-- Two terms are removed from a workspace by removing them from two members or from one. -/
theorem isCut_pair_iff : IsCut ρ {x, y} W R ↔
    (∃ (T S T' S' : SyntacticObject α) (U : Workspace α), SyntacticObject.IsCut ρ {x} T S ∧
      SyntacticObject.IsCut ρ {y} T' S' ∧ W = T ::ₘ T' ::ₘ U ∧ R = S ::ₘ S' ::ₘ U) ∨
    ∃ (T S : SyntacticObject α) (U : Workspace α), SyntacticObject.IsCut ρ {x, y} T S ∧
      W = T ::ₘ U ∧ R = S ::ₘ U := by
  constructor
  · intro h
    generalize hE : ({x, y} : Workspace α) = E at h
    induction h with
    | zero => simp at hE
    | @cons F E W R T S h h' ih =>
      rcases add_eq_pair hE.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [SyntacticObject.isCut_zero_iff.1 h]
        rcases ih rfl with ⟨A, B, C, D, U, h₁, h₂, rfl, rfl⟩ | ⟨A, B, U, h₁, rfl, rfl⟩
        · refine .inl ⟨A, B, C, D, T ::ₘ U, h₁, h₂, ?_, ?_⟩
          · rw [Multiset.cons_swap T A, Multiset.cons_swap T C]
          · rw [Multiset.cons_swap T B, Multiset.cons_swap T D]
        · exact .inr ⟨A, B, T ::ₘ U, h₁, Multiset.cons_swap .., Multiset.cons_swap ..⟩
      · rw [isCut_zero_iff.1 h']
        exact .inr ⟨T, S, W, h, rfl, rfl⟩
      · obtain ⟨A, B, U, hr, rfl, rfl⟩ := isCut_singleton_iff.1 h'
        exact .inl ⟨T, S, A, B, U, h, hr, rfl, rfl⟩
      · obtain ⟨A, B, U, hr, rfl, rfl⟩ := isCut_singleton_iff.1 h'
        exact .inl ⟨A, B, T, S, U, hr, h, Multiset.cons_swap .., Multiset.cons_swap ..⟩
  · rintro (⟨T, S, T', S', U, h, h', rfl, rfl⟩ | ⟨T, S, U, h, rfl, rfl⟩)
    · simpa using IsCut.cons h (.cons h' (.refl U))
    · simpa using IsCut.cons h (.refl U)

/-! ### Merge -/

/-- `MergeStep ρ E V W` says that one application of Merge takes `V` to `W` and removes the
accessible terms `E`. The two objects merged are those of `E` and some whole members. -/
inductive MergeStep (ρ : Residue α) : Workspace α → Workspace α → Workspace α → Prop
  | merge {P E W R : Workspace α} {x y : SyntacticObject α} (hxy : P + E = {x, y})
    (h : IsCut ρ E W R) : MergeStep ρ E (P + W) ((x * y) ::ₘ R)

/-- External Merge replaces two members of a workspace by their Merge. -/
inductive ExternalMerge : Workspace α → Workspace α → Prop
  | merge (W : Workspace α) (x y : SyntacticObject α) :
    ExternalMerge (x ::ₘ y ::ₘ W) ((x * y) ::ₘ W)

/-- Internal Merge replaces a member of a workspace by the Merge of one of its accessible terms
with what is left when that term is removed. -/
inductive InternalMerge (ρ : Residue α) : Workspace α → Workspace α → Prop
  | merge (W : Workspace α) {x T R : SyntacticObject α} (h : SyntacticObject.IsCut ρ {x} T R) :
    InternalMerge ρ (T ::ₘ W) ((x * R) ::ₘ W)

/-- Sideward Merge removes one or two accessible terms from the members of a workspace and adds an
object they form. -/
inductive SidewardMerge (ρ : Residue α) : Workspace α → Workspace α → Prop
  /-- A term of one member merges with another member. -/
  | termMember (W : Workspace α) {x T R : SyntacticObject α} (y : SyntacticObject α)
    (h : SyntacticObject.IsCut ρ {x} T R) :
    SidewardMerge ρ (y ::ₘ T ::ₘ W) ((x * y) ::ₘ R ::ₘ W)
  /-- Terms of two members merge. -/
  | termTerm (W : Workspace α) {x y T R T' R' : SyntacticObject α}
    (h : SyntacticObject.IsCut ρ {x} T R) (h' : SyntacticObject.IsCut ρ {y} T' R') :
    SidewardMerge ρ (T ::ₘ T' ::ₘ W) ((x * y) ::ₘ R ::ₘ R' ::ₘ W)
  /-- Two disjoint terms of one member merge. -/
  | sameMember (W : Workspace α) {x y T R : SyntacticObject α}
    (h : SyntacticObject.IsCut ρ {x, y} T R) :
    SidewardMerge ρ (T ::ₘ W) ((x * y) ::ₘ R ::ₘ W)

namespace MergeStep

/-- Each accessible term that is removed adds a member, and the Merge takes one away. -/
theorem card_add_one (h : MergeStep ρ E V W) : W.card + 1 = V.card + E.card := by
  obtain @⟨P, E, W, R, x, y, hxy, h⟩ := h
  have := congrArg Multiset.card hxy
  rw [Multiset.card_add, Multiset.card_pair] at this
  rw [Multiset.card_cons, Multiset.card_add, h.card_eq]
  omega

/-- Merge keeps the leaves under deletion. -/
theorem leaves_eq (h : MergeStep .deletion E V W) : W.leaves = V.leaves := by
  obtain @⟨P, E, W, R, x, y, hxy, h⟩ := h
  have := congrArg leaves hxy
  rw [leaves_add, Multiset.insert_eq_cons, leaves_cons, leaves_singleton] at this
  rw [leaves_cons, leaves_mul, leaves_add, h.leaves_eq, ← add_assoc, this]

/-- Merge keeps every term with copies. -/
theorem terms_le (h : MergeStep .copy E V W) : V.terms ≤ W.terms := by
  obtain @⟨P, E, W, R, x, y, hxy, h⟩ := h
  have := (Multiset.le_add_right P E).trans hxy.le
  obtain ⟨Q, hQ⟩ := Multiset.le_iff_exists_add.1 this
  have := congrArg terms hQ
  simp only [terms, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind,
    Multiset.add_bind] at this
  rw [h.eq_of_copy, terms_cons, terms_mul, this]
  simp only [terms, Multiset.add_bind]
  exact add_le_add_left ((Multiset.le_add_right _ _).trans (Multiset.le_cons_self _ _)) _

end MergeStep

/-- An application of Merge that removes no accessible term is External Merge. -/
@[simp] theorem mergeStep_zero_iff : MergeStep ρ 0 V W ↔ ExternalMerge V W := by
  constructor
  · intro h
    generalize hE : (0 : Workspace α) = E at h
    obtain @⟨P, E, W, R, x, y, hxy, h⟩ := h
    subst hE
    obtain rfl := isCut_zero_iff.1 h
    rw [show P = {x, y} by simpa using hxy]
    simpa using ExternalMerge.merge R x y
  · rintro ⟨W, x, y⟩
    simpa using MergeStep.merge (ρ := ρ) (P := {x, y}) (add_zero _) (.refl W)

/-- An application of Merge that removes one accessible term merges it with another member. -/
theorem mergeStep_singleton_iff : MergeStep ρ {x} V W ↔
    ∃ (y T R : SyntacticObject α) (U : Workspace α),
      SyntacticObject.IsCut ρ {x} T R ∧ V = y ::ₘ T ::ₘ U ∧ W = (x * y) ::ₘ R ::ₘ U := by
  constructor
  · intro h
    generalize hE : ({x} : Workspace α) = E at h
    obtain @⟨P, E, W, R, a, b, hab, h⟩ := h
    subst hE
    obtain ⟨T, S, U, hr, rfl, rfl⟩ := isCut_singleton_iff.1 h
    rcases add_eq_pair hab with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simpa using congrArg Multiset.card h
    · simp at h
    · obtain rfl := Multiset.singleton_inj.1 h
      exact ⟨a, T, S, U, hr, Multiset.singleton_add .., by rw [mul_comm]⟩
    · obtain rfl := Multiset.singleton_inj.1 h
      exact ⟨b, T, S, U, hr, Multiset.singleton_add .., rfl⟩
  · rintro ⟨y, T, R, U, h, rfl, rfl⟩
    rw [← Multiset.singleton_add y]
    exact .merge (Multiset.pair_comm y x) (isCut_singleton_iff.2 ⟨T, R, U, h, rfl, rfl⟩)

/-- One application of Merge is External Merge or Sideward Merge. -/
theorem exists_mergeStep_iff :
    (∃ E, MergeStep ρ E V W) ↔ ExternalMerge V W ∨ SidewardMerge ρ V W := by
  constructor
  · rintro ⟨E, h⟩
    obtain @⟨P, _, W, R, x, y, hxy, hc⟩ := id h
    rcases add_eq_pair hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [zero_add]
      rcases isCut_pair_iff.1 hc with ⟨_, _, _, _, U, h₁, h₂, rfl, rfl⟩ | ⟨_, _, U, h₁, rfl, rfl⟩
      · exact .inr (.termTerm U h₁ h₂)
      · exact .inr (.sameMember U h₁)
    · exact .inl (mergeStep_zero_iff.1 h)
    all_goals
      obtain ⟨z, T, S, U, hr, hV, hW⟩ := mergeStep_singleton_iff.1 h
      rw [hV, hW]
      exact .inr (.termMember U z hr)
  · rintro (h | h)
    · exact ⟨0, mergeStep_zero_iff.2 h⟩
    · cases h with
      | termMember U y h => exact ⟨_, mergeStep_singleton_iff.2 ⟨y, _, _, U, h, rfl, rfl⟩⟩
      | termTerm U h h' =>
        rw [← zero_add (_ ::ₘ _ ::ₘ U)]
        exact ⟨_, .merge (zero_add _) (isCut_pair_iff.2 (.inl ⟨_, _, _, _, U, h, h', rfl, rfl⟩))⟩
      | sameMember U h =>
        rw [← zero_add (_ ::ₘ U)]
        exact ⟨_, .merge (zero_add _) (isCut_pair_iff.2 (.inr ⟨_, _, U, h, rfl, rfl⟩))⟩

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

theorem leaves_eq (h : ExternalMerge V W) : W.leaves = V.leaves :=
  (mergeStep_zero_iff.2 h).leaves_eq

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

/-- Internal Merge is the removal of an accessible term, which joins the workspace as a member,
followed by External Merge. -/
theorem exists_isCut_externalMerge (h : InternalMerge ρ V W) :
    ∃ (x : SyntacticObject α) (R : Workspace α), IsCut ρ {x} V R ∧ ExternalMerge (x ::ₘ R) W := by
  obtain @⟨W, x, T, R, h⟩ := h
  exact ⟨x, R ::ₘ W, isCut_singleton_iff.2 ⟨T, R, W, h, rfl, rfl⟩, .merge W x R⟩

theorem card_eq (h : InternalMerge ρ V W) : W.card = V.card := by
  cases h; simp

theorem leaves_eq (h : InternalMerge .deletion V W) : W.leaves = V.leaves := by
  obtain ⟨x, R, h, h'⟩ := h.exists_isCut_externalMerge
  rw [h'.leaves_eq, leaves_cons, h.leaves_eq, leaves_singleton]

theorem terms_le (h : InternalMerge .copy V W) : V.terms ≤ W.terms := by
  obtain ⟨x, R, h, h'⟩ := h.exists_isCut_externalMerge
  rw [← h.eq_of_copy]
  exact (terms_cons x R ▸ Multiset.le_add_left _ _).trans h'.terms_le

end InternalMerge

/-! ### Sideward Merge -/

namespace SidewardMerge

theorem leaves_eq (h : SidewardMerge .deletion V W) : W.leaves = V.leaves :=
  (exists_mergeStep_iff.2 (.inr h)).elim fun _ ↦ MergeStep.leaves_eq

end SidewardMerge

end Workspace

end Minimalist
