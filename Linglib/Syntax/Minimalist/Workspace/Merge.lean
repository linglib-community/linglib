/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Logic.Relation
public import Linglib.Syntax.Minimalist.Workspace.Cut

/-!
# Merge on workspaces

A workspace is a finite collection of syntactic objects in which an object may be repeated, a
forest of binary unordered trees. Merge acts on workspaces. It takes two objects out of a
workspace, adds the object they form, and keeps what is left. Each of the two is either a whole
member or an accessible term of a member.

Merge is defined for any residue `ρ`, which says what a term leaves in its place when it is removed.
It may leave nothing, a trace, or a copy of itself.

For every `ρ`, one application of Merge is External Merge, of two members, or Sideward Merge, which
removes at least one accessible term. Internal Merge, of an accessible term with what is left of
its member, takes two steps. The term is first taken out, and the two are then merged as members.
Merge keeps the leaves of a workspace when a removed term leaves nothing, and keeps every term when
it leaves a copy.

When the leaves are distinct tokens of lexical items, a term at two vertices is a copy. External
Merge makes none, and with copies every other step makes one that stays. Two tokens of one item are
a repetition. The map from tokens to items relabels the leaves and commutes with Merge, but it may
send a copy and a repetition to the same object.

The size of a workspace is measured by its members and its terms. Minimal Yield asks that an
operation add no member, lose no accessible term, and add exactly one term in all, where traces are
not counted. With traces, External Merge, Internal Merge, and the form of Sideward Merge that
removes one term satisfy it, and the other forms do not. Under deletion only External Merge adds a
term, and the other two are within the bounds.

## Main definitions

* `Minimalist.Workspace.MergeStep`: one application of Merge, with the accessible terms it removes.
* `Minimalist.Workspace.ExternalMerge`, `Minimalist.Workspace.InternalMerge`,
  `Minimalist.Workspace.SidewardMerge`: the cases of Merge.
* `Minimalist.Workspace.YieldBounds`, `Minimalist.Workspace.MinimalYield`: the conditions on the
  size of a workspace.

## Main results

* `Minimalist.Workspace.exists_mergeStep_iff`: one application of Merge is External Merge or
  Sideward Merge.
* `Minimalist.Workspace.InternalMerge.exists_isCut_externalMerge`: Internal Merge is the removal of
  a term followed by External Merge.
* `Minimalist.Workspace.MergeStep.leaves_eq`: Merge keeps the leaves under deletion.
* `Minimalist.Workspace.MergeStep.terms_le`: Merge keeps every term with copies.
* `Minimalist.Workspace.MergeStep.minimalYield_trace_iff`: with traces, an application of Merge
  satisfies Minimal Yield exactly when it removes at most one accessible term.
* `Minimalist.Workspace.reflTransGen_externalMerge_iff`: External Merge forms a workspace from
  some items exactly when they are its leaves.
* `Minimalist.Workspace.exists_nodup_externalMerge_iff`: External Merge forms a workspace from some
  distinct items exactly when no term is at two vertices of it.
* `Minimalist.Workspace.not_nodup_terms_of_copy`: with copies, any other step leaves a term at two
  vertices for good.
* `Minimalist.Workspace.MergeStep.map`, `Minimalist.Workspace.MergeStep.exists_of_map`: the
  applications of Merge to a relabelled workspace are the relabelled applications of Merge.

## Implementation notes

Which residue is the right one is contested. Marcolli, Chomsky, and Berwick define Merge with
deletion, and use traces, which they do not count among the leaves, at the interface with meaning.
Under the copy theory of movement the lower occurrence stays, and accounts of reconstruction such as
Keine and Bhatt's depend on it. The definitions here take the residue as an argument with no
default, and an account says which one it uses.

Marcolli, Chomsky, and Berwick define Merge as an operator on formal sums of workspaces, by a
coproduct. The relations here say which workspaces it gives, without multiplicities, and the
operator is `Workspace/MergeOperator.lean`.

A residue on the leaves before a relabelling and one on those after it agree when what a term leaves
is relabelled along with the term. Deletion always agrees with deletion, and copies with copies. Two
trace residues agree when the trace labels do.

## References

* [marcolli-chomsky-berwick-2025]
* [keine-bhatt-2025]
-/

@[expose] public section

namespace Minimalist

open Relation

variable {α : Type*}

namespace Workspace

open SyntacticObject

variable {ρ : Residue α} {E V W R : Workspace α} {x y : SyntacticObject α}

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

/-- Merge adds the leaves of the residues. -/
theorem leaves_add (h : MergeStep ρ E V W) : V.leaves + (E.map ρ.leaves).sum = W.leaves := by
  obtain @⟨P, E, W, R, x, y, hxy, h⟩ := h
  have := congrArg leaves hxy
  rw [Workspace.leaves_add, Multiset.insert_eq_cons, leaves_cons, leaves_singleton] at this
  rw [leaves_cons, leaves_mul, Workspace.leaves_add, add_assoc, h.leaves_add, ← add_assoc, this]

/-- Merge keeps the leaves under deletion. -/
theorem leaves_eq (h : MergeStep .deletion E V W) : W.leaves = V.leaves := by
  simpa using h.leaves_add.symm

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
    rcases Multiset.add_eq_pair hab with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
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
    rcases Multiset.add_eq_pair hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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

theorem exists_leaves_add (h : InternalMerge ρ V W) : ∃ x, V.leaves + ρ.leaves x = W.leaves := by
  obtain ⟨x, R, h, h'⟩ := h.exists_isCut_externalMerge
  exact ⟨x, by simpa [h'.leaves_eq] using h.leaves_add⟩

theorem leaves_eq (h : InternalMerge .deletion V W) : W.leaves = V.leaves := by
  obtain ⟨x, h⟩ := h.exists_leaves_add
  simpa using h.symm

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

/-! ### Distinct leaves -/

/-- No term of a workspace is at two vertices exactly when no leaf is. -/
theorem nodup_terms_iff : W.terms.Nodup ↔ W.leaves.Nodup := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons x W ih =>
    rw [terms_cons, leaves_cons, Multiset.nodup_add, Multiset.nodup_add, ih,
      SyntacticObject.nodup_terms_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    simp only [Multiset.disjoint_left, terms, leaves, Multiset.mem_bind, not_exists, not_and]
    refine ⟨fun h a ha y hy hay ↦ h (mem_leaves_iff.1 ha) y hy (mem_leaves_iff.1 hay),
      fun h z hz y hy hzy ↦ ?_⟩
    obtain ⟨a, ha⟩ := z.exists_mem_leaves
    exact h (Multiset.mem_of_le (leaves_mono hz) ha) y hy (Multiset.mem_of_le (leaves_mono hzy) ha)

/-- External Merge forms a workspace from some distinct items exactly when no term is at two
vertices of it. -/
theorem exists_nodup_externalMerge_iff :
    (∃ s : Multiset α, s.Nodup ∧ ReflTransGen ExternalMerge (s.map leaf) W) ↔ W.terms.Nodup := by
  simp only [reflTransGen_externalMerge_iff, nodup_terms_iff]
  exact ⟨fun ⟨_, h, e⟩ ↦ e ▸ h, fun h ↦ ⟨_, h, rfl⟩⟩

/-- Merge keeps distinct leaves distinct exactly when the leaves of the residues are distinct and
new. -/
theorem MergeStep.nodup_leaves_iff (h : MergeStep ρ E V W) (hV : V.leaves.Nodup) :
    W.leaves.Nodup ↔ (E.map ρ.leaves).sum.Nodup ∧ Disjoint V.leaves (E.map ρ.leaves).sum := by
  rw [← h.leaves_add, Multiset.nodup_add, and_iff_right hV]

private theorem MergeStep.mem_leaves (h : MergeStep ρ E V W) (hx : x ∈ E) {a : α}
    (ha : a ∈ x.leaves) : a ∈ V.leaves := by
  obtain @⟨P, E, W, R, p, q, hxy, h⟩ := h
  rw [Workspace.leaves_add, Multiset.mem_add]; right
  clear hxy
  induction h with
  | zero => simp at hx
  | cons h _ ih =>
    rw [leaves_cons, Multiset.mem_add]
    exact (Multiset.mem_add.1 hx).imp
      (fun hx ↦ Multiset.mem_of_le (leaves_mono (h.lt_of_mem hx).le) ha) ih

/-- With copies, an application of Merge keeps distinct leaves distinct exactly when it removes no
accessible term. -/
theorem MergeStep.nodup_leaves_copy_iff (h : MergeStep .copy E V W) (hV : V.leaves.Nodup) :
    W.leaves.Nodup ↔ E = 0 := by
  rw [h.nodup_leaves_iff hV]
  refine ⟨fun ⟨_, hd⟩ ↦ Multiset.eq_zero_of_forall_notMem fun x hx ↦ ?_,
    by rintro rfl; simp [Multiset.disjoint_left]⟩
  obtain ⟨a, ha⟩ := x.exists_mem_leaves
  refine Multiset.disjoint_left.1 hd (h.mem_leaves hx ha) ?_
  obtain ⟨E, rfl⟩ := Multiset.exists_cons_of_mem hx
  simp [ha]

theorem InternalMerge.not_nodup_leaves_copy (h : InternalMerge .copy V W) :
    ¬ W.leaves.Nodup := by
  obtain @⟨W, x, T, R, h⟩ := h
  obtain ⟨hx, rfl⟩ := isCut_copy_singleton_iff.1 h
  rw [leaves_cons, leaves_mul, Multiset.nodup_add, Multiset.nodup_add]
  exact fun hn ↦ not_disjoint_leaves le_rfl hx.le hn.1.2.2

/-- Under deletion no term is ever at two vertices of a workspace formed from distinct items. -/
theorem nodup_terms_of_deletion {s : Multiset α} (hs : s.Nodup)
    (h : ReflTransGen (fun V W ↦ (∃ E, MergeStep .deletion E V W) ∨ InternalMerge .deletion V W)
      (s.map leaf) W) : W.terms.Nodup := by
  have : W.leaves = s := by
    induction h with
    | refl => simp
    | tail _ h ih => exact (h.elim (fun ⟨_, h⟩ ↦ h.leaves_eq) InternalMerge.leaves_eq).trans ih
  rwa [nodup_terms_iff, this]

private theorem terms_le_of_copy
    (h : ReflTransGen (fun V W ↦ (∃ E, MergeStep .copy E V W) ∨ InternalMerge .copy V W) V W) :
    V.terms ≤ W.terms := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (h.elim (fun ⟨_, h⟩ ↦ h.terms_le) InternalMerge.terms_le)

/-- With copies, a step other than External Merge leaves a term at two vertices for good. -/
theorem not_nodup_terms_of_copy {X : Workspace α}
    (h₁ : (∃ E, MergeStep .copy E V W) ∨ InternalMerge .copy V W) (hV : ¬ ExternalMerge V W)
    (h₂ : ReflTransGen (fun V W ↦ (∃ E, MergeStep .copy E V W) ∨ InternalMerge .copy V W) W X) :
    ¬ X.terms.Nodup := fun hX ↦ by
  have hW := Multiset.nodup_of_le (terms_le_of_copy h₂) hX
  have hV' := Multiset.nodup_of_le (terms_le_of_copy (.single h₁)) hW
  rw [nodup_terms_iff] at hW hV'
  rcases h₁ with ⟨E, h⟩ | h
  · obtain rfl := (h.nodup_leaves_copy_iff hV').1 hW
    exact hV (mergeStep_zero_iff.1 h)
  · exact h.not_nodup_leaves_copy hW

/-! ### Relabelling -/

section Relabel

variable {β : Type*} {f : α → β} {σ : Residue β}

private theorem exists_of_map_eq_cons {γ δ : Type*} {g : γ → δ} {s : Multiset γ} {c : δ}
    {t : Multiset δ} (h : s.map g = c ::ₘ t) : ∃ a u, s = a ::ₘ u ∧ g a = c ∧ u.map g = t := by
  classical
  obtain ⟨a, ha, rfl, rfl⟩ := (Multiset.map_eq_cons ..).2 h
  exact ⟨a, s.erase a, (Multiset.cons_erase ha).symm, rfl, rfl⟩

private theorem exists_of_map_eq_add {γ δ : Type*} {g : γ → δ} {s : Multiset γ} {p t : Multiset δ}
    (h : s.map g = p + t) : ∃ q u, s = q + u ∧ q.map g = p ∧ u.map g = t := by
  induction p using Multiset.induction_on generalizing s with
  | empty => exact ⟨0, s, by simp, rfl, by simpa using h⟩
  | cons c p ih =>
    rw [Multiset.cons_add] at h
    obtain ⟨a, u, rfl, rfl, hu⟩ := exists_of_map_eq_cons h
    obtain ⟨q, v, rfl, rfl, rfl⟩ := ih hu
    exact ⟨a ::ₘ q, v, by simp, by simp, rfl⟩

variable (hn : ∀ x, σ (FreeCommMagma.map f x) = WithOne.mapMulHom (FreeCommMagma.map f) (ρ x))
include hn

theorem IsCut.map (h : IsCut ρ E W R) :
    IsCut σ (E.map (FreeCommMagma.map f)) (W.map (FreeCommMagma.map f))
      (R.map (FreeCommMagma.map f)) := by
  induction h with
  | zero => exact .zero
  | cons h _ ih => simpa using IsCut.cons (h.map hn) ih

theorem IsCut.exists_of_map {V' E' R' : Workspace β}
    (h : IsCut σ E' V' R') : ∀ W : Workspace α, V' = W.map (FreeCommMagma.map f) →
    ∃ E R, IsCut ρ E W R ∧ E.map (FreeCommMagma.map f) = E' ∧ R.map (FreeCommMagma.map f) = R' := by
  induction h with
  | zero => intro W h; obtain rfl := Multiset.map_eq_zero.1 h.symm; exact ⟨0, 0, .zero, rfl, rfl⟩
  | @cons F E V' R' T' S' h _ ih =>
    intro W hW
    obtain ⟨T, U, rfl, rfl, rfl⟩ := exists_of_map_eq_cons hW.symm
    obtain ⟨F₁, S, h₁, rfl, rfl⟩ := h.exists_of_map hn
    obtain ⟨E₁, R₁, h₂, rfl, rfl⟩ := ih U rfl
    exact ⟨F₁ + E₁, S ::ₘ R₁, .cons h₁ h₂, by simp, by simp⟩

/-- Relabelling leaves commutes with Merge, for residues that agree. -/
theorem MergeStep.map (h : MergeStep ρ E V W) :
    MergeStep σ (E.map (FreeCommMagma.map f)) (V.map (FreeCommMagma.map f))
      (W.map (FreeCommMagma.map f)) := by
  obtain @⟨P, E, W, R, x, y, hxy, h⟩ := h
  have := MergeStep.merge (ρ := σ) (P := P.map (FreeCommMagma.map f)) (x := FreeCommMagma.map f x)
    (y := FreeCommMagma.map f y) (by rw [← Multiset.map_add, hxy]; simp) (h.map hn)
  simpa using this

/-- Relabelling leaves commutes with Internal Merge, for residues that agree. -/
theorem InternalMerge.map (h : InternalMerge ρ V W) :
    InternalMerge σ (V.map (FreeCommMagma.map f)) (W.map (FreeCommMagma.map f)) := by
  obtain @⟨W, x, T, R, h⟩ := h
  simpa using InternalMerge.merge (W.map (FreeCommMagma.map f)) (by simpa using h.map hn)

/-- An application of Merge to a relabelled workspace relabels one to the workspace. -/
theorem MergeStep.exists_of_map {E' W' : Workspace β}
    (h : MergeStep σ E' (V.map (FreeCommMagma.map f)) W') :
    ∃ E W, MergeStep ρ E V W ∧ E.map (FreeCommMagma.map f) = E' ∧
      W.map (FreeCommMagma.map f) = W' := by
  generalize hV : V.map (FreeCommMagma.map f) = V' at h
  obtain @⟨P', E', U', R', x', y', hxy, h⟩ := h
  obtain ⟨P, U, rfl, rfl, rfl⟩ := exists_of_map_eq_add hV
  obtain ⟨E, R, h₁, rfl, rfl⟩ := h.exists_of_map hn U rfl
  have hxy' : (P + E).map (FreeCommMagma.map f) = x' ::ₘ y' ::ₘ 0 := by
    rw [Multiset.map_add]; exact hxy
  obtain ⟨x, Q, hPE, rfl, hQ⟩ := exists_of_map_eq_cons hxy'
  obtain ⟨y, Z, rfl, rfl, hZ⟩ := exists_of_map_eq_cons hQ
  obtain rfl := Multiset.map_eq_zero.1 hZ
  exact ⟨E, (x * y) ::ₘ R, .merge (hPE.trans rfl) h₁, rfl, by simp⟩

/-- Internal Merge in a relabelled workspace relabels Internal Merge in the workspace. -/
theorem InternalMerge.exists_of_map {W' : Workspace β}
    (h : InternalMerge σ (V.map (FreeCommMagma.map f)) W') :
    ∃ W, InternalMerge ρ V W ∧ W.map (FreeCommMagma.map f) = W' := by
  generalize hV : V.map (FreeCommMagma.map f) = V' at h
  obtain @⟨U', x', T', R', h⟩ := h
  obtain ⟨T, U, rfl, rfl, rfl⟩ := exists_of_map_eq_cons hV
  obtain ⟨F, R, h₁, hF, rfl⟩ := h.exists_of_map hn
  obtain ⟨x, rfl, rfl⟩ := Multiset.map_eq_singleton.1 hF
  exact ⟨_, .merge U h₁, by simp⟩

end Relabel

/-! ### The size of a workspace -/

section Size

variable (t : α → Prop) [DecidablePred t]

/-- The number of terms of a workspace, where the leaves in `t` are traces and do not count. -/
def size (W : Workspace α) : ℕ := W.terms.card - W.leaves.countP t

/-- The number of accessible terms of a workspace, which are its terms without its members. -/
def accessible (W : Workspace α) : ℕ := size t W - W.card

/-- The two bounds on a change of a workspace that Minimal Yield balances. -/
structure YieldBounds (V W : Workspace α) : Prop where
  /-- No divergence: the number of members does not grow. -/
  card_le : W.card ≤ V.card
  /-- No information loss: the number of accessible terms does not fall. -/
  accessible_le : accessible t V ≤ accessible t W

/-- The Minimal Yield principle ([marcolli-chomsky-berwick-2025], Definition 1.6.1): within the two
bounds, the number of terms grows by exactly one. -/
structure MinimalYield (V W : Workspace α) : Prop extends YieldBounds t V W where
  size_eq : size t W = size t V + 1

variable {t}

theorem size_add_card (W : Workspace α) :
    size t W + W.leaves.countP t + W.card = 2 * W.leaves.card := by
  have h₁ := card_terms_add_card W
  have h₂ := card_le_card_terms W
  have h₃ := W.leaves.countP_le_card t
  unfold size
  omega

theorem yieldBounds_of_leaves_eq (h : W.leaves = V.leaves) (hc : W.card ≤ V.card) :
    YieldBounds t V W := by
  have h₁ := size_add_card (t := t) V
  have h₂ := size_add_card (t := t) W
  rw [h] at h₂
  exact ⟨hc, by unfold accessible; omega⟩

/-- Under deletion, an application of Merge is within the bounds exactly when it removes at most
one accessible term. -/
theorem MergeStep.yieldBounds_iff (h : MergeStep .deletion E V W) :
    YieldBounds t V W ↔ E.card ≤ 1 := by
  have := h.card_add_one
  exact ⟨fun h' ↦ by have := h'.card_le; omega,
    fun hE ↦ yieldBounds_of_leaves_eq h.leaves_eq (by omega)⟩

/-- Under deletion, only External Merge satisfies Minimal Yield. -/
theorem MergeStep.minimalYield_deletion_iff (h : MergeStep .deletion E V W) :
    MinimalYield t V W ↔ E = 0 := by
  have h₁ := h.card_add_one
  have h₂ := size_add_card (t := t) V
  have h₃ := size_add_card (t := t) W
  rw [h.leaves_eq] at h₃
  rw [← Multiset.card_eq_zero]
  exact ⟨fun h' ↦ by have := h'.size_eq; omega,
    fun hE ↦ ⟨h.yieldBounds_iff.2 (by omega), by omega⟩⟩

private theorem card_sum_trace {l : SyntacticObject α → α} (hl : ∀ x, t (l x))
    (E : Workspace α) : (E.map (Residue.trace l).leaves).sum.card = E.card ∧
      (E.map (Residue.trace l).leaves).sum.countP t = E.card := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons x E ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_add, Multiset.countP_add, ih.1, ih.2,
      Residue.leaves_trace, ← Multiset.cons_zero, Multiset.countP_cons_of_pos 0 (hl x)]
    simp [add_comm]

/-- With traces, an application of Merge satisfies Minimal Yield exactly when it removes at most
one accessible term. -/
theorem MergeStep.minimalYield_trace_iff {l : SyntacticObject α → α} (hl : ∀ x, t (l x))
    (h : MergeStep (.trace l) E V W) : MinimalYield t V W ↔ E.card ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := card_sum_trace hl E
  have h₃ := h.card_add_one
  have h₄ := size_add_card (t := t) V
  have h₅ := size_add_card (t := t) W
  rw [← h.leaves_add, Multiset.countP_add, Multiset.card_add, h₁, h₂] at h₅
  exact ⟨fun h' ↦ by have := h'.card_le; omega,
    fun hE ↦ ⟨⟨by omega, by unfold accessible; omega⟩, by omega⟩⟩

theorem InternalMerge.yieldBounds (h : InternalMerge .deletion V W) : YieldBounds t V W :=
  yieldBounds_of_leaves_eq h.leaves_eq h.card_eq.le

/-- With traces, Internal Merge satisfies Minimal Yield. -/
theorem InternalMerge.minimalYield {l : SyntacticObject α → α} (hl : ∀ x, t (l x))
    (h : InternalMerge (.trace l) V W) : MinimalYield t V W := by
  obtain ⟨x, hx⟩ := h.exists_leaves_add
  have h₁ := h.card_eq
  have h₂ := size_add_card (t := t) V
  have h₃ := size_add_card (t := t) W
  rw [← hx, Multiset.countP_add, Multiset.card_add, Residue.leaves_trace, ← Multiset.cons_zero,
    Multiset.countP_cons_of_pos 0 (hl x), Multiset.card_cons, Multiset.countP_zero,
    Multiset.card_zero] at h₃
  exact ⟨⟨h₁.le, by unfold accessible; omega⟩, by omega⟩

end Size

end Workspace

end Minimalist
