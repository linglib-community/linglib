/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.Algebra.Order.Monoid.Multiset
public import Mathlib.Data.Multiset.Bind
public import Linglib.Core.Algebra.Group.WithOne
public import Linglib.Core.Data.Multiset
public import Linglib.Syntax.Minimalist.SyntacticObject.Term

/-!
# Cuts of a syntactic object

A workspace is a finite collection of syntactic objects in which an object may be repeated, a
forest of binary unordered trees. What Merge can take out of an object of a workspace is described
by the cuts of the object. A cut is the object with some of its vertices marked, no one below
another, each mark a leaf that carries the term found there.

What is left of the object depends on what a removed term leaves in its place, which is a parameter
`ρ` here. If it leaves nothing, its sister replaces their mother. It may also leave a trace, or a
copy of itself, and with copies the object is left as it was. In each case what is left is the image
of the cut under a homomorphism, the one that sends a mark on `x` to `ρ x`.

An object that occurs twice in another can be removed in two ways. The list of the cuts of an object
records each way once, and is defined by recursion. At the Merge of two objects, each daughter is
cut or is removed whole, and the choices for the two are independent. A mark is never removed, so
the recursion applies to an object that has already been cut. The list takes the label of a mark to
be any function of the term removed.

## Main definitions

* `Minimalist.Workspace`: the workspaces on some leaves.
* `Minimalist.Residue`: what a removed term leaves in its place, with the cases
  `Minimalist.Residue.deletion`, `Minimalist.Residue.trace`, and `Minimalist.Residue.copy`.
* `Minimalist.Cut`: an object with some of its vertices marked.
* `Minimalist.Cut.whole`, `Minimalist.Cut.removed`, `Minimalist.Cut.remainder`: the object cut, the
  terms removed, and what is left.
* `Minimalist.SyntacticObject.IsCut`, `Minimalist.Workspace.IsCut`: what is left of an object, or of
  a workspace, when some accessible terms are removed.
* `Minimalist.SyntacticObject.cuts`: the list of the cuts of an object, each with the terms removed.

## Main results

* `Minimalist.Cut.eq_remainder`: a homomorphism that keeps the unmarked leaves is the remainder for
  some residue.
* `Minimalist.SyntacticObject.exists_isCut_singleton_iff`: the terms that can be removed alone from
  an object are its accessible terms, for every residue.
* `Minimalist.SyntacticObject.mem_cuts_none_iff`: the list of the cuts of an object has each of its
  cuts other than a mark.

## Implementation notes

In the quotient by contraction of Marcolli, Chomsky, and Berwick, a trace is a leaf labeled by the
term removed. What is left is then a cut, and an object on more leaves than the one that was cut. So
that Merge can apply again to the result, a trace left by a residue is one of the leaves given at
the start, and the map from a term to its trace is an argument.

They have a third version, in which the mother of a removed term stays with one daughter. It has no
counterpart here, where an object is a leaf or the Merge of two.

An object that occurs twice in another may leave different objects when it is removed, so what is
left is a relation and not a function.

What is left of an object is an element of `WithOne (SyntacticObject α)`, with `1` for nothing, so
that `1 * y = y` says that a sister replaces its mother. A residue applies to accessible terms
only. A whole member that merges leaves nothing behind, and a member that is cut leaves something.

## References

* [marcolli-chomsky-berwick-2025]
* [bekki-2026]
-/

@[expose] public section

namespace Minimalist

variable {α : Type*}

/-- The workspaces on the leaves `α`, the multisets of syntactic objects. -/
abbrev Workspace (α : Type*) := Multiset (SyntacticObject α)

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

/-- A removed term `x` leaves a trace, the leaf `l x`. -/
def trace (l : SyntacticObject α → α) : Residue α :=
  fun x ↦ (SyntacticObject.leaf (l x) : SyntacticObject α)

/-- A removed term leaves a copy of itself. -/
def copy : Residue α := fun x ↦ x

@[simp] theorem deletion_apply (x : SyntacticObject α) : deletion x = 1 := rfl

@[simp] theorem trace_apply (l : SyntacticObject α → α) (x : SyntacticObject α) :
    trace l x = (SyntacticObject.leaf (l x) : SyntacticObject α) := rfl

@[simp] theorem copy_apply (x : SyntacticObject α) : copy x = x := rfl

/-- The leaves of what a term leaves in its place. -/
def leaves (ρ : Residue α) (x : SyntacticObject α) : Multiset α :=
  (WithOne.lift SyntacticObject.leavesHom (ρ x)).toAdd

@[simp] theorem leaves_deletion (x : SyntacticObject α) : deletion.leaves x = 0 := rfl

@[simp] theorem leaves_trace (l : SyntacticObject α → α) (x : SyntacticObject α) :
    (trace l).leaves x = {l x} := rfl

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
that carries the term found there. It is the quotient by contraction of
[marcolli-chomsky-berwick-2025], Definition 1.2.4, in which each term that is removed is contracted
to a leaf labeled by it, its trace. -/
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
    obtain ⟨h₁, h₂⟩ := add_eq_zero.1 ((removed_mul u v).symm.trans h)
    rw [map_mul, map_mul, hu h₁, hv h₂, WithOne.coe_mul]

/-- The cut of an object that marks nothing. -/
protected def none : SyntacticObject α →ₙ* Cut α := FreeCommMagma.map .inl

@[simp] theorem whole_none (x : SyntacticObject α) : whole (Cut.none x) = x := by
  induction x using FreeCommMagma.inductionOn with
  | of a => rfl
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

@[simp] theorem removed_none (x : SyntacticObject α) : removed (Cut.none x) = 0 := by
  induction x using FreeCommMagma.inductionOn with
  | of a => rfl
  | mul x y hx hy => rw [map_mul, removed_mul, hx, hy, add_zero]

@[simp] theorem remainder_none (x : SyntacticObject α) : remainder ρ (Cut.none x) = x := by
  rw [remainder_of_removed_eq_zero (removed_none x), whole_none]

theorem none_ne_mark (x y : SyntacticObject α) : Cut.none x ≠ mark y := fun h ↦ by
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

theorem le_whole_of_mem_removed (h : x ∈ u.removed) : x ≤ whole u := by
  induction u using FreeCommMagma.inductionOn with
  | of a =>
    cases a with
    | inl a => simp at h
    | inr y => exact (Multiset.mem_singleton.1 h).le
  | mul u v hu hv =>
    rw [removed_mul, Multiset.mem_add] at h
    rw [map_mul]
    exact h.elim (fun h ↦ (hu h).trans (left_lt_mul _ _).le)
      fun h ↦ (hv h).trans (right_lt_mul _ _).le

section Relabel

variable {β : Type*} {f : α → β} {σ : Residue β}

/-- The cut of a relabelled object at the same vertices. -/
private abbrev relabel (f : α → β) : Cut α →ₙ* Cut β :=
  FreeCommMagma.map (Sum.map f (FreeCommMagma.map f))

private theorem whole_relabel (u : Cut α) : whole (relabel f u) = FreeCommMagma.map f (whole u) :=
  DFunLike.congr_fun (f := whole.comp (relabel f)) (g := (FreeCommMagma.map f).comp whole)
    (FreeCommMagma.hom_ext fun a ↦ by cases a <;> rfl) u

private theorem remainder_relabel
    (h : ∀ x, σ (FreeCommMagma.map f x) = WithOne.mapMulHom (FreeCommMagma.map f) (ρ x))
    (u : Cut α) :
    remainder σ (relabel f u) = WithOne.mapMulHom (FreeCommMagma.map f) (remainder ρ u) := by
  induction u using FreeCommMagma.inductionOn with
  | of a => cases a with
    | inl a => rfl
    | inr x => exact h x
  | mul u v hu hv =>
    rw [map_mul, map_mul, map_mul, hu, hv, map_mul]

private theorem removed_relabel (u : Cut α) :
    removed (relabel f u) = (removed u).map (FreeCommMagma.map f) := by
  induction u using FreeCommMagma.inductionOn with
  | of a => cases a <;> rfl
  | mul u v hu hv => rw [map_mul, removed_mul, removed_mul, Multiset.map_add, hu, hv]

/-- A cut of a relabelled object is a relabelled cut. -/
private theorem exists_relabel_eq (v : Cut β) : ∀ T : SyntacticObject α,
    whole v = FreeCommMagma.map f T → ∃ u : Cut α, whole u = T ∧ relabel f u = v := by
  induction v using FreeCommMagma.inductionOn with
  | of a =>
    intro T h
    cases a with
    | inr y => exact ⟨mark T, rfl, congrArg (fun z ↦ (mark z : Cut β)) h.symm⟩
    | inl b =>
      induction T using FreeCommMagma.inductionOn with
      | of a => exact ⟨.of (.inl a), rfl,
          congrArg (fun z ↦ (FreeCommMagma.of (.inl z) : Cut β))
            (FreeCommMagma.of_injective h.symm)⟩
      | mul l r => exact absurd h (by rw [map_mul]; exact FreeCommMagma.of_ne_mul _ _ _)
  | mul v w hv hw =>
    intro T h
    induction T using FreeCommMagma.inductionOn with
    | of a => exact absurd h.symm (by rw [map_mul]; exact FreeCommMagma.of_ne_mul _ _ _)
    | mul l r =>
      rw [map_mul, map_mul, FreeCommMagma.mul_eq_mul_iff] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨u, rfl, rfl⟩ := hv l h₁
        obtain ⟨u', rfl, rfl⟩ := hw r h₂
        exact ⟨u * u', map_mul .., map_mul ..⟩
      · obtain ⟨u, rfl, rfl⟩ := hv r h₁
        obtain ⟨u', rfl, rfl⟩ := hw l h₂
        exact ⟨u * u', (map_mul ..).trans (mul_comm _ _), map_mul ..⟩

private theorem relabel_ne_mark {u : Cut α} (h : ∀ y, u ≠ mark y) (y : SyntacticObject β) :
    relabel f u ≠ mark y := by
  induction u using FreeCommMagma.inductionOn with
  | of a => cases a with
    | inl a => exact fun h ↦ by simpa using congrArg removed h
    | inr x => exact absurd rfl (h x)
  | mul u v => rw [map_mul]; exact mul_ne_mark _ _ _

end Relabel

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

namespace IsCut

/-- The terms removed from an object are accessible. -/
theorem lt_of_mem (h : IsCut ρ F T R) (hx : x ∈ F) : x < T := by
  obtain ⟨u, hu, rfl, rfl, _⟩ := h
  induction u using FreeCommMagma.inductionOn with
  | of a =>
    cases a with
    | inl a => simp at hx
    | inr y => exact absurd rfl (hu y)
  | mul u v _ _ =>
    rw [Cut.removed_mul, Multiset.mem_add] at hx
    rw [map_mul, lt_mul]
    exact hx.imp Cut.le_whole_of_mem_removed Cut.le_whole_of_mem_removed

/-- A daughter is removed from an object, and its residue merges with its sister. -/
theorem of_mul_eq {y : SyntacticObject α} (h : ρ x * y = R) : IsCut ρ {x} (x * y) R :=
  ⟨.mark x * Cut.none y, Cut.mul_ne_mark _ _, by simp, by simp, by simpa using h⟩

/-- Terms removed from a daughter are removed from the object, and the other daughter stays. -/
theorem mul_right (h : IsCut ρ F T R) (y : SyntacticObject α) : IsCut ρ F (T * y) (R * y) := by
  obtain ⟨u, _, hF, hT, hR⟩ := h
  exact ⟨u * Cut.none y, Cut.mul_ne_mark _ _, by simp [hF], by simp [hT], by simp [hR]⟩

end IsCut

/-- Whatever a removed term leaves, the terms that can be removed alone from an object are its
accessible terms. -/
theorem exists_isCut_singleton_iff : (∃ R, IsCut ρ {x} T R) ↔ x < T := by
  refine ⟨fun ⟨_, h⟩ ↦ h.lt_of_mem (Multiset.mem_singleton_self x), fun h ↦ ?_⟩
  have sister (y : SyntacticObject α) : ∃ R, IsCut ρ {x} (x * y) R := by
    cases hx : ρ x using WithOne.cases_on with
    | one => exact ⟨y, .of_mul_eq (by rw [hx, one_mul])⟩
    | coe z => exact ⟨z * y, .of_mul_eq (by rw [hx, WithOne.coe_mul])⟩
  induction T using FreeCommMagma.inductionOn with
  | of a => exact absurd h not_lt_of
  | mul l r hl hr =>
    rcases lt_mul.1 h with h | h
    · rcases h.eq_or_lt with rfl | h
      · exact sister r
      · exact (hl h).imp' (· * r) fun _ h ↦ h.mul_right r
    · rw [mul_comm]
      rcases h.eq_or_lt with rfl | h
      · exact sister l
      · exact (hr h).imp' (· * l) fun _ h ↦ h.mul_right l

namespace IsCut

theorem leaves_add (h : IsCut ρ F T R) :
    T.leaves + (F.map ρ.leaves).sum = F.leaves + R.leaves := by
  obtain ⟨u, _, rfl, rfl, hR⟩ := h
  rw [Cut.leaves_whole_add, hR]
  rfl

/-- Deletion keeps the leaves. -/
theorem leaves_eq (h : IsCut .deletion F T R) : T.leaves = F.leaves + R.leaves := by
  simpa using h.leaves_add

/-- Deletion never removes all the leaves, so the two daughters of an object are not both removed
from it. -/
theorem leaves_lt (h : IsCut .deletion F T R) : F.leaves.card < T.leaves.card := by
  rw [h.leaves_eq, Multiset.card_add]
  exact Nat.lt_add_of_pos_right R.card_leaves_pos

/-- With copies, an object is left as it was. -/
theorem eq_of_copy (h : IsCut .copy F T R) : R = T := by
  obtain ⟨u, _, _, rfl, hR⟩ := h
  exact (WithOne.coe_inj.1 ((Cut.remainder_copy u).symm.trans hR)).symm

end IsCut

/-- Under deletion, the sister of a daughter that is removed takes the place of their mother. -/
theorem isCut_deletion_mul (x y : SyntacticObject α) : IsCut .deletion {x} (x * y) y :=
  .of_mul_eq (one_mul _)

/-- With copies, removing one term leaves the object as it was. -/
@[simp] theorem isCut_copy_singleton_iff : IsCut .copy {x} T R ↔ x < T ∧ R = T := by
  refine ⟨fun h ↦ ⟨exists_isCut_singleton_iff.1 ⟨R, h⟩, h.eq_of_copy⟩, ?_⟩
  rintro ⟨h, rfl⟩
  obtain ⟨S, h⟩ := exists_isCut_singleton_iff.2 h
  exact h.eq_of_copy ▸ h

section Relabel

variable {β : Type*} {f : α → β} {σ : Residue β}
  (hn : ∀ x, σ (FreeCommMagma.map f x) = WithOne.mapMulHom (FreeCommMagma.map f) (ρ x))
include hn

/-- Relabelling leaves commutes with the removal of terms, for residues that agree. -/
theorem IsCut.map (h : IsCut ρ F T R) :
    IsCut σ (F.map (FreeCommMagma.map f)) (FreeCommMagma.map f T) (FreeCommMagma.map f R) := by
  obtain ⟨u, hu, rfl, rfl, hR⟩ := h
  exact ⟨Cut.relabel f u, Cut.relabel_ne_mark hu, Cut.removed_relabel u, Cut.whole_relabel u, by
    rw [Cut.remainder_relabel hn, hR]; rfl⟩

/-- A removal from a relabelled object relabels a removal from the object. -/
theorem IsCut.exists_of_map {F' : Workspace β} {R' : SyntacticObject β}
    (h : IsCut σ F' (FreeCommMagma.map f T) R') :
    ∃ F R, IsCut ρ F T R ∧ F.map (FreeCommMagma.map f) = F' ∧ FreeCommMagma.map f R = R' := by
  obtain ⟨v, hv, rfl, hT, hR⟩ := h
  obtain ⟨u, rfl, rfl⟩ := v.exists_relabel_eq T hT
  rw [Cut.remainder_relabel hn] at hR
  cases hr : Cut.remainder ρ u using WithOne.cases_on with
  | one => rw [hr] at hR; exact absurd hR WithOne.one_ne_coe
  | coe R =>
    rw [hr, WithOne.mapMulHom_coe, WithOne.coe_inj] at hR
    exact ⟨_, R, ⟨u, fun y e ↦ hv _ (by rw [e]; rfl), rfl, rfl, hr⟩,
      (Cut.removed_relabel u).symm, hR⟩

end Relabel

/-! ### The list of cuts -/

section Cuts

variable {ι : Type*} (l : SyntacticObject (α ⊕ ι) → ι)

/-- The removal of a whole object, which leaves a mark. A mark is not removed. -/
def rootCut : SyntacticObject (α ⊕ ι) → Multiset (Workspace (α ⊕ ι) × SyntacticObject (α ⊕ ι)) :=
  FreeCommMagma.elim
    (Sum.elim (fun a ↦ {({leaf (.inl a)}, leaf (.inr (l (leaf (.inl a)))))}) fun _ ↦ 0)
    (fun x y _ _ ↦ {({x * y}, leaf (.inr (l (x * y))))}) fun x y _ _ ↦ by rw [mul_comm]

/-- Cuts of two objects, put together into cuts of their Merge. -/
def mulCuts (s t : Multiset (Workspace α × SyntacticObject α)) :
    Multiset (Workspace α × SyntacticObject α) :=
  (s ×ˢ t).map fun p ↦ (p.1.1 + p.2.1, p.1.2 * p.2.2)

theorem mulCuts_comm (s t : Multiset (Workspace α × SyntacticObject α)) :
    mulCuts s t = mulCuts t s := by
  unfold mulCuts
  rw [← Multiset.map_swap_product, Multiset.map_map]
  exact Multiset.map_congr rfl fun p _ ↦ by simp [add_comm, mul_comm]

theorem mem_mulCuts {s t : Multiset (Workspace α × SyntacticObject α)} :
    (F, R) ∈ mulCuts s t ↔
      ∃ F₁ R₁ F₂ R₂, (F₁, R₁) ∈ s ∧ (F₂, R₂) ∈ t ∧ F₁ + F₂ = F ∧ R₁ * R₂ = R := by
  simp [mulCuts, and_assoc]

/-- The cuts of an object, each with the terms it removes. A term that is removed leaves the mark
labeled by `l`. The object itself is not removed. -/
def cuts : SyntacticObject (α ⊕ ι) → Multiset (Workspace (α ⊕ ι) × SyntacticObject (α ⊕ ι)) :=
  FreeCommMagma.elim (fun a ↦ {(0, leaf a)})
    (fun x y s t ↦ mulCuts (rootCut l x + s) (rootCut l y + t)) fun _ _ _ _ ↦ mulCuts_comm _ _

/-- The cuts of an object that is a daughter, which may itself be removed. -/
def daughterCuts (T : SyntacticObject (α ⊕ ι)) :
    Multiset (Workspace (α ⊕ ι) × SyntacticObject (α ⊕ ι)) :=
  rootCut l T + cuts l T

variable {l} {G : Workspace (α ⊕ ι)} {S S' : SyntacticObject (α ⊕ ι)}

@[simp] theorem rootCut_inr (i : ι) : rootCut (α := α) l (FreeCommMagma.of (.inr i)) = 0 := rfl

theorem rootCut_of_ne (h : ∀ i, S ≠ leaf (.inr i)) :
    rootCut l S = {({S}, leaf (.inr (l S)))} := by
  induction S using FreeCommMagma.inductionOn with
  | of a =>
    cases a with
    | inl a => rfl
    | inr i => exact absurd rfl (h i)
  | mul x y => exact FreeCommMagma.elim_mul ..

@[simp] theorem cuts_of (a : α ⊕ ι) : cuts l (FreeCommMagma.of a) = {(0, leaf a)} := rfl

@[simp] theorem cuts_mul (S S' : SyntacticObject (α ⊕ ι)) :
    cuts l (S * S') = mulCuts (daughterCuts l S) (daughterCuts l S') :=
  FreeCommMagma.elim_mul ..

@[simp] theorem daughterCuts_inr (i : ι) :
    daughterCuts (α := α) l (FreeCommMagma.of (.inr i)) = {(0, leaf (.inr i))} := rfl

/-- To check what every cut of an object satisfies, it is enough to check that the removal of a
whole object satisfies it, and that the Merge of two cuts does. -/
theorem cuts_induction
    {C : SyntacticObject (α ⊕ ι) → Workspace (α ⊕ ι) → SyntacticObject (α ⊕ ι) → Prop}
    (of : ∀ a, C (leaf a) 0 (leaf a)) (root : ∀ S, (∀ i, S ≠ leaf (.inr i)) →
      C S {S} (leaf (.inr (l S))))
    (mul : ∀ {S S' F F' R R'}, C S F R → C S' F' R' → C (S * S') (F + F') (R * R'))
    {R : SyntacticObject (α ⊕ ι)} (h : (G, R) ∈ cuts l S) : C S G R := by
  have hd {S} (ih : ∀ {F R}, (F, R) ∈ cuts l S → C S F R) {F R}
      (h : (F, R) ∈ daughterCuts l S) : C S F R := by
    rcases Multiset.mem_add.1 h with h | h
    · by_cases hS : ∀ i, S ≠ leaf (.inr i)
      · rw [rootCut_of_ne hS, Multiset.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact root S hS
      · push Not at hS
        obtain ⟨i, rfl⟩ := hS
        simp at h
    · exact ih h
  induction S using FreeCommMagma.inductionOn generalizing G R with
  | of a =>
    rw [cuts_of, Multiset.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact of a
  | mul x y hx hy =>
    rw [cuts_mul, mem_mulCuts] at h
    obtain ⟨F₁, R₁, F₂, R₂, h₁, h₂, rfl, rfl⟩ := h
    exact mul (hd hx h₁) (hd hy h₂)

/-- What is left of an object that is not a mark is not a mark. -/
theorem ne_inr_of_mem_cuts {R : SyntacticObject (α ⊕ ι)} (hS : ∀ i, S ≠ leaf (.inr i))
    (h : (G, R) ∈ cuts l S) (i : ι) : R ≠ leaf (.inr i) := by
  induction S using FreeCommMagma.inductionOn with
  | of a =>
    rw [cuts_of, Multiset.mem_singleton, Prod.mk.injEq] at h
    exact h.2 ▸ hS i
  | mul x y =>
    rw [cuts_mul, mem_mulCuts] at h
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h
    exact (FreeCommMagma.of_ne_mul _ _ _).symm

/-- When marks are labeled by the terms removed, putting these back gives the object that was
cut. -/
theorem whole_of_mem_cuts {T u : Cut α} {G : Workspace (α ⊕ SyntacticObject α)}
    (h : (G, u) ∈ cuts Cut.whole T) : u.whole = T.whole := by
  refine cuts_induction (C := fun T _ u ↦ Cut.whole u = Cut.whole T) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun h h' ↦ ?_) h
  rw [map_mul, map_mul, h, h']

private theorem none_ne_inr (T : SyntacticObject α) (x : SyntacticObject α) :
    Cut.none T ≠ leaf (.inr x) := Cut.none_ne_mark T x

/-- The list of the cuts of an object has each of its cuts other than a mark. -/
theorem mem_cuts_none_iff {T : SyntacticObject α} {u : Cut α}
    {G : Workspace (α ⊕ SyntacticObject α)} : (G, u) ∈ cuts Cut.whole (Cut.none T) ↔
      (∀ y, u ≠ .mark y) ∧ u.removed.map Cut.none = G ∧ u.whole = T := by
  constructor
  · intro h
    refine ⟨ne_inr_of_mem_cuts (none_ne_inr T) h, ?_, by simpa using whole_of_mem_cuts h⟩
    induction T using FreeCommMagma.inductionOn generalizing G u with
    | of a =>
      rw [show Cut.none (FreeCommMagma.of a) = .of (.inl a) from rfl, cuts_of,
        Multiset.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | mul x y hx hy =>
      have hd {x : SyntacticObject α} (ih : ∀ {G u}, (G, u) ∈ cuts Cut.whole (Cut.none x) →
          (Cut.removed u).map Cut.none = G) {G u}
          (h : (G, u) ∈ daughterCuts Cut.whole (Cut.none x)) :
          (Cut.removed u).map Cut.none = G := by
        rw [daughterCuts, rootCut_of_ne (none_ne_inr x), Multiset.mem_add, Multiset.mem_singleton,
          Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | h
        · simp
        · exact ih h
      rw [map_mul, cuts_mul, mem_mulCuts] at h
      obtain ⟨F₁, R₁, F₂, R₂, h₁, h₂, rfl, rfl⟩ := h
      rw [Cut.removed_mul, Multiset.map_add, hd hx h₁, hd hy h₂]
  · rintro ⟨hu, rfl, rfl⟩
    induction u using FreeCommMagma.inductionOn with
    | of a =>
      cases a with
      | inl a => exact Multiset.mem_singleton_self _
      | inr x => exact absurd rfl (hu x)
    | mul u v hu' hv' =>
      have hd {u : Cut α} (ih : (∀ y, u ≠ .mark y) →
          ((Cut.removed u).map Cut.none, u) ∈ cuts Cut.whole (Cut.none (Cut.whole u))) :
          ((Cut.removed u).map Cut.none, u) ∈
            daughterCuts Cut.whole (Cut.none (Cut.whole u)) := by
        rw [daughterCuts, rootCut_of_ne (none_ne_inr _), Multiset.mem_add, Multiset.mem_singleton]
        by_cases h : ∀ y, u ≠ .mark y
        · exact .inr (ih h)
        · push Not at h
          obtain ⟨y, rfl⟩ := h
          exact .inl (by simp)
      rw [map_mul, map_mul, cuts_mul, mem_mulCuts]
      exact ⟨_, _, _, _, hd hu', hd hv', by rw [Cut.removed_mul, Multiset.map_add], rfl⟩

end Cuts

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

theorem leaves_add (h : IsCut ρ E W R) :
    W.leaves + (E.map ρ.leaves).sum = E.leaves + R.leaves := by
  induction h with
  | zero => rfl
  | cons h _ ih =>
    rw [leaves_cons, leaves_cons, Workspace.leaves_add, Multiset.map_add, Multiset.sum_add,
      add_add_add_comm, h.leaves_add, ih, add_add_add_comm]

/-- Deletion keeps the leaves. -/
theorem leaves_eq (h : IsCut .deletion E W R) : W.leaves = E.leaves + R.leaves := by
  simpa using h.leaves_add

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
    obtain ⟨rfl, rfl⟩ := add_eq_zero.1 hE.symm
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
      rcases Multiset.add_eq_singleton hE.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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
      rcases Multiset.add_eq_pair hE.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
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

end Workspace

end Minimalist
