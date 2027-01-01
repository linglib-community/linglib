/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.Ring
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Basic

/-!
# Planarizations of syntactic objects

A planarization of a syntactic object is a planar syntactic object that becomes it when the order of
daughters is forgotten. It is given by a choice, at each Merge, of which daughter is on the left.
An object with $n$ leaves has $n - 1$ Merges, so there are $2^{n - 1}$ choices. Two choices give the
same planarization when they differ only in the order of two equal daughters, and the number of
planarizations is therefore $2^{n - 1 - s}$, where $s$ is the number of terms that are the Merge of
an object with itself.

When no item is repeated, planarizations with the same string are equal. Of the $n!$ orders of the
items of such an object, $2^{n - 1}$ are then the string of a planarization.

## Main definitions

* `Minimalist.SyntacticObject.planarizations`: the planarizations of a syntactic object.

## Main results

* `Minimalist.SyntacticObject.card_planarizations_mul`: the number of planarizations.
* `Minimalist.SyntacticObject.injOn_yield_planarizations`: when no item is repeated, the string
  determines the planarization.
* `Minimalist.SyntacticObject.card_image_yield_planarizations`: when no item is repeated, there are
  $2^{n - 1}$ strings.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist

namespace SyntacticObject

open PlanarSyntacticObject
open scoped Pointwise

variable {α : Type*} [DecidableEq α] {x : SyntacticObject α} {p : PlanarSyntacticObject α}

/-- The planarizations of a syntactic object, the planar objects that become it when the order of
daughters is forgotten. -/
def planarizations : SyntacticObject α → Finset (PlanarSyntacticObject α) :=
  FreeCommMagma.elim (fun a ↦ {FreeMagma.of a}) (fun _ _ s t ↦ s * t ∪ t * s)
    fun _ _ _ _ ↦ Finset.union_comm _ _

@[simp] theorem planarizations_of (a : α) :
    planarizations (FreeCommMagma.of a) = {FreeMagma.of a} := rfl

@[simp] theorem planarizations_mul (l r : SyntacticObject α) :
    planarizations (l * r) =
      planarizations l * planarizations r ∪ planarizations r * planarizations l :=
  FreeCommMagma.elim_mul _ _ _ l r

@[simp] theorem mem_planarizations : p ∈ planarizations x ↔ p.toSyntacticObject = x := by
  constructor
  · intro h
    induction x using FreeCommMagma.inductionOn generalizing p with
    | of a => rw [Finset.mem_singleton.1 h, toSyntacticObject_of]
    | mul l r hl hr =>
      rw [planarizations_mul, Finset.mem_union, Finset.mem_mul, Finset.mem_mul] at h
      rcases h with ⟨a, ha, b, hb, rfl⟩ | ⟨b, hb, a, ha, rfl⟩
      · rw [toSyntacticObject_mul, hl ha, hr hb]
      · rw [toSyntacticObject_mul, hl ha, hr hb, mul_comm]
  · rintro rfl
    induction p using FreeMagma.recOnMul with
    | ih1 a => exact Finset.mem_singleton_self _
    | ih2 l r hl hr =>
      rw [toSyntacticObject_mul, planarizations_mul]
      exact Finset.mem_union_left _ (Finset.mul_mem_mul hl hr)

private theorem card_mul (s t : Finset (PlanarSyntacticObject α)) :
    (s * t).card = s.card * t.card :=
  Finset.card_mul_iff.2 fun ⟨a, b⟩ _ ⟨c, d⟩ _ h ↦ by
    injection (h : FreeMagma.mul a b = FreeMagma.mul c d) with h₁ h₂; exact Prod.ext h₁ h₂

private theorem disjoint_mul {l r : SyntacticObject α} (h : l ≠ r) :
    Disjoint (planarizations l * planarizations r) (planarizations r * planarizations l) := by
  rw [Finset.disjoint_left]
  rintro _ hp hq
  obtain ⟨a, ha, b, -, rfl⟩ := Finset.mem_mul.1 hp
  obtain ⟨c, hc, d, -, e⟩ := Finset.mem_mul.1 hq
  injection (e : FreeMagma.mul c d = FreeMagma.mul a b) with e
  exact h ((mem_planarizations.1 ha).symm.trans (e ▸ mem_planarizations.1 hc))

open Classical in
/-- An object with `n` leaves has `2 ^ (n - 1)` planarizations, divided by a factor of two for each
term that is the Merge of an object with itself. -/
theorem card_planarizations_mul (x : SyntacticObject α) :
    x.planarizations.card * 2 ^ x.terms.countP IsSquare = 2 ^ (x.leaves.card - 1) := by
  induction x using FreeCommMagma.inductionOn with
  | of a => simp [FreeCommMagma.not_isSquare_of, Multiset.countP_eq_zero]
  | mul l r hl hr =>
    have hl' := card_leaves_pos l
    have hr' := card_leaves_pos r
    have e : (leaves (l * r)).card - 1 = (leaves l).card - 1 + ((leaves r).card - 1) + 1 := by
      rw [leaves_mul, Multiset.card_add]; omega
    rw [e, pow_succ, pow_add, ← hl, ← hr, planarizations_mul, terms_mul, Multiset.countP_cons,
      Multiset.countP_add, FreeCommMagma.isSquare_mul_iff]
    by_cases h : l = r
    · subst h
      rw [Finset.union_self, card_mul, ite_eq_left rfl]; ring
    · rw [Finset.card_union_of_disjoint (disjoint_mul h), card_mul, card_mul, ite_eq_right h]; ring

/-- An object has the full number of planarizations exactly when no term of it is the Merge of an
object with itself. -/
theorem card_planarizations_eq_iff :
    x.planarizations.card = 2 ^ (x.leaves.card - 1) ↔ ∀ y ≤ x, ¬ IsSquare y := by
  classical
  have h := card_planarizations_mul x
  have hpos : 0 < x.planarizations.card := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at h
    exact pow_ne_zero _ two_ne_zero h.symm
  rw [← h, eq_comm, Nat.mul_eq_left hpos.ne', Nat.pow_eq_one, Multiset.countP_eq_zero]
  simp

/-! ### Strings -/

omit [DecidableEq α] in
theorem not_isSquare_of_nodup (h : x.leaves.Nodup) {y : SyntacticObject α} (hy : y ≤ x) :
    ¬ IsSquare y := by
  rintro ⟨r, rfl⟩
  have h' := Multiset.nodup_of_le (leaves_mono hy) h
  rw [leaves_mul, Multiset.nodup_add] at h'
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (card_leaves_pos r)
  exact Multiset.disjoint_left.1 h'.2.2 ha ha

omit [DecidableEq α] in
theorem head_yield_mem_leaves (p : PlanarSyntacticObject α) :
    (yield p).head ∈ p.toSyntacticObject.leaves := by
  induction p using FreeMagma.recOnMul with
  | ih1 a => exact Multiset.mem_singleton_self a
  | ih2 l r hl _ =>
    rw [map_mul, FreeSemigroup.head_mul, toSyntacticObject_mul, leaves_mul]
    exact Multiset.mem_add.2 (.inl hl)

omit [DecidableEq α] in
private theorem yield_mul_inj {a b c d : PlanarSyntacticObject α}
    (hac : a.toSyntacticObject = c.toSyntacticObject) (h : yield (a * b) = yield (c * d)) :
    yield a = yield c ∧ yield b = yield d := by
  have h := congrArg (·.toFreeMonoid.toList) h
  simp only [map_mul, FreeMonoid.toList_mul] at h
  have hlen : (yield a).toFreeMonoid.toList.length = (yield c).toFreeMonoid.toList.length := by
    rw [← Multiset.coe_card, ← Multiset.coe_card, coe_toList_yield, coe_toList_yield, hac]
  exact (List.append_inj h hlen).imp (FreeSemigroup.toFreeMonoid_injective <| FreeMonoid.ext ·)
    (FreeSemigroup.toFreeMonoid_injective <| FreeMonoid.ext ·)

/-- When no item is repeated, planarizations with the same string are equal. -/
theorem injOn_yield_planarizations (h : x.leaves.Nodup) :
    Set.InjOn yield (x.planarizations : Set (PlanarSyntacticObject α)) := by
  induction x using FreeCommMagma.inductionOn with
  | of a => simp
  | mul l r hl hr =>
    rw [leaves_mul, Multiset.nodup_add] at h
    obtain ⟨hnl, hnr, hd⟩ := h
    have cross {a b c d : PlanarSyntacticObject α} (ha : a.toSyntacticObject = l)
        (hc : c.toSyntacticObject = r) : yield (a * b) ≠ yield (c * d) := fun e ↦ by
      have e := congrArg FreeSemigroup.head e
      rw [map_mul, map_mul, FreeSemigroup.head_mul, FreeSemigroup.head_mul] at e
      exact Multiset.disjoint_left.1 hd (ha ▸ head_yield_mem_leaves a)
        (e ▸ hc ▸ head_yield_mem_leaves c)
    intro p hp q hq e
    simp only [planarizations_mul, Finset.coe_union, Finset.coe_mul, Set.mem_union, Set.mem_mul,
      Finset.mem_coe] at hp hq
    rcases hp with ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ <;>
      rcases hq with ⟨c, hc, d, hd, rfl⟩ | ⟨c, hc, d, hd, rfl⟩
    · obtain ⟨h₁, h₂⟩ :=
        yield_mul_inj ((mem_planarizations.1 ha).trans (mem_planarizations.1 hc).symm) e
      rw [hl hnl ha hc h₁, hr hnr hb hd h₂]
    · exact absurd e (cross (mem_planarizations.1 ha) (mem_planarizations.1 hc))
    · exact absurd e.symm (cross (mem_planarizations.1 hc) (mem_planarizations.1 ha))
    · obtain ⟨h₁, h₂⟩ :=
        yield_mul_inj ((mem_planarizations.1 ha).trans (mem_planarizations.1 hc).symm) e
      rw [hr hnr ha hc h₁, hl hnl hb hd h₂]

/-- When none of its `n` items is repeated, an object has `2 ^ (n - 1)` strings. -/
theorem card_image_yield_planarizations (h : x.leaves.Nodup) :
    (x.planarizations.image yield).card = 2 ^ (x.leaves.card - 1) := by
  rw [Finset.card_image_of_injOn (injOn_yield_planarizations h)]
  exact card_planarizations_eq_iff.2 fun _ ↦ not_isSquare_of_nodup h

end SyntacticObject

end Minimalist
