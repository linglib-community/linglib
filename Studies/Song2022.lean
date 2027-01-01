/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Song2022
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Relation
public import Mathlib.Order.Sigma
public import Studies.Nilsen2003

/-!
# Song (2022): Weakening cartography

In classical cartography the categories of a clause form a functional hierarchy under a relation
that is irreflexive, asymmetric, transitive, and total, a strict total order. The relation is
functional selection. Song finds two problems with this. First, transitivity fails: in Norwegian,
Venetian, and Imbabura Quechua the observed orders are cyclic or lack an order that transitivity
requires, and in general a category selects only the next one. Second, totality fails: categories
that never occur in one projection line, as a complete and a defective *v* or the gender flavors of
*n*, cannot be related by a relation that holds only between categories that occur together.

Song replaces selection by scope. If a category selects another, the second has a scope smaller than
or equal to that of the first, and this relation is reflexive and transitive by nature. Song's
earlier proposal makes it a partial order, which has incomparable categories and no cycles. Larson
proposes total preorders, which have cycles and no incomparable categories. The weak cartographic
hypothesis asks only for a preorder, which can have both, and lets some hierarchies be total
preorders, partial orders, or linear orders. The hierarchies of a language then join into one
preorder.

## Implementation notes

* Totality is stated for distinct categories, since a relation that is total on each category and
  itself is not irreflexive.
* One head is taken to select another if it is right above it in an accepted example. This is how
  Song reads the Quechua suffixes, and the other two languages are read in the same way.
* Song also gives topic above focus for Venetian, and no example of that order. Only the failure of
  transitivity from focus over topic is derived here.
* The hierarchies that Song draws as examples are sequences of layers, each of which is a cycle or a
  set of incomparable categories.
* Larson's order is on features and not on categories. Song states both on categories, as here.

## References

* [song-2022]
* [nilsen-2003]
-/

@[expose] public section

namespace Song2022

open Examples (Item Example)

variable {α : Type*} {R le : α → α → Prop} {a b c : α}

/-! ### Classical cartography -/

/-- The four axioms of classical cartography say that the relation is a strict total order. -/
theorem isStrictTotalOrder_iff : IsStrictTotalOrder α R ↔
    (∀ x, ¬ R x x) ∧ (∀ x y, R x y → ¬ R y x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
      ∀ x y, x ≠ y → R x y ∨ R y x := by
  refine ⟨fun _ ↦ ⟨irrefl_of R, fun _ _ ↦ asymm_of R, fun _ _ _ ↦ trans_of R, fun x y h ↦ ?_⟩, ?_⟩
  · exact (trichotomous_of R x y).imp_right fun h' ↦ h'.resolve_left h
  · rintro ⟨h₁, -, h₃, h₄⟩
    exact { irrefl := h₁, trans := h₃, trichotomous := fun x y hxy hyx ↦
      not_not.1 fun h ↦ (h₄ x y h).elim hxy hyx }

/-! ### Transitivity failure -/

/-- A strict total order has no cycle of three categories. -/
theorem not_cycle [IsStrictTotalOrder α R] : ¬ (R a b ∧ R b c ∧ R c a) :=
  fun ⟨h₁, h₂, h₃⟩ ↦ irrefl_of R a (trans_of R h₁ (trans_of R h₂ h₃))

/-- No strict total order contains the Norwegian orders of *possibly*, *not*, and *always*. -/
theorem not_isStrictTotalOrder_norwegian {R : Nilsen2003.Examples.Expression → _ → Prop}
    (hR : Nilsen2003.Precedes ≤ R) : ¬ IsStrictTotalOrder _ R := fun _ ↦
  not_cycle ⟨hR _ _ Nilsen2003.precedes_possibly_negation,
    hR _ _ Nilsen2003.precedes_negation_always, hR _ _ Nilsen2003.precedes_always_possibly⟩

/-- The heads of an example from the highest to the lowest, each named by the expression it
hosts. -/
def Examples.Example.heads (e : Example) : List Item :=
  if e.direction = some .ascending then e.items.reverse else e.items

/-- An example is accepted if it is unmarked. -/
def Examples.Example.Accepted (e : Example) : Prop := e.datum.judgment = .acceptable

instance : DecidablePred Example.Accepted := fun _ ↦ inferInstanceAs (Decidable (_ = _))

/-- One head selects another if it is right above it in an accepted example. -/
def Selects (a b : Item) : Prop := ∃ e : Example, e.Accepted ∧ [a, b] <:+: e.heads

instance : DecidableRel Selects := fun a b ↦
  inferInstanceAs (Decidable (∃ e : Example, e.Accepted ∧ [a, b] <:+: e.heads))

theorem selects_venetian : Selects .wh .complementizer ∧ Selects .complementizer .dislocated :=
  ⟨⟨.ex_4a_wh_che, by decide, by decide⟩, ⟨.ex_4b_che_topic, by decide, by decide⟩⟩

theorem selects_quechua : Selects .progressive .firstPerson ∧
    Selects .firstPerson .desiderative ∧ Selects .desiderative .progressive :=
  ⟨⟨.ex_5a, by decide, by decide⟩, ⟨.ex_5a, by decide, by decide⟩,
    ⟨.ex_5b, by decide, by decide⟩⟩

/-- No strict total order contains the Quechua orders of the desiderative, first-person, and
progressive suffixes. -/
theorem not_isStrictTotalOrder_quechua {R : Item → Item → Prop} (hR : Selects ≤ R) :
    ¬ IsStrictTotalOrder Item R := fun _ ↦
  not_cycle ⟨hR _ _ selects_quechua.1, hR _ _ selects_quechua.2.1, hR _ _ selects_quechua.2.2⟩

/-- Selection is not transitive. The first-person suffix selects the desiderative and the
desiderative the progressive, but the first-person suffix does not select the progressive. -/
theorem not_isTrans_selects : ¬ IsTrans Item Selects := fun h ↦
  (by decide +kernel : ¬ Selects .firstPerson .progressive)
    (h.trans _ _ _ selects_quechua.2.1 selects_quechua.2.2)

/-! ### Totality failure -/

/-- If a relation holds only between categories that occur in one projection line, and two
categories never do, the relation is not a strict total order. -/
theorem not_isStrictTotalOrder_of_not_cooccur {lines : Set (List α)}
    (hR : ∀ x y, R x y → ∃ l ∈ lines, x ∈ l ∧ y ∈ l) (hab : a ≠ b)
    (h : ∀ l ∈ lines, a ∈ l → b ∉ l) : ¬ IsStrictTotalOrder α R := fun hS ↦
  ((isStrictTotalOrder_iff.1 hS).2.2.2 a b hab).elim
    (fun h' ↦ let ⟨l, hl, ha, hb⟩ := hR _ _ h'; h l hl ha hb)
    (fun h' ↦ let ⟨l, hl, hb, ha⟩ := hR _ _ h'; h l hl ha hb)

/-! ### Scope -/

/-- If scope is a preorder that contains selection, a category has a smaller scope than any category
above it in a chain of selection, whatever lies between them. -/
theorem le_of_transGen [IsPreorder α le] (h : ∀ x y, R y x → le x y)
    (hab : Relation.TransGen R a b) : le b a := by
  induction hab with
  | single h' => exact h _ _ h'
  | tail _ h' ih => exact trans_of le (h _ _ h') ih

/-- A partial order, Song's earlier proposal, does not contain the Quechua orders. -/
theorem not_isPartialOrder_quechua {le : Item → Item → Prop} (h : ∀ x y, Selects y x → le x y) :
    ¬ IsPartialOrder Item le := fun _ ↦ by
  obtain ⟨h₁, h₂, h₃⟩ := selects_quechua
  exact absurd (antisymm_of le (h _ _ h₁) (trans_of le (h _ _ h₃) (h _ _ h₂))) (by decide)

/-! ### The weak cartographic hypothesis -/

/-- The hierarchy whose categories are ranked in layers. The categories of a layer in `cyc` are
ordered in both directions, and those of any other layer are incomparable. -/
def Layered (rank : α → ℕ) (cyc : Set ℕ) (a b : α) : Prop :=
  rank a < rank b ∨ a = b ∨ rank a = rank b ∧ rank a ∈ cyc

variable {rank : α → ℕ} {cyc : Set ℕ}

/-- Every layered hierarchy is a preorder. -/
instance : IsPreorder α (Layered rank cyc) where
  refl _ := .inr (.inl rfl)
  trans a b c := by
    rintro (h | rfl | ⟨h, h'⟩) (k | rfl | ⟨k, k'⟩)
    · exact .inl (h.trans k)
    · exact .inl h
    · exact .inl (k ▸ h)
    · exact .inl k
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨k, k'⟩)
    · exact .inl (h ▸ k)
    · exact .inr (.inr ⟨h, h'⟩)
    · exact .inr (.inr ⟨h.trans k, h'⟩)

/-- A layered hierarchy is a partial order iff no two categories form a cycle. -/
theorem isPartialOrder_layered_iff : IsPartialOrder α (Layered rank cyc) ↔
    ∀ a b, a ≠ b → rank a = rank b → rank a ∉ cyc := by
  refine ⟨fun _ a b hab h hc ↦ hab (antisymm_of (Layered rank cyc)
    (.inr (.inr ⟨h, hc⟩)) (.inr (.inr ⟨h.symm, h ▸ hc⟩))), fun h ↦ { antisymm := ?_ }⟩
  rintro a b (h₁ | rfl | ⟨h₁, hc⟩) h₂
  · rcases h₂ with h₂ | rfl | ⟨h₂, -⟩ <;> first | rfl | omega
  · rfl
  · exact not_not.1 fun hab ↦ h a b hab h₁ hc

/-- A layered hierarchy is total iff no two categories are incomparable. -/
theorem total_layered_iff : Std.Total (Layered rank cyc) ↔
    ∀ a b, a ≠ b → rank a = rank b → rank a ∈ cyc := by
  refine ⟨fun ht a b hab h ↦ ?_, fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  · rcases ht.total a b with (h' | h' | h') | (h' | h' | h')
    exacts [absurd h h'.ne, absurd h' hab, h'.2, absurd h h'.ne', absurd h'.symm hab, h ▸ h'.2]
  · by_cases hab : a = b
    · exact .inl (.inr (.inl hab))
    · rcases lt_trichotomy (rank a) (rank b) with h' | h' | h'
      exacts [.inl (.inl h'), .inl (.inr (.inr ⟨h', h a b hab h'⟩)), .inr (.inl h')]

/-- A hierarchy with a cycle and two incomparable categories, `X → Y ⇆ Z → {W₁, W₂} → V`, is a
preorder, but neither a partial order nor total. -/
theorem exists_isPreorder_not_isPartialOrder_not_total : ∃ le : Fin 6 → Fin 6 → Prop,
    IsPreorder (Fin 6) le ∧ ¬ IsPartialOrder (Fin 6) le ∧ ¬ Std.Total le := by
  refine ⟨Layered ![0, 1, 1, 2, 2, 3] {1}, inferInstance, ?_, ?_⟩
  · exact fun h ↦ isPartialOrder_layered_iff.1 h 1 2 (by decide) rfl rfl
  · exact fun h ↦ absurd (total_layered_iff.1 h 3 4 (by decide) rfl) (by simp)

/-- The functional hierarchies of a language join into a single preorder that orders the categories
of each as before. -/
theorem exists_superhierarchy {ι : Type*} {A : ι → Type*} [∀ i, Preorder (A i)] :
    ∃ le : (Σ i, A i) → (Σ i, A i) → Prop, IsPreorder _ le ∧
      ∀ i (a b : A i), le ⟨i, a⟩ ⟨i, b⟩ ↔ a ≤ b :=
  ⟨(· ≤ ·), inferInstance, fun _ _ _ ↦ Sigma.mk_le_mk_iff⟩

/-! ### A remark on scope and adjacency

This observation is not Song's. Since scope is transitive and selection is not, scope also relates
heads that cannot be adjacent. -/

/-- A transitive relation that contains selection orders the heads of some starred examples. -/
theorem pairwise_heads_of_selects_le {s : Item → Item → Prop} [IsTrans Item s] (hs : Selects ≤ s) :
    ∀ e ∈ [Example.ex_4c, .ju_wa], ¬ e.Accepted ∧ e.heads.Pairwise s := by
  obtain ⟨v₁, v₂⟩ := selects_venetian
  obtain ⟨-, q₁, q₂⟩ := selects_quechua
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide, List.pairwise_pair.2 (trans_of s (hs _ _ v₁) (hs _ _ v₂))⟩,
    ⟨by decide, List.pairwise_pair.2 (trans_of s (hs _ _ q₁) (hs _ _ q₂))⟩⟩

end Song2022
