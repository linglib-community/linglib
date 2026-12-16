module

public import Linglib.Semantics.Plurality.Algebra
public import Linglib.Semantics.Plurality.Reciprocal

/-!
# Sternefeld (1998): Reciprocity and cumulative predication

This file formalizes [sternefeld-1998]'s derivation of the readings of plural and reciprocal
sentences from the placement of Link's `*` and Krifka's `**` at Logical Form, on
[schwarzschild-1996]'s set-based ontology: pluralities are finite sets of individuals, an
individual is its singleton, and sum is union. Weak distributivity is `**R` and weak
reciprocity is `**` of the relation with non-identity conjoined into it, so the reciprocal
carries no quantifier of its own; strong distributivity and strong reciprocity are iterated
`*`. We prove that for a relation between individuals each form is the corresponding formula
of [langendoen-1978], that Langendoen's weak reciprocity always entails the cumulation form,
and that the converse fails in Langendoen's model where two individuals relate to a third only
jointly.

## Implementation notes

* A relation between individuals enters the set-based ontology as its image under singleton
  formation, `Relation.Map R ({·}) ({·})`; this is the paper's D-based case (§2.3), and
  Langendoen's formulae are the substrate schemes `Reciprocal.WeakReciprocity` and
  `Reciprocal.StrongReciprocity` of `R` itself.
* Denotations are nonempty, so the weak equivalences carry the nonemptiness hypothesis that `*`
  and `**` build in and Langendoen's formulae leave vacuous. Strong reciprocity requires two or
  more members, as iterated `*` does.
* The n-ary `***` (§3.1), dependent plurals (§3.2–3.3), LF movement (§3.4), the Geach–Kaplan
  sentence (§3.6) and the cover pragmatics of §4 are not formalized.

## References

* [sternefeld-1998]
* [langendoen-1978]
* [krifka-1986]
* [link-1983]
* [schwarzschild-1996]
-/

@[expose] public section

namespace Sternefeld1998

open Mereology Reciprocal

variable {α β : Type*}

/-! ### Relations between individuals -/

@[simp]
theorem map_singleton_singleton (R : α → β → Prop) (a : α) (b : β) :
    Relation.Map R ({·}) ({·}) ({a} : Finset α) ({b} : Finset β) ↔ R a b := by
  simp [Relation.Map, Finset.singleton_inj]

theorem mem_supClosure_map_iff [DecidableEq β] (R : α → β → Prop) (a : α) (B : Finset β) :
    B ∈ supClosure {y | Relation.Map R ({·}) ({·}) ({a} : Finset α) y} ↔
      B.Nonempty ∧ ∀ b ∈ B, R a b := by
  rw [Finset.mem_supClosure_iff_of_subset_range_singleton]
  · simp only [Set.mem_ofPred_eq, map_singleton_singleton]
  · rintro _ ⟨_, b, _, _, rfl⟩
    exact ⟨b, rfl⟩

private theorem supClosure_map_subset_range [DecidableEq β] (R : α → β → Prop)
    (B : Finset α → Finset β) :
    {x : Finset α | B x ∈ supClosure {y | Relation.Map R ({·}) ({·}) x y}} ⊆
      Set.range ({·} : α → Finset α) :=
  fun _ h ↦
    let ⟨_, hy, _⟩ := exists_le_of_mem_supClosure h
    let ⟨a, _, _, ha, _⟩ := hy
    ⟨a, ha⟩

variable [DecidableEq α] [DecidableEq β]

/-! ### Weak distributivity and weak reciprocity -/

-- (2b), (26a)
theorem mem_supClosure_image_iff (R : α → β → Prop) {A : Finset α} (hA : A.Nonempty)
    (B : Finset β) :
    (A, B) ∈ supClosure (Prod.map ({·}) ({·}) '' {p : α × β | R p.1 p.2}) ↔
      (∀ a ∈ A, ∃ b ∈ B, R a b) ∧ ∀ b ∈ B, ∃ a ∈ A, R a b :=
  (Finset.mem_supClosure_image_prodMap_singleton _ A B).trans (and_iff_right hA)

/-- Weak reciprocity (6), (26b): the reciprocal NP denotes the others, and non-identity is
conjoined into the relation before `**` applies. -/
def WR (R : Finset α → Finset α → Prop) (A : Finset α) : Prop :=
  (A, A) ∈ supClosure {p : Finset α × Finset α | R p.1 p.2 ∧ p.1 ≠ p.2}

-- (25b), (26b)
theorem wr_of_weakReciprocity {R : Finset α → Finset α → Prop} {A : Finset α}
    (hA : A.Nonempty) (h : WeakReciprocity (fun a b ↦ R {a} {b}) A) : WR R A := by
  refine supClosure_mono ?_
    ((mem_supClosure_image_iff (fun a b ↦ R {a} {b} ∧ a ≠ b) hA A).2 h)
  rintro _ ⟨⟨a, b⟩, ⟨hab, hne⟩, rfl⟩
  exact ⟨hab, Finset.singleton_injective.ne hne⟩

-- (26b), (25b)
theorem wr_map_iff (R : α → α → Prop) {A : Finset α} (hA : A.Nonempty) :
    WR (Relation.Map R ({·}) ({·})) A ↔ WeakReciprocity R A := by
  have : {p : Finset α × Finset α | Relation.Map R ({·}) ({·}) p.1 p.2 ∧ p.1 ≠ p.2} =
      Prod.map ({·}) ({·}) '' {p : α × α | R p.1 p.2 ∧ p.1 ≠ p.2} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b, hab, rfl, rfl⟩, hne⟩
      exact ⟨(a, b), ⟨hab, Finset.singleton_injective.ne_iff.1 hne⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hne⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨⟨a, b, hab, rfl, rfl⟩, Finset.singleton_injective.ne hne⟩
  rw [WR, this]
  exact mem_supClosure_image_iff (fun a b ↦ R a b ∧ a ≠ b) hA A

/-! ### Langendoen's model

`A = {a, b, c}` and `R = {⟨{a, b}, c⟩, ⟨c, a⟩, ⟨c, b⟩}` (§3): the As relate to each other,
but no individual relates to `c` on its own, so (25b) fails while (26b) holds. -/

/-- Langendoen's relation: `a` and `b` relate to `c` jointly, and `c` relates to each. -/
def langendoenModel (x y : Finset (Fin 3)) : Prop :=
  (x = {0, 1} ∧ y = {2}) ∨ (x = {2} ∧ y = {0}) ∨ (x = {2} ∧ y = {1})

instance : DecidableRel langendoenModel := fun _ _ ↦ by
  unfold langendoenModel; infer_instance

theorem langendoenModel_ne_map (R : Fin 3 → Fin 3 → Prop) :
    langendoenModel ≠ Relation.Map R ({·}) ({·}) := by
  intro h
  have hL : langendoenModel {0, 1} {2} := Or.inl ⟨rfl, rfl⟩
  rw [h] at hL
  obtain ⟨a, -, -, ha, -⟩ := hL
  revert a
  decide

-- (26b)
theorem wr_langendoenModel : WR langendoenModel Finset.univ := by
  have key {x y : Finset (Fin 3)} (h : langendoenModel x y ∧ x ≠ y) :
      (x, y) ∈ supClosure {p | langendoenModel p.1 p.2 ∧ p.1 ≠ p.2} := subset_supClosure h
  have h := supClosed_supClosure (key (x := {0, 1}) (y := {2}) (by decide))
    (supClosed_supClosure (key (x := {2}) (y := {0}) (by decide))
      (key (x := {2}) (y := {1}) (by decide)))
  rwa [show ((({0, 1}, {2}) : Finset (Fin 3) × Finset (Fin 3)) ⊔ (({2}, {0}) ⊔ ({2}, {1}))) =
    (Finset.univ, Finset.univ) by decide] at h

-- (25b)
theorem not_weakReciprocity_langendoenModel :
    ¬ WeakReciprocity (fun a b ↦ langendoenModel {a} {b}) Finset.univ := by
  decide

/-! ### Strong distributivity and strong reciprocity by iterated `*` -/

/-- Strong distributivity by iterated `*` (7): `A ∈ *{x : B ∈ *{y : R(x, y)}}`. -/
def SD (R : α → β → Prop) (A : Finset α) (B : Finset β) : Prop :=
  A ∈ supClosure {x : Finset α | B ∈ supClosure {y | Relation.Map R ({·}) ({·}) x y}}

/-- Strong reciprocity by iterated `*` (48b): `A ∈ *λx[{y : y ∈ A ∧ y ≠ x} ∈ *λy.R(x, y)]`,
the reciprocal interpreted in situ as one NP. -/
def SR (R : α → α → Prop) (A : Finset α) : Prop :=
  A ∈ supClosure {x : Finset α |
    A.filter (fun b ↦ ({b} : Finset α) ≠ x) ∈ supClosure {y | Relation.Map R ({·}) ({·}) x y}}

-- (7), (2a)
theorem sd_iff (R : α → β → Prop) {A : Finset α} {B : Finset β} (hA : A.Nonempty)
    (hB : B.Nonempty) : SD R A B ↔ ∀ a ∈ A, ∀ b ∈ B, R a b := by
  rw [SD,
    Finset.mem_supClosure_iff_of_subset_range_singleton (supClosure_map_subset_range R fun _ ↦ B),
    and_iff_right hA]
  exact forall₂_congr fun a _ ↦ (mem_supClosure_map_iff R a B).trans (and_iff_right hB)

-- (48b), (3a)
theorem sr_iff (R : α → α → Prop) {A : Finset α} : SR R A ↔ StrongReciprocity R A := by
  rw [SR, Finset.mem_supClosure_iff_of_subset_range_singleton (supClosure_map_subset_range R _),
    strongReciprocity_iff, ← Finset.one_lt_card_iff_nontrivial]
  simp only [Set.mem_ofPred_eq, mem_supClosure_map_iff, Finset.mem_filter, ne_eq,
    Finset.singleton_inj, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    obtain ⟨⟨b, hb, hba⟩, -⟩ := h a ha
    exact ⟨Finset.one_lt_card.2 ⟨a, ha, b, hb, Ne.symm hba⟩,
      fun x hx y hy hxy ↦ (h x hx).2 y ⟨hy, hxy.symm⟩⟩
  · rintro ⟨hcard, h⟩
    refine ⟨Finset.card_pos.1 (by omega), fun a ha ↦ ⟨?_, fun b ⟨hb, hba⟩ ↦ h ha hb (Ne.symm hba)⟩⟩
    obtain ⟨b, hb, hba⟩ := A.exists_mem_ne hcard a
    exact ⟨b, hb, hba⟩

end Sternefeld1998
