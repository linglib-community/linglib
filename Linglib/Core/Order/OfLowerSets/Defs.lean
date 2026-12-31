module

public import Mathlib.Data.Set.Image
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.SetNotation

/-!
# The ordering a family of sets induces

A family `A` of sets orders the points: `a` lies below `b` when every member of `A` containing `b`
contains `a`. We write this preorder `≤[A]`. It is the pullback of `⊇` along the map sending a
point to the members of `A` containing it, two points are equivalent in it exactly when they lie
in the same members, and the complements of the members induce the reverse ordering.

## Main definitions

* `Preorder.ofCriterion`: the ordering of a single predicate.
* `Preorder.ofLowerSets`, with notation `≤[A]`, `a ≤[A] b`, `a <[A] b` in the scope `Preorder`: the
  ordering a family of sets induces.

## Main results

* `Preorder.ofLowerSets_le_iff_subset`: a point lies below another just in case it lies in every
  member the other lies in.
* `Preorder.ofLowerSets_image_compl_le_iff`: the complements of a family induce the reverse
  ordering.
* `Preorder.mem_sInter_iff_ofLowerSets_le`: when some point lies in every member, the points that do
  are the points below it.

## Implementation notes

`Preorder.ofLowerSets` is `Preorder.lift` along the map `fun a ↦ {s ∈ A | a ∈ s}` into the order
dual of the sets of members. Its unfolded condition `∀ s ∈ A, b ∈ s → a ∈ s` is
`Preorder.ofLowerSets_le_iff`. The same relation is mathlib's specialization in the topology
`A` generates; the order-theoretic form is used so that no topology is imported.
-/

@[expose] public section

namespace Preorder

variable {α : Type*}

/-- The ordering a family `A` of sets induces ranks `a` below `b` when every member of `A`
containing `b` contains `a`. -/
@[reducible] def ofLowerSets (A : Set (Set α)) : Preorder α :=
  Preorder.lift fun a ↦ OrderDual.toDual {s ∈ A | a ∈ s}

end Preorder

/-- `≤[A]` is the ordering the family `A` of sets induces. -/
scoped[Preorder] notation "≤[" A "]" => Preorder.ofLowerSets A

/-- `a ≤[A] b` says that `a` lies in every member of `A` that `b` lies in. -/
scoped[Preorder] notation:50 a " ≤[" A "] " b =>
  @LE.le _ (@Preorder.toLE _ (Preorder.ofLowerSets A)) a b

/-- `a <[A] b` says that `a` lies in every member of `A` that `b` lies in, and not conversely. -/
scoped[Preorder] notation:50 a " <[" A "] " b =>
  @LT.lt _ (@Preorder.toLT _ (Preorder.ofLowerSets A)) a b

open scoped Preorder

namespace Preorder

variable {α : Type*} {A B : Set (Set α)} {a b : α}

theorem ofLowerSets_le_iff (A : Set (Set α)) (a b : α) :
    (a ≤[A] b) ↔ ∀ s ∈ A, b ∈ s → a ∈ s :=
  ⟨fun h _ hs hb ↦ (h ⟨hs, hb⟩).2, fun h _ hs ↦ ⟨hs.1, h _ hs.1 hs.2⟩⟩

instance (A : Set (Set α)) : IsPreorder α (≤[A]).le where
  refl := (≤[A]).le_refl
  trans := (≤[A]).le_trans

theorem ofLowerSets_lt_iff (A : Set (Set α)) (a b : α) :
    (a <[A] b) ↔ (a ≤[A] b) ∧ ¬ (b ≤[A] a) :=
  @lt_iff_le_not_ge _ (≤[A]) a b

theorem ofLowerSets_le_iff_subset (A : Set (Set α)) (a b : α) :
    (a ≤[A] b) ↔ {s ∈ A | b ∈ s} ⊆ {s ∈ A | a ∈ s} :=
  Iff.rfl

/-- A family indexed by another type induces the ordering of its image. -/
theorem ofLowerSets_image_le_iff {ι : Type*} (f : ι → Set α) (I : Set ι) (a b : α) :
    (a ≤[f '' I] b) ↔ ∀ i ∈ I, b ∈ f i → a ∈ f i :=
  (ofLowerSets_le_iff _ a b).trans Set.forall_mem_image

/-- The complements of a family induce the reverse ordering. -/
theorem ofLowerSets_image_compl_le_iff (A : Set (Set α)) (a b : α) :
    (a ≤[compl '' A] b) ↔ (b ≤[A] a) := by
  simp only [ofLowerSets_le_iff, Set.forall_mem_image, Set.mem_compl_iff, not_imp_not]

/-- Two points are equivalent exactly when they lie in the same members of `A`. -/
theorem antisymmRel_ofLowerSets_iff :
    AntisymmRel (≤[A]).le a b ↔ {s ∈ A | a ∈ s} = {s ∈ A | b ∈ s} :=
  ((ofLowerSets_le_iff_subset A a b).and (ofLowerSets_le_iff_subset A b a))
    |>.trans (and_comm.trans Set.Subset.antisymm_iff.symm)

theorem ofLowerSets_le_of_mem_sInter (hb : b ∈ ⋂₀ A) (a : α) : b ≤[A] a :=
  (ofLowerSets_le_iff A b a).2 fun s hs _ ↦ hb s hs

/-- When `b` lies in every member of `A`, the points that do are the points below `b`. -/
theorem mem_sInter_iff_ofLowerSets_le (hb : b ∈ ⋂₀ A) : a ∈ ⋂₀ A ↔ (a ≤[A] b) :=
  ⟨fun ha ↦ ofLowerSets_le_of_mem_sInter ha b,
    fun h s hs ↦ (ofLowerSets_le_iff A a b).1 h s hs (hb s hs)⟩

/-! ### A single predicate -/

/-- The preorder of a single predicate ranks `a` below `b` when `a` satisfies the predicate
whenever `b` does. It is defined directly rather than as the ordering of a singleton, so that its
meet with another preorder unfolds to a conjunction. -/
@[reducible] def ofCriterion (P : α → Prop) : Preorder α where
  le a b := P b → P a
  le_refl _ := id
  le_trans _ _ _ hab hbc h := hab (hbc h)
  lt a b := (P b → P a) ∧ ¬ (P a → P b)
  lt_iff_le_not_ge _ _ := Iff.rfl

instance {C : Type*} (sat : α → C → Prop) (l : List C) [∀ a c, Decidable (sat a c)] (a b : α) :
    Decidable ({c ∈ {c | c ∈ l} | sat a c} ⊆ {c ∈ {c | c ∈ l} | sat b c}) :=
  decidable_of_iff (∀ c ∈ l, sat a c → sat b c)
    ⟨fun h _ hc ↦ ⟨hc.1, h _ hc.1 hc.2⟩, fun h _ hc ha ↦ (h ⟨hc, ha⟩).2⟩

end Preorder
