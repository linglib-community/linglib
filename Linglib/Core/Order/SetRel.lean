module

public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relator
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.SupClosed

/-!
# Relations between ordered types

Let `R` be a relation between two ordered types, as a set of pairs in their product. If the types
are join-semilattices and `R` is closed under joins, so are its converse and the image under `R`
of a set closed under joins.

If `R` is a chain in the product order, related pairs never cross: when one first coordinate is
strictly below another, its partner is not strictly above the other's. Such relations do not
compose in general. If every `a` is related to a single `b` and that `b` to every `c`, the
composite relates everything to everything. The composite of two chains is a chain when the first
relation sends no two elements to one, or the second sends no element to two.

## Main results

* `SupClosed.relImage`: the image of a set closed under joins, under a relation closed under joins.
* `IsChain.relComp`: the composite of two chains.

## Implementation notes

`[UPSTREAM]` Supplements to `Mathlib/Order/SupClosed.lean` and `Mathlib/Order/Preorder/Chain.lean`.
-/

@[expose] public section

open Set
open scoped SetRel

variable {α β : Type*}

namespace SetRel

section SemilatticeSup

variable [SemilatticeSup α] [SemilatticeSup β] {R : SetRel α β}

@[simp]
theorem supClosed_inv : SupClosed R.inv ↔ SupClosed R :=
  ⟨fun h _ ha _ hb ↦ h (a := Prod.swap _) ha (b := Prod.swap _) hb, fun h _ ha _ hb ↦ h ha hb⟩

alias ⟨_, _root_.SupClosed.relInv⟩ := supClosed_inv

end SemilatticeSup

end SetRel

/-- The image of a set closed under joins, under a relation closed under joins, is closed under
joins. -/
theorem SupClosed.relImage [SemilatticeSup α] [SemilatticeSup β] {R : SetRel α β} {s : Set α}
    (hR : SupClosed R) (hs : SupClosed s) : SupClosed (R.image s) :=
  fun _ ⟨_, ha, hab⟩ _ ⟨_, ha', hab'⟩ ↦ ⟨_, hs ha ha', hR hab hab'⟩

/-- The composite of two relations that are chains in the product order is a chain, provided the
first is left-unique or the second is right-unique. -/
theorem IsChain.relComp {γ : Type*} [Preorder α] [PartialOrder β] [Preorder γ] {R : SetRel α β}
    {S : SetRel β γ} (hR : IsChain (· ≤ ·) R) (hS : IsChain (· ≤ ·) S)
    (h : Relator.LeftUnique (· ~[R] ·) ∨ Relator.RightUnique (· ~[S] ·)) :
    IsChain (· ≤ ·) (R ○ S) := by
  have key : ∀ {a a' b b' c c'}, a ~[R] b → b ~[S] c → a' ~[R] b' → b' ~[S] c' →
      (a, b) ≤ (a', b') → (a, c) ≤ (a', c') ∨ (a', c') ≤ (a, c) := by
    intro a a' b b' c c' hab hbc hab' hbc' hle
    rcases hS.total hbc hbc' with hle' | hle'
    · exact .inl ⟨hle.1, hle'.2⟩
    · obtain rfl : b = b' := le_antisymm hle.2 hle'.1
      rcases h with h | h
      · obtain rfl := h hab hab'
        exact .inr ⟨le_rfl, hle'.2⟩
      · obtain rfl := h hbc hbc'
        exact .inl ⟨hle.1, le_rfl⟩
  rintro ⟨a, c⟩ ⟨b, hab, hbc⟩ ⟨a', c'⟩ ⟨b', hab', hbc'⟩ -
  exact (hR.total hab hab').elim (key hab hbc hab' hbc') fun hle ↦
    (key hab' hbc' hab hbc hle).symm
