/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Data.List.Infix
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Preorder.Chain

/-!
# Spines

A *spine* is the list of heads a phrase projects, from the lowest upward, each the head of the
complement of the next. A phrase whose head `c` takes as its complement a phrase headed by `b`,
which in turn takes one headed by `a`, has the spine `[a, b, c]`. Specifiers and adjuncts are not on
it.

A spine can be truncated to its lowest `n` heads, and a shell can be appended over it. Spines are
ordered by truncation: `s ≤ t` if `s` is a lower part of `t`, as the spine of a phrase is a lower
part of the spine of any larger phrase it is the complement in. The empty spine is the least, and
the truncations of one spine form a chain. A head may recur on a spine, and what a recurrence means
is left to the type of heads.

## Main definitions

* `Spine`: the list of heads a phrase projects, bottom-up.
* `Spine.take`: the lowest `n` heads.
* `Spine.append`: the spine with a shell over it.
* `Spine.map`: the spine of the images of the heads, and `Spine.mapHom`, the same as an order
  homomorphism.

## Main results

* `Spine.le_def`: a spine lies below another when its list of heads is a prefix of the other's.
* `Spine.isChain_Iic`: the truncations of a spine form a chain.

## Implementation notes

The type of heads is a parameter, which a framework supplies. A condition on spines, such as being
an extended projection, takes what it needs to know of the heads as further parameters.

A spine of categories may repeat a category without any head occupying two positions, and a spine of
head tokens repeats one only where the same head does. `Spine.map` takes a spine of tokens to the
spine of their categories.

Mathlib orders lists lexicographically and states that `<+:` is a partial order without making it
the order of a type. The order on `Spine` is `<+:`.

## References

* [grimshaw-2000]
-/

@[expose] public section

/-- A spine is the list of heads a phrase projects, from the lowest upward. -/
structure Spine (H : Type*) where
  /-- The projected heads, bottom-up. -/
  heads : List H
  deriving Repr, DecidableEq

namespace Spine

variable {H : Type*} {s t : Spine H} {c d : H} {l : List H}

instance : Membership H (Spine H) := ⟨fun s c ↦ c ∈ s.heads⟩

@[simp] theorem mem_def : c ∈ s ↔ c ∈ s.heads := Iff.rfl

instance [DecidableEq H] (c : H) (s : Spine H) : Decidable (c ∈ s) :=
  inferInstanceAs (Decidable (c ∈ s.heads))

instance (priority := low) (P : H → Prop) [DecidablePred P] (s : Spine H) :
    Decidable (∀ c ∈ s, P c) :=
  inferInstanceAs (Decidable (∀ c ∈ s.heads, P c))

instance (priority := low) (P : H → Prop) [DecidablePred P] (s : Spine H) :
    Decidable (∃ c ∈ s, P c) :=
  inferInstanceAs (Decidable (∃ c ∈ s.heads, P c))

/-! ### Truncations -/

/-- A spine lies below another when it is a truncation of it, its heads the lowest of the other's
in the same order. -/
instance : PartialOrder (Spine H) where
  le s t := s.heads <+: t.heads
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ := List.IsPrefix.trans
  le_antisymm := fun ⟨_⟩ ⟨_⟩ h h' ↦ congrArg mk (antisymm h h')

theorem le_def : s ≤ t ↔ s.heads <+: t.heads := Iff.rfl

instance [DecidableEq H] : DecidableLE (Spine H) := fun s t ↦
  inferInstanceAs (Decidable (s.heads <+: t.heads))

instance : OrderBot (Spine H) where
  bot := ⟨[]⟩
  bot_le _ := List.nil_prefix

@[simp] theorem heads_bot : (⊥ : Spine H).heads = [] := rfl

theorem mem_of_le (h : s ≤ t) (hc : c ∈ s) : c ∈ t := h.subset hc

/-- The truncations of a spine form a chain. -/
theorem isChain_Iic (s : Spine H) : IsChain (· ≤ ·) (Set.Iic s) := fun _ h _ h' _ ↦
  List.prefix_or_prefix_of_prefix h h'

/-- The lowest `n` heads of a spine. -/
def take (s : Spine H) (n : ℕ) : Spine H := ⟨s.heads.take n⟩

@[simp] theorem heads_take (s : Spine H) (n : ℕ) : (s.take n).heads = s.heads.take n := rfl

theorem take_le (s : Spine H) (n : ℕ) : s.take n ≤ s := List.take_prefix _ _

theorem take_mono (s : Spine H) : Monotone s.take := fun _ _ h ↦ List.take_prefix_take_left h

/-! ### Shells -/

/-- Appending heads to a spine projects a nominal or adpositional shell over the phrase. -/
def append (s : Spine H) (l : List H) : Spine H := ⟨s.heads ++ l⟩

@[simp] theorem heads_append (s : Spine H) (l : List H) :
    (s.append l).heads = s.heads ++ l :=
  rfl

theorem le_append (s : Spine H) (l : List H) : s ≤ s.append l := List.prefix_append _ _

@[simp] theorem mem_append : c ∈ s.append l ↔ c ∈ s ∨ c ∈ l := List.mem_append

/-! ### The image of a spine -/

section Map

variable {K : Type*} {f : H → K}

/-- The spine of the images of the heads, as when a head's features are forgotten for its
category. -/
def map (f : H → K) (s : Spine H) : Spine K := ⟨s.heads.map f⟩

@[simp] theorem heads_map (f : H → K) (s : Spine H) : (s.map f).heads = s.heads.map f := rfl

@[simp] theorem mem_map {k : K} : k ∈ s.map f ↔ ∃ c ∈ s, f c = k := List.mem_map

theorem map_mono (f : H → K) : Monotone (map f) := fun _ _ h ↦ h.map f

/-- `Spine.map` as an order homomorphism. -/
def mapHom (f : H → K) : Spine H →o Spine K := ⟨map f, map_mono f⟩

@[simp] theorem coe_mapHom (f : H → K) : ⇑(mapHom f) = map f := rfl

end Map

end Spine
