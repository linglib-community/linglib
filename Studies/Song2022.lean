/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.Song2022
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Defs.Unbundled

/-!
# Song (2022): Weakening cartography

Cartography takes the functional heads of a clause to form a strict total order, given by which
head selects which. Song collects cases in which the order is cyclic. In Norwegian *possibly*
precedes *not*, *not* precedes *always*, and *always* precedes *possibly*. In Venetian a
*wh*-phrase precedes the complementizer and the complementizer a dislocated phrase, but the
*wh*-phrase cannot precede the dislocated phrase. In Imbabura Quechua the desiderative, first
person, and progressive suffixes occur in two orders.

One head selects another if it is right above it in an accepted example. No linear order contains
this relation, in Norwegian or in Quechua. Song gives up antisymmetry and totality and keeps
transitivity: every functional hierarchy is a preorder, defined by the scope of its heads and not
by selection. The preorder that selection generates then relates some pairs whose direct order the
examples star, in each of the three languages, so scope in this sense does not say which heads can
be adjacent.

## Implementation notes

* The reflexive transitive closure of any relation is a preorder, so the hypothesis that
  hierarchies are preorders excludes no set of accepted examples by itself.
* The comparison of the generated preorder with the starred orders is this file's. Song gives the
  Quechua case of it, as the reason why selection is not transitive.
* Song's second argument, from heads that never occur in one clause, is not formalized.

## References

* [song-2022]
* [nilsen-2003]
-/

@[expose] public section

namespace Song2022

open Examples (Item Example)

namespace Examples.Example

/-- The heads of an example from the highest to the lowest, each named by the expression it
hosts. -/
def heads (e : Example) : List Item :=
  if e.direction = some .ascending then e.items.reverse else e.items

/-- An example is accepted if it is unmarked. -/
def Accepted (e : Example) : Prop := e.datum.judgment = .acceptable

instance : DecidablePred Accepted := fun _ ↦ inferInstanceAs (Decidable (_ = _))

end Examples.Example

/-- One head selects another if it is right above it in an accepted example. -/
def Selects (a b : Item) : Prop := ∃ e : Example, e.Accepted ∧ [a, b] <:+: e.heads

instance : DecidableRel Selects := fun a b ↦
  inferInstanceAs (Decidable (∃ e : Example, e.Accepted ∧ [a, b] <:+: e.heads))

theorem selects_norwegian :
    Selects .possibly .negation ∧ Selects .negation .always ∧ Selects .always .possibly :=
  ⟨⟨.ex_3a_possibly_not, by decide, by decide⟩, ⟨.ex_3b_not_always, by decide, by decide⟩,
    ⟨.ex_3c, by decide, by decide⟩⟩

theorem selects_venetian : Selects .wh .complementizer ∧ Selects .complementizer .dislocated :=
  ⟨⟨.ex_4a_wh_che, by decide, by decide⟩, ⟨.ex_4b_che_topic, by decide, by decide⟩⟩

theorem selects_quechua : Selects .progressive .firstPerson ∧
    Selects .firstPerson .desiderative ∧ Selects .desiderative .progressive :=
  ⟨⟨.ex_5a, by decide, by decide⟩, ⟨.ex_5a, by decide, by decide⟩, ⟨.ex_5b, by decide, by decide⟩⟩

/-- Selection is not transitive. -/
theorem not_isTrans_selects : ¬ IsTrans Item Selects := fun h ↦ by
  obtain ⟨-, h₁, h₂⟩ := selects_quechua
  exact (by decide +kernel : ¬ Selects .firstPerson .progressive) (h.trans _ _ _ h₁ h₂)

/-- No linear order of the heads contains selection in Norwegian, and none contains it in Quechua. -/
theorem not_isLinearOrder {s : Item → Item → Prop} [IsLinearOrder Item s] :
    ¬ (s .possibly .negation ∧ s .negation .always ∧ s .always .possibly) ∧
      ¬ (s .progressive .firstPerson ∧ s .firstPerson .desiderative ∧
        s .desiderative .progressive) :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ absurd (antisymm_of s h₁ (trans_of s h₂ h₃)) (by decide),
    fun ⟨h₁, h₂, h₃⟩ ↦ absurd (antisymm_of s h₁ (trans_of s h₂ h₃)) (by decide)⟩

/-- Every transitive relation that contains selection also orders the heads as some starred
examples do, in each of the three languages. -/
theorem pairwise_heads_of_selects_le {s : Item → Item → Prop} [IsTrans Item s]
    (hs : Selects ≤ s) :
    ∀ e ∈ [Example.ex_3a_not_possibly, .ex_3b_always_not, .ex_4c, .ju_wa],
      ¬ e.Accepted ∧ e.heads.Pairwise s := by
  obtain ⟨n₁, n₂, n₃⟩ := selects_norwegian
  obtain ⟨v₁, v₂⟩ := selects_venetian
  obtain ⟨-, q₁, q₂⟩ := selects_quechua
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide, List.pairwise_pair.2 (trans_of s (hs _ _ n₂) (hs _ _ n₃))⟩,
    ⟨by decide, List.pairwise_pair.2 (trans_of s (hs _ _ n₃) (hs _ _ n₁))⟩,
    ⟨by decide, List.pairwise_pair.2 (trans_of s (hs _ _ v₁) (hs _ _ v₂))⟩,
    ⟨by decide, List.pairwise_pair.2 (trans_of s (hs _ _ q₁) (hs _ _ q₂))⟩⟩

end Song2022
