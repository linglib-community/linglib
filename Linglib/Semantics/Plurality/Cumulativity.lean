module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Linglib.Semantics.Mereology.Basic

/-!
# Cumulative predication

This file relates the two forms of the cumulative operator `**` on relations between
individuals. In the coverage form of [beck-sauerland-2000], `**R` holds of two pluralities when
every member of the first is `R`-related to some member of the second and conversely; over a
singleton it is distribution, the number effect of [johnston-2023]. In the closure form of
[krifka-1986] and [sternefeld-1998], `**R` is the smallest relation containing `R` and closed
under componentwise sum, which is Link's `*` on the product semilattice. The two agree on nonempty
finite sets of individuals.

## Definitions

* `Plurality.Cumulativity.Cumulation R x y`: the closure form, on any pair of
  join-semilattices.

## Main results

* `Plurality.Cumulativity.cumulation_iff_of_cum`: a cumulative relation is its own cumulation.
* `Plurality.Cumulativity.cumulation_map_singleton`: on finite sets, the closure form of a
  relation between individuals is the coverage form, of a nonempty pair.

## References

* [M. Krifka, *Nominalreferenz und Zeitkonstitution* (1986)][krifka-1986]
* [W. Sternefeld, *Reciprocity and cumulative predication* (1998)][sternefeld-1998]
* [S. Beck and U. Sauerland, *Cumulation is needed: A reply to Winter (2000)*
  (2000)][beck-sauerland-2000]
* [G. Link, *The logical analysis of plurals and mass terms* (1983)][link-1983]
* [W. Johnston, *Pair-list answers to questions with plural definites* (2023)][johnston-2023]
-/

@[expose] public section

namespace Plurality.Cumulativity

/-! ### Closure form

Krifka's `**R` is Link's `*` applied to `R` as a predicate on the product semilattice: the
smallest relation containing `R` and closed under componentwise sum. -/

section Closure

open Mereology

variable {α β : Type*} [SemilatticeSup α] [SemilatticeSup β] {R S : α → β → Prop}
  {x x' : α} {y y' : β}

/-- The cumulation `**R` of a relation ([krifka-1986]; [sternefeld-1998]): the closure of `R`
under componentwise sum, `supClosure` on the product semilattice. -/
def Cumulation (R : α → β → Prop) (x : α) (y : β) : Prop :=
  (x, y) ∈ supClosure {p : α × β | R p.1 p.2}

theorem Cumulation.of_rel (h : R x y) : Cumulation R x y := subset_supClosure h

theorem Cumulation.sup (h : Cumulation R x y) (h' : Cumulation R x' y') :
    Cumulation R (x ⊔ x') (y ⊔ y') :=
  supClosed_supClosure h h'

theorem Cumulation.mono (hRS : ∀ x y, R x y → S x y) (h : Cumulation R x y) :
    Cumulation S x y :=
  supClosure_mono (fun p hp ↦ hRS p.1 p.2 hp) h

/-- A cumulative relation is its own cumulation. -/
theorem cumulation_iff_of_cum (hR : CUM {p : α × β | R p.1 p.2}) : Cumulation R x y ↔ R x y :=
  Set.ext_iff.1 hR.supClosure_eq (x, y)

end Closure

/-! ### Sets of individuals -/

section Finset

open Mereology

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- On finite sets, `**` of a relation between individuals, taken as singletons, is
bidirectional coverage of a nonempty pair: the closure form of [krifka-1986] and the coverage
form of [beck-sauerland-2000] agree away from the empty pair. -/
theorem cumulation_map_singleton (R : A → B → Prop) (x : Finset A) (y : Finset B) :
    Cumulation (Relation.Map R ({·}) ({·})) x y ↔
      x.Nonempty ∧ (∀ a ∈ x, ∃ b ∈ y, R a b) ∧ ∀ b ∈ y, ∃ a ∈ x, R a b := by
  constructor
  · suffices ∀ p ∈ supClosure {p : Finset A × Finset B | Relation.Map R ({·}) ({·}) p.1 p.2},
        p.1.Nonempty ∧ (∀ a ∈ p.1, ∃ b ∈ p.2, R a b) ∧ ∀ b ∈ p.2, ∃ a ∈ p.1, R a b from this (x, y)
    intro p h
    induction h using supClosure_induction with
    | mem p h =>
      obtain ⟨_, _⟩ := p
      obtain ⟨a, b, hab, rfl, rfl⟩ := h
      simpa using hab
    | sup _ _ _ _ ih ih' =>
      refine ⟨ih.1.mono Finset.subset_union_left, ?_⟩
      simp only [Prod.fst_sup, Prod.snd_sup, Finset.mem_union]
      exact ⟨fun a ha ↦ ha.elim (fun ha ↦ (ih.2.1 a ha).imp fun _ h ↦ ⟨.inl h.1, h.2⟩)
          fun ha ↦ (ih'.2.1 a ha).imp fun _ h ↦ ⟨.inr h.1, h.2⟩,
        fun b hb ↦ hb.elim (fun hb ↦ (ih.2.2 b hb).imp fun _ h ↦ ⟨.inl h.1, h.2⟩)
          fun hb ↦ (ih'.2.2 b hb).imp fun _ h ↦ ⟨.inr h.1, h.2⟩⟩
  · classical
    rintro ⟨⟨a₀, ha₀⟩, hl, hr⟩
    have hD : ((x ×ˢ y).filter fun p ↦ R p.1 p.2).Nonempty :=
      let ⟨b, hb, hab⟩ := hl a₀ ha₀; ⟨(a₀, b), by simp [ha₀, hb, hab]⟩
    have key : ((x ×ˢ y).filter fun p ↦ R p.1 p.2).sup' hD
        (fun p ↦ (({p.1} : Finset A), ({p.2} : Finset B))) = (x, y) := by
      refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_)
        (Prod.le_def.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_product] at hp
        simpa [Prod.le_def] using hp.1
      · obtain ⟨b, hb, hab⟩ := hl a ha
        exact Finset.singleton_subset_iff.1 (Prod.le_def.1 (Finset.le_sup' (f := fun p : A × B ↦
          (({p.1} : Finset A), ({p.2} : Finset B))) (b := (a, b)) (by simp [ha, hb, hab]))).1
      · obtain ⟨a, ha, hab⟩ := hr b hb
        exact Finset.singleton_subset_iff.1 (Prod.le_def.1 (Finset.le_sup' (f := fun p : A × B ↦
          (({p.1} : Finset A), ({p.2} : Finset B))) (b := (a, b)) (by simp [ha, hb, hab]))).2
    show (x, y) ∈ supClosure _
    rw [← key]
    exact finsetSup'_mem_supClosure hD fun p hp ↦ ⟨p.1, p.2, (Finset.mem_filter.1 hp).2, rfl, rfl⟩

end Finset

end Plurality.Cumulativity
