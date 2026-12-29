/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Plurality.Number
public import Linglib.Semantics.Presupposition.Strengthening

/-!
# The presuppositions of number

The *domain* of a number feature is the set of entities it is defined of. The singular is defined of
the atoms, and every other number of all entities. Strengthened against the singular under Maximize
Presupposition, the plural is defined of the non-atoms.

## Main definitions

* `Number.Bundle.dom b`: the domain of a bundle `b` of number features.
* `Number.dom n`: the domain of an optional number `n`.
* `Number.alts n`: the numbers that `n` competes with.

## Main results

* `Number.strengthen_plural`: the strengthened plural is defined of the non-atoms.

## Implementation notes

The domain of a bundle depends on its positive values only, whereas `Number.Bundle.region` also
reads the negative ones. The plural `[−atomic, −minimal]` therefore has no restriction before
strengthening.

## References

* [sauerland-2003]
* [harbour-2014]
* [marti-2020a]
-/

@[expose] public section

namespace Number

open Presupposition

variable {E : Type*} [PartialOrder E] [OrderBot E] (x : E)

/-- The domain of a number feature consists of the atoms for `[+atomic]`, and all entities
otherwise. -/
def Feature.dom : Feature → Set E
  | .atomic => restrictAtomic true Set.univ
  | .minimal | .additive => Set.univ

/-- The domain of a bundle is the intersection of the domains of its positive features. -/
def Bundle.dom (b : Bundle) : Set E := (b.filter (·.2)).inf (Feature.dom ·.1)

@[simp] theorem Bundle.dom_empty : Bundle.dom (E := E) ∅ = Set.univ := rfl

theorem Bundle.region_subset_dom {E : Type*} [SemilatticeSup E] [OrderBot E] {cut : ℕ → Set E}
    (b : Bundle) {x : E} (h : x ∈ b.region cut Set.univ) : x ∈ Bundle.dom b := by
  refine Set.singleton_subset_iff.1 (Finset.le_inf fun v hv ↦ Set.singleton_subset_iff.2 ?_)
  obtain ⟨hvb, hv2⟩ := Finset.mem_filter.1 hv
  obtain ⟨f, _ | _⟩ := v
  · cases hv2
  · cases f
    · exact Bundle.region_subset_restrictAtomic hvb _ h
    · trivial
    · trivial

/-- The domain of an optional number consists of the atoms for the singular, and all entities
otherwise. -/
def dom : Option Number → Set E
  | some .singular => {x | IsAtom x}
  | _ => Set.univ

@[simp] theorem dom_none : dom (E := E) none = Set.univ := rfl

@[simp] theorem mem_dom_singular : x ∈ dom (E := E) (some .singular) ↔ IsAtom x := Iff.rfl

@[simp] theorem dom_dual : dom (E := E) (some .dual) = Set.univ := rfl

@[simp] theorem dom_plural : dom (E := E) (some .plural) = Set.univ := rfl

theorem Bundle.dom_eq (b : Bundle) :
    Bundle.dom (E := E) b =
      if (.atomic, true) ∈ b then Number.dom (some .singular) else Set.univ := by
  ext x
  simp only [Bundle.dom, Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter,
    Finset.mem_filter, and_imp, Prod.forall]
  split_ifs with h
  · refine ⟨fun H ↦ ?_, fun hx f v _ hv ↦ ?_⟩
    · simpa [Feature.dom] using H .atomic true h rfl
    · subst hv
      cases f <;> simp_all [Feature.dom]
  · refine iff_of_true (fun f v hf hv ↦ ?_) trivial
    subst hv
    cases f <;> simp_all [Feature.dom]

theorem dom_eq_univ_of_ne_singular {n : Option Number} (h : n ≠ some .singular) :
    dom (E := E) n = Set.univ := by
  rcases n with _ | n
  · rfl
  · cases n <;> first | exact absurd rfl h | rfl

/-- The numbers that a number competes with under Maximize Presupposition. The absent value has no
competitors. -/
def alts : Option Number → Set (Option Number)
  | none => ∅
  | some _ => {some .singular, some .plural}

variable {y : E}

theorem dom_singular_ssubset_dom_plural (hy : ¬ IsAtom y) :
    dom (E := E) (some .singular) ⊂ dom (some .plural) := by
  rw [dom_plural]
  exact ⟨Set.subset_univ _, fun h ↦ hy ((mem_dom_singular y).1 (h (Set.mem_univ y)))⟩

/-- The strengthened singular is defined of the atoms. -/
theorem strengthen_singular :
    strengthen alts dom (some .singular) = restrictAtomic true (Set.univ : Set E) := by
  rw [strengthen_eq_self]
  · ext x
    simp
  · rintro ψ hψ hss
    rcases hψ with rfl | rfl
    · exact hss.ne rfl
    · exact hss.not_subset fun x _ ↦ by rw [dom_plural]; trivial

/-- If some entity is not an atom, then the strengthened plural is defined of the non-atoms. -/
theorem strengthen_plural (hy : ¬ IsAtom y) :
    strengthen alts dom (some .plural) = restrictAtomic false (Set.univ : Set E) := by
  rw [strengthen_eq_sdiff (ψ := some .singular) (Set.mem_insert _ _)
    (dom_singular_ssubset_dom_plural hy)]
  · ext x
    simp [mem_dom_singular]
  · rintro χ (rfl | rfl) hss
    · exact le_rfl
    · exact absurd rfl hss.ne

end Number
