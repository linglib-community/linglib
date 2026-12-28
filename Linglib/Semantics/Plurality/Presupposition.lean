module

public import Linglib.Semantics.Plurality.Number
public import Linglib.Semantics.Presupposition.Strengthening

/-!
# The presuppositions of number

A number feature denotes a partial identity function on entities, so it is given by its domain, a
set of entities, and a bundle of features is defined on the intersection of its features' domains.
The singular is defined of the atoms and every other number of everything. Under Maximize
Presupposition a value competes with the singular and the plural, so the strengthened plural is
defined of the non-atoms.

## Main definitions

* `Number.Bundle.dom`: the domain of a bundle of number features.
* `Number.dom`: the domain of an optional value.
* `Number.alts`: the values a value competes with.

## Main results

* `Number.Bundle.region_subset_dom`: a bundle's region lies in its domain.
* `Number.strengthen_singular`, `Number.strengthen_plural`: the singular is strengthened to the
  atoms and the plural to the non-atoms.

## Implementation notes

An absent feature and the numbers beyond the dual denote the whole domain. Sauerland's singular is
defined of the individuals with no atom as a proper part, which admits masses; the singular here is
defined of the atoms. Number is read at the positive values of a bundle alone, so the plural,
`[−atomic, −minimal]`, restricts nothing, where Harbour's region operators read the same bundle as
excluding atoms. Strengthening recovers those regions for the singular and the plural but not for
the dual, whose region is `[+minimal]` of `[−atomic]`, a value this reading lacks, so the dual
restricts nothing. This is Martí's undergeneration argument against inclusive-only plurals.

## References

* [sauerland-2003]
* [harbour-2014]
* [marti-2020a]
-/

@[expose] public section

namespace Number

open Presupposition

variable {E : Type*} [PartialOrder E] [OrderBot E] (x : E)

/-- `[+atomic]` is defined of the atoms, the `[+atomic]` region of the whole domain, and
`[+minimal]`, whose dual region needs `[−atomic]`, and `[+additive]`, of everything. -/
def Feature.dom : Feature → Set E
  | .atomic => restrictAtomic true Set.univ
  | .minimal | .additive => Set.univ

/-- A bundle is defined where its positive values are. -/
def Bundle.dom (b : Bundle) : Set E := (b.filter (·.2)).inf (Feature.dom ·.1)

@[simp] theorem Bundle.dom_empty : Bundle.dom (E := E) ∅ = Set.univ := rfl

/-- A bundle's region lies in its domain: `dom` is the inclusive reading of what `Bundle.region`
reads exclusively. -/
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

/-- The singular is defined of the atoms; any other value, and an absent one, restricts
nothing. -/
def dom : Option Number → Set E
  | some .singular => {x | IsAtom x}
  | _ => Set.univ

@[simp] theorem dom_none : dom (E := E) none = Set.univ := rfl

@[simp] theorem mem_dom_singular : x ∈ dom (E := E) (some .singular) ↔ IsAtom x := Iff.rfl

@[simp] theorem dom_dual : dom (E := E) (some .dual) = Set.univ := rfl

@[simp] theorem dom_plural : dom (E := E) (some .plural) = Set.univ := rfl

/-- Of the features only `[+atomic]` restricts, so a bundle is defined where the singular is if
it carries `[+atomic]` and everywhere otherwise. -/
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

/-- Only the singular restricts. -/
theorem dom_eq_univ_of_ne_singular {n : Option Number} (h : n ≠ some .singular) :
    dom (E := E) n = Set.univ := by
  rcases n with _ | n
  · rfl
  · cases n <;> first | exact absurd rfl h | rfl

/-- The alternatives of a number value under Maximize Presupposition: a value competes with the
singular and the plural, and an absent value, which carries no number, with nothing. -/
def alts : Option Number → Set (Option Number)
  | none => ∅
  | some _ => {some .singular, some .plural}

variable {y : E}

theorem dom_singular_ssubset_dom_plural (hy : ¬ IsAtom y) :
    dom (E := E) (some .singular) ⊂ dom (some .plural) := by
  rw [dom_plural]
  exact ⟨Set.subset_univ _, fun h ↦ hy ((mem_dom_singular y).1 (h (Set.mem_univ y)))⟩

/-- The singular's strengthening is the `[+atomic]` region. -/
theorem strengthen_singular :
    strengthen alts dom (some .singular) = restrictAtomic true (Set.univ : Set E) := by
  rw [strengthen_eq_self]
  · ext x
    simp
  · rintro ψ hψ hss
    rcases hψ with rfl | rfl
    · exact hss.ne rfl
    · exact hss.not_subset fun x _ ↦ by rw [dom_plural]; trivial

/-- Strengthened against the singular, the plural's unrestricted domain is the `[−atomic]` region:
the inclusive reading of the bundle recovers the exclusive one. -/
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
