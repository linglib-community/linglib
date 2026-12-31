/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Presupposition.Strengthening
public import Linglib.Semantics.Reference.Presupposition.Basic

/-!
# Maximize Presupposition for person and gender

Under Maximize Presupposition a form is used only where no stronger competitor is defined, which
gives each person and gender a *strengthened* domain. The first person is defined of the referents
that include the speaker, so the third person, which has no presupposition, is not used of them.

## Main definitions

* `Person.alts p`, `Gender.alts g`: the values that a person or gender competes with.

## Main results

* `Person.strengthen_dom`: a strengthened person is defined of the referents whose participants it
  covers.
* `Person.sup_mem_strengthen_dom`: the sum of referents of persons `p` and `q` is in the
  strengthened domain of `p ⊔ q`.
* `Gender.strengthen_masculine`, `Gender.strengthen_feminine`: the strengthened masculine is defined
  of the referents with a male part, and the strengthened feminine of those whose gendered parts are
  all female.

## References

* [sauerland-2003]
* [sauerland-2008b]
* [schlenker-2012]
* [wang-r-2023]
-/

@[expose] public section

/-! ### Person -/

namespace Person

open Presupposition

section PartialOrder

variable {W E P T : Type*} [PartialOrder E] (c : SpeechAct.Context W E P T)

/-- Among all bundles, the bundle of some referent is strengthened to the referents whose bundle it
is. -/
theorem Features.strengthen_dom {F : Features}
    (h : ∃ y, bundle Finset.univ (c.participants y) = F) :
    strengthen (fun _ ↦ Set.univ) (Features.dom c) F =
      {x | bundle Finset.univ (c.participants x) = F} := by
  rw [funext (Features.dom_eq_preimage_Ici c)]
  exact strengthen_preimage_Ici (β := id) h fun w _ ↦ ⟨_, trivial, rfl⟩

/-- The persons that a person competes with under Maximize Presupposition. The absent value has no
competitors. -/
def alts : Option Person → Set (Option Person)
  | none => ∅
  | some _ => Set.range some

/-- If some referent is of person `p`, then the strengthened `p` is defined of the referents of
person `p`. -/
theorem strengthen_dom {p : Person} (h : ∃ y, c.participants y ∈ p.participantSets) :
    strengthen alts (dom c) (some p) = c.participants ⁻¹' ↑p.participantSets := by
  have hdom : dom c = fun q : Option Person ↦
      (fun x ↦ bundle {.participant, .speaker} (c.participants x)) ⁻¹'
        Set.Ici (q.elim ∅ (toFeatures {.participant, .speaker})) := by
    funext q
    rcases q with _ | q
    · ext; simp
    · ext x
      simp only [dom, Option.elim_some, Features.mem_dom, Set.mem_preimage, Set.mem_Ici,
        Finset.subset_iff, mem_bundle]
      exact forall₂_congr fun f hf ↦ (and_iff_right (mem_toFeatures.1 hf).1).symm
  obtain ⟨y, hy⟩ := h
  have hF : Feature.addressee ∉ ({.participant, .speaker} : Features) := by decide
  have halt (w : E) : ∃ ψ ∈ alts (some p),
      ψ.elim ∅ (toFeatures {.participant, .speaker}) =
        bundle {.participant, .speaker} (c.participants w) :=
    ⟨some (ofParticipants (c.participants w)), Set.mem_range_self _,
      toFeatures_ofParticipants hF _⟩
  rw [hdom, strengthen_preimage_Ici (φ := some p) ⟨y, (mem_participantSets_iff _).1 hy⟩
    fun w _ ↦ halt w]
  ext x
  simp [mem_participantSets_iff]

end PartialOrder

/-! ### The person of a sum -/

/-- The sum of referents of persons `p` and `q` is in the strengthened domain of `p ⊔ q`, if the
holder of a role is part of a sum only by being part of a summand. -/
theorem sup_mem_strengthen_dom {W E P T : Type*} [SemilatticeSup E]
    (c : SpeechAct.Context W E P T) {x y : E} {p q : Person}
    (h : ∀ r ⦃x y⦄, c.holder r ≤ x ⊔ y → c.holder r ≤ x ∨ c.holder r ≤ y) (hx : c.participants x ∈ p.participantSets)
    (hy : c.participants y ∈ q.participantSets) :
    x ⊔ y ∈ strengthen alts (dom c) (some (p ⊔ q)) := by
  have hxy := participants_sup_mem_participantSets c h hx hy
  rw [strengthen_dom c ⟨_, hxy⟩]
  exact hxy

end Person

/-! ### Gender -/

namespace Gender

open Presupposition ReferentGender

section PartialOrder

variable {E : Type*} [PartialOrder E] {gender : E → Option ReferentGender} {x : E}

/-- The genders that a gender competes with under Maximize Presupposition. The absent value has no
competitors. -/
def alts : Option UD.Gender → Set (Option UD.Gender)
  | none => ∅
  | some _ => {some .Masc, some .Fem, some .Neut}

/-- If some referent has a male part, then the strengthened masculine is defined of the referents
with a male part. -/
theorem strengthen_masculine (h : ∃ y, .male ∈ ofParts gender y) :
    strengthen alts (dom gender) (some .Masc) = {x | .male ∈ ofParts gender x} := by
  obtain ⟨y, hy⟩ := h
  rw [strengthen_eq_sdiff (ψ := some .Fem) (by simp [alts])
    ⟨by simp, fun hsub ↦ mem_dom_feminine.1 (hsub (by simp)) hy⟩]
  · ext x; simp
  · rintro χ (rfl | rfl | rfl) hss
    exacts [absurd rfl hss.ne, subset_rfl, dom_neuter_subset_dom_feminine gender]

/-- If the gendered parts of some referent are all female, then the strengthened feminine is defined
of such referents. -/
theorem strengthen_feminine (h : ∃ y, ofParts gender y = {.female}) :
    strengthen alts (dom gender) (some .Fem) = {x | ofParts gender x = {.female}} := by
  obtain ⟨y, hy⟩ := h
  have hm : .male ∉ ofParts gender y := by rw [hy]; simp
  rw [strengthen_eq_sdiff (ψ := some .Neut) (by simp [alts])
    ⟨dom_neuter_subset_dom_feminine gender, fun hsub ↦
      Set.singleton_ne_empty _ (hy ▸ mem_dom_neuter.1 (hsub (mem_dom_feminine.2 hm)))⟩]
  · ext x
    simp only [Set.mem_sdiff, mem_dom_feminine, mem_dom_neuter, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hm, hne⟩ ↦ Set.ext fun g ↦ ?_, fun hx ↦ by simp [hx]⟩
    obtain ⟨g', hg'⟩ := Set.nonempty_iff_ne_empty.2 hne
    cases g <;> cases g' <;> simp_all
  · rintro χ (rfl | rfl | rfl) hss
    exacts [absurd (by simp) hss.not_subset, absurd rfl hss.ne, subset_rfl]

variable (gender) in
/-- The strengthened neuter is defined of the referents with no gendered part. -/
theorem strengthen_neuter :
    strengthen alts (dom gender) (some .Neut) = {x | ofParts gender x = ∅} := by
  rw [strengthen_eq_self]
  · ext x; simp
  · rintro ψ (rfl | rfl | rfl) hss
    exacts [hss.not_subset (by simp), hss.not_subset (dom_neuter_subset_dom_feminine gender),
      hss.ne rfl]

theorem mem_strengthen_toUD {g : ReferentGender} (hx : ofParts gender x = {g}) :
    x ∈ strengthen alts (dom gender) (some g.toUD) := by
  cases g
  · rw [toUD, strengthen_masculine ⟨x, by simp [hx]⟩]
    simp [hx]
  · rw [toUD, strengthen_feminine ⟨x, hx⟩]
    exact hx

end PartialOrder

/-! ### The gender of a sum -/

section Sup

variable {E : Type*} [SemilatticeSup E] {gender : E → Option ReferentGender} {x y : E}

/-- A sum with a male part is in the strengthened domain of the masculine. -/
theorem sup_mem_strengthen_masculine (hx : .male ∈ ofParts gender x) :
    x ⊔ y ∈ strengthen alts (dom gender) (some .Masc) := by
  have hxy := monotone_ofParts gender (le_sup_left : x ≤ x ⊔ y) hx
  rw [strengthen_masculine ⟨_, hxy⟩]
  exact hxy

/-- The sum of a referent whose gendered parts are all female and one with no male part is in the
strengthened domain of the feminine, if a gendered individual is part of a sum only by being part of
a summand. -/
theorem sup_mem_strengthen_feminine
    (h : ∀ a, (gender a).isSome → ∀ ⦃x y⦄, a ≤ x ⊔ y → a ≤ x ∨ a ≤ y)
    (hx : ofParts gender x = {.female}) (hy : .male ∉ ofParts gender y) :
    x ⊔ y ∈ strengthen alts (dom gender) (some .Fem) := by
  have hxy : ofParts gender (x ⊔ y) = {.female} := by
    rw [ofParts_sup gender h, hx]
    exact Set.union_eq_left.2 fun g hg ↦ by cases g <;> [exact absurd hg hy; rfl]
  rw [strengthen_feminine ⟨_, hxy⟩]
  exact hxy

end Sup

end Gender
