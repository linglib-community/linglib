/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Presupposition.Strengthening
public import Linglib.Semantics.Reference.Context.Participants
public import Linglib.Semantics.Reference.Gender
public import Linglib.Syntax.Gender.Bivalent
public import Linglib.Syntax.Person.Decomposition
public import Linglib.Syntax.Person.Deixis

/-!
# The presuppositions of person and gender

The *domain* of a person or gender feature is the set of referents that it is defined of. The domain
of a bundle of features is the intersection of the domains of its features. Under Maximize
Presupposition a form is used only where no stronger competitor is defined, which gives each person
and gender a *strengthened* domain. The first person is defined of the referents that include the
speaker, so the third person, which has no presupposition, is not used of them.

## Main definitions

* `Person.Features.dom c F`: the domain of a bundle `F` of person features at the context `c`.
* `Person.dom c p`: the domain of an optional person `p` at the context `c`.
* `Gender.dom gender g`: the domain of an optional gender `g`, given the gender of individuals.
* `Person.alts p`, `Gender.alts g`: the values that a person or gender competes with.

## Main results

* `Person.strengthen_dom`: a strengthened person is defined of the referents whose participants it
  covers.
* `Person.sup_mem_strengthen_dom`: the sum of referents of persons `p` and `q` is in the
  strengthened domain of `p ⊔ q`.
* `Gender.strengthen_masculine`, `Gender.strengthen_feminine`: the strengthened masculine is defined
  of the referents with a male part, and the strengthened feminine of those whose gendered parts are
  all female.

## Implementation notes

The gender of individuals is an argument and not a class on the entity type, so that it can differ
between contexts. A person is the bundle of its [participant] and [speaker] features, which does not
distinguish the inclusive from the exclusive. The agent and the addressee are required to be parts
of a referent and not only to overlap it.

## References

* [sauerland-2003]
* [sauerland-2008b]
* [wang-r-2023]
* [schlenker-2012]
-/

@[expose] public section

/-! ### Person features -/

namespace Person

open Presupposition

variable {W E P T : Type*} [PartialOrder E] (c : SpeechAct.Context W E P T) {x : E}

/-- The domain of a person feature at a context consists of the referents that include the holder of
one of its roles. -/
def Feature.dom (f : Feature) : Set E := ⋃ r ∈ f.roles, Set.Ici (c.holder r)

@[simp] theorem Feature.mem_dom_speaker : x ∈ Feature.dom c .speaker ↔ c.agent ≤ x := by
  simp [Feature.dom]

@[simp] theorem Feature.mem_dom_addressee : x ∈ Feature.dom c .addressee ↔ c.addressee ≤ x := by
  simp [Feature.dom]

@[simp] theorem Feature.mem_dom_participant :
    x ∈ Feature.dom c .participant ↔ c.agent ≤ x ∨ c.addressee ≤ x := by
  simp [Feature.dom, SpeechAct.Role.exists_role]

theorem Feature.mem_dom_iff (f : Feature) : x ∈ Feature.dom c f ↔ Bears (c.participants x) f := by
  simp only [Feature.dom, Set.mem_iUnion₂, Set.mem_Ici, Bears, Finset.not_disjoint_iff,
    SpeechAct.Context.mem_participants, exists_prop, and_comm]

theorem Feature.dom_anti : Antitone (Feature.dom c : Feature → Set E) := fun _ _ h _ hx ↦
  (Feature.mem_dom_iff c _).2 (Feature.le_iff_forall_bears.1 h _ ((Feature.mem_dom_iff c _).1 hx))

theorem ValuedFeature.preimage_participants_plus (f : Feature) :
    c.participants ⁻¹' ↑(⟨f, .plus⟩ : ValuedFeature).participantSets = Feature.dom c f := by
  ext x; simp [ValuedFeature.Holds, Feature.mem_dom_iff]

theorem ValuedFeature.preimage_participants_minus (f : Feature) :
    c.participants ⁻¹' ↑(⟨f, .minus⟩ : ValuedFeature).participantSets = (Feature.dom c f)ᶜ := by
  ext x; simp [ValuedFeature.Holds, Feature.mem_dom_iff]

/-! ### Bundles of person features -/

/-- The domain of a bundle of person features is the intersection of the domains of its features. -/
def Features.dom (F : Features) : Set E := F.inf (Feature.dom c)

variable {F G : Features}

theorem Features.mem_dom : x ∈ Features.dom c F ↔ ∀ f ∈ F, Bears (c.participants x) f := by
  simp [Features.dom, Finset.inf_set_eq_iInter, Feature.mem_dom_iff]

@[simp] theorem Features.dom_empty : Features.dom c ∅ = (Set.univ : Set E) := rfl

/-- A bundle is defined of the referents whose own bundle includes it. -/
theorem Features.dom_eq_preimage_Ici (F : Features) :
    Features.dom c F = (fun x ↦ bundle Finset.univ (c.participants x)) ⁻¹' Set.Ici F := by
  ext x; simp [Features.mem_dom, Finset.subset_iff]

theorem Features.dom_eq_preimage_lowerPolar (F : Features) :
    Features.dom c F = c.participants ⁻¹' lowerPolar Bears ↑F := by
  ext x; simp [Features.mem_dom, mem_lowerPolar_iff]

theorem Features.dom_anti : Antitone (Features.dom c : Features → Set E) :=
  fun _ _ h ↦ Finset.inf_mono h

/-- Among all bundles, the bundle of some referent is strengthened to the referents whose bundle it
is. -/
theorem Features.strengthen_dom (h : ∃ y, bundle Finset.univ (c.participants y) = F) :
    strengthen (fun _ ↦ Set.univ) (Features.dom c) F =
      {x | bundle Finset.univ (c.participants x) = F} := by
  rw [funext (Features.dom_eq_preimage_Ici c)]
  exact strengthen_preimage_Ici (β := id) h fun w _ ↦ ⟨_, trivial, rfl⟩

/-- The domains of the exclusive first person and of the second person are not nested, if neither
the agent nor the addressee is part of the other. -/
theorem Features.not_dom_subset_dom (h₁ : ¬ c.agent ≤ c.addressee) (h₂ : ¬ c.addressee ≤ c.agent) :
    ¬ Features.dom c {.participant, .speaker} ⊆ Features.dom c {.participant, .addressee} ∧
      ¬ Features.dom c {.participant, .addressee} ⊆ Features.dom c {.participant, .speaker} := by
  refine ⟨fun h ↦ h₂ ?_, fun h ↦ h₁ ?_⟩
  · simpa [Features.dom] using h (a := c.agent) (by simp [Features.dom])
  · simpa [Features.dom] using h (a := c.addressee) (by simp [Features.dom])

/-! ### The three persons -/

/-- The domain of an optional person at a context: the referents that include the agent for the
first person, those that include the agent or the addressee for the second, and all referents
otherwise. -/
def dom (p : Option Person) : Set E :=
  p.elim Set.univ fun p ↦ Features.dom c (p.toFeatures {.participant, .speaker})

@[simp] theorem dom_none : dom c none = Set.univ := rfl

@[simp] theorem mem_dom_first : x ∈ dom c (some .first) ↔ c.agent ≤ x := by
  simp [dom, Features.dom, or_and_right]

@[simp] theorem mem_dom_second : x ∈ dom c (some .second) ↔ c.agent ≤ x ∨ c.addressee ≤ x := by
  simp [dom, Features.dom]

@[simp] theorem dom_third : dom c (some .third) = Set.univ := by
  simp [dom]

theorem dom_anti {p q : Person} (h : p ≤ q) : dom c (some q) ⊆ dom c (some p) :=
  Features.dom_anti c (toFeatures_subset_toFeatures_iff.2 h)

/-- The domains of two persons are nested. -/
theorem dom_subset_or_subset (p q : Person) :
    dom c (some p) ⊆ dom c (some q) ∨ dom c (some q) ⊆ dom c (some p) :=
  (le_total q p).imp (dom_anti c) (dom_anti c)

theorem participants_mem_participantSets_iff {p : Person} :
    c.participants x ∈ p.participantSets ↔ ∀ f ∈ ({.participant, .speaker} : Features),
      (x ∈ Feature.dom c f ↔ f ∈ p.toFeatures {.participant, .speaker}) := by
  rw [mem_participantSets_iff, Finset.ext_iff]
  refine forall_congr' fun f ↦ ?_
  simp only [mem_bundle, Feature.mem_dom_iff]
  by_cases hf : f ∈ ({.participant, .speaker} : Features)
  · simp [hf, mem_toFeatures]
  · simp [hf, mem_toFeatures]

theorem participants_mem_participantSets_first :
    c.participants x ∈ Person.first.participantSets ↔ c.agent ≤ x := by
  by_cases h : c.agent ≤ x <;> by_cases h' : c.addressee ≤ x <;>
    simp [mem_participantSets_iff_eq_ofParticipants, ofParticipants, h, h']

theorem participants_mem_participantSets_second :
    c.participants x ∈ Person.second.participantSets ↔ c.addressee ≤ x ∧ ¬ c.agent ≤ x := by
  by_cases h : c.agent ≤ x <;> by_cases h' : c.addressee ≤ x <;>
    simp [mem_participantSets_iff_eq_ofParticipants, ofParticipants, h, h']

theorem participants_mem_participantSets_third :
    c.participants x ∈ Person.third.participantSets ↔ ¬ c.agent ≤ x ∧ ¬ c.addressee ≤ x := by
  by_cases h : c.agent ≤ x <;> by_cases h' : c.addressee ≤ x <;>
    simp [mem_participantSets_iff_eq_ofParticipants, ofParticipants, h, h']

theorem exists_participants_mem_participantSets_second :
    (∃ y, c.participants y ∈ Person.second.participantSets) ↔ ¬ c.agent ≤ c.addressee := by
  simp only [participants_mem_participantSets_second]
  exact ⟨fun ⟨_, hy, hn⟩ h ↦ hn (h.trans hy), fun h ↦ ⟨_, le_rfl, h⟩⟩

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

/-! ### The person of a sum -/

section Sup

variable {W E P T : Type*} [SemilatticeSup E] (c : SpeechAct.Context W E P T) {x y : E}
  {p q : Person} (h : ∀ r ⦃x y⦄, c.holder r ≤ x ⊔ y → c.holder r ≤ x ∨ c.holder r ≤ y)

include h

/-- The sum of referents of persons `p` and `q` is of person `p ⊔ q`, if the holder of a role is
part of a sum only by being part of a summand. -/
theorem participants_sup_mem_participantSets (hx : c.participants x ∈ p.participantSets)
    (hy : c.participants y ∈ q.participantSets) :
    c.participants (x ⊔ y) ∈ (p ⊔ q).participantSets :=
  participantSets_sups_subset p q <|
    c.participants_sup_iff.2 h x y ▸ Finset.mem_sups.2 ⟨_, hx, _, hy, rfl⟩

/-- The sum of referents of persons `p` and `q` is in the strengthened domain of `p ⊔ q`, if the
holder of a role is part of a sum only by being part of a summand. -/
theorem sup_mem_strengthen_dom (hx : c.participants x ∈ p.participantSets)
    (hy : c.participants y ∈ q.participantSets) :
    x ⊔ y ∈ strengthen alts (dom c) (some (p ⊔ q)) := by
  have hxy := participants_sup_mem_participantSets c h hx hy
  rw [strengthen_dom c ⟨_, hxy⟩]
  exact hxy

end Sup

end Person

/-! ### Gender -/

namespace Gender

open Presupposition ReferentGender

section PartialOrder

variable {E : Type*} [PartialOrder E] (gender : E → Option ReferentGender) {x y : E}

/-- The domain of a gender feature: the referents with no male part for [feminine], and those with
no gendered part for [neuter]. -/
def Feature.dom : Feature → Set E
  | .feminine => {x | .male ∉ ofParts gender x}
  | .neuter => {x | ofParts gender x = ∅}

theorem Feature.dom_anti : Antitone (Feature.dom gender)
  | .feminine, .feminine, _ | .neuter, .neuter, _ => subset_rfl
  | .feminine, .neuter, _ => fun _ (hx : ofParts gender _ = ∅) ↦ by simp [Feature.dom, hx]
  | .neuter, .feminine, h => absurd h (by decide)

/-- The domain of an optional gender: the referents with no male part for the feminine, those with
no gendered part for the neuter, and all referents otherwise. -/
def dom (g : Option UD.Gender) : Set E :=
  (g.bind Features.ofUD).elim Set.univ (·.inf (Feature.dom gender))

@[simp] theorem dom_none : dom gender none = Set.univ := rfl

@[simp] theorem dom_masculine : dom gender (some .Masc) = Set.univ := by
  simp [dom, Features.ofUD, Features.masculine]

variable {gender}

@[simp] theorem mem_dom_feminine : x ∈ dom gender (some .Fem) ↔ .male ∉ ofParts gender x := by
  simp [dom, Features.ofUD, Features.feminine_eq, Feature.dom]

@[simp] theorem mem_dom_neuter : x ∈ dom gender (some .Neut) ↔ ofParts gender x = ∅ := by
  simp only [dom, Features.ofUD, Option.bind_some, Option.elim_some, Features.neuter_eq,
    Finset.inf_insert, Finset.inf_singleton, Feature.dom]
  exact ⟨And.right, fun h ↦ ⟨by simp [h], h⟩⟩

variable (gender)

theorem dom_neuter_subset_dom_feminine : dom gender (some .Neut) ⊆ dom gender (some .Fem) :=
  Finset.inf_mono (by decide : Features.feminine ⊆ Features.neuter)

/-- The genders that a gender competes with under Maximize Presupposition. The absent value has no
competitors. -/
def alts : Option UD.Gender → Set (Option UD.Gender)
  | none => ∅
  | some _ => {some .Masc, some .Fem, some .Neut}

variable {gender}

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
