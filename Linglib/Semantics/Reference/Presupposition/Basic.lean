/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Reference.Context.Participants
public import Linglib.Semantics.Reference.Gender
public import Linglib.Syntax.Gender.Bivalent
public import Linglib.Syntax.Person.Decomposition
public import Linglib.Syntax.Person.Deixis

/-!
# The presuppositions of person and gender

The *domain* of a person or gender feature is the set of referents that it is defined of. The domain
of a bundle of features is the intersection of the domains of its features. The first person is
defined of the referents that include the speaker, the second of those that include the speaker or
the addressee, and the third person has no presupposition. The masculine has none either, the
feminine is defined of the referents with no male part, and the neuter of those with no gendered
part.

## Main definitions

* `Person.Features.dom c F`: the domain of a bundle `F` of person features at the context `c`.
* `Person.dom c p`: the domain of an optional person `p` at the context `c`.
* `Gender.dom gender g`: the domain of an optional gender `g`, given the gender of individuals.

## Main results

* `Person.dom_subset_or_subset`: the domains of two persons are nested.
* `Person.participants_sup_mem_participantSets`: the sum of referents of persons `p` and `q` is of
  person `p ⊔ q`.

## Implementation notes

The gender of individuals is an argument and not a class on the entity type, so that it can differ
between contexts. A person is the bundle of its [participant] and [speaker] features, which does not
distinguish the inclusive from the exclusive. The agent and the addressee are required to be parts
of a referent and not only to overlap it.

## References

* [sauerland-2003]
* [sauerland-2008b]
* [wang-r-2023]
-/

@[expose] public section

/-! ### Person features -/

namespace Person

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

end Sup

end Person

/-! ### Gender -/

namespace Gender

open ReferentGender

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

variable (gender) in
theorem dom_neuter_subset_dom_feminine : dom gender (some .Neut) ⊆ dom gender (some .Fem) :=
  Finset.inf_mono (by decide : Features.feminine ⊆ Features.neuter)

end Gender
