/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.Grade
public import Linglib.Syntax.Person.Category
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Minimal

/-!
# Configurations of a referent

The *configuration* of a referent is the set of speech-act participants it contains together with
the number of its other members. The speaker with one other has the speaker and one. One
configuration lies below another when it has a subset of the participants and no more others, as the
configuration of a part lies below that of the whole, and the order is graded by the number of
members. Cysouw's referential categories are the configurations with several others counted alike.

A finite set of individuals has a configuration once each role has a holder: the roles whose holders
it contains, with the number of its members that hold no role. A proper part of a set has a
configuration strictly below that of the set, and where the two roles have different holders every
configuration below that of a set is the configuration of a part of it.

## Main definitions

* `Person.Configuration`: the participants of a referent and the number of its others.
* `Person.Configuration.category x`: the referential category of `x`.
* `Person.Configuration.region S`: the referents with participants among `S`.
* `Person.Configuration.ofFinset h u`: the configuration of the set `u` of individuals, `h` giving
  the holder of each role.

## Main results

* `Person.Configuration.category_eq_none_iff`, `Person.Configuration.category_eq_some_iff`: every
  configuration but the empty one has a category, with its participants and its others counted.
* `Person.Configuration.exists_le_ofFinset_eq`: every configuration below that of a set is the
  configuration of a part of it.

## Implementation notes

The order is the product order on the two fields. No join is given: the configuration of a sum of
two referents depends on the others they share, which a configuration does not record.

The holders of the roles are a function and not an embedding: one individual may hold both roles, as
a speaker addressing themself does, and the order lemmas hold of any such function. The lemmas that
count members or build a part take the injectivity of the holders as a hypothesis.

## References

* [cysouw-2003]
-/

@[expose] public section

namespace Person

open SpeechAct

/-- The configuration of a referent consists of the speech-act participants it contains and the
number of its other members. -/
@[ext]
structure Configuration where
  /-- The speech-act participants the referent contains. -/
  participants : Finset Role
  /-- The number of members that are not participants. -/
  others : ℕ

namespace Configuration

variable {x y : Configuration} {s : Finset Role}

/-- The pair of the participants and the number of others, the injection that induces the
order. -/
def toProd (x : Configuration) : Finset Role × ℕ := (x.participants, x.others)

theorem toProd_injective : Function.Injective toProd := fun _ _ h ↦
  Configuration.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance : DecidableEq Configuration := toProd_injective.decidableEq

instance : LE Configuration := ⟨fun x y ↦ x.participants ⊆ y.participants ∧ x.others ≤ y.others⟩

theorem le_def : x ≤ y ↔ x.participants ⊆ y.participants ∧ x.others ≤ y.others := Iff.rfl

instance : DecidableLE Configuration := fun _ _ ↦ decidable_of_iff' _ le_def

instance : PartialOrder Configuration := { PartialOrder.lift toProd toProd_injective with
  le := (· ≤ ·) }

/-- `toProd` as an order isomorphism. -/
@[simps]
def toProdIso : Configuration ≃o Finset Role × ℕ where
  toFun := toProd
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

instance : LocallyFiniteOrderBot Configuration := toProdIso.locallyFiniteOrderBot

/-- The empty configuration, of no referent, lies below every other. -/
instance : OrderBot Configuration where
  bot := ⟨∅, 0⟩
  bot_le _ := ⟨Finset.empty_subset _, Nat.zero_le _⟩

@[simp] theorem participants_bot : (⊥ : Configuration).participants = ∅ := rfl

@[simp] theorem others_bot : (⊥ : Configuration).others = 0 := rfl

/-- The number of members of a referent with the configuration. -/
def card (x : Configuration) : ℕ := x.participants.card + x.others

theorem eq_bot_iff_card_eq_zero : x = ⊥ ↔ x.card = 0 := by
  simp [Configuration.ext_iff, card]

/-- Configurations are graded by the number of members. -/
instance : GradeMinOrder ℕ Configuration :=
  letI : GradeOrder ℕ Configuration := .liftRight toProd toProdIso.strictMono fun _ _ ↦
    (apply_covBy_apply_iff toProdIso).2
  { this with isMin_grade := fun a ha ↦ by rw [isMin_iff_eq_bot.1 ha]; exact isMin_bot }

theorem grade_eq_card (x : Configuration) : grade ℕ x = x.card := rfl

theorem card_le_card (h : x ≤ y) : x.card ≤ y.card := grade_mono (𝕆 := ℕ) h

/-- The fewest others a referent with the participants `s` has: one where it has no participant,
none otherwise. -/
def minimum (s : Finset Role) : ℕ := if s = ∅ then 1 else 0

@[simp] theorem minimum_empty : minimum ∅ = 1 := rfl

theorem minimum_of_nonempty (h : s.Nonempty) : minimum s = 0 := by simp [minimum, h.ne_empty]

/-- A configuration is of some referent exactly when it has at least the minimum of others. -/
theorem ne_bot_iff_minimum_le : x ≠ ⊥ ↔ minimum x.participants ≤ x.others := by
  obtain ⟨s, n⟩ := x
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp [Configuration.ext_iff, Nat.one_le_iff_ne_zero]
  · simp [Configuration.ext_iff, minimum_of_nonempty h, h.ne_empty]

/-- The referential category of a configuration, several others counting alike, and none for
the empty configuration. -/
def category (x : Configuration) : Option Category :=
  match decide (Role.speaker ∈ x.participants), decide (Role.addressee ∈ x.participants),
    x.others with
  | true, true, 0 => some .speakerAddressee
  | true, true, _ + 1 => some .speakerAddresseeOthers
  | true, false, 0 => some .speaker
  | true, false, _ + 1 => some .speakerOthers
  | false, true, 0 => some .addressee
  | false, true, _ + 1 => some .addresseeOthers
  | false, false, 0 => none
  | false, false, 1 => some .other
  | false, false, _ + 2 => some .others

@[simp] theorem category_bot : (⊥ : Configuration).category = none := rfl

/-- Only the configuration of no referent has no category. -/
@[simp] theorem category_eq_none_iff : x.category = none ↔ x = ⊥ := by
  obtain ⟨s, n⟩ := x
  rcases n with _ | _ | n
  · revert s; decide
  · revert s; decide
  · simp only [category, Configuration.ext_iff, others_bot]
    split <;> simp_all

/-- A category is that of a configuration exactly when it has the configuration's participants
and counts its others, one or several beside no participant and none or some beside one. -/
theorem category_eq_some_iff {c : Category} :
    x.category = some c ↔ c.participants = x.participants ∧
      c.otherCount = min x.others (if x.participants = ∅ then 2 else 1) := by
  obtain ⟨s, n⟩ := x
  rcases n with _ | _ | n
  · revert s c; decide
  · revert s c; decide
  · have h1 : category ⟨s, n + 2⟩ = category ⟨s, 2⟩ := by
      simp only [category]; split <;> simp_all
    have h2 : min (n + 2) (if s = ∅ then 2 else 1) = min 2 (if s = ∅ then 2 else 1) := by
      split_ifs <;> omega
    rw [h1]
    change _ ↔ c.participants = s ∧ (c.otherCount : ℕ) = min (n + 2) _
    rw [h2]
    clear h1 h2
    revert s c; decide

/-! ### Regions -/

/-- The region of `S` is the referents whose participants are among `S`. -/
def region (S : Finset (Finset Role)) : Set Configuration := {x | x.participants ∈ S ∧ x ≠ ⊥}

variable {S : Finset (Finset Role)}

@[simp] theorem mem_region : x ∈ region S ↔ x.participants ∈ S ∧ x ≠ ⊥ := Iff.rfl

theorem mem_region_iff_minimum_le :
    x ∈ region S ↔ x.participants ∈ S ∧ minimum x.participants ≤ x.others :=
  and_congr_right' ne_bot_iff_minimum_le

instance : DecidablePred (· ∈ region S) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-! ### The configuration of a set of individuals -/

variable {ι : Type*} [DecidableEq ι] (h : Role → ι) {u v : Finset ι} {r : Role}

/-- The configuration of a set of individuals, `h r` being the holder of the role `r`: the roles
whose holders it contains and the number of its members holding no role. -/
def ofFinset (u : Finset ι) : Configuration :=
  ⟨Finset.univ.filter (h · ∈ u), (u \ Finset.univ.image h).card⟩

@[simp] theorem mem_participants_ofFinset : r ∈ (ofFinset h u).participants ↔ h r ∈ u := by
  simp [ofFinset]

theorem participants_ofFinset_sdiff (u v : Finset ι) :
    (ofFinset h (u \ v)).participants =
      (ofFinset h u).participants \ (ofFinset h v).participants := by
  ext; simp

theorem ofFinset_mono : Monotone (ofFinset h) := fun _ _ hvu ↦
  ⟨fun _ hr ↦ (mem_participants_ofFinset h).2 (hvu ((mem_participants_ofFinset h).1 hr)),
    Finset.card_le_card (Finset.sdiff_subset_sdiff hvu subset_rfl)⟩

/-- `ofFinset` as an order homomorphism. -/
@[simps]
def ofFinsetHom : Finset ι →o Configuration := ⟨ofFinset h, ofFinset_mono h⟩

/-- A proper part of a set of individuals has a strictly smaller configuration. -/
theorem ofFinset_strictMono : StrictMono (ofFinset h) := fun v u hlt ↦ by
  refine lt_of_le_of_ne (ofFinset_mono h hlt.le) fun he ↦ hlt.ne (le_antisymm hlt.le fun z hz ↦ ?_)
  have ho : v \ Finset.univ.image h = u \ Finset.univ.image h :=
    Finset.eq_of_subset_of_card_le (Finset.sdiff_subset_sdiff hlt.le subset_rfl)
      (congrArg others he).ge
  by_cases hzr : z ∈ Finset.univ.image h
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hzr
    exact (mem_participants_ofFinset h).1
      (congrArg participants he ▸ (mem_participants_ofFinset h).2 hz)
  · exact (Finset.mem_sdiff.1 (ho ▸ Finset.mem_sdiff.2 ⟨hz, hzr⟩)).1

section Injective

variable {h} (hh : Function.Injective h)

include hh

/-- With different holders for the two roles, the configuration of a set has as many members as
the set. -/
theorem card_ofFinset (u : Finset ι) : (ofFinset h u).card = u.card := by
  rw [card, ofFinset, ← Finset.card_image_of_injective _ hh,
    ← Finset.card_inter_add_card_sdiff u (Finset.univ.image h)]
  congr 2
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  exact ⟨fun ⟨r, hr, e⟩ ↦ ⟨e ▸ hr, r, e⟩, fun ⟨hz, r, e⟩ ↦ ⟨r, e ▸ hz, e⟩⟩

theorem others_ofFinset (u : Finset ι) :
    (ofFinset h u).others = u.card - (ofFinset h u).participants.card :=
  Nat.eq_sub_of_add_eq' (card_ofFinset hh u)

/-- Every configuration below that of a set of individuals is the configuration of a part of
it, the two roles having different holders. -/
theorem exists_le_ofFinset_eq {y : Configuration} (hle : y ≤ ofFinset h u) :
    ∃ v ≤ u, ofFinset h v = y := by
  obtain ⟨t, m⟩ := y
  obtain ⟨ht, hm⟩ := hle
  obtain ⟨o, ho, rfl⟩ := Finset.exists_subset_card_eq hm
  have ho' : ∀ z ∈ o, z ∈ u ∧ z ∉ Finset.univ.image h := fun z hz ↦ Finset.mem_sdiff.1 (ho hz)
  refine ⟨t.image h ∪ o, fun z hz ↦ ?_, Configuration.ext ?_ ?_⟩
  · rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
      exact (mem_participants_ofFinset h).1 (ht hr)
    · exact (ho' z hz).1
  · ext r
    simp only [mem_participants_ofFinset, Finset.mem_union, Finset.mem_image]
    exact ⟨fun hr ↦ hr.elim (fun ⟨r', hr', e⟩ ↦ hh e ▸ hr')
      fun hr ↦ absurd (Finset.mem_image_of_mem h (Finset.mem_univ r)) (ho' _ hr).2,
      fun hr ↦ Or.inl ⟨r, hr, rfl⟩⟩
  · change ((t.image h ∪ o) \ Finset.univ.image h).card = o.card
    congr 1
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hz, hzr⟩ ↦ hz.resolve_left fun ⟨r, _, e⟩ ↦ hzr ⟨r, e⟩,
      fun hz ↦ ⟨Or.inr hz, by simpa using (ho' z hz).2⟩⟩

end Injective

end Configuration

end Person
