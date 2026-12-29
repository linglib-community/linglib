/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Plurality.Cardinality
public import Linglib.Semantics.Plurality.Number
public import Linglib.Syntax.Number.System

/-!
# Number features on the configurations of a person

The referents with a given set of speech-act participants form a region, and Harbour's number
features act on it as on any region. Each such region is a copy of the natural numbers, a referent
corresponding to its number of others beyond the fewest its person allows. `[+minimal]` therefore
selects the one referent with the fewest others, the speaker alone, the addressee alone, the speaker
with the addressee, or a single other, and `[+minimal]` of `[−minimal]` the referent with one more,
the unit augmented. The atoms are the referents of one member, so the speaker with the addressee has
no singular.

The number labels cover what compositions of the two features select, whatever the person and
clusivity: the dual is `[+minimal]` of `[−atomic]`, the trial `[+minimal]` of `[−minimal]` of
`[−atomic]`, and the unit augmented `[+minimal]` of `[−minimal]`. The unit augmented is therefore
the trial of the inclusive and the dual of every other person.

A set of individuals has a configuration once each role has a holder. Where the two roles have
different holders, either feature selects from the sets whose configuration lies in a region those
whose configuration it selects from the region, so the statements above hold of the sets
themselves.

## Main definitions

* `Person.Configuration.orderIsoNat`: the order isomorphism with `ℕ` of the region of the referents
  with given participants.

## Main results

* `Person.Configuration.atomize_iterate_region_iff`: `[+minimal]` after `n` applications of
  `[−minimal]` selects the referent with `n` others beyond the fewest.
* `Person.Configuration.not_atom_of_participants_eq_univ`: the inclusive has no singular.
* `Person.Configuration.covered_dual`, `Person.Configuration.covered_trial`: the dual and the trial
  as compositions of the features.
* `Person.Configuration.covered_univ_unitAugmented`,
  `Person.Configuration.covered_unitAugmented_of_ne_univ`: the unit augmented is the trial of the
  inclusive and the dual elsewhere.
* `Person.Configuration.isValue_iff_eq_ofCard`: in a system of the singular, the plural and any of
  the dual and the trial, the value of a referent is that of its cardinality.
* `Person.Configuration.restrictAtomic_ofFinset_preimage`,
  `Person.Configuration.restrictMinimal_ofFinset_preimage`: `[±atomic]` and `[±minimal]` act on sets
  of individuals as they act on their configurations.

## References

* [harbour-2014]
* [bickel-nichols-2005]
* [corbett-2000]
* [cysouw-2003]
-/

@[expose] public section

namespace Person.Configuration

open SpeechAct Mereology Number

variable {x : Configuration} {s : Finset Role}

theorem mem_region_singleton :
    x ∈ region {s} ↔ x.participants = s ∧ minimum s ≤ x.others := by
  rw [mem_region_iff_minimum_le, Finset.mem_singleton]
  exact and_congr_right fun h ↦ by rw [h]

/-- The region of each set of participants is a copy of the natural numbers, a referent
corresponding to its number of others beyond the fewest. -/
def orderIsoNat (s : Finset Role) : region {s} ≃o ℕ where
  toFun x := x.1.others - minimum s
  invFun n := ⟨⟨s, minimum s + n⟩, mem_region_singleton.2 ⟨rfl, Nat.le_add_right _ _⟩⟩
  left_inv x := by
    obtain ⟨h, hx⟩ := mem_region_singleton.1 x.2
    exact Subtype.ext (Configuration.ext h.symm (Nat.add_sub_of_le hx))
  right_inv n := Nat.add_sub_cancel_left _ n
  map_rel_iff' {x y} := by
    obtain ⟨hx, hx'⟩ := mem_region_singleton.1 x.2
    obtain ⟨hy, hy'⟩ := mem_region_singleton.1 y.2
    rw [← Subtype.coe_le_coe, le_def, hx, hy]
    simp only [Equiv.coe_fn_mk, le_refl, true_and]
    omega

@[simp] theorem orderIsoNat_apply (x : region {s}) :
    orderIsoNat s x = x.1.others - minimum s := rfl

/-- The height of a referent among those with its participants is its number of others beyond the
fewest. -/
theorem height_region (x : region {s}) :
    Order.height x = (x.1.others - minimum s : ℕ) := by
  rw [← Order.height_orderIso (orderIsoNat s), Order.height_nat, orderIsoNat_apply]

/-- `[+minimal]` after `n` applications of `[−minimal]` to the region of a set of participants
selects its one referent with `n` others more than the fewest. -/
theorem atomize_iterate_region_iff (n : ℕ) :
    x ∈ atomize ((restrictMinimal false)^[n] (region {s})) ↔
      x = ⟨s, minimum s + n⟩ := by
  have key (hx : x ∈ region {s}) :=
    (mem_atomize_iterate_restrictMinimal_false_iff n (⟨x, hx⟩ : region {s})).trans <| by
      rw [height_region, Nat.cast_inj]
  constructor
  · intro h
    have hx := iterate_restrictMinimal_false_subset n _ (atomize_subset _ h)
    have hn := (key hx).1 h
    have := (mem_region_singleton.1 hx).2
    exact Configuration.ext (Finset.mem_singleton.1 hx.1) (by dsimp only at hn ⊢; omega)
  · rintro rfl
    exact (key (mem_region_singleton.2 ⟨rfl, Nat.le_add_right _ _⟩)).2 (Nat.add_sub_cancel_left _ n)

/-- `[+minimal]` of the region of a set of participants is its one referent with the fewest
others, the logical minimum. -/
theorem atomize_region_iff : x ∈ atomize (region {s}) ↔ x = ⟨s, minimum s⟩ :=
  atomize_iterate_region_iff 0

/-- `[+minimal]` of `[−minimal]` is the referent with one other more than the fewest, the unit
augmented. -/
theorem atomize_restrictMinimal_false_region_iff :
    x ∈ atomize (restrictMinimal false (region {s})) ↔
      x = ⟨s, minimum s + 1⟩ :=
  atomize_iterate_region_iff 1

/-- `[−minimal]` of the region of a set of participants is its referents with more than the
fewest others, the augmented. -/
theorem restrictMinimal_false_region_iff :
    x ∈ restrictMinimal false (region {s}) ↔
      x.participants = s ∧ minimum s < x.others := by
  rw [mem_restrictMinimal_false, atomize_region_iff, mem_region_singleton,
    Configuration.ext_iff]
  dsimp only
  grind

theorem ne_bot_iff_one_le_card : x ≠ ⊥ ↔ 1 ≤ x.card := by
  rw [Ne, eq_bot_iff_card_eq_zero]; omega

/-- The atoms are the configurations of one member: the speaker, the addressee, and a single
other. -/
theorem isAtom_iff_card_eq_one : IsAtom x ↔ x.card = 1 := by
  rw [isAtom_iff_of_fibration (grade_strictMono (𝕆 := ℕ)) (fun _ _ ↦ exists_le_grade_eq),
    Nat.isAtom_iff_eq_one, grade_eq_card]

/-- The speaker with the addressee is no atom, whatever its others: the inclusive has no
singular. -/
theorem not_atom_of_participants_eq_univ (h : x.participants = Finset.univ) : ¬ IsAtom x := by
  intro ha
  have h1 := isAtom_iff_card_eq_one.1 ha
  have h2 : (Finset.univ : Finset Role).card = 2 := by decide
  rw [card, h, h2] at h1
  omega

/-! ### The number labels

Each label with a fixed denotation covers the referents that a composition of `[±atomic]` and
`[±minimal]` selects, whatever the person and clusivity. -/

variable {S : Finset (Finset Role)}

theorem covered_singular : covered S .singular = restrictAtomic true (region S) := by
  ext x; simp only [covered, mem_restrictAtomic_true, isAtom_iff_card_eq_one]; rfl

theorem covered_plural : covered S .plural = restrictAtomic false (region S) := by
  ext x
  simp only [covered, mem_restrictAtomic_false, isAtom_iff_card_eq_one]
  exact and_congr_right fun h ↦ by have := ne_bot_iff_one_le_card.1 h.2; omega

theorem covered_minimal : covered S .minimal = restrictMinimal true (region S) := rfl

theorem covered_augmented : covered S .augmented = restrictMinimal false (region S) := rfl

theorem covered_unitAugmented :
    covered S .unitAugmented = restrictMinimal true (restrictMinimal false (region S)) := rfl

/-- The smallest referents of a region with at least `k` members, two or more, are those with
exactly `k`. -/
private theorem atomize_region_card_ge {k : ℕ} (hk : 2 ≤ k) :
    atomize {x ∈ region S | k ≤ x.card} = {x ∈ region S | x.card = k} := by
  have hc (s : Finset Role) : s.card ≤ 2 := s.card_le_univ
  have key : {x ∈ region S | k ≤ x.card} = region S ∩ card ⁻¹' Set.Ici k := rfl
  rw [key, atomize_inter_preimage (d := card)
    (fun _ _ _ _ h ↦ grade_strictMono (𝕆 := ℕ) h), atomize_Ici]
  · rfl
  · intro x hx j hj hjx
    have := hc x.participants
    rw [Set.mem_Ici] at hj
    have hcard : (⟨x.participants, j - x.participants.card⟩ : Configuration).card = j := by
      simp only [card]; omega
    exact ⟨⟨x.participants, j - x.participants.card⟩,
      ⟨hx.1, ne_bot_iff_one_le_card.2 (by omega)⟩,
      ⟨subset_rfl, by simp only [card] at hjx ⊢; omega⟩, hcard⟩

/-- The dual is `[+minimal]` of `[−atomic]`. -/
theorem covered_dual :
    covered S .dual = restrictMinimal true (restrictAtomic false (region S)) := by
  rw [← covered_plural]; exact (atomize_region_card_ge le_rfl).symm

/-- The trial is `[+minimal]` of `[−minimal]` of `[−atomic]`. -/
theorem covered_trial :
    covered S .trial =
      restrictMinimal true (restrictMinimal false (restrictAtomic false (region S))) := by
  have h : restrictMinimal false (restrictAtomic false (region S)) =
      {x ∈ region S | 3 ≤ x.card} := by
    ext x
    rw [mem_restrictMinimal_false, ← restrictMinimal_true, ← covered_dual, ← covered_plural]
    simp only [covered, Set.mem_ofPred_eq]
    grind
  rw [h]; exact (atomize_region_card_ge (by omega)).symm

/-- The unit augmented of the inclusive is its trial. -/
theorem covered_univ_unitAugmented :
    covered {.univ} .unitAugmented = covered {.univ} .trial := by
  ext x
  rw [covered_unitAugmented, restrictMinimal_true, atomize_restrictMinimal_false_region_iff]
  simp only [covered, Set.mem_ofPred_eq, mem_region_singleton, Configuration.ext_iff, card]
  have h : (Finset.univ : Finset Role).card = 2 := rfl
  rw [minimum_of_nonempty Finset.univ_nonempty]
  constructor <;> rintro ⟨hx, _⟩ <;> simp_all; omega

/-- The unit augmented of any other person is its dual. -/
theorem covered_unitAugmented_of_ne_univ (hs : s ≠ .univ) :
    covered {s} .unitAugmented = covered {s} .dual := by
  have hc : s.card + minimum s = 1 := by revert s; decide
  ext x
  rw [covered_unitAugmented, restrictMinimal_true, atomize_restrictMinimal_false_region_iff]
  simp only [covered, Set.mem_ofPred_eq, mem_region_singleton, Configuration.ext_iff, card]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, by omega⟩, by omega⟩
  · rintro ⟨⟨rfl, _⟩, h⟩; exact ⟨rfl, by omega⟩

/-- A referent that a number label of fixed cardinality covers has that many members. -/
theorem card_eq_of_mem_exactCard {n : Number} {k : ℕ+} (hk : k ∈ n.exactCard)
    (h : x ∈ covered S n) : x.card = k := by
  cases n <;> simp only [exactCard, Option.mem_def, Option.some.injEq, reduceCtorEq] at hk <;>
    subst hk <;> exact h.2

/-- In a system of the singular, the plural and any of the dual and the trial, the value of a
referent is the value of its cardinality, whatever its person. -/
theorem isValue_iff_eq_ofCard {s : Finset Number} {v : Number}
    (hs : s ⊆ {.singular, .dual, .trial, .plural}) (h₁ : .singular ∈ s) (h₂ : .plural ∈ s)
    (hx : x ∈ region S) :
    IsValue s S x v ↔ v = ofCard s ⟨x.card, ne_bot_iff_one_le_card.1 hx.2⟩ := by
  have hpos := ne_bot_iff_one_le_card.1 hx.2
  have hsucc : (⟨x.participants, x.others + 1⟩ : Configuration) ∈ region S :=
    ⟨hx.1, ne_bot_iff_one_le_card.2 (by simp only [card]; omega)⟩
  have hc : (⟨x.participants, x.others + 1⟩ : Configuration).card = x.card + 1 := by
    simp only [card]; omega
  have key (n : Number) (hn : n ∈ s) (hd : n.IsDeterminate) :
      x ∈ covered S n ↔ n.exactCard = some ⟨x.card, hpos⟩ := by
    have := hs hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl
    iterate 3 simp [covered, exactCard, ← PNat.coe_inj, hx.1, hx.2, eq_comm]
    exact absurd hd (by decide)
  have hpl (n : Number) (hn : n ∈ s) (hd : ¬ n.IsDeterminate) : n = .plural := by
    have := hs hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd (by decide) hd
  by_cases hd : (ofCard s ⟨x.card, hpos⟩).IsDeterminate
  · obtain ⟨hw, he⟩ := (ofCard_eq_iff hd).1 rfl
    generalize ofCard s ⟨x.card, hpos⟩ = w at hd hw he ⊢
    have hcard {y : Configuration} (hy : y ∈ covered S w) : y.card = x.card :=
      card_eq_of_mem_exactCard he hy
    have hsub {n : Number} (hn : n ∈ s) (hxn : x ∈ covered S n) : covered S w ⊆ covered S n := by
      by_cases hn' : n.IsDeterminate
      · rw [exactCardPEquiv.inj ((key n hn hn').1 hxn) he]
      · obtain rfl := hpl n hn hn'
        exact fun y hy ↦ ⟨covered_subset_region w hy, (hcard hy).symm ▸ hxn.2⟩
    refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ ⟨⟨hw, (key w hw hd).2 he⟩, fun n hn _ ↦ hsub hn.1 hn.2⟩⟩
    by_cases hv' : v.IsDeterminate
    · exact exactCardPEquiv.inj ((key v hv.1.1 hv').1 hv.1.2) he
    · obtain rfl := hpl v hv.1.1 hv'
      have h2 : 2 ≤ x.card := hv.1.2.2
      have := hcard (hv.2 ⟨hw, (key w hw hd).2 he⟩ (hsub h₂ hv.1.2)
        (show _ ∈ covered S .plural from ⟨hsucc, by omega⟩))
      omega
  · have hn := ofCard_eq_plural_iff_forall.1 (ofCard_eq_plural_iff.2 hd)
    rw [ofCard_eq_plural_iff.2 hd]
    have hall (n : Number) (hns : n ∈ s) (hxn : x ∈ covered S n) : n = .plural :=
      hpl n hns fun hd' ↦ hn n hns ((key n hns hd').1 hxn)
    have h1 : x.card ≠ 1 := fun h ↦ hn _ h₁ (by simp [exactCard, h])
    refine ⟨fun hv ↦ hall v hv.1.1 hv.1.2, fun hv ↦ hv ▸ ⟨⟨h₂, hx, by omega⟩, fun n hn _ ↦ ?_⟩⟩
    rw [hall n hn.1 hn.2]

section OfFinset

variable {ι : Type*} [DecidableEq ι] {h : Role → ι} (hh : Function.Injective h) (v : Bool)
  (R : Set Configuration)

include hh

/-- `[±atomic]` selects from the sets of individuals whose configuration lies in a region those
whose configuration it selects from the region. -/
theorem restrictAtomic_ofFinset_preimage :
    restrictAtomic v (ofFinset h ⁻¹' R) = ofFinset h ⁻¹' restrictAtomic v R :=
  restrictAtomic_preimage (ofFinset_strictMono h) (fun _ _ ↦ exists_le_ofFinset_eq hh) v R

/-- `[±minimal]` selects from the sets of individuals whose configuration lies in a region those
whose configuration it selects from the region. -/
theorem restrictMinimal_ofFinset_preimage :
    restrictMinimal v (ofFinset h ⁻¹' R) = ofFinset h ⁻¹' restrictMinimal v R :=
  restrictMinimal_preimage (ofFinset_strictMono h) (fun _ _ ↦ exists_le_ofFinset_eq hh) v R

end OfFinset

end Person.Configuration
