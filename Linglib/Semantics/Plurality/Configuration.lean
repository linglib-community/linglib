/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Plurality.Cardinality
public import Linglib.Semantics.Plurality.Number
public import Linglib.Syntax.Person.Configuration

/-!
# Number features on the configurations of a person

The referents with a given set of speech-act participants form a region, and Harbour's number
features act on it as on any region. Each such region is a copy of the natural numbers, a referent
corresponding to its number of others beyond the fewest its person allows. `[+minimal]` therefore
selects the one referent with the fewest others, the speaker alone, the addressee alone, the speaker
with the addressee, or a single other, and `[+minimal]` of `[−minimal]` the referent with one more,
the unit augmented. The atoms are the referents of one member, so the speaker with the addressee has
no singular, and the dual of a region is its referents of two members.

A set of individuals has a configuration once each role has a holder. Where the two roles have
different holders, either feature selects from the sets whose configuration lies in a region those
whose configuration it selects from the region, so the statements above hold of the sets
themselves.

## Main definitions

* `Person.Configuration.OfParticipants`: the region of the referents with given participants.
* `Person.Configuration.orderIsoNat`: the order isomorphism of that region with `ℕ`.

## Main results

* `Person.Configuration.atomize_iterate_ofParticipants_iff`: `[+minimal]` after `n` applications of
  `[−minimal]` selects the referent with `n` others beyond the fewest.
* `Person.Configuration.not_atom_of_participants_eq_univ`: the inclusive has no singular.
* `Person.Configuration.dual_ofParticipants_iff`: the dual is the referents of two members.
* `Person.Configuration.restrictAtomic_ofFinset_preimage`,
  `Person.Configuration.restrictMinimal_ofFinset_preimage`: `[±atomic]` and `[±minimal]` act on sets
  of individuals as they act on their configurations.

## References

* [harbour-2014]
* [corbett-2000]
* [cysouw-2003]
-/

@[expose] public section

namespace Person.Configuration

open SpeechAct Mereology Number

variable {x : Configuration} {s : Finset Role}

/-- The region of the referents whose participants are `s`. -/
def OfParticipants (s : Finset Role) : Set Configuration := {x | x.participants = s ∧ x ≠ ⊥}

theorem ofParticipants_iff : x ∈ OfParticipants s ↔ x.participants = s ∧ minimum s ≤ x.others :=
  ⟨fun ⟨h, hx⟩ ↦ ⟨h, h ▸ ne_bot_iff_minimum_le.1 hx⟩,
    fun ⟨h, hx⟩ ↦ ⟨h, ne_bot_iff_minimum_le.2 (h ▸ hx)⟩⟩

/-- The region of each set of participants is a copy of the natural numbers, a referent
corresponding to its number of others beyond the fewest. -/
def orderIsoNat (s : Finset Role) : OfParticipants s ≃o ℕ where
  toFun x := x.1.others - minimum s
  invFun n := ⟨⟨s, minimum s + n⟩, ofParticipants_iff.2 ⟨rfl, Nat.le_add_right _ _⟩⟩
  left_inv x := by
    obtain ⟨h, hx⟩ := ofParticipants_iff.1 x.2
    exact Subtype.ext (Configuration.ext h.symm (Nat.add_sub_of_le hx))
  right_inv n := Nat.add_sub_cancel_left _ n
  map_rel_iff' {x y} := by
    obtain ⟨hx, hx'⟩ := ofParticipants_iff.1 x.2
    obtain ⟨hy, hy'⟩ := ofParticipants_iff.1 y.2
    rw [← Subtype.coe_le_coe, le_def, hx, hy]
    simp only [Equiv.coe_fn_mk, le_refl, true_and]
    omega

@[simp] theorem orderIsoNat_apply (x : OfParticipants s) :
    orderIsoNat s x = x.1.others - minimum s := rfl

/-- The height of a referent among those with its participants is its number of others beyond the
fewest. -/
theorem height_ofParticipants (x : OfParticipants s) :
    Order.height x = (x.1.others - minimum s : ℕ) := by
  rw [← Order.height_orderIso (orderIsoNat s), Order.height_nat, orderIsoNat_apply]

/-- `[+minimal]` after `n` applications of `[−minimal]` to the region of a set of participants
selects its one referent with `n` others more than the fewest. -/
theorem atomize_iterate_ofParticipants_iff (n : ℕ) :
    x ∈ atomize ((restrictMinimal false)^[n] (OfParticipants s)) ↔
      x = ⟨s, minimum s + n⟩ := by
  have key (hx : x ∈ OfParticipants s) :=
    (mem_atomize_iterate_restrictMinimal_false_iff n (⟨x, hx⟩ : OfParticipants s)).trans <| by
      rw [height_ofParticipants, Nat.cast_inj]
  constructor
  · intro h
    have hx := iterate_restrictMinimal_false_subset n _ (atomize_subset _ h)
    have hn := (key hx).1 h
    have := (ofParticipants_iff.1 hx).2
    exact Configuration.ext hx.1 (by dsimp only at hn ⊢; omega)
  · rintro rfl
    exact (key (ofParticipants_iff.2 ⟨rfl, Nat.le_add_right _ _⟩)).2 (Nat.add_sub_cancel_left _ n)

/-- `[+minimal]` of the region of a set of participants is its one referent with the fewest
others, the logical minimum. -/
theorem atomize_ofParticipants_iff : x ∈ atomize (OfParticipants s) ↔ x = ⟨s, minimum s⟩ :=
  atomize_iterate_ofParticipants_iff 0

/-- `[+minimal]` of `[−minimal]` is the referent with one other more than the fewest, the unit
augmented. -/
theorem atomize_restrictMinimal_false_ofParticipants_iff :
    x ∈ atomize (restrictMinimal false (OfParticipants s)) ↔
      x = ⟨s, minimum s + 1⟩ :=
  atomize_iterate_ofParticipants_iff 1

/-- `[−minimal]` of the region of a set of participants is its referents with more than the
fewest others, the augmented. -/
theorem restrictMinimal_false_ofParticipants_iff :
    x ∈ restrictMinimal false (OfParticipants s) ↔
      x.participants = s ∧ minimum s < x.others := by
  rw [mem_restrictMinimal_false, atomize_ofParticipants_iff, ofParticipants_iff,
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

/-- The dual of the region of a set of participants is its referents of two members. -/
theorem dual_ofParticipants_iff :
    x ∈ restrictMinimal true (restrictAtomic false (OfParticipants s)) ↔
      x.participants = s ∧ x.card = 2 := by
  have hs : s.card ≤ 2 := s.card_le_univ
  have key : restrictAtomic false (OfParticipants s) =
      {y | y.participants = s} ∩ card ⁻¹' Set.Ici 2 := by
    ext y
    simp only [mem_restrictAtomic_false, isAtom_iff_card_eq_one, OfParticipants,
      ne_bot_iff_one_le_card, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
    grind
  rw [restrictMinimal_true, key,
    atomize_inter_preimage (d := card) fun _ _ _ _ h ↦ grade_strictMono (𝕆 := ℕ) h, atomize_Ici]
  · rfl
  · rintro y rfl j hj hjy
    rw [Set.mem_Ici] at hj
    exact ⟨⟨y.participants, j - y.participants.card⟩, rfl,
      ⟨le_rfl, by simp only [card] at hjy ⊢; omega⟩, by simp only [card]; omega⟩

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

namespace Person.Category

/-- A category without others has exactly its participants, so a number label of fixed
cardinality covers it only at that cardinality. -/
theorem exactCard_eq_card_of_mem_ofPersonNumber :
    ∀ p cl n c, c ∈ ofPersonNumber p cl n → c.otherCount = 0 →
      ∀ k ∈ n.exactCard, (k : ℕ) = c.card := by
  decide

end Person.Category
