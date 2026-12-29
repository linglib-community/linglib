/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Number.Basic
public import Linglib.Syntax.Person.Configuration

/-!
# The referents of a number label

A number label covers the configurations of a person's region by their size. The singular covers
those of one member and the dual those of two, whatever the person. The minimal covers the smallest
of the region, which in the inclusive is the speaker with the addressee, and the augmented the rest.
A person, a clusivity and a number together thus cover some of the referential categories.

What a label covers does not depend on the number of others once there are four, so the labels are
compared, and the categories they cover computed, on the referents with at most four others.

## Main definitions

* `Person.Configuration.covered S n`: the referents with participants among `S` that the number
  label `n` covers.
* `Person.Configuration.truncate x`: `x` with its others counted up to four.
* `Person.Category.ofPersonNumber p cl n`: the categories that the person `p`, the optional
  clusivity `cl` and the number `n` cover.

## Main results

* `Person.Configuration.truncate_mem_covered`: a label covers a referent exactly when it covers the
  referent with its others counted up to four.
* `Person.Category.mem_ofNumber`: a number label covers a category exactly when it covers a referent
  of the category.
* `Person.Category.ofPersonNumber_inclusive_singular`: the inclusive has no singular.

## References

* [cysouw-2003]
* [corbett-2000]
* [bickel-nichols-2005]
-/

@[expose] public section

namespace Person

open SpeechAct

namespace Configuration

variable {x : Configuration} {S : Finset (Finset Role)}

instance (P : Configuration → Prop) [DecidablePred P] (x : Configuration) :
    Decidable (Minimal P x) :=
  decidable_of_iff (P x ∧ ∀ y ∈ Finset.Iio x, ¬ P y) <| by simp [minimal_iff_forall_lt]

/-- The referents in the region of `S` that a number label covers at the most. An exact number
covers those with that many members. The minimal covers the smallest referents of the region, the
augmented the rest, and the unit augmented the smallest of the rest. The plural covers the groups,
and so bounds the approximative numbers, whose own boundaries vary with the speaker and the
occasion. A system narrows a label further by its other labels, as the plural excludes two where
there is an obligatory dual. -/
def covered (S : Finset (Finset Role)) : Number → Set Configuration
  | .general => region S
  | .singular => {x ∈ region S | x.card = 1}
  | .dual => {x ∈ region S | x.card = 2}
  | .trial => {x ∈ region S | x.card = 3}
  | .minimal => {x | Minimal (· ∈ region S) x}
  | .augmented => {x ∈ region S | ¬ Minimal (· ∈ region S) x}
  | .unitAugmented => {x | Minimal (fun y ↦ y ∈ region S ∧ ¬ Minimal (· ∈ region S) y) x}
  | .plural | .paucal | .greaterPaucal | .greaterPlural | .globalPlural =>
    {x ∈ region S | 2 ≤ x.card}

instance : ∀ n, DecidablePred (· ∈ covered S n)
  | .general => fun x ↦ inferInstanceAs (Decidable (x ∈ region S))
  | .singular | .dual | .trial | .plural | .paucal | .greaterPaucal | .greaterPlural
  | .globalPlural | .augmented => fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))
  | .minimal => fun x ↦ inferInstanceAs (Decidable (Minimal (· ∈ region S) x))
  | .unitAugmented => fun x ↦ inferInstanceAs
      (Decidable (Minimal (fun y ↦ y ∈ region S ∧ ¬ Minimal (· ∈ region S) y) x))

theorem covered_subset_region (n : Number) : covered S n ⊆ region S := by
  cases n <;> first | exact fun _ h ↦ h | exact fun _ h ↦ h.1 | exact fun _ h ↦ h.1.1

/-! ### Counting the others up to four -/

/-- The referent with the participants of `x` and its others counted up to four. -/
def truncate (x : Configuration) : Configuration := ⟨x.participants, min x.others 4⟩

theorem truncate_of_others_le (h : x.others ≤ 4) : x.truncate = x := by simp [truncate, h]

theorem truncate_le_univ_four (x : Configuration) : x.truncate ≤ ⟨.univ, 4⟩ :=
  ⟨Finset.subset_univ _, min_le_right _ _⟩

@[simp] theorem category_truncate (x : Configuration) : x.truncate.category = x.category := by
  obtain ⟨s, n⟩ := x
  rcases n with _ | _ | n
  · rfl
  · rfl
  · obtain ⟨m, hm⟩ : ∃ m, min (n + 2) 4 = m + 2 := ⟨min (n + 2) 4 - 2, by omega⟩
    simp only [truncate, hm, category]; split <;> simp_all

private theorem mk_mem_region {s : Finset Role} {k : ℕ} (hk : 1 ≤ k) :
    ⟨s, k⟩ ∈ region S ↔ s ∈ S :=
  and_iff_left fun e ↦ by have := congrArg others e; simp at this; omega

theorem not_minimal_region_of_two_le (h : 2 ≤ x.others) : ¬ Minimal (· ∈ region S) x := fun hx ↦ by
  have := (hx.2 ((mk_mem_region (k := x.others - 1) (by omega)).2 hx.1.1)
    ⟨subset_rfl, Nat.sub_le _ _⟩).2
  dsimp only at this; omega

theorem notMem_covered_unitAugmented_of_three_le (h : 3 ≤ x.others) :
    x ∉ covered S .unitAugmented := fun hx ↦ by
  have := (hx.2 ⟨(mk_mem_region (k := x.others - 1) (by omega)).2 hx.1.1.1,
    not_minimal_region_of_two_le (by dsimp only; omega)⟩ ⟨subset_rfl, Nat.sub_le _ _⟩).2
  dsimp only at this; omega

/-- A label covers a referent exactly when it covers the referent with its others counted up to
four. -/
@[simp] theorem truncate_mem_covered {n : Number} : x.truncate ∈ covered S n ↔ x ∈ covered S n := by
  rcases le_or_gt x.others 4 with h | h
  · rw [truncate_of_others_le h]
  have ht : x.truncate = ⟨x.participants, 4⟩ := by simp [truncate, h.le]
  have hr : x.truncate ∈ region S ↔ x ∈ region S := by
    rw [ht, mk_mem_region (by omega)]; exact (mk_mem_region (by omega)).symm
  have hx := not_minimal_region_of_two_le (S := S) (x := x) (by omega)
  have hx' := not_minimal_region_of_two_le (S := S) (x := x.truncate)
    (by rw [ht]; dsimp only; omega)
  have hc : 4 ≤ x.truncate.card := by rw [ht]; exact Nat.le_add_left _ _
  have hc' : 4 ≤ x.card := h.le.trans (Nat.le_add_left _ _)
  cases n
  case general => exact hr
  case minimal => exact iff_of_false hx' hx
  case augmented => exact and_congr hr (iff_of_true hx' hx)
  case unitAugmented =>
    exact iff_of_false (notMem_covered_unitAugmented_of_three_le (by rw [ht]; dsimp only; omega))
      (notMem_covered_unitAugmented_of_three_le (by omega))
  all_goals exact and_congr hr (by omega)

theorem covered_subset_covered_iff {m n : Number} : covered S m ⊆ covered S n ↔
    ∀ x ∈ Finset.Iic (⟨.univ, 4⟩ : Configuration), x ∈ covered S m → x ∈ covered S n :=
  ⟨fun h _ _ hx ↦ h hx, fun h x hx ↦ truncate_mem_covered.1 <|
    h _ (Finset.mem_Iic.2 x.truncate_le_univ_four) (truncate_mem_covered.2 hx)⟩

instance (m n : Number) : Decidable (covered S m ⊆ covered S n) :=
  decidable_of_iff' _ covered_subset_covered_iff

end Configuration

namespace Category

/-- The categories of the referents in the region of `S` that a number label covers. Those with
at most four others have them all. -/
def ofNumber (S : Finset (Finset Role)) (n : Number) : Finset Category :=
  ((Finset.Iic (⟨.univ, 4⟩ : Configuration)).filter (· ∈ Configuration.covered S n)).biUnion
    (·.category.toFinset)

/-- A number label covers a category exactly when it covers a referent of the category. -/
theorem mem_ofNumber {S : Finset (Finset Role)} {n : Number} {c : Category} :
    c ∈ ofNumber S n ↔ ∃ x ∈ Configuration.covered S n, x.category = some c := by
  simp only [ofNumber, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Iic, Option.mem_toFinset,
    Option.mem_def]
  refine ⟨fun ⟨x, ⟨_, hx⟩, hc⟩ ↦ ⟨x, hx, hc⟩, fun ⟨x, hx, hc⟩ ↦ ?_⟩
  refine ⟨x.truncate, ⟨x.truncate_le_univ_four, Configuration.truncate_mem_covered.2 hx⟩, ?_⟩
  rwa [Configuration.category_truncate]

/-- The categories a person, an optional clusivity and a number label cover: those of the
referents in the region of the person, narrowed by the clusivity, that the label covers. The
first person without a clusivity is every referent with the speaker, of which the speaker
alone is the smallest; with one, the inclusive has the speaker and the addressee as its
smallest and the exclusive the speaker alone. -/
def ofPersonNumber (p : Person) (cl : Option Clusivity) (n : Number) : Finset Category :=
  ofNumber (Clusivity.restrict cl p.participantSets) n

/-- Every category is recovered from its person and clusivity at some number label. -/
theorem ofPersonNumber_person (c : Category) :
    ∃ n, ofPersonNumber c.person c.clusivity n = {c} := by
  cases c
  · exact ⟨.singular, by decide⟩
  · exact ⟨.singular, by decide⟩
  · exact ⟨.singular, by decide⟩
  · exact ⟨.minimal, by decide⟩
  · exact ⟨.augmented, by decide⟩
  · exact ⟨.plural, by decide⟩
  · exact ⟨.plural, by decide⟩
  · exact ⟨.plural, by decide⟩

/-- No category of a region is both minimal and augmented in it. -/
theorem disjoint_ofNumber_minimal_augmented :
    ∀ S, Disjoint (ofNumber S .minimal) (ofNumber S .augmented) := by
  decide

/-- The inclusive has no singular, its smallest referent being the speaker with the addressee:
the gap of the systems [bickel-nichols-2005] call the Belhare type. -/
theorem ofPersonNumber_inclusive_singular :
    ofPersonNumber .first (some .inclusive) .singular = ∅ := by
  decide

/-- The singular of an exclusive is the speaker alone, the referent of a first person singular
without a clusivity: the systems that give the exclusive a singular and those that divide only
the first person non-singular differ in their categories and not in what is referred to. -/
theorem ofPersonNumber_exclusive_singular :
    ofPersonNumber .first (some .exclusive) .singular = ofPersonNumber .first none .singular := by
  decide

/-- The minimal inclusive is the speaker with the addressee, a referent of two, and the minimal
exclusive the speaker alone. -/
theorem ofPersonNumber_minimal :
    ofPersonNumber .first (some .inclusive) .minimal = {.speakerAddressee} ∧
      ofPersonNumber .first (some .exclusive) .minimal = {.speaker} := by
  decide

theorem sharedPerson_ofPersonNumber (p : Person) (cl : Option Clusivity) (n : Number)
    (h : (ofPersonNumber p cl n).Nonempty) : sharedPerson (ofPersonNumber p cl n) = some p := by
  revert h; revert p cl n; decide

end Category

end Person
