module

public import Linglib.Semantics.Exhaustification.Pruning
public import Linglib.Semantics.Questions.Partition.Basic

/-!
# The pruning a question selects

Exhaustifying a sentence over a weakening subset of its alternatives derives one of its readings.
In Bar-Lev's account the question under discussion selects, among the readings so derived, the
strongest one that it determines. The question whether at least two of the invited guests came
selects, for the disjunction that one or another of them came, the reading that at least two did.

## Main definitions

* `Exhaustification.IsPrunedReading`: the strongest derived reading that a question determines.
* `Exhaustification.IsLicensedPruning`: a maximal weakening restriction whose result a question
  determines.

## Main results

* `Exhaustification.isPrunedReading_polar`: every derived reading is selected by the polar question
  whether it holds.
* `Exhaustification.isPrunedReading_iff_exists_isLicensedPruning`: for a disjunction, the reading a
  question selects is the result of a pruning that the question licenses.
* `Exhaustification.not_determines_polar_atLeastTrue`: the question whether at least `k` of the
  disjuncts hold, for `k` at least two, determines none of the sub-disjunctions.

## Implementation notes

The constraint on pruning is stated twice. `IsLicensedPruning` is the rule and `IsPrunedReading` is
its outcome. For a disjunction they agree, because two weakening restrictions weaken together and
pruning less gives a stronger reading.

Fox and Katzir's `IsAllowableRestriction` is a different constraint, which keeps the alternatives
that are relevant one by one. It would prune all the sub-disjunctions under the question whether at
least two disjuncts hold, though some are needed to derive the reading.

## References

* [crnic-chemla-fox-2015]
* [bar-lev-2021]
* [fox-katzir-2011]
-/

@[expose] public section

namespace Exhaustification

open Alternatives

section General

variable {W : Type*} {F : Set (Set W)} {S q r : Set W}

/-- The reading a partition selects is the strongest derived reading it determines. -/
def IsPrunedReading (F : Set (Set W)) (S : Set W) (Q : Setoid W) (q : Set W) : Prop :=
  IsLeast {r ∈ prunedReadings F S | Q.Determines r} q

theorem IsPrunedReading.unique {Q : Setoid W} (hq : IsPrunedReading F S Q q)
    (hr : IsPrunedReading F S Q r) : q = r :=
  IsLeast.unique hq hr

/-- A derived reading that is the cell of a world verifying the unpruned reading is the one
selected. -/
theorem isPrunedReading_of_cell_eq {Q : Setoid W} (hq : q ∈ prunedReadings F S) {w : W}
    (hw : w ∈ exhᴵᴱ⁺ᴵᴵ F S) (hQ : Q.cell w = q) : IsPrunedReading F S Q q := by
  subst hQ
  exact ⟨⟨hq, Setoid.determines_cell w⟩, fun _ hr ↦
    hr.2.cell_subset (exhII_subset_of_mem_prunedReadings hr.1 hw)⟩

/-- Every derived reading is the one selected by the polar question whether it holds. -/
theorem isPrunedReading_polar (hne : (exhᴵᴱ⁺ᴵᴵ F S).Nonempty) (hq : q ∈ prunedReadings F S) :
    IsPrunedReading F S (Setoid.polar q) q :=
  let ⟨_, hw⟩ := hne
  isPrunedReading_of_cell_eq hq hw
    (Setoid.polar_cell_of_mem (exhII_subset_of_mem_prunedReadings hq hw))

/-- A pruning is licensed by a question when it is a maximal weakening restriction of the formal
alternatives whose result the question determines. -/
def IsLicensedPruning (F : Set (Set W)) (S : Set W) (Q : Setoid W) (A : Set (Set W)) : Prop :=
  Maximal (fun A ↦ IsWeakeningRestriction (exhII · S) F A ∧ Q.Determines (exhᴵᴱ⁺ᴵᴵ A S)) A

end General

variable {World ι : Type*} {I : Finset ι} {p : ι → Set World}

/-- The reading a question selects is the result of a pruning it licenses: the strongest derived
reading the question determines is what a maximal weakening restriction with a relevant result
yields. -/
theorem isPrunedReading_iff_exists_isLicensedPruning (h : Separating I p) (hne : I.Nonempty)
    {Q : Setoid World} {q : Set World} :
    IsPrunedReading (supClosure (p '' I)) (⋃ i ∈ I, p i) Q q ↔
      ∃ C, IsLicensedPruning (supClosure (p '' I)) (⋃ i ∈ I, p i) Q C ∧
        exhᴵᴱ⁺ᴵᴵ C (⋃ i ∈ I, p i) = q := by
  constructor
  · rintro ⟨⟨⟨C₀, hC₀, rfl⟩, hdet⟩, hleast⟩
    have hfin : {A | IsWeakeningRestriction (exhII · (⋃ i ∈ I, p i)) (supClosure (p '' I)) A ∧
        Q.Determines (exhᴵᴱ⁺ᴵᴵ A (⋃ i ∈ I, p i))}.Finite :=
      (I.finite_toSet.image p).supClosure.finite_subsets.subset fun A hA ↦ hA.1.1
    obtain ⟨C, hC₀C, hC⟩ := hfin.exists_le_maximal ⟨hC₀, hdet⟩
    exact ⟨C, hC, Set.Subset.antisymm
      (exhII_anti_of_isWeakeningRestriction h hne hC₀ hC.prop.1 hC₀C)
      (hleast ⟨⟨C, hC.prop.1, rfl⟩, hC.prop.2⟩)⟩
  · rintro ⟨C, hC, rfl⟩
    refine ⟨⟨⟨C, hC.prop.1, rfl⟩, hC.prop.2⟩, ?_⟩
    rintro _ ⟨⟨C', hC', rfl⟩, hdet⟩
    have hU := hC.2 ⟨hC.prop.1.union h hne hC', by
      rw [exhII_union h hne hC.prop.1 hC']; exact hC.prop.2.inter hdet⟩ Set.subset_union_left
    exact exhII_anti_of_isWeakeningRestriction h hne hC' hC.prop.1
      (Set.subset_union_right.trans hU)

section Count

variable [DecidableEq ι] [∀ w i, Decidable (w ∈ p i)]

theorem isPrunedReading_polar_atLeastTrue (h : Separating I p) {k : ℕ} (hk : 0 < k)
    (hkn : k ≤ I.card) :
    IsPrunedReading (supClosure (p '' I)) (⋃ i ∈ I, p i) (Setoid.polar (atLeastTrue I p k))
      (atLeastTrue I p k) :=
  isPrunedReading_polar (exhII_supClosure_nonempty h (Finset.card_pos.1 (hk.trans_le hkn)))
    (atLeastTrue_mem_prunedReadings h hk hkn)

omit [DecidableEq ι] in
/-- The question whether at least `k ≥ 2` of the disjuncts hold determines no sub-disjunction,
so keeping only the alternatives that are relevant one by one prunes them all. -/
theorem not_determines_polar_atLeastTrue (h : Separating I p) (hnone : ∃ w, ∀ i ∈ I, w ∉ p i)
    {k : ℕ} (hk : 2 ≤ k) {q : Set World} (hq : q ∈ supClosure (p '' I)) :
    ¬ (Setoid.polar (atLeastTrue I p k)).Determines q := by
  intro hdet
  obtain ⟨S, ⟨a, ha⟩, hS, rfl⟩ := Set.mem_supClosure_image.1 hq
  obtain ⟨w, hw⟩ := irredundantOn_iff.1 h.single a (hS ha)
  obtain ⟨v, hv⟩ := hnone
  have hwk : w ∉ atLeastTrue I p k := by
    have h1 : trueCount I p w = 1 := Finset.card_eq_one.2 ⟨a, Finset.ext fun j ↦ by
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hj, hwj⟩ ↦ (hw j hj).1 hwj, fun hja ↦ hja ▸ ⟨hS ha, (hw a (hS ha)).2 rfl⟩⟩⟩
    rw [mem_atLeastTrue, h1]
    omega
  have hvk : v ∉ atLeastTrue I p k := fun hvk ↦
    let ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.1 (trueCount_pos.1 (lt_of_lt_of_le (by omega) hvk))
    hv i hi hvi
  obtain ⟨i, hi, hvi⟩ := Set.mem_iUnion₂.1 ((hdet.iff (w := w) (v := v)
    (Setoid.polar_iff.2 (iff_of_false hwk hvk))).1 (Set.mem_biUnion ha ((hw a (hS ha)).2 rfl)))
  exact hv i (hS hi) hvi

end Count

end Exhaustification
