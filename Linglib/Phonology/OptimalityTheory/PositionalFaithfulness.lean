module

public import Linglib.Phonology.OptimalityTheory.Candidate.Deletion
public import Linglib.Phonology.OptimalityTheory.Evaluation

/-!
# Positional faithfulness

A positional MAX constraint is MAX restricted to a set `P` of positions of the input: it counts
the segments at positions in `P` that have no correspondent in the output. On a candidate that
deletes the positions `D` and changes nothing else this count is `#{k ∈ D | P k}`, and the file
takes that as the constraint on deletions. A family of such constraints `P i` protects each
position `k` by the set `{i | P i k}`.

Two deletions of one position each are compared through these sets. The violations of the one
are at most those of the other exactly when its set is included in the other's. So such a
deletion is optimal under some ranking exactly when its set is minimal among the candidates',
it is the sole winner under every ranking when its set is properly included in its
competitor's, and two tie under a ranking exactly when their sets are equal. A deletion that
every candidate shares leaves the optimal candidates unchanged, so deletions that differ in one
position compete as single deletions do.

## Implementation notes

The restriction is to positions of the input, as in the position-sensitive MAX constraints of
[casali-1997]. The positional MAX schema of [beckman-1999] restricts the position of the output
correspondent instead, requiring every input segment to have a correspondent in the prominent
position, and is not formalized here.

## References

* [beckman-1999]
* [casali-1997]
* [mccarthy-prince-1995]
-/

@[expose] public section

namespace OptimalityTheory

/-! ### MAX restricted to a set of positions -/

namespace Constraint

section MaxAt

variable (P : ℕ → Prop) [DecidablePred P]

/-- `maxAt P D` counts the positions of the deletion `D` that lie in `P`, the violations of MAX
restricted to `P`. -/
def maxAt : Constraint (Finset ℕ) := fun D ↦ (D.filter P).card

@[simp] theorem maxAt_singleton (k : ℕ) : maxAt P {k} = if P k then 1 else 0 := by
  simp only [maxAt, Finset.filter_singleton]
  split_ifs <;> rfl

/-- On the deletion of one position from a string, `maxAt P` counts the input segments in `P`
that have no correspondent in the output. -/
theorem maxAt_singleton_eq_card_unmatched {α : Type*} {s : List α} (k : Fin s.length) :
    maxAt P {(k : ℕ)} = (((Correspondence.Coindexation.eraseIdx s k).rel .lhs .rhs).unmatched.filter
      fun k : Fin _ ↦ P k).card := by
  rw [maxAt, ← Correspondence.Coindexation.map_unmatched_eraseIdx, Finset.filter_map,
    Finset.card_map]
  rfl

/-- On the deletion of the positions `D` from a string, `maxAt P` counts the input segments in `P`
that have no correspondent in the output. -/
theorem maxAt_eq_card_unmatched {α : Type*} {s : List α} {D : Finset ℕ}
    (hD : ∀ k ∈ D, k < s.length) :
    maxAt P D = (((Correspondence.Coindexation.eraseIdxs s D).rel .lhs .rhs).unmatched.filter
      fun k : Fin _ ↦ P k).card := by
  conv_lhs => rw [← Correspondence.Coindexation.map_unmatched_eraseIdxs hD]
  rw [maxAt, Finset.filter_map, Finset.card_map]
  rfl

end MaxAt

end Constraint

/-! ### Families of positional constraints -/

section Positional

variable {ι C : Type*} (P : ι → ℕ → Prop) [∀ i, DecidablePred (P i)]
  (del : C → Finset ℕ)

/-- `positionalMax P del` is MAX restricted to each set of positions `P i`, on candidates that
delete the positions `del c`. -/
def positionalMax (c : C) : ι → ℕ := fun i ↦ Constraint.maxAt (P i) (del c)

@[simp] theorem positionalMax_apply (c : C) (i : ι) :
    positionalMax P del c i = Constraint.maxAt (P i) (del c) := rfl

variable {P del} {c d : C} {k k' : ℕ}

theorem positionalMax_lt_positionalMax_iff (hc : del c = {k}) (hd : del d = {k'}) {i : ι} :
    positionalMax P del c i < positionalMax P del d i ↔ ¬ P i k ∧ P i k' := by
  simp only [positionalMax_apply, hc, hd, Constraint.maxAt_singleton]
  split_ifs <;> simp_all

theorem positionalMax_le_iff (hc : del c = {k}) (hd : del d = {k'}) :
    positionalMax P del c ≤ positionalMax P del d ↔ {i | P i k} ⊆ {i | P i k'} := by
  simp only [Pi.le_def, positionalMax_apply, hc, hd, Constraint.maxAt_singleton, Set.subset_def]
  refine forall_congr' fun i ↦ ?_
  split_ifs <;> simp_all

theorem positionalMax_lt_iff (hc : del c = {k}) (hd : del d = {k'}) :
    positionalMax P del c < positionalMax P del d ↔ {i | P i k} ⊂ {i | P i k'} := by
  rw [lt_iff_le_not_ge, positionalMax_le_iff hc hd, positionalMax_le_iff hd hc, Set.ssubset_def]

variable [DecidableEq C] {n : ℕ} {cands : Finset C}

theorem optimal_eq_singleton_positionalMax_iff (hcand : cands = {c, d}) (hne : c ≠ d)
    (hc : del c = {k}) (hd : del d = {k'}) (r : Ranking.Enumeration ι n) :
    r.optimal (positionalMax P del) cands = {c} ↔
      ∃ i, P i k' ∧ ¬ P i k ∧ ∀ j, P j k → ¬ P j k' → r.Dominates i j := by
  rw [Ranking.Enumeration.optimal_eq_singleton_iff_pair hcand hne,
    Ranking.Enumeration.profile_lt_iff_exists_dominates]
  simp only [positionalMax_lt_positionalMax_iff hc hd, positionalMax_lt_positionalMax_iff hd hc]
  exact exists_congr fun _ ↦ ⟨fun ⟨⟨h, h'⟩, hr⟩ ↦ ⟨h', h, fun j hj hj' ↦ hr j ⟨hj', hj⟩⟩,
    fun ⟨h', h, hr⟩ ↦ ⟨⟨h, h'⟩, fun j ⟨hj', hj⟩ ↦ hr j hj hj'⟩⟩

/-- Of two single deletions, the one whose position is protected by a proper subset of the
constraints protecting the other's is the sole winner under every ranking. -/
theorem optimal_eq_singleton_positionalMax_of_ssubset (hcand : cands = {c, d}) (hc : del c = {k})
    (hd : del d = {k'}) (h : {i | P i k} ⊂ {i | P i k'}) (r : Ranking.Enumeration ι n) :
    r.optimal (positionalMax P del) cands = {c} :=
  Ranking.Enumeration.optimal_eq_singleton_of_forall_lt (by simp [hcand]) fun e he hne ↦ by
    obtain rfl : e = d := by simpa [hcand, hne] using he
    exact (positionalMax_lt_iff hc hd).2 h

theorem optimal_eq_pair_positionalMax_iff (hcand : cands = {c, d}) (hc : del c = {k})
    (hd : del d = {k'}) (r : Ranking.Enumeration ι n) :
    r.optimal (positionalMax P del) cands = {c, d} ↔
      {i | P i k} = {i | P i k'} := by
  rw [Ranking.Enumeration.optimal_eq_pair_iff hcand, funext_iff, Set.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [positionalMax_apply, hc, hd, Constraint.maxAt_singleton]
  split_ifs <;> simp_all

omit [DecidableEq C] in
theorem positionalMax_union_of_disjoint {D : Finset ℕ} (h : Disjoint (del c) D) :
    positionalMax P (fun c ↦ del c ∪ D) c =
      positionalMax P del c + fun i ↦ Constraint.maxAt (P i) D := by
  funext i
  simp only [positionalMax_apply, Pi.add_apply, Constraint.maxAt, Finset.filter_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)

omit [DecidableEq C] in
/-- A deletion that every candidate shares does not affect which candidates are optimal. -/
theorem optimal_positionalMax_union {D : Finset ℕ} (h : ∀ c ∈ cands, Disjoint (del c) D)
    (r : Ranking.Enumeration ι n) :
    r.optimal (positionalMax P fun c ↦ del c ∪ D) cands = r.optimal (positionalMax P del) cands :=
  Ranking.Enumeration.optimal_congr_add fun c hc ↦ positionalMax_union_of_disjoint (h c hc)

variable [Fintype ι] (hn : Fintype.card ι = n)
include hn

omit [DecidableEq C] in
/-- Among deletions of one position each, one is optimal under some ranking exactly when the
constraints protecting its position are minimal among the sets protecting each. -/
theorem exists_mem_optimal_positionalMax_iff {pos : C → ℕ} :
    (∃ r : Ranking.Enumeration ι n,
        c ∈ r.optimal (positionalMax P fun d ↦ {pos d}) cands) ↔
      MinimalFor (· ∈ cands) (fun d ↦ {i | P i (pos d)}) c := by
  rw [Ranking.Enumeration.exists_mem_optimal_iff_minimalFor hn fun d _ i ↦ by
    rw [positionalMax_apply, Constraint.maxAt_singleton]; split_ifs <;> simp]
  exact and_congr_right fun _ ↦ forall_congr' fun d ↦ imp_congr_right fun _ ↦
    imp_congr (positionalMax_le_iff rfl rfl) (positionalMax_le_iff rfl rfl)

theorem exists_optimal_eq_singleton_positionalMax_iff (hcand : cands = {c, d})
    (hne : c ≠ d) (hc : del c = {k}) (hd : del d = {k'}) :
    (∃ r : Ranking.Enumeration ι n, r.optimal (positionalMax P del) cands =
        {c}) ↔
      ¬ {i | P i k'} ⊆ {i | P i k} := by
  rw [Ranking.Enumeration.exists_optimal_eq_singleton_iff_pair hn hcand hne, Set.not_subset]
  simp only [positionalMax_lt_positionalMax_iff hc hd]
  exact exists_congr fun _ ↦ and_comm

end Positional

end OptimalityTheory
