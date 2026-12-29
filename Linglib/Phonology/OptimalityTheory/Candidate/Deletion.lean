module

public import Linglib.Phonology.OptimalityTheory.Candidate.Basic

/-!
# Deletion, insertion, and coalescence

A candidate deletes a segment of the input when no segment of the output bears its index, and
inserts a segment when the output has one that bears no index, and merges two segments when one
segment of the output bears both their indices. From the input /p₁a₂u₃/ the output [p₁u₃] deletes
the second segment, the output [p₁a₂ʔu₃] inserts a glottal stop, and the output [p₁o₂₃] merges the
two vowels. We define the candidates that delete a set of positions or one position, insert one
segment, or merge two adjacent segments, and leave every other segment unchanged.

A deletion violates DEP nowhere and violates MAX, restricted to any set of positions, once for each
position deleted in that set. An insertion violates DEP once and MAX nowhere. A merger violates
neither, and violates UNIFORMITY once. I-CONTIG tells the
deletion of a medial segment from that of a first or last one, and O-CONTIG does the same for
insertion.

## Main definitions

* `Coindexation.eraseIdxs s D`: the deletion of the positions `D` of `s`.
* `Coindexation.eraseIdx s i`: the deletion of the position `i` of `s`.
* `Coindexation.insertIdx s i a`: the insertion of `a` at the position `i` of `s`.
* `Coindexation.coalesce s i a`: the merger of the positions `i` and `i + 1` of `s` into `a`.

## Main results

* `Coindexation.maxViolOn_eraseIdxs`: positional MAX on a deletion.
* `Coindexation.contigIViol_eraseIdx_eq_zero_iff`: I-CONTIG allows deletion at the edges alone.
* `Coindexation.contigOViol_insertIdx_eq_zero_iff`: O-CONTIG allows insertion at the edges alone.
* `Coindexation.uniformityViol_coalesce`: a merger violates UNIFORMITY once.

## References

* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
-/

@[expose] public section

namespace OptimalityTheory.Correspondence.Coindexation

variable {α : Type*} {s : List α}

/-- An output whose segments are all segments of the input inserts nothing. -/
theorem depViol_ofOutput_of_subset {t : List (Segment α)} (h : t ⊆ indexed s) :
    ((ofOutput s t).rel .lhs .rhs).depViol = 0 := by
  rw [depViol_ofOutput, List.countP_eq_zero]
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_indexed.1 (h hy)
  simpa [Segment.ofIndex] using hk

private theorem countP_one_lt_card_eq_zero {n : ℕ} {t : List (Segment α)}
    (h : ∀ y ∈ t, y.indices.length ≤ 1) :
    t.countP (fun y ↦ 1 < ((Finset.range n).filter (· ∈ y.indices)).card) = 0 := by
  refine List.countP_eq_zero.2 fun y hy ↦ ?_
  have : ((Finset.range n).filter (· ∈ y.indices)).card ≤ y.indices.length :=
    (Finset.card_le_card fun k hk ↦ List.mem_toFinset.2 (Finset.mem_filter.1 hk).2).trans
      (List.toFinset_card_le _)
  simpa using this.trans (h y hy)

/-- An output whose segments each bear at most one index has no UNIFORMITY violation. -/
theorem uniformityViol_ofOutput_of_forall {t : List (Segment α)}
    (h : ∀ y ∈ t, y.indices.length ≤ 1) :
    ((ofOutput s t).rel .lhs .rhs).uniformityViol = 0 := by
  rw [uniformityViol_ofOutput, countP_one_lt_card_eq_zero h]

theorem maxViol_parallel {t : List α} (h : s.length ≤ t.length) :
    ((parallel s t).rel .lhs .rhs).maxViol = 0 := by
  rw [parallel, maxViol_ofOutput, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  simpa using (Finset.mem_range.1 hk).trans_le h

theorem depViol_parallel {t : List α} (h : t.length ≤ s.length) :
    ((parallel s t).rel .lhs .rhs).depViol = 0 := by
  rw [parallel, depViol_ofOutput, List.countP_eq_zero]
  intro y hy
  obtain ⟨k, hk, rfl⟩ := mem_indexed.1 hy
  simpa using hk.trans_le h

@[simp] theorem uniformityViol_parallel (t : List α) :
    ((parallel s t).rel .lhs .rhs).uniformityViol = 0 :=
  uniformityViol_ofOutput_of_forall fun _ hy ↦ (length_indices_of_mem_indexed hy).le

@[simp] theorem uniformityViol_identity : ((identity s).rel .lhs .rhs).uniformityViol = 0 :=
  uniformityViol_parallel s

/-! ### Deletion -/

/-- `eraseIdxs s D` is the deletion of the segments at the positions `D` of `s`, every other
segment unchanged. Positions past the end of `s` delete nothing. -/
def eraseIdxs (s : List α) (D : Finset ℕ) : Coindexation BinaryRole α :=
  ofOutput s ((indexed s).filter fun x ↦ ∀ k ∈ x.indices, k ∉ D)

/-- `eraseIdx s i` is the deletion of the segment at the position `i` of `s`, every other segment
unchanged. -/
def eraseIdx (s : List α) (i : Fin s.length) : Coindexation BinaryRole α :=
  ofOutput s ((indexed s).eraseIdx i)

/-- A deletion of the positions `D` violates a positional MAX once for each protected position
in `D`. -/
theorem maxViolOn_eraseIdxs {D : Finset ℕ} (hD : ∀ k ∈ D, k < s.length) (P : ℕ → Prop)
    [DecidablePred P] :
    ((eraseIdxs s D).rel .lhs .rhs).maxViolOn (fun k : Fin _ ↦ P k) = (D.filter P).card := by
  rw [eraseIdxs, maxViolOn_ofOutput]
  congr 1
  ext k
  have := hD k
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_flatMap, List.mem_filter, mem_indexed]
  simp [Segment.ofIndex]
  grind

theorem depViol_eraseIdxs {D : Finset ℕ} : ((eraseIdxs s D).rel .lhs .rhs).depViol = 0 :=
  depViol_ofOutput_of_subset List.filter_sublist.subset

section eraseIdx

variable {i : Fin s.length}

@[simp] theorem eraseIdx_string_rhs : (eraseIdx s i).string .rhs = s.eraseIdx i := by
  simp [eraseIdx, ← List.eraseIdx_map]

private theorem mem_flatMap_indices_eraseIdx {k : ℕ} :
    k ∈ ((indexed s).eraseIdx i).flatMap (·.indices) ↔ k < s.length ∧ k ≠ i := by
  simp [List.mem_eraseIdx_iff_getElem, Segment.ofIndex]
  grind

theorem maxViolOn_eraseIdx (P : ℕ → Prop) [DecidablePred P] :
    ((eraseIdx s i).rel .lhs .rhs).maxViolOn (fun k : Fin _ ↦ P k) = if P i then 1 else 0 := by
  rw [eraseIdx, maxViolOn_ofOutput, ← Finset.card_singleton (i : ℕ), ← Finset.card_empty (α := ℕ),
    ← apply_ite Finset.card]
  congr 1
  ext k
  simp only [mem_flatMap_indices_eraseIdx, Finset.mem_filter, Finset.mem_range]
  split_ifs <;> grind

theorem maxViol_eraseIdx : ((eraseIdx s i).rel .lhs .rhs).maxViol = 1 := by
  simpa using maxViolOn_eraseIdx (i := i) fun _ ↦ True

theorem depViol_eraseIdx : ((eraseIdx s i).rel .lhs .rhs).depViol = 0 :=
  depViol_ofOutput_of_subset (List.eraseIdx_subset ..)

theorem uniformityViol_eraseIdx : ((eraseIdx s i).rel .lhs .rhs).uniformityViol = 0 :=
  uniformityViol_ofOutput_of_forall fun _ hy ↦
    (length_indices_of_mem_indexed (List.eraseIdx_subset hy)).le

/-- The deletion of one segment satisfies I-CONTIG exactly when the segment is the first or the
last. -/
theorem contigIViol_eraseIdx_eq_zero_iff :
    ((eraseIdx s i).rel .lhs .rhs).contigIViol = 0 ↔ (i : ℕ) = 0 ∨ i + 1 = s.length := by
  simp only [eraseIdx, contigIViol_ofOutput_eq_zero_iff, mem_flatMap_indices_eraseIdx,
    Set.ordConnected_def, Set.subset_def, Set.mem_Icc, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, by omega⟩
  by_contra! hc
  have := h (x := 0) (by omega) (y := i + 1) (by omega) i (by omega)
  omega

end eraseIdx

/-! ### Insertion -/

/-- `insertIdx s i a` is the insertion of the segment `a`, bearing no index, at the position `i` of
`s`. -/
def insertIdx (s : List α) (i : Fin (s.length + 1)) (a : α) : Coindexation BinaryRole α :=
  ofOutput s ((indexed s).insertIdx i ⟨a, []⟩)

section insertIdx

variable {i : Fin (s.length + 1)} {a : α}

@[simp] theorem insertIdx_string_rhs : (insertIdx s i a).string .rhs = s.insertIdx i a := by
  simp [insertIdx, List.map_insertIdx]

private theorem insertIdx_perm :
    ((indexed s).insertIdx i ⟨a, []⟩).Perm (⟨a, []⟩ :: indexed s) :=
  List.perm_insertIdx _ _ (by simpa using i.is_le)

theorem maxViol_insertIdx : ((insertIdx s i a).rel .lhs .rhs).maxViol = 0 := by
  simp only [insertIdx, maxViol_ofOutput, Finset.card_eq_zero,
    (insertIdx_perm.flatMap_right _).mem_iff]
  simp

theorem depViol_insertIdx : ((insertIdx s i a).rel .lhs .rhs).depViol = 1 := by
  rw [insertIdx, depViol_ofOutput, insertIdx_perm.countP_eq, List.countP_cons, ← depViol_ofOutput,
    depViol_ofOutput_of_subset (List.Subset.refl _)]
  simp

theorem uniformityViol_insertIdx : ((insertIdx s i a).rel .lhs .rhs).uniformityViol = 0 :=
  uniformityViol_ofOutput_of_forall fun y hy ↦ by
    obtain rfl | hy := List.mem_cons.1 (insertIdx_perm.mem_iff.1 hy)
    exacts [Nat.zero_le _, (length_indices_of_mem_indexed hy).le]

/-- The insertion of one segment satisfies O-CONTIG exactly when the segment is inserted before the
first or after the last. -/
theorem contigOViol_insertIdx_eq_zero_iff :
    ((insertIdx s i a).rel .lhs .rhs).contigOViol = 0 ↔ (i : ℕ) = 0 ∨ (i : ℕ) = s.length := by
  have hj (j : ℕ) : (∃ y, ((indexed s).insertIdx i ⟨a, []⟩)[j]? = some y ∧
      ∃ k ∈ y.indices, k < s.length) ↔ j ≤ s.length ∧ j ≠ i := by
    rw [List.getElem?_insertIdx, length_indexed]
    split_ifs <;> simp [getElem?_indexed, Segment.ofIndex, List.getElem?_eq_some_iff] <;> omega
  simp only [insertIdx, contigOViol_ofOutput_eq_zero_iff, hj, Set.ordConnected_def, Set.subset_def,
    Set.mem_Icc, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, by omega⟩
  by_contra! hc
  have := h (x := 0) (by omega) (y := i + 1) (by omega) i (by omega)
  omega

end insertIdx

/-! ### Coalescence -/

/-- `coalesce s i a` is the merger of the segments at the positions `i` and `i + 1` of `s` into the
segment `a`, which bears both positions. -/
def coalesce (s : List α) (i : ℕ) (a : α) : Coindexation BinaryRole α :=
  ofOutput s ((indexed s).take i ++ ⟨a, [i, i + 1]⟩ :: (indexed s).drop (i + 2))

section coalesce

variable {i : ℕ} {a : α}

@[simp] theorem coalesce_string_rhs :
    (coalesce s i a).string .rhs = s.take i ++ a :: s.drop (i + 2) := by
  simp [coalesce, List.map_take, List.map_drop]

theorem maxViol_coalesce : ((coalesce s i a).rel .lhs .rhs).maxViol = 0 := by
  rw [coalesce, maxViol_ofOutput, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  rw [Finset.mem_range] at hk
  have hk' : k < (indexed s).length := by simpa
  simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, not_not, List.mem_flatMap]
  rcases lt_or_ge k i with h | h
  · exact .inl ⟨_, List.mem_take_iff_getElem.2 ⟨k, by simp; omega, rfl⟩, by simp⟩
  rcases lt_or_ge k (i + 2) with h' | h'
  · exact .inr (.inl (by simp; omega))
  · refine .inr (.inr ⟨(indexed s)[k],
      List.mem_drop_iff_getElem.2 ⟨k - (i + 2), by simp; omega, ?_⟩, by simp⟩)
    congr 1; omega

theorem depViol_coalesce (h : i < s.length) : ((coalesce s i a).rel .lhs .rhs).depViol = 0 := by
  rw [coalesce, depViol_ofOutput, List.countP_eq_zero]
  intro y hy
  simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with hy | rfl | hy
  · obtain ⟨k, hk, rfl⟩ := mem_indexed.1 (List.mem_of_mem_take hy); simpa using hk
  · simpa using fun h' ↦ absurd h' (not_le.2 h)
  · obtain ⟨k, hk, rfl⟩ := mem_indexed.1 (List.mem_of_mem_drop hy); simpa using hk

theorem uniformityViol_coalesce (h : i + 1 < s.length) :
    ((coalesce s i a).rel .lhs .rhs).uniformityViol = 1 := by
  have h₀ {l : List (Segment α)} (hl : l ⊆ indexed s) (y) (hy : y ∈ l) : y.indices.length ≤ 1 :=
    (length_indices_of_mem_indexed (hl hy)).le
  have h₁ : (Finset.range s.length).filter (· ∈ [i, i + 1]) = {i, i + 1} := by
    ext k
    simp
    omega
  rw [coalesce, uniformityViol_ofOutput, List.countP_append,
    List.countP_cons_of_pos (by simp only [h₁]; simp),
    countP_one_lt_card_eq_zero (h₀ (List.take_subset ..)),
    countP_one_lt_card_eq_zero (h₀ (List.drop_subset ..))]

end coalesce

end OptimalityTheory.Correspondence.Coindexation
