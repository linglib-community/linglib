module

public import Linglib.Phonology.OptimalityTheory.Correspondence.Coindexation

/-!
# Deletion and insertion

A candidate deletes a segment of the input when no segment of the output bears its index, and
inserts a segment when the output has one that bears no index. From the input /p₁a₂u₃/ the output
[p₁u₃] deletes the second segment and the output [p₁a₂ʔu₃] inserts a glottal stop. We define the
candidates that delete a set of positions or one position, or insert one segment, and leave every
other segment unchanged.

A deletion violates DEP nowhere and violates MAX, restricted to any set of positions, once for each
position deleted in that set. An insertion violates DEP once and MAX nowhere. I-CONTIG tells the
deletion of a medial segment from that of a first or last one, and O-CONTIG does the same for
insertion.

## Main definitions

* `Coindexation.eraseIdxs s D`: the deletion of the positions `D` of `s`.
* `Coindexation.eraseIdx s i`: the deletion of the position `i` of `s`.
* `Coindexation.insertIdx s i a`: the insertion of `a` at the position `i` of `s`.

## Main results

* `Coindexation.maxViolOn_eraseIdxs`: positional MAX on a deletion.
* `Coindexation.contigIViol_eraseIdx_eq_zero_iff`: I-CONTIG allows deletion at the edges alone.
* `Coindexation.contigOViol_insertIdx_eq_zero_iff`: O-CONTIG allows insertion at the edges alone.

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

end OptimalityTheory.Correspondence.Coindexation
