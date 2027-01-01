/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Candidate.Basic
public import Linglib.Phonology.OptimalityTheory.Correspondence.Order

/-!
# Deletion, insertion, and coalescence

A candidate deletes a segment of the input that has no correspondent in the output, inserts a
segment of the output that has none in the input, and merges two segments of the input that have the
same correspondent. We define the candidates that delete a set of positions or one position, insert
one segment, or merge two adjacent segments, and leave every other segment unchanged.

The correspondence of an insertion at the position $i$ is the map of positions that skips $i$, and
that of a deletion is the converse of such a map. A merger is the map that sends $i$ and $i + 1$ to
$i$.

A deletion violates DEP nowhere and violates MAX, restricted to any set of positions, once for each
position deleted in that set. An insertion violates DEP once and MAX nowhere. A merger violates
neither, and violates UNIFORMITY once. I-CONTIG tells the deletion of a medial segment from that of
a first or last one, and O-CONTIG does the same for insertion.

## Main definitions

* `Candidate.eraseIdxs s D`: the deletion of the positions `D` of `s`.
* `Candidate.eraseIdx s i`: the deletion of the position `i` of `s`.
* `Candidate.insertIdx s i a`: the insertion of `a` at the position `i` of `s`.
* `Candidate.coalesce s i a`: the merger of the positions `i` and `i + 1` of `s` into `a`.

## Main results

* `Candidate.map_unmatched_eraseIdxs`: the unmatched positions of a deletion are the deleted ones.
* `Candidate.contigIViol_eraseIdx_eq_zero_iff`: I-CONTIG allows deletion at the edges alone.
* `Candidate.contigOViol_insertIdx_eq_zero_iff`: O-CONTIG allows insertion at the edges alone.
* `Candidate.uniformityViol_coalesce`: a merger violates UNIFORMITY once.

## References

* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
-/

@[expose] public section

namespace OptimalityTheory

namespace Correspondence

variable {m n : ℕ}

/-! ### The map that skips a position -/

/-- The map of positions that skips `i`. -/
def skip (i k : ℕ) : ℕ := if k < i then k else k + 1

theorem skip_injective (i : ℕ) : (skip i).Injective := fun k k' h ↦ by grind [skip]

/-- The one position without a correspondent under the map that skips `i` is `i`. -/
theorem map_unmatched_inv_ofMap_skip {i : ℕ} (hn : n = m + 1) (hi : i ≤ m) :
    (ofMap (skip i) : Correspondence (Fin m) (Fin n)).inv.unmatched.map Fin.valEmbedding = {i} := by
  ext j
  simp only [Finset.mem_map, mem_unmatched, mem_inv, mem_ofMap, Fin.valEmbedding_apply,
    Finset.mem_singleton, Fin.forall_iff, Fin.exists_iff, skip]
  constructor
  · rintro ⟨j, hj, h, rfl⟩
    have h₁ := h j; have h₂ := h (j - 1); grind
  · rintro rfl; exact ⟨j, by omega, by grind, rfl⟩

theorem contigOViol_ofMap_skip_eq_zero_iff {i : ℕ} (hn : n = m + 1) (hi : i ≤ m) :
    (ofMap (skip i) : Correspondence (Fin m) (Fin n)).contigOViol = 0 ↔ i = 0 ∨ i = m := by
  have hc (j : Fin n) : j ∈ (ofMap (skip i) : Correspondence (Fin m) (Fin n)).rel.cod ↔
      (j : ℕ) ≠ i := by
    have : j ∈ (ofMap (skip i) : Correspondence (Fin m) (Fin n)).inv.unmatched ↔ (j : ℕ) = i :=
      (Finset.mem_map' Fin.valEmbedding).symm.trans <|
        (Finset.ext_iff.1 (map_unmatched_inv_ofMap_skip hn hi) _).trans Finset.mem_singleton
    rw [ne_eq, ← this]
    simp
  simp only [contigOViol_eq_zero_iff, Set.ordConnected_def, Set.subset_def, Set.mem_Icc, hc,
    Fin.forall_iff, Fin.le_def]
  refine ⟨fun h ↦ ?_, by omega⟩
  by_contra! h'
  exact h 0 (by omega) (by omega) (i + 1) (by omega) (by omega) i (by omega) (by omega) rfl

end Correspondence

open Correspondence

namespace Candidate

variable {α : Type*} {s : List α}

/-! ### Deletion -/

/-- The deletion of the segment at the position `i`, every other segment unchanged. -/
def eraseIdx (s : List α) (i : Fin s.length) : Candidate α :=
  ⟨s, s.eraseIdx i, (ofMap (skip i)).inv⟩

section eraseIdx

variable {i : Fin s.length}

private theorem length_eraseIdx : s.length = (s.eraseIdx i).length + 1 := by
  have := i.2; rw [List.length_eraseIdx_of_lt i.2]; omega

theorem map_unmatched_eraseIdx :
    (eraseIdx s i).corr.unmatched.map Fin.valEmbedding = {(i : ℕ)} :=
  map_unmatched_inv_ofMap_skip length_eraseIdx (by have := length_eraseIdx (i := i); omega)

@[simp] theorem maxViol_eraseIdx : (eraseIdx s i).corr.maxViol = 1 := by
  rw [maxViol, ← Finset.card_map Fin.valEmbedding, map_unmatched_eraseIdx, Finset.card_singleton]

@[simp] theorem depViol_eraseIdx : (eraseIdx s i).corr.depViol = 0 :=
  (depViol_inv _).trans <| maxViol_ofMap fun k hk ↦ by
    have := length_eraseIdx (i := i); grind [skip]

@[simp] theorem uniformityViol_eraseIdx : (eraseIdx s i).corr.uniformityViol = 0 :=
  (uniformityViol_inv _).trans integrityViol_ofMap

theorem contigIViol_eraseIdx_eq_zero_iff :
    (eraseIdx s i).corr.contigIViol = 0 ↔ (i : ℕ) = 0 ∨ i + 1 = s.length := by
  have := length_eraseIdx (i := i)
  exact (contigOViol_ofMap_skip_eq_zero_iff this (by omega)).trans (by omega)

end eraseIdx

/-- The deletion of the segments at the positions `D`. -/
def eraseIdxs (s : List α) (D : Finset ℕ) : Candidate α :=
  let t := s.zipIdx.filter (·.2 ∉ D)
  ⟨s, t.map Prod.fst, Finset.univ.filter fun x ↦ (t[x.2]'(by simpa using x.2.2)).2 = x.1⟩

theorem map_unmatched_eraseIdxs {D : Finset ℕ} (hD : ∀ k ∈ D, k < s.length) :
    (eraseIdxs s D).corr.unmatched.map Fin.valEmbedding = D := by
  have h (k : Fin s.length) : k ∈ (eraseIdxs s D).corr.unmatched ↔ (k : ℕ) ∈ D := by
    have : (∃ x ∈ s.zipIdx.filter (·.2 ∉ D), x.2 = k) ↔ (k : ℕ) ∉ D := by
      simp [List.mem_zipIdx_iff_getElem?]
    rw [← not_iff_not, ← this, List.exists_mem_iff_getElem]
    simp [eraseIdxs, Fin.exists_iff]
  ext k
  simp only [Finset.mem_map, h, Fin.valEmbedding_apply, Fin.exists_iff]
  exact ⟨fun ⟨_, _, h, e⟩ ↦ e ▸ h, fun h ↦ ⟨k, hD k h, h, rfl⟩⟩

/-! ### Insertion -/

/-- The insertion of the segment `a` at the position `i`. -/
def insertIdx (s : List α) (i : Fin (s.length + 1)) (a : α) : Candidate α :=
  ⟨s, s.insertIdx i a, ofMap (skip i)⟩

section insertIdx

variable {i : Fin (s.length + 1)} {a : α}

private theorem length_insertIdx : (s.insertIdx i a).length = s.length + 1 :=
  List.length_insertIdx_of_le_length i.is_le _

@[simp] theorem maxViol_insertIdx : (insertIdx s i a).corr.maxViol = 0 :=
  maxViol_ofMap fun k hk ↦ by rw [length_insertIdx]; grind [skip]

@[simp] theorem depViol_insertIdx : (insertIdx s i a).corr.depViol = 1 := by
  rw [depViol, maxViol, ← Finset.card_map Fin.valEmbedding]
  exact congrArg Finset.card (map_unmatched_inv_ofMap_skip length_insertIdx i.is_le)

@[simp] theorem uniformityViol_insertIdx : (insertIdx s i a).corr.uniformityViol = 0 :=
  uniformityViol_ofMap (skip_injective i)

theorem contigOViol_insertIdx_eq_zero_iff :
    (insertIdx s i a).corr.contigOViol = 0 ↔ (i : ℕ) = 0 ∨ (i : ℕ) = s.length :=
  contigOViol_ofMap_skip_eq_zero_iff length_insertIdx i.is_le

end insertIdx

/-! ### Coalescence -/

/-- The merger of the segments at the positions `i` and `i + 1` into `a`. -/
def coalesce (s : List α) (i : ℕ) (a : α) : Candidate α :=
  ⟨s, s.take i ++ a :: s.drop (i + 2), ofMap fun k ↦ if k ≤ i then k else k - 1⟩

section coalesce

variable {i : ℕ} {a : α}

@[simp] theorem maxViol_coalesce : (coalesce s i a).corr.maxViol = 0 :=
  maxViol_ofMap fun k hk ↦ by
    change k < s.length at hk
    change _ < (s.take i ++ a :: s.drop (i + 2)).length
    rw [List.length_append, List.length_take, List.length_cons, List.length_drop]; grind

@[simp] theorem depViol_coalesce (h : i < s.length) : (coalesce s i a).corr.depViol = 0 := by
  refine (depViol_eq_zero_iff _).2 <| Set.eq_univ_of_forall fun ⟨j, hj⟩ ↦ ?_
  simp only [coalesce, List.length_append, List.length_take, List.length_cons,
    List.length_drop] at hj
  exact ⟨⟨if j ≤ i then j else j + 1, by simp only [coalesce]; grind⟩, mem_ofMap.2 (by grind)⟩

@[simp] theorem uniformityViol_coalesce (h : i + 1 < s.length) :
    (coalesce s i a).corr.uniformityViol = 1 := by
  have hi : i < (coalesce s i a).output.length := by simp [coalesce]; omega
  rw [uniformityViol, integrityViol, Finset.card_eq_one]
  refine ⟨⟨i, hi⟩, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_lt_degree_iff, mem_inv, coalesce,
    mem_ofMap, Finset.mem_singleton, Fin.ext_iff]
  exact ⟨fun ⟨k, k', h₁, h₂, hne⟩ ↦ by grind,
    fun hj ↦ ⟨⟨i, by omega⟩, ⟨i + 1, h⟩, by grind, by grind, by simp⟩⟩

end coalesce

end Candidate

end OptimalityTheory
