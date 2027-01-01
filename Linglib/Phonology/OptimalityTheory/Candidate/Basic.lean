/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Constraint.Defs
public import Linglib.Phonology.OptimalityTheory.Correspondence.Ident

/-!
# Candidates of correspondence theory

A candidate is an underlying string, a surface string, and a correspondence between their positions.
The fully faithful candidate of a string puts each of its positions in correspondence with itself.
A faithfulness constraint is one that every fully faithful candidate satisfies, and a markedness
constraint is one that reads only the surface string.

Papers write a candidate with indices, a surface segment bearing the indices of the underlying
segments it corresponds to, as in the input /p₁a₂t₃/ with the output [p₁t₃].

## Main definitions

* `Candidate`: two strings and a correspondence between their positions.
* `Candidate.id s`: the fully faithful candidate of `s`.
* `Candidate.parallel s t`: two strings that correspond position by position.
* `Candidate.ofOutput s t`: the candidate with input `s` and indexed output `t`.
* `Candidate.ident r`: IDENT for a relation `r` between segments.
* `Candidate.IsFaithfulness`, `Candidate.IsMarkedness`: the two kinds of constraint.

## Implementation notes

* The two strings of a candidate need not be an input and an output. The base and the reduplicant of
  a reduplicated form, or the outputs of two related words, are the strings of a candidate too. A
  form with more than two strings has a candidate for each pair that a constraint reads, and the
  relation read the other way is the converse.
* Two candidates that share a string, `⟨a, b, R⟩` and `⟨b, c, S⟩`, compose to `⟨a, c, R.comp S⟩`.
* MAX, DEP, and the other constraints that read positions alone are applied to the correspondence of
  a candidate. Only the constraint that reads segments, IDENT, is defined here.

## TODO

* The correspondence of a string with itself, on which a constraint must set aside each segment's
  correspondence with itself.

## References

* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
* [G. Magri, *Idempotency in Optimality Theory* (2018)][magri-2018]
* [rose-walker-2004]
-/

@[expose] public section

namespace OptimalityTheory

namespace Correspondence

/-- A segment with the correspondence indices it bears. -/
structure Segment (α : Type*) where
  /-- The segment. -/
  seg : α
  /-- The indices. -/
  indices : List ℕ
  deriving DecidableEq, Repr

/-- The segment `a` bearing the index `k`. -/
def Segment.ofIndex {α : Type*} (a : α) (k : ℕ) : Segment α := ⟨a, [k]⟩

/-- The string `l` with each segment indexed by its position. -/
def indexed {α : Type*} (l : List α) : List (Segment α) := l.zipIdx.map fun x ↦ .ofIndex x.1 x.2

end Correspondence

open Correspondence

/-- A *candidate* is an underlying string, a surface string, and a correspondence between their
positions. -/
@[ext] structure Candidate (α : Type*) where
  /-- The underlying string. -/
  input : List α
  /-- The surface string. -/
  output : List α
  /-- The correspondence between the positions of the two strings. -/
  corr : Correspondence (Fin input.length) (Fin output.length)
  deriving DecidableEq

namespace Candidate

variable {α : Type*}

/-- The fully faithful candidate of a string puts each of its positions in correspondence with
itself. -/
protected def id (s : List α) : Candidate α := ⟨s, s, Finset.univ.diag⟩

/-- The candidate of two strings that correspond position by position. -/
def parallel (s t : List α) : Candidate α := ⟨s, t, ofMap fun k ↦ k⟩

/-- The candidate with input `s` and output `t`, each segment of `t` bearing the positions of its
correspondents, as in the input /p₁a₂t₃/ with the output [p₁t₃]. -/
def ofOutput (s : List α) (t : List (Segment α)) : Candidate α :=
  ⟨s, t.map (·.seg), Finset.univ.filter fun x ↦
    (x.1 : ℕ) ∈ (t[(x.2 : ℕ)]'(by simpa using x.2.2)).indices⟩

/-- IDENT for the relation `r` between segments counts the corresponding pairs that do not bear it.
IDENT(F) is the case of having the same value of a feature, and MAX and DEP of a privative property
are the cases of the implication from the one segment to the other and its converse. -/
def ident (r : α → α → Prop) [DecidableRel r] (c : Candidate α) : ℕ :=
  c.corr.identViol fun i j ↦ r c.input[i] c.output[j]

/-! ### Strings that correspond position by position -/

theorem id_eq_parallel (s : List α) : Candidate.id s = parallel s s := by
  simp only [Candidate.id, parallel]
  congr
  ext ⟨i, j⟩
  simp [Fin.ext_iff]

variable {s t : List α}

/-- MAX counts the segments of the first string past the end of the second. -/
@[simp] theorem maxViol_parallel : (parallel s t).corr.maxViol = s.length - t.length := by
  rw [maxViol, ← Finset.card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext k
  simp only [parallel, Finset.mem_map, mem_unmatched, mem_ofMap, Fin.forall_iff, Fin.exists_iff,
    Fin.valEmbedding_apply, Finset.mem_Ico]
  exact ⟨fun ⟨k, hk, h, e⟩ ↦ e ▸ ⟨not_lt.1 fun h' ↦ h k h' rfl, hk⟩,
    fun ⟨h, hk⟩ ↦ ⟨k, hk, fun j hj e ↦ by omega, rfl⟩⟩

theorem inv_corr_parallel : (parallel s t).corr.inv = (parallel t s).corr := by
  ext ⟨i, j⟩
  simp [parallel, eq_comm]

/-- DEP counts the segments of the second string past the end of the first. -/
@[simp] theorem depViol_parallel : (parallel s t).corr.depViol = t.length - s.length := by
  rw [← maxViol_inv, inv_corr_parallel, maxViol_parallel]

@[simp] theorem uniformityViol_parallel : (parallel s t).corr.uniformityViol = 0 :=
  uniformityViol_ofMap Function.injective_id

@[simp] theorem maxViol_id : (Candidate.id s).corr.maxViol = 0 :=
  id_eq_parallel s ▸ maxViol_parallel.trans (Nat.sub_self _)

@[simp] theorem depViol_id : (Candidate.id s).corr.depViol = 0 :=
  id_eq_parallel s ▸ depViol_parallel.trans (Nat.sub_self _)

@[simp] theorem uniformityViol_id : (Candidate.id s).corr.uniformityViol = 0 :=
  id_eq_parallel s ▸ uniformityViol_parallel

/-! ### Faithfulness and markedness -/

/-- A constraint is *faithfulness* when every fully faithful candidate satisfies it. -/
def IsFaithfulness (k : Constraint (Candidate α)) : Prop := ∀ s, k (.id s) = 0

/-- A constraint is *markedness* when it depends only on the surface string. -/
def IsMarkedness (k : Constraint (Candidate α)) : Prop := k.FactorsThrough output

theorem isFaithfulness_maxViol : IsFaithfulness (α := α) (·.corr.maxViol) := fun _ ↦ maxViol_id

theorem isFaithfulness_depViol : IsFaithfulness (α := α) (·.corr.depViol) := fun _ ↦ depViol_id

theorem isFaithfulness_ident {r : α → α → Prop} [DecidableRel r] (hr : ∀ x, r x x) :
    IsFaithfulness (ident r) := fun _ ↦
  identViol_eq_zero_iff.2 fun i j h ↦ by
    obtain rfl : i = j := by simpa [Candidate.id] using h
    exact hr _

end Candidate

end OptimalityTheory
