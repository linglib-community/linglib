/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Correspondence.Indices
public import Linglib.Phonology.OptimalityTheory.Correspondence.Order
public import Linglib.Phonology.OptimalityTheory.Constraint.Defs

/-!
# Coindexed candidates

A candidate of correspondence theory is a string for each role, the input and the output, or the
input, the base and the reduplicant, with a correspondence relation between each two of them. A
constraint is named for the two strings it reads, MAX-IO for the input and the output, IDENT-OI
for the output and the input, IDENT-CC for the consonants of the output among themselves. Here
each segment bears indices on its correspondence with the string of each role, and the string of
one role as it corresponds with another is a coindexed string, on which the constraint families are
those of two coindexed strings.

A candidate with one input and one output can be written by indexing the input by position and
giving each output segment the positions it realizes. The fully faithful candidate, deletion,
insertion and coalescence differ in those positions alone, and MAX, DEP and the two contiguity
constraints are read off them.

## Main definitions

* `Correspondence.Coindexation`: a string for each role, coindexed with those of the others.
* `Correspondence.Coindexation.ofOutput s t`: the candidate with input `s` and indexed output `t`.
* `Correspondence.Coindexation.ofPairs`: the candidate of given pairs of positions.
* `Correspondence.Coindexation.IsFaithfulness`, `Correspondence.Coindexation.IsMarkedness`: the two
  kinds of constraint.

## Implementation notes

* The segments of a role correspond with those of another through the indices each bears toward
  the other, so the relation between two roles is symmetric, and the relations of a role with
  two others are independent.
* A constraint over binary candidates is faithfulness when the fully faithful candidate
  satisfies it, and markedness when it reads only the output string.

## References

* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
* [rose-walker-2004]
-/

@[expose] public section

namespace OptimalityTheory

/-- The roles of a binary candidate are its two strings, as in
`Correspondence.Coindexation.parallel` and `Correspondence.Coindexation.identity`. -/
inductive BinaryRole where
  | lhs
  | rhs
  deriving DecidableEq, Repr

/-- The roles of the basic model of reduplication are the input, the base and the
reduplicant. -/
inductive ReduplicationRole where
  | input
  | base
  | reduplicant
  deriving DecidableEq, Repr

namespace Correspondence

/-- The index pairs `(0, 0), …, (k - 1, k - 1)` of two strings paired position by position. -/
def diagonalPairs (k : ℕ) : List (ℕ × ℕ) := (List.range k).map fun i ↦ (i, i)

/-- A *coindexation* of the strings of a candidate: a string for each role, each segment with
the indices it bears on its correspondence with the string of each role. -/
structure Coindexation (Role α : Type*) where
  form : Role → List (α × (Role → List ℕ))

namespace Coindexation

variable {Role α F : Type*} (c : Coindexation Role α) (r₁ r₂ : Role)

/-- The string of the role `r`. -/
def string (r : Role) : List α := (c.form r).map Prod.fst

/-- The string of `r₁` with the indices its segments bear toward `r₂`. -/
def toward : List (Segment α) := (c.form r₁).map fun x ↦ ⟨x.1, x.2 r₂⟩

/-! ### Constraint families -/

/-- MAX counts the segments of `r₁` without a correspondent in `r₂`. -/
def maxViol : ℕ := Segment.maxViol (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- DEP counts the segments of `r₂` without a correspondent in `r₁`. -/
def depViol : ℕ := Segment.depViol (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- MAX restricted to the segments of `r₁` satisfying `P`, as in MAX-V and MAX-C. -/
def maxViolOn (P : α → Prop) [DecidablePred P] (c : Coindexation Role α) (r₁ r₂ : Role) : ℕ :=
  Segment.maxViolOn P (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- DEP restricted to the segments of `r₂` satisfying `P`, as in DEP-V and DEP-C. -/
def depViolOn (P : α → Prop) [DecidablePred P] (c : Coindexation Role α) (r₁ r₂ : Role) : ℕ :=
  Segment.depViolOn P (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- MAX restricted to the positions of `r₁` that satisfy `P`, which is the form of a positional
faithfulness constraint. -/
def maxViolAt (P : ℕ → Prop) [DecidablePred P] (c : Coindexation Role α) (r₁ r₂ : Role) : ℕ :=
  Segment.maxViolAt P (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- DEP restricted to the positions of `r₂` that satisfy `P`. -/
def depViolAt (P : ℕ → Prop) [DecidablePred P] (c : Coindexation Role α) (r₁ r₂ : Role) : ℕ :=
  Segment.depViolAt P (c.toward r₁ r₂) (c.toward r₂ r₁)

theorem maxViolAt_true : maxViolAt (fun _ ↦ True) c r₁ r₂ = c.maxViol r₁ r₂ :=
  Segment.maxViolAt_true _ _

theorem depViolAt_true : depViolAt (fun _ ↦ True) c r₁ r₂ = c.depViol r₁ r₂ :=
  Segment.maxViolAt_true _ _

/-- IDENT(F) for the feature `f` counts the corresponding pairs that differ under `f`. -/
def identViolFeature [DecidableEq F] (f : α → F) (c : Coindexation Role α) (r₁ r₂ : Role) : ℕ :=
  Segment.identViol f (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- MAX of a privative property counts the corresponding pairs whose first member has `P` and
whose second lacks it, the autosegment being lost. -/
def maxViolFeature (P : α → Prop) [DecidablePred P] (c : Coindexation Role α) (r₁ r₂ : Role) :
    ℕ :=
  Segment.maxViolFeature P (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- DEP of a privative property counts the corresponding pairs whose second member has `P` and
whose first lacks it, the autosegment being inserted. -/
def depViolFeature (P : α → Prop) [DecidablePred P] (c : Coindexation Role α) (r₁ r₂ : Role) :
    ℕ :=
  Segment.depViolFeature P (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- The correspondence between the positions of `r₁` and those of `r₂`. -/
def rel : Correspondence (Fin (c.toward r₁ r₂).length) (Fin (c.toward r₂ r₁).length) :=
  ofIndices (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- INTEGRITY counts the segments of `r₁` with more than one correspondent. -/
def integrityViol : ℕ := Segment.integrityViol (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- UNIFORMITY counts the segments of `r₂` with more than one correspondent. -/
def uniformityViol : ℕ := Segment.uniformityViol (c.toward r₁ r₂) (c.toward r₂ r₁)

/-- LINEARITY counts the inversions of the correspondence. -/
def linearityViol : ℕ := (c.rel r₁ r₂).linearityViol

/-- I-CONTIG is violated once unless the segments of `r₁` with a correspondent are a contiguous
substring. -/
def contigIViol : ℕ := (c.rel r₁ r₂).contigIViol

/-- O-CONTIG is violated once unless the segments of `r₂` with a correspondent are a contiguous
substring. -/
def contigOViol : ℕ := (c.rel r₁ r₂).contigOViol

/-- L-ANCHOR is violated once unless the leftmost segments of the two strings correspond. -/
def anchorLViol : ℕ := (c.rel r₁ r₂).anchorLViol

/-- R-ANCHOR is violated once unless the rightmost segments of the two strings correspond. -/
def anchorRViol : ℕ := (c.rel r₁ r₂).anchorRViol

/-! ### Faithfulness and markedness -/

/-- `ofOutput s t` is the candidate with input `s` and output `t`, the segments of `s` indexed by
position and those of `t` bearing the positions of their correspondents, as in the input
/p₁a₂t₃/ with the output [p₁t₃]. No segment bears an index toward its own string. -/
def ofOutput (s : List α) (t : List (Segment α)) : Coindexation BinaryRole α where
  form
    | .lhs => (indexed s).map fun x ↦ (x.seg, fun | .rhs => x.indices | .lhs => [])
    | .rhs => t.map fun x ↦ (x.seg, fun | .lhs => x.indices | .rhs => [])

/-- The two strings coindexed position by position. -/
def parallel (s₁ s₂ : List α) : Coindexation BinaryRole α := ofOutput s₁ (indexed s₂)

/-- `identity s` is the fully faithful candidate, a string and itself coindexed position by
position. -/
def identity (s : List α) : Coindexation BinaryRole α := parallel s s

section ofOutput

variable (s : List α) (t : List (Segment α))

@[simp] theorem toward_ofOutput_lhs_rhs : (ofOutput s t).toward .lhs .rhs = indexed s := by
  simp [toward, ofOutput, Function.comp_def]

@[simp] theorem toward_ofOutput_rhs_lhs : (ofOutput s t).toward .rhs .lhs = t := by
  simp [toward, ofOutput, Function.comp_def]

@[simp] theorem string_ofOutput_lhs : (ofOutput s t).string .lhs = s := by
  simp [string, ofOutput, Function.comp_def]

@[simp] theorem string_ofOutput_rhs : (ofOutput s t).string .rhs = t.map (·.seg) := by
  simp [string, ofOutput, Function.comp_def]

/-- MAX counts the positions of the input that the output does not bear as an index. -/
theorem maxViolAt_ofOutput (P : ℕ → Prop) [DecidablePred P] :
    (ofOutput s t).maxViolAt P .lhs .rhs =
      ((Finset.range s.length).filter fun k ↦ P k ∧ k ∉ t.flatMap (·.indices)).card := by
  simp only [maxViolAt, toward_ofOutput_lhs_rhs, toward_ofOutput_rhs_lhs, maxViolAt_indexed_left]

theorem maxViol_ofOutput : (ofOutput s t).maxViol .lhs .rhs =
    ((Finset.range s.length).filter (· ∉ t.flatMap (·.indices))).card := by
  simp only [maxViol, toward_ofOutput_lhs_rhs, toward_ofOutput_rhs_lhs, maxViol_indexed_left]

/-- DEP counts the segments of the output that bear no position of the input. -/
theorem depViol_ofOutput : (ofOutput s t).depViol .lhs .rhs =
    t.countP fun y ↦ ∀ k ∈ y.indices, s.length ≤ k := by
  simp only [depViol, toward_ofOutput_lhs_rhs, toward_ofOutput_rhs_lhs, depViol_indexed_left]

private theorem ordConnected_preimage_val {n : ℕ} {S : Set ℕ} (h : ∀ k ∈ S, k < n) :
    ((↑) ⁻¹' S : Set (Fin n)).OrdConnected ↔ S.OrdConnected :=
  ⟨fun hS ↦ ⟨fun i hi j hj k hk ↦ hS.out (x := ⟨i, h i hi⟩) (y := ⟨j, h j hj⟩) hi hj
    (show (⟨k, hk.2.trans_lt (h j hj)⟩ : Fin n) ∈ Set.Icc _ _ from hk)⟩,
    fun hS ↦ hS.preimage_mono Fin.val_strictMono.monotone⟩

/-- I-CONTIG is satisfied exactly when the positions that the output bears are an interval. -/
theorem contigIViol_ofOutput_eq_zero_iff : (ofOutput s t).contigIViol .lhs .rhs = 0 ↔
    {k | k < s.length ∧ k ∈ t.flatMap (·.indices)}.OrdConnected := by
  rw [contigIViol, rel, toward_ofOutput_lhs_rhs, toward_ofOutput_rhs_lhs,
    Correspondence.contigIViol_eq_zero_iff,
    ← ordConnected_preimage_val (n := (indexed s).length) (by simp +contextual)]
  refine iff_of_eq (congrArg _ (Set.ext fun i ↦ ?_))
  have hi : (i : ℕ) < s.length := by simpa using i.2
  simp [Segment.ofIndex_corresponds, hi, List.mem_iff_getElem (l := t), Fin.exists_iff]

/-- O-CONTIG is satisfied exactly when the segments of the output that bear a position of the
input are an interval. -/
theorem contigOViol_ofOutput_eq_zero_iff : (ofOutput s t).contigOViol .lhs .rhs = 0 ↔
    {j : ℕ | ∃ y, t[j]? = some y ∧ ∃ k ∈ y.indices, k < s.length}.OrdConnected := by
  rw [contigOViol, rel, toward_ofOutput_lhs_rhs, toward_ofOutput_rhs_lhs,
    Correspondence.contigOViol_eq_zero_iff,
    ← ordConnected_preimage_val (n := t.length) (by
      rintro k ⟨_, hy, _⟩; exact (List.getElem?_eq_some_iff.1 hy).1)]
  refine iff_of_eq (congrArg _ (Set.ext fun j ↦ ?_))
  simp [Segment.ofIndex_corresponds, Fin.exists_iff, and_comm]

end ofOutput

theorem toward_parallel_lhs_rhs (s₁ s₂ : List α) :
    (parallel s₁ s₂).toward .lhs .rhs = indexed s₁ := toward_ofOutput_lhs_rhs ..

theorem toward_parallel_rhs_lhs (s₁ s₂ : List α) :
    (parallel s₁ s₂).toward .rhs .lhs = indexed s₂ := toward_ofOutput_rhs_lhs ..

@[simp] theorem string_parallel_lhs (s₁ s₂ : List α) : (parallel s₁ s₂).string .lhs = s₁ :=
  string_ofOutput_lhs ..

@[simp] theorem string_parallel_rhs (s₁ s₂ : List α) : (parallel s₁ s₂).string .rhs = s₂ := by
  simp [parallel]

@[simp] theorem string_identity (s : List α) (r : BinaryRole) : (identity s).string r = s := by
  cases r <;> simp [identity]

theorem toward_identity {s : List α} {r₁ r₂ : BinaryRole} (h : r₁ ≠ r₂) :
    (identity s).toward r₁ r₂ = indexed s := by
  cases r₁ <;> cases r₂ <;>
    first
    | exact absurd rfl h
    | exact toward_parallel_lhs_rhs s s
    | exact toward_parallel_rhs_lhs s s

/-- The candidate with the strings `form` and, for each `(r₁, r₂, l)` of `pairs`, the positions
of `r₁` and `r₂` paired in `l` corresponding. -/
def ofPairs [DecidableEq Role] (form : Role → List α)
    (pairs : List (Role × Role × List (ℕ × ℕ))) : Coindexation Role α where
  form r := (form r).zipIdx.map fun x ↦ (x.1, fun r' ↦
    (((pairs.flatMap fun e ↦ e.2.2.map fun p ↦ (e.1, e.2.1, p)).zipIdx.filter fun q ↦
      (q.1.1 = r ∧ q.1.2.1 = r' ∧ q.1.2.2.1 = x.2) ∨
        (q.1.1 = r' ∧ q.1.2.1 = r ∧ q.1.2.2.2 = x.2)).map (·.2)))

/-- A constraint over binary candidates is *faithfulness* when the fully faithful candidate
`identity s` satisfies it. -/
def IsFaithfulness (k : Constraint (Coindexation BinaryRole α)) : Prop :=
  ∀ s : List α, k (identity s) = 0

/-- A constraint is *markedness* for the role `out` when it depends only on the string of
`out`. -/
def IsMarkedness (out : Role) (k : Constraint (Coindexation Role α)) : Prop :=
  k.FactorsThrough (·.string out)

theorem isFaithfulness_maxViol : IsFaithfulness (α := α) (maxViol · .lhs .rhs) := fun s ↦ by
  show Segment.maxViol ((identity s).toward .lhs .rhs) ((identity s).toward .rhs .lhs) = 0
  rw [toward_identity (by decide), toward_identity (by decide)]
  exact maxViol_indexed_self s

theorem isFaithfulness_depViol : IsFaithfulness (α := α) (depViol · .lhs .rhs) := fun s ↦ by
  show Segment.maxViol ((identity s).toward .rhs .lhs) ((identity s).toward .lhs .rhs) = 0
  rw [toward_identity (by decide), toward_identity (by decide)]
  exact maxViol_indexed_self s

theorem isFaithfulness_identViolFeature [DecidableEq F] (f : α → F) :
    IsFaithfulness (α := α) (identViolFeature f · .lhs .rhs) := fun s ↦ by
  show Segment.identViol f ((identity s).toward .lhs .rhs) ((identity s).toward .rhs .lhs) = 0
  rw [toward_identity (by decide), toward_identity (by decide)]
  exact identViol_indexed_self f s

@[simp] theorem maxViol_identity (s : List α) : (identity s).maxViol .lhs .rhs = 0 :=
  isFaithfulness_maxViol s

@[simp] theorem depViol_identity (s : List α) : (identity s).depViol .lhs .rhs = 0 :=
  isFaithfulness_depViol s

/-! ### One indexing of every string -/

/-- The candidate whose strings bear the same indices toward every role. -/
def ofStrings (f : Role → List (Segment α)) : Coindexation Role α where
  form r := (f r).map fun x ↦ (x.seg, fun _ ↦ x.indices)

@[simp] theorem toward_ofStrings (f : Role → List (Segment α)) (r₁ r₂ : Role) :
    (ofStrings f).toward r₁ r₂ = f r₁ := by
  simp [toward, ofStrings, Function.comp_def]

@[simp] theorem string_ofStrings (f : Role → List (Segment α)) (r : Role) :
    (ofStrings f).string r = (f r).map (·.seg) := by
  simp [string, ofStrings]

/-- The input, the base and the reduplicant, coindexed position by position. -/
def reduplication (input base reduplicant : List α) : Coindexation ReduplicationRole α :=
  ofStrings fun
    | .input => indexed input
    | .base => indexed base
    | .reduplicant => indexed reduplicant

end Coindexation

end Correspondence

end OptimalityTheory
