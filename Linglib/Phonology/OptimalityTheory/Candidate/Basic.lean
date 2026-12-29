/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Candidate.Indices
public import Linglib.Phonology.OptimalityTheory.Constraint.Defs
public import Linglib.Phonology.OptimalityTheory.Correspondence.Ident
public import Linglib.Phonology.OptimalityTheory.Correspondence.OfRel
public import Linglib.Phonology.OptimalityTheory.Correspondence.Order

/-!
# Coindexed candidates

A candidate of correspondence theory is a string for each role, the input and the output, or the
input, the base, and the reduplicant, with a correspondence relation between each two of them. A
constraint is named for the two strings it reads, MAX-IO for the input and the output, IDENT-OI
for the output and the input, IDENT-CC for the consonants of the output among themselves. Here
each segment bears indices on its correspondence with the string of each role. Two positions
correspond when their segments share an index, which gives a correspondence between the positions
of every two roles, and the constraints on the two strings are those on that correspondence.

A candidate with one input and one output can be written by indexing the input by position and
giving each output segment the positions it realizes. The fully faithful candidate, deletion,
insertion, and coalescence differ in those positions alone, and MAX, DEP, and the two contiguity
constraints are read off them.

## Main definitions

* `Correspondence.Coindexation`: a string for each role, coindexed with those of the others.
* `Correspondence.Coindexation.rel c r₁ r₂`: the correspondence between the positions of two roles.
* `Correspondence.Coindexation.ofOutput s t`: the candidate with input `s` and indexed output `t`.
* `Correspondence.Coindexation.ofPairs`: the candidate of given pairs of positions.
* `Correspondence.Coindexation.IsFaithfulness`, `Correspondence.Coindexation.IsMarkedness`: the two
  kinds of constraint.

## Implementation notes

* In the sources a candidate comes with its correspondence relations, and indices notate them.
  Here the indices are the data and the relations are derived, so the relation of `r₂` to `r₁` is
  the converse of that of `r₁` to `r₂`, and the relations of a role with two others are
  independent.
* The positions of a role are those of its string, whichever role it is related to, so that the
  relations of a candidate compose.
* MAX, DEP, and the other constraints that read positions alone are applied to `c.rel r₁ r₂`. Only
  the constraints that read segments, IDENT and the MAX and DEP of a property, are defined here.
* A constraint over binary candidates is faithfulness when the fully faithful candidate
  satisfies it, and markedness when it reads only the output string.

## TODO

* Within one string a segment shares its own indices, so a constraint on the correspondence of a
  string with itself must set aside each segment's correspondence with itself.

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

/-- The roles of the basic model of reduplication are the input, the base, and the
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

/-! ### The correspondence between two roles -/

/-- The correspondence between the positions of `r₁` and those of `r₂`, two positions
corresponding when the indices they bear toward each other's string share one. -/
def rel : Correspondence (Fin (c.form r₁).length) (Fin (c.form r₂).length) :=
  ofRel (fun x y ↦ ∃ k ∈ x.2 r₂, k ∈ y.2 r₁) (c.form r₁).get (c.form r₂).get

variable {c r₁ r₂} in
theorem mem_rel {i : Fin (c.form r₁).length} {j : Fin (c.form r₂).length} :
    (i, j) ∈ c.rel r₁ r₂ ↔ ∃ k ∈ (c.form r₁)[i].2 r₂, k ∈ (c.form r₂)[j].2 r₁ :=
  mem_ofRel

@[simp] theorem inv_rel : (c.rel r₁ r₂).inv = c.rel r₂ r₁ := by
  ext ⟨j, i⟩
  simp only [mem_inv, mem_rel, and_comm]

/-- IDENT(F) for the feature `f` counts the corresponding pairs that differ under `f`. -/
def identViolFeature [DecidableEq F] (f : α → F) (c : Coindexation Role α) (r₁ r₂ : Role) : ℕ :=
  (c.rel r₁ r₂).identViol (fun i ↦ f (c.form r₁)[i].1) fun j ↦ f (c.form r₂)[j].1

/-- MAX of a privative property counts the corresponding pairs whose first member has `P` and
whose second lacks it, the autosegment being lost. -/
def maxViolFeature (P : α → Prop) [DecidablePred P] (c : Coindexation Role α) (r₁ r₂ : Role) :
    ℕ :=
  (c.rel r₁ r₂).maxViolFeature (fun i ↦ P (c.form r₁)[i].1) fun j ↦ P (c.form r₂)[j].1

/-- DEP of a privative property counts the corresponding pairs whose second member has `P` and
whose first lacks it, the autosegment being inserted. -/
def depViolFeature (P : α → Prop) [DecidablePred P] (c : Coindexation Role α) (r₁ r₂ : Role) :
    ℕ :=
  (c.rel r₁ r₂).depViolFeature (fun i ↦ P (c.form r₁)[i].1) fun j ↦ P (c.form r₂)[j].1

/-! ### A string indexed by position

When the string of `r₁` is indexed by position toward `r₂`, its position `i` corresponds with the
segments of `r₂` that bear the index `i`. -/

section Indexed

variable {c r₁ r₂} {s : List α} (h : c.toward r₁ r₂ = indexed s)
include h

theorem length_form_of_toward : (c.form r₁).length = s.length := by
  simpa [toward] using congrArg List.length h

theorem mem_rel_of_toward {i : Fin (c.form r₁).length} {j : Fin (c.form r₂).length} :
    (i, j) ∈ c.rel r₁ r₂ ↔ (i : ℕ) ∈ (c.form r₂)[(j : ℕ)].2 r₁ := by
  have hi : (c.form r₁)[i].2 r₂ = [(i : ℕ)] := by
    have h' := congrArg (·[(i : ℕ)]?) h
    have hs : (i : ℕ) < s.length := length_form_of_toward h ▸ i.2
    simp only [toward, List.getElem?_map, getElem?_indexed, List.getElem?_eq_getElem i.2,
      List.getElem?_eq_getElem hs, Option.map_some, Option.some.injEq] at h'
    exact congrArg Segment.indices h'
  rw [mem_rel, hi]
  simp

theorem dom_rel_of_toward : (c.rel r₁ r₂).rel.dom =
    {i : Fin _ | (i : ℕ) ∈ (c.toward r₂ r₁).flatMap (·.indices)} := by
  ext i
  simp only [SetRel.mem_dom, Correspondence.mem_rel, mem_rel_of_toward h, toward,
    List.flatMap_map, Set.mem_ofPred_eq, List.mem_flatMap, List.mem_iff_getElem (l := c.form r₂),
    Fin.exists_iff]
  exact ⟨fun ⟨j, hj, hk⟩ ↦ ⟨_, ⟨j, hj, rfl⟩, hk⟩, fun ⟨_, ⟨j, hj, rfl⟩, hk⟩ ↦ ⟨j, hj, hk⟩⟩

/-- MAX counts the positions of the indexed string that no segment of the other bears as an
index. -/
theorem maxViolOn_of_toward (P : ℕ → Prop) [DecidablePred P] :
    (c.rel r₁ r₂).maxViolOn (fun i : Fin _ ↦ P i) =
      ((Finset.range s.length).filter fun k ↦
        P k ∧ k ∉ (c.toward r₂ r₁).flatMap (·.indices)).card := by
  rw [maxViolOn, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext k
  have hd (i) : i ∈ (c.rel r₁ r₂).image Prod.fst ↔
      (i : ℕ) ∈ (c.toward r₂ r₁).flatMap (·.indices) := by
    rw [← Finset.mem_coe, ← dom_rel, dom_rel_of_toward h]; exact Iff.rfl
  simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hd,
    Fin.valEmbedding_apply, Fin.exists_iff, Finset.mem_range, ← length_form_of_toward h]
  exact ⟨fun ⟨_, hk, hP, e⟩ ↦ e ▸ ⟨hk, hP⟩, fun ⟨hk, hP⟩ ↦ ⟨k, hk, hP, rfl⟩⟩

theorem maxViol_of_toward : (c.rel r₁ r₂).maxViol =
    ((Finset.range s.length).filter (· ∉ (c.toward r₂ r₁).flatMap (·.indices))).card := by
  simpa using maxViolOn_of_toward h fun _ ↦ True

/-- DEP counts the segments of the other string that bear no index of a position. -/
theorem depViol_of_toward : (c.rel r₁ r₂).depViol =
    (c.toward r₂ r₁).countP fun y ↦ ∀ k ∈ y.indices, s.length ≤ k := by
  rw [rel, depViol_ofRel_get, toward, List.countP_map]
  refine List.countP_congr fun y _ ↦ ?_
  have hx (k : ℕ) : (∃ x ∈ c.form r₁, k ∈ x.2 r₂) ↔ k < s.length := by
    simpa [toward] using congrArg (k ∈ ·.flatMap (·.indices)) h
  simp only [Function.comp_apply, decide_eq_true_eq, ← not_lt, ← hx]
  exact ⟨fun H k hk ⟨x, hx, hkx⟩ ↦ H x hx ⟨k, hkx, hk⟩,
    fun H x hx ⟨k, hkx, hk⟩ ↦ H k hk ⟨x, hx, hkx⟩⟩

/-- Between two strings indexed by position the segments of the first beyond the length of the
second have no correspondent. -/
theorem maxViol_of_toward_of_toward {t : List α} (h' : c.toward r₂ r₁ = indexed t) :
    (c.rel r₁ r₂).maxViol = s.length - t.length := by
  rw [maxViol_of_toward h, h', ← Nat.card_Ico]
  congr 1
  ext
  simp [and_comm]

end Indexed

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
theorem maxViolOn_ofOutput (P : ℕ → Prop) [DecidablePred P] :
    ((ofOutput s t).rel .lhs .rhs).maxViolOn (fun i : Fin _ ↦ P i) =
      ((Finset.range s.length).filter fun k ↦ P k ∧ k ∉ t.flatMap (·.indices)).card := by
  simpa using maxViolOn_of_toward (toward_ofOutput_lhs_rhs s t) P

theorem maxViol_ofOutput : ((ofOutput s t).rel .lhs .rhs).maxViol =
    ((Finset.range s.length).filter (· ∉ t.flatMap (·.indices))).card := by
  simpa using maxViol_of_toward (toward_ofOutput_lhs_rhs s t)

/-- DEP counts the segments of the output that bear no position of the input. -/
theorem depViol_ofOutput : ((ofOutput s t).rel .lhs .rhs).depViol =
    t.countP fun y ↦ ∀ k ∈ y.indices, s.length ≤ k := by
  simpa using depViol_of_toward (toward_ofOutput_lhs_rhs s t)

private theorem card_filter_getElem {β : Type*} (l : List β) (p : β → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin l.length ↦ p l[(i : ℕ)]).card = l.countP (p ·) := by
  conv_rhs => rw [← List.ofFn_get l]
  rw [← Multiset.coe_countP, ← Fin.univ_val_map, Multiset.countP_map, Finset.card_def,
    Finset.filter_val]
  rfl

/-- UNIFORMITY counts the segments of the output that bear several positions of the input. -/
theorem uniformityViol_ofOutput : ((ofOutput s t).rel .lhs .rhs).uniformityViol =
    t.countP fun y ↦ 1 < ((Finset.range s.length).filter (· ∈ y.indices)).card := by
  have hs := length_form_of_toward (toward_ofOutput_lhs_rhs s t)
  have hm {j : Fin ((ofOutput s t).form .rhs).length} {i : Fin ((ofOutput s t).form .lhs).length} :
      (j, i) ∈ (ofOutput s t).rel .rhs .lhs ↔
        (i : ℕ) ∈ (((ofOutput s t).form .rhs)[(j : ℕ)]).2 .lhs := by
    rw [← inv_rel, mem_inv, mem_rel_of_toward (toward_ofOutput_lhs_rhs s t)]
  have hcard (j : Fin ((ofOutput s t).form .rhs).length) :
      (((ofOutput s t).rel .rhs .lhs).filter fun x ↦ x.1 = j).card =
        ((Finset.range s.length).filter
          (· ∈ (((ofOutput s t).form .rhs)[(j : ℕ)]).2 .lhs)).card := by
    refine Finset.card_bij (fun x _ ↦ (x.2 : ℕ)) ?_ ?_ ?_
    · rintro ⟨_, i⟩ h
      obtain ⟨hr, rfl⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hs ▸ i.2), hm.1 hr⟩
    · rintro ⟨a, i⟩ h ⟨b, i'⟩ h' e
      obtain rfl : a = j := (Finset.mem_filter.1 h).2
      obtain rfl : b = a := (Finset.mem_filter.1 h').2
      exact Prod.ext rfl (Fin.ext e)
    · intro k hk
      obtain ⟨hk, h⟩ := Finset.mem_filter.1 hk
      exact ⟨(j, ⟨k, hs ▸ Finset.mem_range.1 hk⟩), Finset.mem_filter.2 ⟨hm.2 h, rfl⟩, rfl⟩
  rw [uniformityViol, inv_rel, integrityViol]
  simp only [hcard]
  exact (card_filter_getElem ((ofOutput s t).form .rhs) fun x ↦
    1 < ((Finset.range s.length).filter (· ∈ x.2 .lhs)).card).trans List.countP_map

private theorem ordConnected_preimage_val {n : ℕ} {S : Set ℕ} (h : ∀ k ∈ S, k < n) :
    ((↑) ⁻¹' S : Set (Fin n)).OrdConnected ↔ S.OrdConnected :=
  ⟨fun hS ↦ ⟨fun i hi j hj k hk ↦ hS.out (x := ⟨i, h i hi⟩) (y := ⟨j, h j hj⟩) hi hj
    (show (⟨k, hk.2.trans_lt (h j hj)⟩ : Fin n) ∈ Set.Icc _ _ from hk)⟩,
    fun hS ↦ hS.preimage_mono Fin.val_strictMono.monotone⟩

/-- I-CONTIG is satisfied exactly when the positions that the output bears are an interval. -/
theorem contigIViol_ofOutput_eq_zero_iff : ((ofOutput s t).rel .lhs .rhs).contigIViol = 0 ↔
    {k | k < s.length ∧ k ∈ t.flatMap (·.indices)}.OrdConnected := by
  have hs := length_form_of_toward (toward_ofOutput_lhs_rhs s t)
  rw [contigIViol_eq_zero_iff, dom_rel_of_toward (toward_ofOutput_lhs_rhs s t),
    ← ordConnected_preimage_val (n := ((ofOutput s t).form .lhs).length) (by
      rintro k ⟨hk, -⟩; exact hs ▸ hk)]
  refine iff_of_eq (congrArg _ (Set.ext fun i ↦ ?_))
  have hi : (i : ℕ) < s.length := hs ▸ i.2
  simp [hi]

/-- O-CONTIG is satisfied exactly when the segments of the output that bear a position of the
input are an interval. -/
theorem contigOViol_ofOutput_eq_zero_iff : ((ofOutput s t).rel .lhs .rhs).contigOViol = 0 ↔
    {j : ℕ | ∃ y, t[j]? = some y ∧ ∃ k ∈ y.indices, k < s.length}.OrdConnected := by
  have hs := length_form_of_toward (toward_ofOutput_lhs_rhs s t)
  have ht : ((ofOutput s t).form .rhs).length = t.length := by simp [ofOutput]
  rw [contigOViol_eq_zero_iff,
    ← ordConnected_preimage_val (n := ((ofOutput s t).form .rhs).length) (by
      rintro k ⟨_, hy, _⟩; exact ht ▸ (List.getElem?_eq_some_iff.1 hy).1)]
  refine iff_of_eq (congrArg _ (Set.ext fun j ↦ ?_))
  have hj : (j : ℕ) < t.length := ht ▸ j.2
  simp only [SetRel.mem_cod, Correspondence.mem_rel,
    mem_rel_of_toward (toward_ofOutput_lhs_rhs s t), Fin.exists_iff, hs]
  simp only [ofOutput, List.getElem_map]
  simp [hj, and_comm]

end ofOutput

@[simp] theorem string_parallel_lhs (s₁ s₂ : List α) : (parallel s₁ s₂).string .lhs = s₁ :=
  string_ofOutput_lhs ..

@[simp] theorem string_parallel_rhs (s₁ s₂ : List α) : (parallel s₁ s₂).string .rhs = s₂ := by
  simp [parallel]

@[simp] theorem string_identity (s : List α) (r : BinaryRole) : (identity s).string r = s := by
  cases r <;> simp [identity]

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

theorem mem_rel_identity {s : List α} {i : Fin ((identity s).form .lhs).length}
    {j : Fin ((identity s).form .rhs).length} :
    (i, j) ∈ (identity s).rel .lhs .rhs ↔ (i : ℕ) = j := by
  refine (mem_rel_of_toward (c := identity s) (toward_ofOutput_lhs_rhs ..)).trans ?_
  simp only [identity, parallel, ofOutput, List.getElem_map]
  simp

theorem isFaithfulness_maxViol :
    IsFaithfulness (α := α) fun c ↦ (c.rel .lhs .rhs).maxViol := fun s ↦ by
  simp [identity, parallel, maxViol_ofOutput]

theorem isFaithfulness_depViol :
    IsFaithfulness (α := α) fun c ↦ (c.rel .lhs .rhs).depViol := fun s ↦ by
  simp only [identity, parallel, depViol_ofOutput, List.countP_eq_zero, mem_indexed]
  rintro _ ⟨k, hk, rfl⟩
  simpa using hk

theorem isFaithfulness_identViolFeature [DecidableEq F] (f : α → F) :
    IsFaithfulness (α := α) (identViolFeature f · .lhs .rhs) := fun s ↦ by
  simp only [identViolFeature, identViol, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Prod.forall, mem_rel_identity, not_not, Fin.getElem_fin]
  intro i j hij
  simp only [identity, parallel, ofOutput, List.getElem_map, hij]

@[simp] theorem maxViol_identity (s : List α) : ((identity s).rel .lhs .rhs).maxViol = 0 :=
  isFaithfulness_maxViol s

@[simp] theorem depViol_identity (s : List α) : ((identity s).rel .lhs .rhs).depViol = 0 :=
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

/-- The input, the base, and the reduplicant, coindexed position by position. -/
def reduplication (input base reduplicant : List α) : Coindexation ReduplicationRole α :=
  ofStrings fun
    | .input => indexed input
    | .base => indexed base
    | .reduplicant => indexed reduplicant

theorem depViol_reduplication_input_base (input base reduplicant : List α) :
    ((reduplication input base reduplicant).rel .input .base).depViol =
      base.length - input.length := by
  rw [← maxViol_inv, inv_rel]
  exact maxViol_of_toward_of_toward (by simp [reduplication]) (by simp [reduplication])

end Coindexation

end Correspondence

end OptimalityTheory
