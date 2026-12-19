/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Evaluation

/-!
# Languages and typologies

An OT system gives each input its candidates and each candidate its marks on the constraints.
Under a ranking `r`, the *language* of the system assigns each input `i` the candidates of least
violation profile, `S.language r i`. The rankings with the same language form a ranking grammar,
and the grammars partition the rankings: this partition is the *typology* of the system, the
kernel of the map `S.language` from rankings to languages.

A ranking *picks* an output at an input when the output is the only winner there. This holds iff
the output's violations, read in rank order, are lexicographically below those of every other
candidate, and iff against each other candidate some constraint preferring the output dominates
every constraint preferring that candidate.

For a system with finitely many inputs, the joint system has a single input whose candidates
choose a candidate for every input, with marks `∑ i, S.marks i (g i)`. Its language is the product
of the languages of the system, and its typology is the typology of the system, so the grammars
of any system are those of a single tableau.

## Main definitions

* `OptimalityTheory.ConstraintSystem.language`: the optimal candidates of each input under a
  ranking.
* `OptimalityTheory.ConstraintSystem.typology`: the equivalence of rankings with the same
  language.
* `OptimalityTheory.ConstraintSystem.PicksAt`: a ranking has an output as its only winner at an
  input.

## Main results

* `OptimalityTheory.ConstraintSystem.mem_language_iff_of_mem`: beside a winner, the winners at an
  input are the candidates with the same marks.
* `OptimalityTheory.ConstraintSystem.picksAt_iff_exists_dominates`: a ranking picks an output iff
  against each other candidate some constraint preferring the output dominates every constraint
  preferring that candidate.
* `OptimalityTheory.ConstraintSystem.exists_picksAt`: at an input whose candidates have distinct
  marks, every ranking picks a candidate.
* `OptimalityTheory.ConstraintSystem.language_joint`: the language of the joint system is the
  product of the languages of the system.
* `OptimalityTheory.ConstraintSystem.typology_joint`: when every input has a candidate, the joint
  system has the typology of the system.

## Implementation notes

The typology is a `Setoid` on the rankings, as mathlib states partitions, and its classes are the
ranking grammars of [merchant-prince-2022].

The product formula for the joint system is proved from the additivity of the lexicographic order,
the condition of [magri-2015]: reading a sum of violation vectors in rank order gives the sum of
their profiles, and minimizing a sum over a product of candidate sets in an ordered cancellative
monoid minimizes each summand. The proof of [prince-2015] instead compares the elementary ranking
conditions of the summed tableau with those of its summands.

## References

* [N. Merchant and A. Prince, *The Mother of All Tableaux* (2022)][merchant-prince-2022]
* [A. Prince, *One Tableau Suffices* (2015)][prince-2015]
* [G. Magri, *When is it the case that one tableau suffices?* (2015)][magri-2015]
-/

@[expose] public section

namespace OptimalityTheory

namespace ConstraintSystem

variable {I O ι : Type*} {n : ℕ} (S : ConstraintSystem I O ι) (r : Ranking.Enumeration ι n) (i : I)

/-- The **language** of a ranking assigns each input its optimal candidates
([merchant-prince-2022]). -/
def language : Finset O := r.optimal (S.marks i) (S.gen i)

/-- The **typology** of a system identifies the rankings with the same language, so that its
classes, the ranking grammars, partition the rankings ([merchant-prince-2022]). -/
def typology : Setoid (Ranking.Enumeration ι n) := Setoid.ker S.language

variable {S r i} {o : O}

theorem typology_iff {r' : Ranking.Enumeration ι n} : S.typology r r' ↔ S.language r =
    S.language r' :=
  Iff.rfl

theorem language_subset : S.language r i ⊆ S.gen i := Ranking.Enumeration.optimal_subset

theorem language_eq_singleton_iff : S.language r i = {o} ↔ o ∈ S.gen i ∧ ∀ o' ∈ S.gen i, o' ≠ o →
    r.profile (S.marks i) o < r.profile (S.marks i) o' :=
  Finset.argmin_eq_singleton_iff

theorem language_nonempty (h : (S.gen i).Nonempty) : (S.language r i).Nonempty :=
  Ranking.Enumeration.optimal_nonempty h

/-- The language of a ranking at an input consists of the candidates with the violations of any
one of its winners. -/
theorem mem_language_iff_of_mem {o' : O} (ho : o ∈ S.language r i) :
    o' ∈ S.language r i ↔ o' ∈ S.gen i ∧ S.marks i o' = S.marks i o :=
  Ranking.Enumeration.mem_optimal_iff_of_mem ho

/-! ### Sole winners -/

variable (S r i o) in
/-- The ranking `r` *picks* the output `o` for the input `i` when `o` alone is the language of `r`
at `i`, the sole winner of the input's tableau. -/
def PicksAt : Prop := S.language r i = {o}

/-- A ranking picks `o` iff `o` is a candidate whose violations, read in rank order, are
lexicographically below every other candidate's. -/
theorem picksAt_iff : S.PicksAt r i o ↔ o ∈ S.gen i ∧ ∀ o' ∈ S.gen i, o' ≠ o →
    r.profile (S.marks i) o < r.profile (S.marks i) o' :=
  language_eq_singleton_iff

/-- A ranking picks `o` iff `o` is a candidate and, against each rival, some constraint
preferring `o` dominates every constraint preferring the rival. -/
theorem picksAt_iff_exists_dominates : S.PicksAt r i o ↔ o ∈ S.gen i ∧ ∀ o' ∈ S.gen i, o' ≠ o →
    ∃ c, S.marks i o c < S.marks i o' c ∧
      ∀ c', S.marks i o' c' < S.marks i o c' → r.Dominates c c' :=
  Ranking.Enumeration.optimal_eq_singleton_iff

/-- Picking is decided by comparing the candidate with each rival, without computing the set of
winners. -/
instance [DecidableEq O] : Decidable (S.PicksAt r i o) := decidable_of_iff _ picksAt_iff.symm

theorem PicksAt.unique {o' : O} (h : S.PicksAt r i o) (h' : S.PicksAt r i o') : o = o' :=
  Finset.singleton_injective (h.symm.trans h')

/-- A ranking picks some candidate at an input whose candidates have distinct violations. -/
theorem exists_picksAt (h : (S.gen i).Nonempty) (hinj : Set.InjOn (S.marks i) (S.gen i))
    (r : Ranking.Enumeration ι n) : ∃ o ∈ S.gen i, S.PicksAt r i o := by
  obtain ⟨o, ho⟩ := language_nonempty (r := r) h
  refine ⟨o, language_subset ho, Finset.eq_singleton_iff_unique_mem.2 ⟨ho, fun o' ho' ↦ ?_⟩⟩
  exact hinj (language_subset ho') (language_subset ho) ((mem_language_iff_of_mem ho).1 ho').2

section Joint

variable [Fintype I] [DecidableEq I] (S r)

/-- The language of the joint system is the product of the system's languages, so a tuple wins
iff each of its candidates wins at its input ([prince-2015]). -/
theorem language_joint : S.joint.language r () = Fintype.piFinset (S.language r) := by
  have h : r.profile (S.joint.marks ()) = fun g ↦ ∑ i, r.profile (S.marks i) (g i) :=
    funext fun _ ↦ map_sum r.profileAddEquiv _ _
  rw [language, Ranking.Enumeration.optimal, h]
  exact Finset.argmin_piFinset_sum S.gen fun i ↦ r.profile (S.marks i)

variable {S}

/-- One tableau suffices: when every input has a candidate, the joint system has the typology of
the system ([prince-2015]). -/
theorem typology_joint (h : ∀ i, (S.gen i).Nonempty) :
    (S.joint.typology : Setoid (Ranking.Enumeration ι n)) = S.typology := by
  classical
  refine Setoid.ext fun r r' ↦ ?_
  rw [typology_iff, typology_iff]
  refine ⟨fun hj ↦ funext fun i ↦ ?_, fun hl ↦ funext fun _ ↦ by rw [language_joint, hl,
    ← language_joint]⟩
  have hne (r : Ranking.Enumeration ι n) : ∀ j, i ≠ j → (S.language r j).Nonempty :=
    fun j _ ↦ language_nonempty (h j)
  have := congrArg (fun F ↦ (F ()).image (· i)) hj
  simpa only [language_joint, Fintype.eval_image_piFinset _ _ (hne _)] using this

end Joint

end ConstraintSystem

end OptimalityTheory
