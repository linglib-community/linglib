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
Under a ranking `r`, the *language* of the system assigns each input `i` its optimal candidates,
`S.language r i`. The rankings with the same language form a ranking grammar, and the grammars
partition the rankings: this partition is the *typology* of the system, the kernel of the map
`S.language` from rankings to languages.

For a system with finitely many inputs, the joint system has a single input whose candidates
choose a candidate for every input, with marks `∑ i, S.marks i (g i)`. Its language is the product
of the languages of the system, and its typology is the typology of the system, so the grammars
of any system are those of a single tableau.

## Main definitions

* `OptimalityTheory.ConstraintSystem.language`: the optimal candidates of each input under a
  ranking.
* `OptimalityTheory.ConstraintSystem.typology`: the equivalence of rankings with the same
  language.

## Main results

* `OptimalityTheory.ConstraintSystem.language_joint`: the language of the joint system is the
  product of the languages of the system.
* `OptimalityTheory.ConstraintSystem.typology_joint`: when every input has a candidate, the joint
  system has the typology of the system.

## Implementation notes

The language at an input is an abbreviation of the optimal candidates of the input's tableau, so
that what is proved of optimal candidates applies to it as stated. A ranking has an output as its
only winner at an input when `S.language r i = {o}`.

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
abbrev language : Finset O := r.optimal (S.marks i) (S.gen i)

/-- The **typology** of a system identifies the rankings with the same language, so that its
classes, the ranking grammars, partition the rankings ([merchant-prince-2022]). -/
def typology : Setoid (Ranking.Enumeration ι n) := Setoid.ker S.language

variable {S r i}

theorem typology_iff {r' : Ranking.Enumeration ι n} : S.typology r r' ↔ S.language r =
    S.language r' :=
  Iff.rfl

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
    fun j _ ↦ Ranking.Enumeration.optimal_nonempty (h j)
  have := congrArg (fun F ↦ (F ()).image (· i)) hj
  simpa only [language_joint, Fintype.eval_image_piFinset _ _ (hne _)] using this

end Joint

end ConstraintSystem

end OptimalityTheory
