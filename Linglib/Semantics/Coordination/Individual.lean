module

public import Linglib.Semantics.Coordination.Basic
public import Linglib.Semantics.Quantifier.Individual

/-!
# Coordination of individuals

The individual `a` denotes the quantifier that holds of the sets containing `a`. Coordinating the
individuals of a set `A` gives a quantifier at the restrictor `A`: their conjunction is *every*,
their disjunction is *some*, and their negative coordination is *no*.

## Main results

* `Coordinator.Role.denote_conjunctive_image_individual`: the conjunction of the individuals of
  `A` is `every A`.
* `Coordinator.Role.denote_disjunctive_image_individual`: their disjunction is `some A`.
* `Coordinator.Role.denote_negative_image_individual`: their negative coordination is `no A`.

## References

* [shimoyama-2006]
-/

public section

namespace Coordinator.Role

open Quantifier Quantifier.Det

variable {E : Type*} (A : Set E)

/-- The conjunction of the individuals of `A` is *every* at the restrictor `A`. -/
theorem denote_conjunctive_image_individual : conjunctive.denote (individual '' A) = every A := by
  rw [every_eq_iInf_individual, denote_conjunctive, sInf_image]

/-- The disjunction of the individuals of `A` is *some* at the restrictor `A`. -/
theorem denote_disjunctive_image_individual :
    disjunctive.denote (individual '' A) = Det.some A := by
  rw [some_eq_iSup_individual, denote_disjunctive, sSup_image]

/-- The negative coordination of the individuals of `A` is *no* at the restrictor `A`. -/
theorem denote_negative_image_individual : negative.denote (individual '' A) = no A := by
  rw [no_eq_iInf_compl_individual, denote_negative_eq_sInf, Set.image_image, sInf_image]

end Coordinator.Role
