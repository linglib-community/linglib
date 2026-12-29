module

public import Linglib.Core.Order.StrictBounds
public import Linglib.Semantics.Degree.PositiveStandard.Basic

/-!
# Excess and sufficiency

A set `S` of degrees determines two standards. The standard of **excess** is the set
`strictUpperBounds S` of the degrees above every degree in `S`, and the standard of **sufficiency**
is the set `upperClosure S` of the degrees at or above some degree in `S`. If `S` contains only
Mary's height, they are the standards of *taller than Mary* and *as tall as Mary*. If `S` contains
the degrees that a purpose allows, they are those of *too tall* and *tall enough*.

## Main results

* `PositiveStandard.mem_standards_minEndpoint_iff`,
  `PositiveStandard.mem_standards_maxEndpoint_iff`: the endpoint standards as excess and
  sufficiency.
* `PositiveStandard.mem_standards_excess_iff`, `PositiveStandard.mem_standards_necessity_iff`: the
  standards set by a purpose as excess and sufficiency.

## Implementation notes

Excess and sufficiency are stated with the order-theoretic operations and have no definitions of
their own. They do not require that `S` have a greatest or a least degree, which the formulas with a
maximum degree in the literature do.

## References

* [beltrama-2025]
* [bylinina-2012]
* [kennedy-2007]
-/

@[expose] public section

namespace PositiveStandard

variable {D : Type*} [Preorder D] {U : UpperSet D}

/-- A minimum standard is the standard of excess over a least degree. -/
theorem mem_standards_minEndpoint_iff :
    U ∈ minEndpoint.standards D ↔ ∃ m, IsBot m ∧ (U : Set D) = strictUpperBounds {m} := by
  simp only [strictUpperBounds_singleton, ← UpperSet.coe_Ioi, SetLike.coe_set_eq]; rfl

/-- A maximum standard is the standard of sufficiency at a greatest degree. -/
theorem mem_standards_maxEndpoint_iff :
    U ∈ maxEndpoint.standards D ↔ ∃ m, IsTop m ∧ U = upperClosure {m} := by
  simp only [upperClosure_singleton]; rfl

/-- An excess standard, as for *too tall*, is the standard of excess over a set of degrees with a
greatest element. -/
theorem mem_standards_excess_iff :
    U ∈ excess.standards D ↔ ∃ S m, IsGreatest S m ∧ (U : Set D) = strictUpperBounds S := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨{θ}, θ, isGreatest_singleton, by simp⟩
  · rintro ⟨S, m, hm, hU⟩
    exact ⟨m, SetLike.coe_injective (hU.trans hm.strictUpperBounds_eq)⟩

/-- A necessity standard, as for *tall enough*, is the standard of sufficiency at a set of degrees
with a least element. -/
theorem mem_standards_necessity_iff :
    U ∈ necessity.standards D ↔ ∃ S m, IsLeast S m ∧ U = upperClosure S := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨{θ}, θ, isLeast_singleton, by simp⟩
  · rintro ⟨S, m, hm, rfl⟩
    exact ⟨m, SetLike.coe_injective hm.coe_upperClosure_eq⟩

end PositiveStandard
