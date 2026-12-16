module

public import Linglib.Core.Order.StrictBounds
public import Linglib.Semantics.Degree.PositiveStandard.Basic

/-!
# Excess and sufficiency

A standard is often given by a set `S` of degrees to compare with. There are two ways to do so. The
standard of **excess** is the set `strictUpperBounds S` of the degrees above every degree in `S`,
and the standard of **sufficiency** the set `upperClosure S` of the degrees at or above some degree
in `S`.

With one degree in `S`, that of Mary's height, the two are the standards of *taller than Mary* and
*as tall as Mary*. With the degrees that a purpose allows they are those of *too tall* and *tall
enough*. With the least degree of the scale, excess is the minimum standard of *wet*, and with the
greatest degree, sufficiency is the maximum standard of *full*.

When the degrees a purpose allows have a greatest one, what is too tall exceeds it, and when they
have a least one, what is tall enough reaches it. Allowing more degrees makes fewer things too tall
and more things tall enough.

Excess on a scale and sufficiency on the reversed scale are complementary. What is not short enough
is too tall, as what is not dry is wet.

## Main results

* `isCompl_strictUpperBounds`: excess is the complement of sufficiency on the reversed scale.
* `PositiveStandard.mem_standards_minEndpoint_iff`,
  `PositiveStandard.mem_standards_maxEndpoint_iff`: the endpoint standards as excess over the least
  degree and sufficiency at the greatest.
* `PositiveStandard.mem_standards_excess_iff`, `PositiveStandard.mem_standards_necessity_iff`: the
  standards set by a purpose, as excess over a set with a greatest degree and sufficiency at a set
  with a least one.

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

/-- A minimum standard is the excess over a least degree. -/
theorem mem_standards_minEndpoint_iff :
    U ∈ minEndpoint.standards D ↔ ∃ m, IsBot m ∧ (U : Set D) = strictUpperBounds {m} := by
  simp only [strictUpperBounds_singleton, ← UpperSet.coe_Ioi, SetLike.coe_set_eq]; rfl

/-- A maximum standard is sufficiency at a greatest degree. -/
theorem mem_standards_maxEndpoint_iff :
    U ∈ maxEndpoint.standards D ↔ ∃ m, IsTop m ∧ U = upperClosure {m} := by
  simp only [upperClosure_singleton]; rfl

/-- The standard of *too tall* is the excess over the degrees a purpose allows, when these have a
greatest one. -/
theorem mem_standards_excess_iff :
    U ∈ excess.standards D ↔ ∃ S m, IsGreatest S m ∧ (U : Set D) = strictUpperBounds S := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨{θ}, θ, isGreatest_singleton, by simp⟩
  · rintro ⟨S, m, hm, hU⟩
    exact ⟨m, SetLike.coe_injective (hU.trans hm.strictUpperBounds_eq)⟩

/-- The standard of *tall enough* is sufficiency at the degrees a purpose allows, when these have a
least one. -/
theorem mem_standards_necessity_iff :
    U ∈ necessity.standards D ↔ ∃ S m, IsLeast S m ∧ U = upperClosure S := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨{θ}, θ, isLeast_singleton, by simp⟩
  · rintro ⟨S, m, hm, rfl⟩
    exact ⟨m, SetLike.coe_injective hm.coe_upperClosure_eq⟩

end PositiveStandard
