module

public import Linglib.Semantics.Degree.Boundedness.Defs

/-!
# Positive standards

The positive form of a gradable predicate, as in *the rod is long*, compares the degree of an
individual with a *standard*. A relative adjective such as *tall* takes the norm of a comparison
class as its standard, and an absolute adjective takes an endpoint of its scale: *bent* holds of
what exceeds the minimum, and *full* of what reaches the maximum.

Antonyms measure on one scale in opposite orders. When one takes the minimum and the other the
maximum, denying one asserts the other. When both take the norm of a comparison class, an
individual may fall under neither.

Inferences [kennedy-2007]: (47a); (48a)

## Main definitions

* `PositiveStandard`: the kinds of standard.
* `PositiveStandard.dual`: the kind of standard that corresponds to a kind on the reversed scale.
* `Boundedness.defaultStandard`: the kind of standard a scale takes by default.

## Main results

* `Boundedness.defaultStandard_dual_iff`: reversing a scale dualizes its default standard, unless
  the scale is closed.

## Implementation notes

A lexical entry stores a kind of standard, so the kinds are defined apart from the sets of degrees
that they denote on a scale.

## References

* [kennedy-2007]
* [kennedy-levin-2008]
* [beltrama-2025]
* [bylinina-2012]
* [morzycki-2012]
-/

@[expose] public section

/-- A **positive standard** is a kind of standard for the positive form of a gradable predicate. -/
inductive PositiveStandard where
  /-- The norm of a comparison class, as for *tall*. -/
  | contextual
  /-- The minimum of the scale, as for *bent* and *wet*. -/
  | minEndpoint
  /-- The maximum of the scale, as for *full* and *dry*. -/
  | maxEndpoint
  /-- The minimum value an object must have to be pursued, as for *decent* ([beltrama-2025]). -/
  | necessity
  /-- The most a purpose allows, which an object exceeds, as for *expensive for a three-year-old*
  said of a hat ([bylinina-2012]). -/
  | excess
  /-- A standard beyond every degree salient in the context, as for *gigantic*
  ([morzycki-2012]). -/
  | extreme
  deriving DecidableEq, Repr

namespace PositiveStandard

/-- The **dual** of a kind of standard exchanges the minimum with the maximum and necessity with
excess, and fixes the other kinds. -/
def dual : PositiveStandard → PositiveStandard
  | .minEndpoint => .maxEndpoint
  | .maxEndpoint => .minEndpoint
  | .necessity => .excess
  | .excess => .necessity
  | s => s

theorem dual_involutive : Function.Involutive dual := fun s ↦ by cases s <;> rfl

@[simp] theorem dual_dual (s : PositiveStandard) : s.dual.dual = s := dual_involutive s

/-- The negative polarity acts on the kinds of standard by `dual`. -/
instance : MulAction Polarity PositiveStandard :=
  .ofEndHom (Polarity.lift ⟨dual, dual_involutive.comp_self⟩)

@[simp] theorem negative_smul (s : PositiveStandard) : Polarity.negative • s = s.dual := rfl

end PositiveStandard

namespace Boundedness

variable {b : Boundedness}

/-- The **default standard** of a scale is contextual if the scale is open, its endpoint if it has
just one, and the maximum if it has both. -/
def defaultStandard : Boundedness → PositiveStandard
  | .open_        => .contextual
  | .lowerClosed => .minEndpoint
  | .upperClosed => .maxEndpoint
  | .closed       => .maxEndpoint

theorem defaultStandard_eq_maxEndpoint_iff :
    b.defaultStandard = .maxEndpoint ↔ b.HasMax := by
  cases b <;> decide

/-- Reversing a scale dualizes its default standard, unless the scale is closed. -/
theorem defaultStandard_dual_iff :
    b.dual.defaultStandard = b.defaultStandard.dual ↔ b ≠ .closed := by
  cases b <;> decide

theorem defaultStandard_withMin (b : Boundedness) :
    b.withMin.defaultStandard = if b.HasMax then .maxEndpoint else .minEndpoint := by
  cases b <;> rfl

end Boundedness
