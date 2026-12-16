module

public import Linglib.Semantics.Degree.Boundedness.Defs

/-!
# Positive standards

The positive form of a gradable predicate, as in *the rod is long*, compares the degree of an
individual with a *standard*. A relative adjective such as *tall* takes a contextual standard, the
norm of a comparison class. An absolute adjective takes an endpoint of its scale: *wet* and *bent*
hold of whatever exceeds the minimum, and *full* and *dry* of whatever reaches the maximum.

Antonyms measure on one scale in opposite orders. When one takes the minimum and the other the
maximum, denying one asserts the other. When both take contextual standards, an individual may fall
under neither.

Inferences [kennedy-2007]: (47a); (48a)

Other predicates take a threshold that is neither an endpoint nor the norm of a comparison class. A
mildly positive adjective such as *decent* holds of what has the minimum value needed to be pursued,
and an extreme adjective such as *gigantic* of what exceeds every degree salient in the context.
*Expensive for a three-year-old*, of a hat, holds of what costs more than a purpose allows.

A scale takes the contextual standard by default when it is open, the endpoint when it has one, and
the maximum when it has both.

## Main definitions

* `PositiveStandard`: the kinds of standard.
* `PositiveStandard.dual`: the kind of the same standard on the reversed scale, by which the
  negative polarity acts.
* `Boundedness.defaultStandard`: the kind of standard a scale takes by default.

## Main results

* `Boundedness.defaultStandard_dual_iff`: the default standard commutes with reversing the scale
  except on a totally closed scale.

## Implementation notes

The file has only what a lexical entry needs. The standards of each kind on a scale, and
Interpretive Economy, which the default is the outcome of, are in a file of their own.

## References

* [kennedy-2007]
* [kennedy-levin-2008]
* [beltrama-2025]
* [bylinina-2012]
* [morzycki-2012]
-/

@[expose] public section

/-- A positive standard is a kind of standard for the positive form: the norm of a comparison class,
an endpoint of the scale, or a threshold of another source. -/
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

/-- The dual of a kind of standard exchanges the minimum and the maximum, and the least a purpose
needs and the most it allows, and fixes the other kinds. -/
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

/-- The default standard of a scale is the kind Interpretive Economy admits where it admits one,
and the maximum on a totally closed scale. -/
def defaultStandard : Boundedness → PositiveStandard
  | .open_        => .contextual
  | .lowerClosed => .minEndpoint
  | .upperClosed => .maxEndpoint
  | .closed       => .maxEndpoint

/-- The default standard is the maximum exactly when the scale has one. -/
theorem defaultStandard_eq_maxEndpoint_iff :
    b.defaultStandard = .maxEndpoint ↔ b.HasMax := by
  cases b <;> decide

/-- The default standard of the dual scale is the dual of the default standard except on a totally
closed scale, where both poles default to the maximum. -/
theorem defaultStandard_dual_iff :
    b.dual.defaultStandard = b.defaultStandard.dual ↔ b ≠ .closed := by
  cases b <;> decide

theorem defaultStandard_withMin (b : Boundedness) :
    b.withMin.defaultStandard = if b.HasMax then .maxEndpoint else .minEndpoint := by
  cases b <;> rfl

end Boundedness
