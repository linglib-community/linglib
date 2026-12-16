module

public import Linglib.Semantics.Degree.Modifier
public import Linglib.Languages.English.Adjectives
public import Linglib.Data.Statistics.Sassoon2012

/-!
# Sassoon (2012): A Slightly Modified Economy Principle

[sassoon-2012] asks whether *slightly* is sensitive to a minimum of the scale or to a minimum
standard, in a survey of thirty English adjectives. The adjectives form five groups by scale and
standard. A *total* adjective takes the maximum of its scale as its standard, a *partial* one the
minimum, and a *relative* one a standard from the context. *Full* and *open* both have a scale with
two endpoints, and *full* is total and *open* partial.

Every partial adjective has a higher median rating with *slightly* than every total one, also where
the two have the same type of scale. The rating is therefore not a function of the type of scale.
The relative adjectives are spread over the range, from *beautiful*, lower than every total
adjective, to *small* and *expensive*, as high as the partial ones.

*Completely* separates the adjectives by scale. Those whose scale has a maximum all have a median of
at least 6.5, whichever standard they take, and of the others only *wet* does.

## Implementation notes

The groups are those fixed before the survey. Twenty-one of the adjectives have an entry in the
English adjectives file, and the scale and the standard of each entry are compared with its group.
The statements compare medians, and the rank tests on the individual ratings are not recorded.

## TODO

* The analysis of *slightly* and *completely* as shifts to a finer granularity.
* The comparison of absolute and relative adjectives in stage-level contexts, with *rarely* and
  *saw*.

## References

* [sassoon-2012]
* [kennedy-2007]
-/

@[expose] public section

namespace Sassoon2012

/-! ### The groups of adjectives (Table 1) -/

/-- Table 1: the boundedness of the scale of a group. -/
def Group.boundedness : Group → Boundedness
  | .upperClosedTotal => .upperClosed
  | .doublyClosedTotal | .doublyClosedPartial => .closed
  | .lowerClosedPartial => .lowerClosed
  | .relative => .open_

/-- Table 1: the kind of standard of a group. -/
def Group.standard : Group → PositiveStandard
  | .upperClosedTotal | .doublyClosedTotal => .maxEndpoint
  | .doublyClosedPartial | .lowerClosedPartial => .minEndpoint
  | .relative => .contextual

-- each group has a standard its scale admits
theorem admits_standard (g : Group) : g.boundedness.Admits g.standard := by
  cases g <;> decide

/-- The entry of an adjective of the survey in the English adjectives file, if it has one. -/
def Item.entry? : Item → Option Adjective
  | .dry => some English.Adjectives.dry
  | .clean => some English.Adjectives.clean
  | .empty => some English.Adjectives.empty
  | .full => some English.Adjectives.full
  | .closed => some English.Adjectives.closed_
  | .openAdj => some English.Adjectives.open_
  | .wet => some English.Adjectives.wet
  | .dirty => some English.Adjectives.dirty
  | .long => some English.Adjectives.long
  | .short => some English.Adjectives.short
  | .small => some English.Adjectives.small
  | .narrow => some English.Adjectives.narrow
  | .shallow => some English.Adjectives.shallow
  | .ugly => some English.Adjectives.ugly
  | .young => some English.Adjectives.young
  | .tall => some English.Adjectives.tall
  | .wide => some English.Adjectives.wide
  | .deep => some English.Adjectives.deep
  | .beautiful => some English.Adjectives.beautiful
  | .expensive => some English.Adjectives.expensive
  | .old => some English.Adjectives.old
  | .healthy | .calm | .opaque | .transparent | .sick | .nervous | .late | .early
  | .inexpensive => none

/-- The scale and the standard of each entry are those of the group of the adjective. -/
theorem entries_check (i : Item) : ∀ a ∈ i.entry?,
    a.boundedness = some (median i).group.boundedness ∧
      a.standard = some (median i).group.standard := by
  cases i <;> decide

/-! ### *Slightly* (§2.4) -/

/-- Every partial adjective has a higher median with *slightly* than every total one. -/
theorem slightly_lt_of_standard (i j : Item) (hi : (median i).group.standard = .maxEndpoint)
    (hj : (median j).group.standard = .minEndpoint) :
    (median i).slightly.toRat < (median j).slightly.toRat := by
  revert i j; decide +kernel

/-- The median with *slightly* does not depend on the scale alone, as a higher one for *open* than
for *full* shows. -/
theorem not_exists_slightly_eq_boundedness :
    ¬ ∃ f : Boundedness → ℚ, ∀ i, (median i).slightly.toRat = f (median i).group.boundedness :=
  fun ⟨_, hf⟩ ↦ (slightly_lt_of_standard .full .openAdj rfl rfl).ne
    ((hf .full).trans (hf .openAdj).symm)

-- the relative adjectives are spread from below every total adjective to the highest median
theorem relative_slightly_spread :
    (∀ i, (median i).group.standard = .maxEndpoint →
      (median .beautiful).slightly.toRat < (median i).slightly.toRat) ∧
    ∀ i, (median i).slightly.toRat ≤ (median .expensive).slightly.toRat := by
  decide +kernel

/-! ### *Completely* (§2.4) -/

/-- The adjectives with a median of at least 6.5 with *completely* are those whose scale has a
maximum, and *wet*. -/
theorem completely_iff_hasMax (i : Item) :
    13 / 2 ≤ (median i).completely.toRat ↔ (median i).group.boundedness.HasMax ∨ i = .wet := by
  revert i; decide +kernel

end Sassoon2012
