module

public import Linglib.Data.Statistics.Schema

/-!
# Sassoon2012: statistics (generated)

Auto-generated from `Linglib/Data/Statistics/Sassoon2012.json` by `scripts/gen_statistics.py`.
Do not edit by hand: edit the JSON and re-run the generator.

An acceptability survey of 30 English gradable adjectives, 14 relative and 16 absolute, with 25
native speakers. Each adjective occurs in six contexts, with the modifiers *slightly*, *completely*,
*extremely*, and *rarely* and in small clauses under *saw* and *consider*. Participants rated
passages from 1 (makes no sense) to 7 (makes complete sense), in two lists of 60 target items and 40
fillers. The groups of adjectives were fixed before the survey, by intuitions on the endpoints of
the scale and by inference tests for the standard. The last column of Table 2, headed max(comp,
slight), and the Mann-Whitney tests and correlations in the text are not recorded.

## References

* [sassoon-2012]
-/

@[expose] public section

namespace Sassoon2012

open Data.Statistics

/-- The groups of adjectives by type of scale and of standard. -/
inductive Group where
  /-- Upper Closed Total: a maximum on the scale, taken as the standard -/
  | upperClosedTotal
  /-- Doubly Closed Total: both endpoints, with the maximum as the standard -/
  | doublyClosedTotal
  /-- Doubly Closed Partial: both endpoints, with the minimum as the standard -/
  | doublyClosedPartial
  /-- Lower Closed Partial: a minimum on the scale, taken as the standard -/
  | lowerClosedPartial
  /-- Relative: a standard the context supplies -/
  | relative
  deriving DecidableEq, Repr, Fintype

/-- The adjectives of the survey. -/
inductive Item where
  /-- healthy: *the N is healthy* -/
  | healthy
  /-- dry: *the N is dry* -/
  | dry
  /-- clean: *the N is clean* -/
  | clean
  /-- calm: *the N is calm* -/
  | calm
  /-- empty: *the N is empty* -/
  | empty
  /-- full: *the N is full* -/
  | full
  /-- closed: *the N is closed* -/
  | closed
  /-- opaque: *the N is opaque* -/
  | opaque
  /-- open: *the N is open* -/
  | openAdj
  /-- transparent: *the N is transparent* -/
  | transparent
  /-- sick: *the N is sick* -/
  | sick
  /-- wet: *the N is wet* -/
  | wet
  /-- dirty: *the N is dirty* -/
  | dirty
  /-- nervous: *the N is nervous* -/
  | nervous
  /-- late: *the N is late* -/
  | late
  /-- early: *the N is early* -/
  | early
  /-- long: *the N is long* -/
  | long
  /-- short: *the N is short* -/
  | short
  /-- small: *the N is small* -/
  | small
  /-- narrow: *the N is narrow* -/
  | narrow
  /-- shallow: *the N is shallow* -/
  | shallow
  /-- ugly: *the N is ugly* -/
  | ugly
  /-- inexpensive: *the N is inexpensive* -/
  | inexpensive
  /-- young: *the N is young* -/
  | young
  /-- tall: *the N is tall* -/
  | tall
  /-- wide: *the N is wide* -/
  | wide
  /-- deep: *the N is deep* -/
  | deep
  /-- beautiful: *the N is beautiful* -/
  | beautiful
  /-- expensive: *the N is expensive* -/
  | expensive
  /-- old: *the N is old* -/
  | old
  deriving DecidableEq, Repr, Fintype

/-- A row of Table 2, p. 174: the median acceptability rating of an adjective in each context. -/
structure Median where
  /-- The group of the adjective. -/
  group : Group
  /-- The median with *slightly*, as *the floor is slightly dirty*. -/
  slightly : Decimal
  /-- The median with *completely*. -/
  completely : Decimal
  /-- The median with *extremely*, a filler. -/
  extremely : Decimal
  /-- The median with *rarely*, as *the floor is rarely dirty*. -/
  rarely : Decimal
  /-- The median in a small clause under *saw*, as *we also saw the floor dirty*. -/
  saw : Decimal
  /-- The median in a small clause under *consider*, a filler. -/
  considers : Decimal
  deriving DecidableEq, Repr

/-- The cells of Table 2, p. 174, by item; from an experiment; checked against the page images. -/
def median : Item → Median
  | .healthy => ⟨.upperClosedTotal, ⟨3, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩⟩
  | .dry => ⟨.upperClosedTotal, ⟨35, 1⟩, ⟨7, 0⟩, ⟨6, 0⟩, ⟨7, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩⟩
  | .clean => ⟨.upperClosedTotal, ⟨2, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩, ⟨65, 1⟩⟩
  | .calm => ⟨.upperClosedTotal, ⟨3, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨3, 0⟩, ⟨65, 1⟩⟩
  | .empty => ⟨.doublyClosedTotal, ⟨2, 0⟩, ⟨7, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩⟩
  | .full => ⟨.doublyClosedTotal, ⟨5, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩⟩
  | .closed => ⟨.doublyClosedTotal, ⟨45, 1⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨3, 0⟩⟩
  | .opaque => ⟨.doublyClosedTotal, ⟨5, 0⟩, ⟨65, 1⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩⟩
  | .openAdj => ⟨.doublyClosedPartial, ⟨7, 0⟩, ⟨7, 0⟩, ⟨35, 1⟩, ⟨7, 0⟩, ⟨65, 1⟩, ⟨4, 0⟩⟩
  | .transparent => ⟨.doublyClosedPartial, ⟨6, 0⟩, ⟨7, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩⟩
  | .sick => ⟨.lowerClosedPartial, ⟨7, 0⟩, ⟨2, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩⟩
  | .wet => ⟨.lowerClosedPartial, ⟨7, 0⟩, ⟨65, 1⟩, ⟨65, 1⟩, ⟨7, 0⟩, ⟨55, 1⟩, ⟨6, 0⟩⟩
  | .dirty => ⟨.lowerClosedPartial, ⟨7, 0⟩, ⟨55, 1⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨4, 0⟩, ⟨7, 0⟩⟩
  | .nervous => ⟨.lowerClosedPartial, ⟨7, 0⟩, ⟨4, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩⟩
  | .late => ⟨.lowerClosedPartial, ⟨7, 0⟩, ⟨25, 1⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩⟩
  | .early => ⟨.lowerClosedPartial, ⟨7, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩⟩
  | .long => ⟨.relative, ⟨4, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨7, 0⟩⟩
  | .short => ⟨.relative, ⟨6, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨15, 1⟩, ⟨1, 0⟩, ⟨7, 0⟩⟩
  | .small => ⟨.relative, ⟨7, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩⟩
  | .narrow => ⟨.relative, ⟨5, 0⟩, ⟨4, 0⟩, ⟨7, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩⟩
  | .shallow => ⟨.relative, ⟨5, 0⟩, ⟨45, 1⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩⟩
  | .ugly => ⟨.relative, ⟨2, 0⟩, ⟨3, 0⟩, ⟨65, 1⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩⟩
  | .inexpensive => ⟨.relative, ⟨2, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩⟩
  | .young => ⟨.relative, ⟨5, 0⟩, ⟨2, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩⟩
  | .tall => ⟨.relative, ⟨6, 0⟩, ⟨15, 1⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩⟩
  | .wide => ⟨.relative, ⟨4, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨65, 1⟩⟩
  | .deep => ⟨.relative, ⟨35, 1⟩, ⟨3, 0⟩, ⟨7, 0⟩, ⟨3, 0⟩, ⟨15, 1⟩, ⟨6, 0⟩⟩
  | .beautiful => ⟨.relative, ⟨15, 1⟩, ⟨3, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩⟩
  | .expensive => ⟨.relative, ⟨7, 0⟩, ⟨2, 0⟩, ⟨7, 0⟩, ⟨45, 1⟩, ⟨1, 0⟩, ⟨7, 0⟩⟩
  | .old => ⟨.relative, ⟨5, 0⟩, ⟨2, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩⟩

end Sassoon2012
