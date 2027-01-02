module

public import Linglib.Data.Statistics.Schema

/-!
# Temperley2007: statistics (generated)

Auto-generated from `Linglib/Data/Statistics/Temperley2007.json` by `scripts/gen_statistics.py`.
Do not edit by hand: edit the JSON and re-run the generator.

Temperley's comparison of two theories of constituent order on Hawkins's counts of Turkish verb
phrases with a head-first noun phrase (mNP) and a head-last one (NPm) before the verb.

## References

* [temperley-2007]
-/

@[expose] public section

namespace Temperley2007

open Data.Statistics

/-- The two situations of Table 1, by the lengths in words of the two noun phrases that stand for
them. -/
inductive Lengths where
  /-- mNP = 5, NPm = 2: the head-first noun phrase is the longer -/
  | mNPLonger
  /-- mNP = 2, NPm = 5: the head-last noun phrase is the longer -/
  | nPmLonger
  deriving DecidableEq, Repr, Fintype

/-- The two orders of the noun phrases before the verb. -/
inductive Order where
  /-- mNP NPm: the head-first noun phrase, the head-last one, and the verb -/
  | mNPFirst
  /-- NPm mNP: the head-last noun phrase, the head-first one, and the verb -/
  | nPmFirst
  deriving DecidableEq, Repr, Fintype

/-- A row of Table 1, p. 324: The two orders in each situation: the length of the constituent
recognition domain, the total dependency length, and the number of occurrences, the last from
Hawkins (1994). -/
structure TurkishRow where
  /-- The length in words of the constituent recognition domain. -/
  domain : ℕ
  /-- The total dependency length, as printed. -/
  dependencyLength : ℕ
  /-- The number of occurrences. -/
  occurrences : ℕ
  deriving DecidableEq, Repr

/-- The cells of Table 1, p. 324, by lengths and order; counted in a corpus; checked against the
page images. -/
def turkish : Lengths → Order → TurkishRow
  | .mNPLonger, .mNPFirst => ⟨8, 8, 1⟩
  | .mNPLonger, .nPmFirst => ⟨7, 11, 7⟩
  | .nPmLonger, .mNPFirst => ⟨8, 8, 35⟩
  | .nPmLonger, .nPmFirst => ⟨4, 4, 28⟩

/-- A row of Table 1, p. 324: The occurrences of each order over noun phrases of all lengths. -/
structure TurkishOverallRow where
  /-- The number of occurrences. -/
  occurrences : ℕ
  deriving DecidableEq, Repr

/-- The cells of Table 1, p. 324, by order; counted in a corpus; checked against the page images. -/
def turkishOverall : Order → TurkishOverallRow
  | .mNPFirst => ⟨45⟩
  | .nPmFirst => ⟨42⟩

end Temperley2007
