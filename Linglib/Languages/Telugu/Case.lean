module

public import Linglib.Morphology.Morph.Basic
public import Linglib.Syntax.Case.Function

/-!
# Telugu case

Telugu marks four cases on the noun by suffix and the other relations by postposition. The
nominative is the bare stem and the genitive the oblique stem, neither with a suffix; the
accusative suffix is *-ni* and the dative *-ki*, each also heard with *-u* for *-i* except after
an *i*. The oblique stem carries the accusative and dative suffixes and the postpositions alike,
among them *lō* 'in' and *nunci* 'from' (`Telugu.Adpositions`). Krishnamurti and Gwynn count the
case suffixes among the postpositions that only occur bound to the stem (§§9.12–9.14), and Aitha
separates them, the postpositions standing outside the noun's prosodic word. The forms
are those of the paradigms of *illu* 'house' and *samudram* 'ocean' that Aitha reproduces from
Krishnamurti and Gwynn's grammar; the oblique stem is analysed by [aitha-2026]. An object is
accusative, and the noun shows it by the suffix if it is animate; an inanimate noun more often has
the form of the nominative, *illu* for the nominative and the accusative of 'house'.

## Main definitions

* `Telugu.Case`, `Telugu.Case.exponents`: the four cases, and the suffixes of the two that have
  one.
* `Telugu.marking`: the case of each argument role.

## Main results

* `Telugu.isMarker_label_marking`: the cases of the marking are markers of the values they are
  named for.

## References

* [aitha-2026]
* [krishnamurti-gwynn-1985]
* [kolichala-2026]
-/

@[expose] public section

namespace Telugu

/-! ### Cases -/

/-- The four cases. -/
inductive Case where
  /-- The nominative, the bare stem. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The genitive, the oblique stem. -/
  | gen
  /-- The dative. -/
  | dat
  deriving DecidableEq, Fintype, Repr

namespace Case

/-- The comparative value a case is named for. -/
def label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | gen => .gen
  | dat => .dat

/-- The suffix of a case, inside the noun's prosodic word, is *-ni* for the accusative, also
*-nu* except after an *i*, and *-ki* for the dative, also *-ku* except after an *i*. The nominative
and the genitive have none, and an inanimate noun mostly goes without that of the accusative
([krishnamurti-gwynn-1985] §9.7). -/
def exponents : Case → List Morphology.Morph
  | nom | gen => []
  | acc => [.suff "ni", .suff "nu"]
  | dat => [.suff "ki", .suff "ku"]

end Case

/-- The case of each argument role. The subject is nominative ([krishnamurti-gwynn-1985] §26.1), the
direct object accusative (§§9.4, 26.9), and the recipient dative, as in *kamala raamuku pustakam
iccindi* 'Kamala gave a book to Rama' (p. 319), whose *pustakam* 'book' is inanimate and has the
form of the nominative. -/
def marking : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => .acc
  | .R => .dat

/-- The nominative, the accusative and the dative are markers of the values they are named for. -/
theorem isMarker_label_marking (r : ArgumentRole) :
    (marking r).label.IsMarker marking (marking r) := by
  cases r <;> decide

end Telugu
