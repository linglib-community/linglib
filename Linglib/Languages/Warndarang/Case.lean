module

public import Linglib.Morphology.Morph.Basic
public import Linglib.Syntax.Case.Function

/-!
# Warndarang case

Warndarang, a language of northern Australia, has six cases. Heath lists the suffixes that make
up the case system: a zero nominative, the ablative *-wala*, the instrumental *-miri*, the
allative *-ñiyi*, the purposive *-ni*, and the locative *-yaŋa*. The nominative marks the subjects
of intransitive and transitive clauses, direct objects and indirect objects. There is no genitive
case: the possessor is a nominative noun phrase followed by a pronominal possessive
postposition. Transitive verb complexes distinguish subject from object, and auxiliary verbs and
a benefactive prefix on the verb specify the role of the object further. Since the nominative marks
every argument alike, it is a marker of no comparative value, the nominative among them.

Blake cites the inventory as one whose gaps on his inflectional case hierarchy, the genitive, the
dative, and a second core case, are covered by bound pronouns.

## Main definitions

* `Warndarang.Case`, `Warndarang.Case.label`: the six cases, and the comparative value each is
  named for.
* `Warndarang.Case.exponents`: the suffixes of each case.
* `Warndarang.marking`: the case of each argument role.

## Main results

* `Warndarang.not_isMarker_nom`: the nominative is a marker of no comparative value.

## References

* [heath-1980]
* [blake-1994]
* [blake-2001]
-/

@[expose] public section

namespace Warndarang

/-- The six cases. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The locative. -/
  | loc
  /-- The ablative. -/
  | abl
  /-- The instrumental. -/
  | inst
  /-- The allative. -/
  | all
  /-- The purposive. -/
  | purp
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | loc => .loc
  | abl => .abl
  | inst => .inst
  | all => .all
  | purp => .purp

/-- The suffixes of a case, none for the nominative ([heath-1980]). -/
def Case.exponents : Case → List Morphology.Morph
  | nom => []
  | loc => [.suff "yaŋa"]
  | abl => [.suff "wala"]
  | inst => [.suff "miri"]
  | all => [.suff "ñiyi"]
  | purp => [.suff "ni"]

/-- The suffixes separate the six cases. -/
theorem Case.exponents_injective : Function.Injective Case.exponents := by decide

/-- The case of each argument role: the nominative is used for the subjects of intransitive and
transitive clauses, for direct and indirect objects, and for the other functions the suffixed cases
do not cover ([heath-1980] §3.7). -/
def marking : ArgumentRole → Case := fun _ ↦ .nom

/-- The nominative, which marks every argument, is a marker of no comparative value. -/
theorem not_isMarker_nom (c : _root_.Case) : ¬ c.IsMarker marking .nom := by
  revert c
  decide

end Warndarang
