module

public import Linglib.Syntax.Case.Basic
public import Linglib.Syntax.Alignment.Basic
public import Linglib.Semantics.Aspect.Viewpoint.Defs
public import Linglib.Syntax.Category.Noun.Basic
public import Linglib.Morphology.Realization.Basic
public import Linglib.Languages.HindiUrdu.Adpositions
public import Linglib.Languages.HindiUrdu.Gender

/-!
# Hindi-Urdu case

Hindi-Urdu nominals carry three layers of case-like marking (Masica §8.4, pp. 231–233). The
first is inflection: a noun has a direct, an oblique and a vocative form in each number, and a
declined adjective agrees with it in the direct–oblique contrast (Spencer (1)–(2); Mohanan p. 62).
The second is the simple postpositions of `HindiUrdu.Adpositions`, which follow the oblique form
and have one shape in both numbers (Masica p. 233; Mohanan pp. 60–63). The third is the complex
postpositions, which follow a genitive, as *bacce-ke liye* 'for the child'.

Which of these are the cases is disputed. Masica treats the postpositions as formal cases under
the traditional labels, and finds no accusative among them (pp. 238–239); Mohanan takes them to
mark universal case features, *ko* both the accusative of objects and the dative of goals
(p. 67); Spencer takes the three inflected forms to be the only cases, the postpositions being
words that select the oblique. The inflected forms, on which the three agree, are `HindiUrdu.Case`,
and a nominal with a postposition is realized by its oblique form and the postposition unless it
lists other forms for the two.

The alignment is split by aspect, as Blake describes it: in the perfective the transitive subject
takes *ne* and the object the direct form, while elsewhere the subject is direct and the object
takes *ko* when it is marked at all. The two markings are independent: a primary object bears
*ko* or is uninflected in either aspect, by its animacy and definiteness, so a perfective clause
may have *ne* on its subject and *ko* on its object (Mohanan §4.3).

## Main definitions

* `HindiUrdu.Case`, `HindiUrdu.Case.label`: the direct, oblique and vocative forms, and the
  comparative value each is named for.
* `HindiUrdu.Noun`, `HindiUrdu.nouns`: Spencer's two nouns with a vocative, by the form of each
  case in each number.
* `HindiUrdu.Nominal`: a nominal in one number, by its direct and oblique forms and the forms
  listed for it with a postposition.
* `HindiUrdu.Nominal.marking`: the realization of a nominal with a postposition.
* `HindiUrdu.Nominal.words`: the words of a nominal by comparative case value.
* `HindiUrdu.alignment`: the alignment of case marking by aspect.
* `HindiUrdu.coreMarker`: the postposition on each argument, by aspect and by whether the object
  is one that takes *ko*.

## Main results

* `HindiUrdu.plural_larkaa_injective`: the plural of *laRkaa* 'boy' keeps the three cases apart,
  the vocative *laRko* against the oblique *laRkõ*.
* `HindiUrdu.singular_oblique_eq_vocative`: the singular has one form for the oblique and the
  vocative.
* `HindiUrdu.Nominal.words_acc`: a nominal has one word for the accusative and the dative, since
  *ko* marks both.
* `HindiUrdu.isMarker_ne_iff`, `HindiUrdu.isMarker_ko_iff`: *ne* is an ergative marker, and *ko* a
  dative marker and with marked objects an accusative marker as well.
* `HindiUrdu.argument_mem_functions_iff`: the arguments a postposition marks are those it is found
  on.

## Implementation notes

Hindi and Urdu are literary styles of one colloquial language, with virtually identical grammar
and core vocabulary (Masica §2.3, p. 27). The sources describe the case system from Hindi data,
and the language file records it for both.

The forms are [spencer-2005]'s transcription, `R` a retroflex rhotic, doubled vowels long and a
tilde marking nasalization. His table gives the inanimates *makaan* 'house' and *mez* 'table' no
vocative, and they are left out.

`HindiUrdu.coreMarker` follows the usual statement of the split, by transitivity. Mohanan shows
verbs that depart from it, intransitives such as *nahaa* 'bathe' whose subject takes *ne* and
transitives such as *laa* 'bring' whose subject does not, and ties *ne* to a conscious choice of
the action instead (§4.3.1, pp. 72–78).

## References

* [masica-1991]
* [mohanan-1994]
* [spencer-2005]
* [blake-1994]
-/

@[expose] public section

namespace HindiUrdu

/-! ### The inflected forms -/

/-- The three inflected forms of a noun. -/
inductive Case where
  /-- The direct form, the citation form and the form of an unmarked subject or object. -/
  | direct
  /-- The oblique form, which the postpositions follow. -/
  | oblique
  /-- The vocative. -/
  | vocative
  deriving DecidableEq, Fintype, Repr

namespace Case

/-- The comparative value a case is named for, the nominative for the direct form. -/
def label : Case → _root_.Case
  | direct => .nom
  | oblique => .obl
  | vocative => .voc

/-- `forms direct oblique vocative` assigns each case its form. -/
def forms (direct oblique vocative : String) : Case → String
  | .direct => direct
  | .oblique => oblique
  | .vocative => vocative

end Case

/-- A noun with its gender, by the form of each case in each number. -/
structure Noun extends GenderedNoun Gender.Value where
  form := singular .direct
  /-- The singular form in each case. -/
  singular : Case → String
  /-- The plural form in each case. -/
  plural : Case → String

/-- *laRkaa* 'boy', masculine ([spencer-2005] (1)). -/
def larkaa : Noun where
  gloss := "boy"
  gender := .masculine
  singular := Case.forms "laRkaa" "laRke" "laRke"
  plural := Case.forms "laRke" "laRkõ" "laRko"

/-- *laRkii* 'girl', feminine ([spencer-2005] (1)). -/
def larkii : Noun where
  gloss := "girl"
  gender := .feminine
  singular := Case.forms "laRkii" "laRkii" "laRkii"
  plural := Case.forms "laRkiyãã" "laRkiyõ" "laRkiyo"

/-- The nouns. -/
def nouns : List Noun := [larkaa, larkii]

/-- The plural of *laRkaa* keeps the three cases apart, the vocative plural *-o* against the
oblique plural *-õ* ([masica-1991] p. 239). -/
theorem plural_larkaa_injective : Function.Injective larkaa.plural := by
  decide

/-- The singular has one form for the oblique and the vocative. -/
theorem singular_oblique_eq_vocative : ∀ n ∈ nouns, n.singular .oblique = n.singular .vocative := by
  decide

theorem singular_larkii_eq (c : Case) : larkii.singular c = "laRkii" := by
  cases c <;> rfl

/-! ### Nominals with a postposition -/

/-- A nominal in one number. A postposition follows its oblique form, except where forms are listed
for the two together, which block the rule. -/
structure Nominal where
  /-- The direct form. -/
  direct : String
  /-- The oblique form. -/
  oblique : String
  /-- The forms listed for the nominal with a postposition, none for a noun. -/
  listed : List (Adposition × Finset (List Morphology.Morph)) := []
  deriving DecidableEq

namespace Nominal

/-- The regular form of a nominal with a postposition, the oblique and then the postposition. -/
def phrase (n : Nominal) (p : Adposition) : List Morphology.Morph := .free n.oblique :: p.morphs

/-- A nominal with a postposition is realized by the forms listed for the two, and by the regular
form where none is. -/
def marking : Morphology.Realization Nominal Adposition (List Morphology.Morph) :=
  ⟨fun n p ↦ (n.listed.lookup p).getD {n.phrase p}⟩

/-- The words that realize each comparative case value on their own. The direct and the oblique
form realize the values they are named for, and a word that stands for the nominal together with a
postposition realizes each value whose functions the postposition marks. -/
def words (n : Nominal) (c : _root_.Case) : Finset String :=
  if c = Case.direct.label then {n.direct}
  else if c = Case.oblique.label then {n.oblique}
  else {p ∈ Adpositions.inventory.toFinset |
      c.functions.Nonempty ∧ c.functions ⊆ p.functions}.biUnion fun p ↦
    ((marking.realize n p).filter (·.length = 1)).image Morphology.Morph.surface

/-- A nominal has one word for the accusative and the dative, since *ko* marks both. -/
theorem words_acc (n : Nominal) : n.words .acc = n.words .dat := by
  have h : {p ∈ Adpositions.inventory.toFinset | _root_.Case.acc.functions.Nonempty ∧
        _root_.Case.acc.functions ⊆ p.functions} =
      {p ∈ Adpositions.inventory.toFinset | _root_.Case.dat.functions.Nonempty ∧
        _root_.Case.dat.functions ⊆ p.functions} := by
    decide +kernel
  simp only [words, Case.label, reduceCtorEq, ite_false, h]

end Nominal

/-! ### Alignment -/

/-- The split by aspect as it is usually stated: ergative in the perfective, where the transitive
subject takes *ne*, and accusative otherwise. `classifies_coreMarker` gives the alignment of the
markers in each clause type. -/
def alignment : Aspect.Perfectivity → Alignment.AlignmentType
  | .perfective => .ergative
  | .imperfective => .accusative

/-- The postposition on an argument, by the aspect of the clause and by whether its object is one
that takes *ko*. The transitive subject takes *ne* in the perfective, and a marked object takes
*ko* in either aspect ([mohanan-1994] §4.3). A recipient always takes *ko* (p. 67), as in
*niinaa-ne bacce-ko kitaab dii* 'Nina gave the child a book' (p. 60). The other arguments are in
the direct form. -/
def coreMarker (a : Aspect.Perfectivity) (markedObject : Bool) : ArgumentRole → Option Adposition
  | .A =>
    match a with
    | .perfective => some Adpositions.ne
    | .imperfective => none
  | .P => if markedObject then some Adpositions.ko else none
  | .R => some Adpositions.ko
  | .S | .T => none

/-- The markers are ergative in the perfective and neutral in the imperfective over an unmarked
object, and tripartite in the perfective and accusative in the imperfective over a marked one.
The split of `alignment` is the first and the last of the four. -/
theorem classifies_coreMarker :
    (alignment .perfective).Classifies (coreMarker .perfective false) ∧
      Alignment.AlignmentType.tripartite.Classifies (coreMarker .perfective true) ∧
      Alignment.AlignmentType.neutral.Classifies (coreMarker .imperfective false) ∧
      (alignment .imperfective).Classifies (coreMarker .imperfective true) := by
  decide

/-- In the perfective *ne* is an ergative marker, whether or not the object is marked. -/
theorem isMarker_ne_iff (markedObject : Bool) (c : _root_.Case) :
    c.IsMarker (coreMarker .perfective markedObject) (some Adpositions.ne) ↔ c = .erg := by
  revert markedObject c; decide

/-- *ko* is a dative marker in every clause, and an accusative marker besides where the object takes
it, the two cases [mohanan-1994] has it mark (p. 67). -/
theorem isMarker_ko_iff (a : Aspect.Perfectivity) (markedObject : Bool) (c : _root_.Case) :
    c.IsMarker (coreMarker a markedObject) (some Adpositions.ko) ↔
      c = .dat ∨ c = .acc ∧ markedObject := by
  cases a <;> revert markedObject c <;> decide

/-- The arguments a simple postposition marks are those it is found on in some clause. -/
theorem argument_mem_functions_iff : ∀ p ∈ Adpositions.inventory, ∀ r,
    .argument r ∈ p.functions ↔ ∃ a m, coreMarker a m r = some p := by
  refine fun p hp r ↦ ⟨fun h ↦ ⟨.perfective, ?_⟩, ?_⟩
  · revert p r
    decide
  · rintro ⟨_ | _, h⟩ <;> revert p r <;> decide

end HindiUrdu
