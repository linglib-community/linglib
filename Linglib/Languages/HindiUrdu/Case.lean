module

public import Linglib.Syntax.Feature.Case.Basic
public import Linglib.Syntax.Alignment.Basic
public import Linglib.Semantics.Aspect.Viewpoint.Defs
public import Linglib.Languages.HindiUrdu.Adpositions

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
words that select the oblique. This file records the inflected forms, on which the three agree,
as `HindiUrdu.Case`.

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
* `HindiUrdu.Nominal.marked`: the forms of a nominal with a postposition.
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

/-- A noun by the form of each case in each number. -/
structure Noun where
  /-- The gloss. -/
  gloss : String
  /-- The singular form in each case. -/
  singular : Case → String
  /-- The plural form in each case. -/
  plural : Case → String

/-- *laRkaa* 'boy', masculine ([spencer-2005] (1)). -/
def larkaa : Noun where
  gloss := "boy"
  singular := Case.forms "laRkaa" "laRke" "laRke"
  plural := Case.forms "laRke" "laRkõ" "laRko"

/-- *laRkii* 'girl', feminine ([spencer-2005] (1)). -/
def larkii : Noun where
  gloss := "girl"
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
for the two together, which block the rule. A noun lists none, and `HindiUrdu.Pronouns` has the
nominals that list some. -/
structure Nominal where
  /-- The direct form. -/
  direct : String
  /-- The oblique form. -/
  oblique : String
  /-- The forms listed for the nominal with a postposition. -/
  listed : List (Adposition × Finset (List Morphology.Morph)) := []

namespace Nominal

/-- The nominal of a noun in one number, which lists no forms. -/
def ofForms (forms : Case → String) : Nominal :=
  { direct := forms .direct, oblique := forms .oblique }

variable (n : Nominal) (p : Adposition)

/-- The regular form of a nominal with a postposition, the oblique and then the postposition. -/
def phrase : List Morphology.Morph := .free n.oblique :: p.morphs

/-- The forms of a nominal with a postposition: those listed for the two, and the regular form
where none is. -/
def marked : Finset (List Morphology.Morph) := (n.listed.lookup p).getD {n.phrase p}

/-- A noun is regular with every postposition. -/
theorem marked_ofForms (forms : Case → String) :
    (ofForms forms).marked p = {(ofForms forms).phrase p} :=
  rfl

/-- The words that realize each comparative case value on their own: the direct form the
nominative, the oblique form the oblique, and a word that stands for the nominal together with a
postposition the values the postposition covers. -/
def words : _root_.Case → Finset String
  | .nom => {n.direct}
  | .obl => {n.oblique}
  | c => (Adpositions.inventory.filter (c ∈ ·.cases)).toFinset.biUnion fun p ↦
      ((n.marked p).filter (·.length = 1)).image Morphology.Morph.surface

/-- A nominal has one word for the accusative and the dative, since *ko* marks both. -/
theorem words_acc : n.words .acc = n.words .dat := by
  have h : Adpositions.inventory.filter (.acc ∈ ·.cases) =
      Adpositions.inventory.filter (.dat ∈ ·.cases) := by decide +kernel
  simp only [words, h]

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

/-- The arguments a simple postposition marks are those it is found on in some clause. -/
theorem argument_mem_functions_iff : ∀ p ∈ Adpositions.inventory, ∀ r,
    .argument r ∈ p.functions ↔ ∃ a m, coreMarker a m r = some p := by
  refine fun p hp r ↦ ⟨fun h ↦ ⟨.perfective, ?_⟩, ?_⟩
  · revert p r
    decide
  · rintro ⟨_ | _, h⟩ <;> revert p r <;> decide

end HindiUrdu
