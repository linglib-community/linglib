module

public import Linglib.Morphology.Inflection.Paradigm.Agreement
public import Linglib.Morphology.Morph.Basic

/-!
# French conjugation

This file defines the endings of the French imperfect, future and conditional, and builds the
forms of the three. The endings of a tense are the same for every verb. The future and the
conditional share a stem and the *-r-* after it. The future adds to these the endings of the
present of *avoir* 'have' and the conditional those of the imperfect, so that *il arrivera*
'he will arrive' and *il arriverait* 'he would arrive' differ only in the last ending.

The stem before the *-r-* is the infinitive without its final *-r* or *-re*, as in *aime-r-ait*,
*fini-r-ait* and *mett-r-ait*. Some verbs have another, as *avoir* has *au-* in *aurait*. The stem of
the imperfect is that of the first person plural of the present, as in *nous partons* and
*il partait*, and only *être* has another, *ét-*.

## Main definitions

* `French.Conjugation.imperfectEndings`, `French.Conjugation.futureEndings`,
  `French.Conjugation.conditionalEndings`: the endings of the three tenses.
* `French.Conjugation.futureStem`: the stem of the future and the conditional.
* `French.Conjugation.imperfect`, `French.Conjugation.future`, `French.Conjugation.conditional`:
  the forms.

## Main results

* `French.Conjugation.getLast?_conditionalEndings`: the last ending of the conditional is the
  imperfect's.

## Implementation notes

The verbs with a stem of their own are the thirteen the Office québécois de la langue française
tabulates. Other such verbs are not covered, among them *devoir* and *vouloir* and the verbs formed
from *tenir* and *venir*, and neither are the changes of spelling in the stem of verbs like
*acheter*, *appeler* and *nettoyer*.

## References

* [oqlf-2026]
-/

@[expose] public section

namespace French.Conjugation

open Agreement (Paradigm Features)
open Morphology (Morph)

/-! ### Endings -/

/-- The endings of the imperfect. -/
def imperfectEndings : Paradigm Morph :=
  Features.personNumberCells.zip
    [.suff "ais", .suff "ais", .suff "ait", .suff "ions", .suff "iez", .suff "aient"]

/-- The endings of a tense built on the stem of the future: *-r-* and the ending of `p`. -/
def afterR (p : Paradigm Morph) : Paradigm (List Morph) := p.map fun e ↦ (e.1, [.suff "r", e.2])

/-- The endings of the future, which after the *-r-* are those of the present of *avoir*. -/
def futureEndings : Paradigm (List Morph) :=
  afterR <| Features.personNumberCells.zip
    [.suff "ai", .suff "as", .suff "a", .suff "ons", .suff "ez", .suff "ont"]

/-- The endings of the conditional, which after the *-r-* are those of the imperfect. -/
def conditionalEndings : Paradigm (List Morph) := afterR imperfectEndings

/-- In every person and number the last ending of the conditional is the imperfect's. -/
theorem getLast?_conditionalEndings :
    ∀ c ∈ Features.personNumberCells,
      (conditionalEndings.realize c).bind List.getLast? = imperfectEndings.realize c := by
  decide

/-! ### Forms -/

/-- The stems of the future that do not come from the infinitive. -/
def irregularFutureStems : List (String × String) :=
  [("acquérir", "acquer"), ("aller", "i"), ("avoir", "au"), ("courir", "cour"),
    ("cueillir", "cueille"), ("être", "se"), ("faire", "fe"), ("mourir", "mour"),
    ("pouvoir", "pour"), ("savoir", "sau"), ("tenir", "tiend"), ("venir", "viend"),
    ("voir", "ver")]

/-- The stem of the future and the conditional of the verb with the infinitive `inf`, without the
*-r-*: the listed one, or the infinitive without its final *-r* or *-re*. -/
def futureStem (inf : String) : String :=
  (irregularFutureStems.lookup inf).getD <|
    match inf.toList.reverse with
    | 'e' :: 'r' :: w | 'r' :: w => String.ofList w.reverse
    | _ => inf

/-- The imperfect of the verb with the stem `stem` in the cell `c`. -/
def imperfect (stem : String) (c : Features) : Option String :=
  (imperfectEndings.realize c).map (stem ++ ·.form)

/-- The future of the verb with the infinitive `inf` in the cell `c`. -/
def future (inf : String) (c : Features) : Option String :=
  (futureEndings.realize c).map (·.foldl (· ++ ·.form) (futureStem inf))

/-- The conditional of the verb with the infinitive `inf` in the cell `c`. -/
def conditional (inf : String) (c : Features) : Option String :=
  (conditionalEndings.realize c).map (·.foldl (· ++ ·.form) (futureStem inf))

/-! ### Examples -/

/-- The regular verbs in *-er* and *-ir* keep the vowel of the infinitive and the verbs in *-re*
have none. -/
example :
    conditional "aimer" (.personNumber .first .plural) = some "aimerions" ∧
      conditional "téléphoner" (.personNumber .third .singular) = some "téléphonerait" ∧
      conditional "finir" (.personNumber .third .plural) = some "finiraient" ∧
      conditional "mettre" (.personNumber .second .singular) = some "mettrais" ∧
      conditional "rire" (.personNumber .second .plural) = some "ririez" ∧
      future "finir" (.personNumber .second .plural) = some "finirez" := by
  decide

/-- The first person singular of the verbs with a stem of their own. -/
example :
    irregularFutureStems.map (fun p ↦ conditional p.1 (.personNumber .first .singular)) =
      ["acquerrais", "irais", "aurais", "courrais", "cueillerais", "serais", "ferais", "mourrais",
        "pourrais", "saurais", "tiendrais", "viendrais", "verrais"].map some := by
  decide

end French.Conjugation
