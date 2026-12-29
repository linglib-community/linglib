module

public import Linglib.Syntax.Category.Adposition.Basic

/-!
# Hindi-Urdu postpositions

The simple postpositions of Hindi-Urdu, *ne*, *ko*, *se*, *kaa*, *mẽ*, *par*, and *tak*, as
`Adposition` entries. They follow the oblique form of the noun and have one shape in both numbers
(Masica p. 233), and they are clitics rather than affixes: a pause may separate them from the
noun, and one may scope over coordinated nouns, *madraas aur haiderabaad-se* 'from Madras and
Hyderabad' (Mohanan pp. 61–62; Masica p. 234). Each is an enclitic.

Mohanan pairs each marker but *tak* with a case, taken to have a core use that languages extend
(pp. 65–67): *ne* the ergative, *ko* the accusative and the dative, *se* the instrumental, *kaa*
the genitive, *mẽ* and *par* two locatives. An entry marks the functions its case is named for,
`Case.functions`, and the extensions its docstring lists.

## Main definitions

* `HindiUrdu.Adpositions.inventory`: the simple postpositions.

## Main results

* `HindiUrdu.Adpositions.nodup_functions`: no two simple postpositions mark the same functions.

## Implementation notes

* The sources agree that these are clitics and disagree on whether they realize case: Mohanan
  takes them to mark case features, Masica treats them as formal cases, and Spencer as
  postpositions that select the oblique, the only cases being the inflected forms of
  `HindiUrdu.Case`.
* The two locatives differ in the configuration Mohanan gives each, containment for *mẽ* and
  contact for *par* (pp. 171, 180), recorded as the inessive and as the superessive with the
  adessive, *par* being both 'on' and 'at' (p. 67).
* Mohanan ties the dative to goals and not to experiencers, since the experiencers of other verbs
  are nominative or ergative (pp. 145–146). The entry of *ko* records that it marks experiencers,
  not that every experiencer takes it.
* *Kaa* is recorded in its masculine singular direct form; `HindiUrdu.Agreement.genitive` has the
  others.
* Left out are the uses no function names, *se* on the causee and on the start of a stretch of
  time, and *ko* on a destination, which only some dialects mark (Mohanan pp. 67, 170, 174).

## References

* [kachru-2006]
* [masica-1991]
* [mohanan-1994]
* [spencer-2005]
-/

@[expose] public section

namespace HindiUrdu.Adpositions

/-- *ne* marks the agent of a perfective verb, the ergative ([mohanan-1994] p. 67). -/
def ne : Adposition := .enclitic "ne" Case.erg.functions

/-- *ko* marks the object, the accusative, and the goal, the dative ([mohanan-1994] p. 67): the
recipient, and the experiencer a state comes to, as in 'Tushar became happy' (pp. 144–146). -/
def ko : Adposition :=
  .enclitic "ko" (Case.acc.functions ∪ Case.dat.functions ∪ {.experiencer})

/-- *se* marks the instrument, the source, and the demoted agent of a passive ([mohanan-1994]
p. 67), the cause, 'because of the cold' (p. 174), the companion ([masica-1991] p. 238,
[kachru-2006] pp. 103–104) and the standard of a comparison ([kachru-2006] p. 66). -/
def se : Adposition :=
  .enclitic "se" (Case.inst.functions ∪ Case.com.functions ∪
    {.spatial none .source, .cause, .passiveAgent, .comparative})

/-- *kaa* marks the possessor, the genitive ([mohanan-1994] p. 67). -/
def kaa : Adposition := .enclitic "kaa" Case.gen.functions

/-- *mẽ* 'in, within' ([mohanan-1994] p. 67). -/
def me : Adposition := .enclitic "mẽ" Case.ine.functions

/-- *par* 'on, at' ([mohanan-1994] p. 67). -/
def par : Adposition := .enclitic "par" (Case.sup.functions ∪ Case.ade.functions)

/-- *tak* 'until, up to', as in *kal-tak* 'until yesterday' ([mohanan-1994] p. 61, [masica-1991]
p. 235). -/
def tak : Adposition := .enclitic "tak" Case.ter.functions

/-- The simple postpositions. -/
def inventory : List Adposition := [ne, ko, se, kaa, me, par, tak]

/-- No two simple postpositions mark the same functions. -/
theorem nodup_functions : (inventory.map Adposition.functions).Nodup := by
  decide

end HindiUrdu.Adpositions
