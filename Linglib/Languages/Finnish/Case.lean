module

public import Linglib.Syntax.Case.Function

/-!
# Finnish case

Karlsson's table of cases lists fifteen, with their endings in the singular: the nominative,
which has none, the genitive -n, the accusative -t, which only the personal pronouns and *kuka*
'who' take, as in *häne-t* 'him, her', the partitive -A, the six local cases, and the essive
-nA, the translative -ksi, the comitative -ine, the abessive -ttA and the instructive -n. The
local cases are structured along two dimensions, location, inside or outside, and direction,
static, away from or towards. The internal cases are the inessive -ssA 'in', the elative -stA
'out of' and the illative -Vn 'into', and the external cases the adessive -llA 'on', the ablative
-ltA 'off' and the allative -lle 'onto'.

Finnish has no surface series, which Hungarian has (`Hungarian.Case`), and no dative, and the
external cases do the work of both: the adessive, ablative and allative also mean on, off and
towards a surface, and the allative marks the recipient, as in *minu-lle* 'to me'. The adessive
also expresses the instrument. The instructive, a case of manner, means, instrument, location or
time found mostly in fixed plural expressions, is labelled the instrumental; its singular ending
is the genitive's, as in *jala-n* 'on foot' beside *auto-n* 'of a car'.

The nominative, the genitive and the partitive each mark both subjects and objects, and the
accusative objects alone. The subject of a transitive verb is nominative, or genitive with verbs of
necessity; that of an intransitive verb can also be partitive. Which case an object takes depends on
polarity, on result and quantity, and on the kind of nominal (`Studies/Karlsson2017.lean`). An
object in a case other than the nominative is set off from the subject, whichever case it is.

## Main definitions

* `Finnish.Case`: the fifteen cases, in the order of Karlsson's table.
* `Finnish.Case.label`, `Finnish.Case.functions`: the comparative value each case is named for,
  and the functions it marks.
* `Finnish.marking`: the case of each argument role, by the case of the object.

## Main results

* `Finnish.Case.label_matches_functions`: each case marks the functions its comparative value is
  named for.
* `Finnish.Case.dat_matches_functions_iff`: the allative is the comparative dative of Finnish.
* `Finnish.Case.existsUnique_spatial_mem_functions_iff`: one case marks each of location, source
  and goal in each configuration.
* `Finnish.isMarker_object_iff`: the genitive, the partitive and the accusative are each an
  accusative marker where they mark the object, and a nominative object has no marker of its own.

## Implementation notes

`functions` leaves out time, which Karlsson gives most of the cases, and the owner the adessive
marks, as in *minu-lla on* 'I have', which has no comparative value. The endings, spelled in
segments, are in `Finnish.Declension`.

## References

* [haspelmath-2010]
* [karlsson-2017]
-/

@[expose] public section

namespace Finnish

/-- The fifteen cases, in the order of Karlsson's table. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The genitive. -/
  | gen
  /-- The accusative. -/
  | acc
  /-- The partitive. -/
  | part
  /-- The inessive. -/
  | ine
  /-- The elative. -/
  | ela
  /-- The illative. -/
  | ill
  /-- The adessive. -/
  | ade
  /-- The ablative. -/
  | abl
  /-- The allative. -/
  | all
  /-- The essive. -/
  | ess
  /-- The translative. -/
  | transl
  /-- The comitative. -/
  | com
  /-- The abessive. -/
  | abess
  /-- The instructive, of manner and means. -/
  | instr
  deriving DecidableEq, Fintype, Repr

namespace Case

/-- The comparative value a case is named for, the instrumental for the instructive. -/
def label : Case → _root_.Case
  | nom => .nom
  | gen => .gen
  | acc => .acc
  | part => .part
  | ine => .ine
  | ela => .ela
  | ill => .ill
  | ade => .ade
  | abl => .abl
  | all => .all
  | ess => .ess
  | transl => .transl
  | com => .com
  | abess => .abess
  | instr => .inst

/-- The functions a case marks. The nominative, the genitive and the partitive mark subjects and
objects ([karlsson-2017] p. 120), the genitive the subject of verbs of necessity (pp. 209–210) and
the partitive a subject of indefinite quantity, as in *Tori-lle tul-i kansa-a* 'People came to the
market place' (p. 189). The external cases also express the surface relations (pp. 243, 247, 250),
the adessive the instrument (p. 243), the allative the recipient (p. 250) and the instructive
location (p. 264). -/
def functions : Case → Finset _root_.Case.Function
  | nom => {.argument .S, .argument .A, .argument .P}
  | gen => {.possessor, .argument .S, .argument .A, .argument .P}
  | part => {.partitive, .argument .S, .argument .P}
  | ade => {.spatial (some .exterior) .place, .spatial (some .surface) .place, .instrumental}
  | abl => {.spatial (some .exterior) .source, .spatial (some .surface) .source}
  | all => {.spatial (some .exterior) .goal, .spatial (some .surface) .goal, .argument .R}
  | instr => {.instrumental, .spatial none .place}
  | c => c.label.functions

theorem label_matches_functions (c : Case) : c.label.Matches c.functions := by
  cases c <;> decide

/-- Finnish has no case named for the recipient, and the allative is the one that matches the
comparative dative ([haspelmath-2010] p. 666). -/
theorem dat_matches_functions_iff (c : Case) :
    _root_.Case.dat.Matches c.functions ↔ c = .all := by
  cases c <;> decide

/-- The local cases are the internal and the external cases, each static, away from or towards
([karlsson-2017] p. 228), and the external cases also express the surface relations, so that one
case marks each of location, source and goal in each configuration, and none marks a route. -/
theorem existsUnique_spatial_mem_functions_iff :
    ∀ (l : Locative.Configuration) (d : Locative.Direction),
      (∃! c : Case, .spatial (some l) d ∈ c.functions) ↔ d ≠ .route := by
  unfold ExistsUnique
  decide

end Case

/-- The case of each argument role in a clause whose object is in the case `object`. The subject is
nominative ([karlsson-2017] pp. 141, 178), the theme has the case of an object, and the recipient is
allative, as in *Anna-n lahja-n poika=ystävä-lle-ni* 'I give a present to my boyfriend'
(p. 251). -/
def marking (object : Case) : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => object
  | .R => .all

/-- Whichever case marks the object is an accusative marker, unless it is the nominative, which
marks the subject as well and is then a marker of no comparative value. -/
theorem isMarker_object_iff {o : Case} (ho : .argument .P ∈ o.functions) (c : _root_.Case) :
    c.IsMarker (marking o) o ↔ c = .acc ∧ o ≠ .nom := by
  revert ho c
  cases o <;> decide

/-- The allative is a dative marker, whichever case marks the object. -/
theorem isMarker_all_iff {o : Case} (ho : .argument .P ∈ o.functions) (c : _root_.Case) :
    c.IsMarker (marking o) .all ↔ c = .dat := by
  revert ho c
  cases o <;> decide

end Finnish
