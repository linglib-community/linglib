module

public import Linglib.Syntax.Case.Function

/-!
# Hungarian case

Hungarian marks case by agglutinative suffix. Kenesei, Vago, and Fenyvesi list eighteen cases:
the nominative, the accusative *-t*, the dative *-nak ~ -nek*, the instrumental *-val ~ -vel*,
the causal *-ért*, the essive *-ul ~ -ül*, the essive-formal *-ként*, the terminative *-ig*, the
translative *-vá ~ -vé*, and the nine local cases, which form a matrix of three regions,
interior, exterior, and near, by three directions, motion toward, rest, and motion away: the
illative *-ba ~ -be*, inessive *-ban ~ -ben*, and elative *-ból ~ -ből*, the sublative *-ra ~
-re*, superessive *-n*, and delative *-ról ~ -ről*, and the allative *-hoz*, adessive *-nál ~
-nél*, and ablative *-tól ~ -től*. Rounds adds the less productive temporal *-kor*, distributive
*-nként*, distributive-temporal *-nta*, and sociative *-stul ~ -stül*. There is no genitive: the
possessor within the noun phrase is nominative or dative, and both grammars gloss *-nak ~ -nek*
as a dative throughout, the reading under which Blake and Caha take Hungarian's missing
genitive as a superficial exception to the case hierarchy.

## Main definitions

* `Hungarian.Case`, `Hungarian.Case.label`: the cases with a comparative label, and that label.
* `Hungarian.Case.functions`: the functions a case marks.
* `Hungarian.marking`: the case of each argument role.

## Main results

* `Hungarian.Case.existsUnique_spatial_mem_functions_iff`: the local cases fill the matrix of three
  regions by three directions.
* `Hungarian.isMarker_label_marking`: the cases of the marking are markers of the values they are
  named for.

## Implementation notes

The essive-formal, the distributive, the distributive-temporal, and the sociative have no
comparative label and are left out; the instrumental *-val ~ -vel* also expresses
accompaniment, and no separate comitative is recorded.

## References

* [kenesei-vago-fenyvesi-1998]
* [rounds-2001]
* [caha-2008]
-/

@[expose] public section

namespace Hungarian

/-- The cases with a comparative label are the three grammatical cases, the nine local cases, the
instrumental, the causal, the essive, the translative, the terminative, and the temporal. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The accusative. -/
  | acc
  /-- The dative. -/
  | dat
  /-- The inessive. -/
  | ine
  /-- The adessive. -/
  | ade
  /-- The superessive. -/
  | sup
  /-- The elative. -/
  | ela
  /-- The ablative. -/
  | abl
  /-- The delative. -/
  | del
  /-- The illative. -/
  | ill
  /-- The allative. -/
  | all
  /-- The sublative. -/
  | sub
  /-- The instrumental. -/
  | inst
  /-- The causal. -/
  | caus
  /-- The essive. -/
  | ess
  /-- The translative. -/
  | transl
  /-- The terminative. -/
  | ter
  /-- The temporal. -/
  | tem
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | acc => .acc
  | dat => .dat
  | ine => .ine
  | ade => .ade
  | sup => .sup
  | ela => .ela
  | abl => .abl
  | del => .del
  | ill => .ill
  | all => .all
  | sub => .sub
  | inst => .inst
  | caus => .caus
  | ess => .ess
  | transl => .transl
  | ter => .ter
  | tem => .tem

/-- The functions a case marks: the dative also marks the possessor, and the allative and the
ablative are the goal and the source of the exterior alone. -/
def Case.functions : Case → Finset _root_.Case.Function
  | dat => {.argument .R, .possessor}
  | all => {.spatial (some .exterior) .goal}
  | abl => {.spatial (some .exterior) .source}
  | c => c.label.functions

theorem Case.label_matches_functions (c : Case) : c.label.Matches c.functions := by
  cases c <;> decide

/-- The nine local cases are the matrix of three regions by three directions. -/
theorem Case.existsUnique_spatial_mem_functions_iff :
    ∀ (l : Locative.Configuration) (d : Locative.Direction),
      (∃! c : Case, .spatial (some l) d ∈ c.functions) ↔ d ≠ .route := by
  unfold ExistsUnique
  decide

/-- The case of each argument role. The subjects of intransitive and of transitive verbs are
nominative ([kenesei-vago-fenyvesi-1998] p. 195), the direct object is accusative and the indirect
object dative (p. 197), as in *Anna Péter-nek adott egy könyv-et* 'Anna gave a book to Peter'
(p. 70). -/
def marking : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => .acc
  | .R => .dat

/-- The nominative, the accusative, and the dative are markers of the values they are named for. -/
theorem isMarker_label_marking (r : ArgumentRole) :
    (marking r).label.IsMarker marking (marking r) := by
  cases r <;> decide

/-- The arguments a case marks, the theme aside, are those of the marking. -/
theorem argument_mem_functions_iff (c : Case) {r : ArgumentRole} (hr : r ≠ .T) :
    .argument r ∈ c.functions ↔ marking r = c := by
  revert hr
  cases c <;> cases r <;> decide

end Hungarian
