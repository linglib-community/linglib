module

public import Linglib.Syntax.Case.Function

/-!
# Latvian case

Latvian has seven cases, the nominative, genitive, dative, accusative, instrumental, locative and
vocative, encoded by endings ([kalnaca-lokmane-2021] §2.1.4, p. 104). The instrumental has
become homonymous with the accusative in the singular and with the dative in the plural, and
only the preposition *ar* 'with' tells them apart (p. 118). It is the standard example of a case
value with no form of its own, kept so that a preposition governs one case whatever the number
([corbett-2015] §3.6).

The subject is nominative and the object accusative, except in the debitive, the mood of necessity
formed with *jā-*, whose subject is dative and whose object is nominative, as in *Man ir jādara
darbs* 'I must do my job'. So the nominative is an accusative marker there and the dative a
nominative one, and since the recipient stays dative, the dative marks both the giver and the
recipient.

## Main definitions

* `Latvian.Case`, `Latvian.Case.label`: the seven cases, and the comparative value each is named
  for.
* `Latvian.marking`, `Latvian.debitiveMarking`: the case of each argument role in the indicative and
  in the debitive.

## Main results

* `Latvian.isMarker_label_marking`: the cases of the indicative are markers of the values they are
  named for.
* `Latvian.isMarker_debitiveMarking_nom_iff`, `Latvian.isMarker_debitiveMarking_dat_iff`: in the
  debitive the nominative is an accusative marker, and the dative a nominative and a dative marker.

## References

* [kalnaca-lokmane-2021]
* [corbett-2015]
-/

@[expose] public section

namespace Latvian

/-- The seven cases. -/
inductive Case where
  /-- The nominative. -/
  | nom
  /-- The genitive. -/
  | gen
  /-- The dative. -/
  | dat
  /-- The accusative. -/
  | acc
  /-- The instrumental, the case the preposition *ar* 'with' governs. -/
  | inst
  /-- The locative. -/
  | loc
  /-- The vocative. -/
  | voc
  deriving DecidableEq, Fintype, Repr

/-- The comparative value a case is named for. -/
def Case.label : Case → _root_.Case
  | nom => .nom
  | gen => .gen
  | dat => .dat
  | acc => .acc
  | inst => .inst
  | loc => .loc
  | voc => .voc

/-- The case of each argument role in the indicative. The subject is nominative
([kalnaca-lokmane-2021] pp. 105, 420), the direct object accusative and the indirect object dative
(p. 454), as in *dot grāmatu mātei* 'to give mother a book' (p. 113). -/
def marking : ArgumentRole → Case
  | .S | .A => .nom
  | .P | .T => .acc
  | .R => .dat

/-- The nominative, the accusative and the dative are markers of the values they are named for. -/
theorem isMarker_label_marking (r : ArgumentRole) :
    (marking r).label.IsMarker marking (marking r) := by
  cases r <;> decide

/-- The case of each argument role in the debitive. The subject is dative and the object nominative
([kalnaca-lokmane-2021] p. 247), and the recipient is dative beside the dative subject, as in *Kas
man jums jāiedod?* 'What do I have to give you?' (p. 386). First and second person objects and the
reflexive pronoun, which stay accusative (p. 247), are left out. -/
def debitiveMarking : ArgumentRole → Case
  | .S | .A | .R => .dat
  | .P | .T => .nom

/-- In the debitive the nominative is an accusative marker. -/
theorem isMarker_debitiveMarking_nom_iff (c : _root_.Case) :
    c.IsMarker debitiveMarking .nom ↔ c = .acc := by
  revert c
  decide

/-- In the debitive the dative is a nominative marker, and still a dative marker. -/
theorem isMarker_debitiveMarking_dat_iff (c : _root_.Case) :
    c.IsMarker debitiveMarking .dat ↔ c = .nom ∨ c = .dat := by
  revert c
  decide

end Latvian
