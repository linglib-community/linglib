module

public import Linglib.Data.Examples.AdamsonZompi2025
public import Linglib.Data.Languages
public import Linglib.Languages.German.Pronouns
public import Linglib.Languages.Romance.Italian.Pronouns
public import Linglib.Languages.Romance.Spanish.Pronouns
public import Linglib.Morphology.Word.Agree
public import Linglib.Morphology.Word.Leipzig
public import Linglib.Syntax.Feature.Person.Participants
public import Studies.BejarRezac2003

/-!
# Adamson and Zompì 2025: polite pronouns and the Person Case Constraint

Italian polite *Lei*, Spanish *usted* and German *Sie* address the hearer and agree as third
persons. Each has two bundles of features: the cell of the paradigm it is used for, which is a
second person, and the bundle it agrees as, which Adamson and Zompì call its interpretable and its
uninterpretable features. A configuration sensitive to person may consult either one, and a polite
pronoun shows which.

The finite verb, the reflexive, the order of clitics and the past participle consult the bundle the
pronoun agrees as, and so does the German copular sentence in which one individual takes on the
role of another. The Person Case Constraint, its counterpart in causatives, the resolved person of
a coordination and the predicative adjective consult the cell. Two sentences of the same form,
*glie la hanno affidata* with *la* 'her' or 'you', agree alike and differ in acceptability, so no
condition on the bundles the two clitics agree as describes the constraint. Conversely *tu* and
*Lei* fill the same cell and take different verbs.

The derivation of the constraint by Béjar and Rezac, in which the theme's first or second person
feature goes unlicensed, therefore gives the judgments when it is run on the cells and not when it
is run on the bundles the pronouns agree as.

## Main definitions

* `AdamsonZompi2025.Strong`, `AdamsonZompi2025.Weak`: the two grammars of the constraint.
* `AdamsonZompi2025.predict`: the judgment predicted for an example when its configuration
  consults a given bundle of each pronoun.
* `AdamsonZompi2025.bundle`: the bundle each configuration consults.

## Implementation notes

* The entries of the language files are the tonic or nominative forms, and a clitic is read as
  the series it belongs to. A nominal that is not a pronoun is third person, with the number and
  gender of its gloss; this covers the imposters *Vostro Onore* and *il signor Duca*, which the
  paper finds to behave as third persons in these configurations.
* Speakers divide on two participant clitics in one cluster, which the Weak grammar admits and the
  Strong one excludes. The prediction is accordingly a band of judgments: divided where the two
  grammars differ.
* In the copular sentences the verb agrees with the subject and must also realize the person and
  the plural of the predicate, as on the account of Coon and Keine that the paper discusses. The
  past tense forms that are syncretic between two persons are not modelled.
* A configuration in which one object is stressed or the dative stands in a prepositional phrase
  has no cluster, and the constraint does not apply to it.

## TODO

The examples with a clitic that refers to an attitude holder fall under a restriction on points of
view that the paper takes from Pancheva and Zubizarreta, and it is not formalized.

## References

* [adamson-zompi-2025]
* [bejar-rezac-2003]
* [coon-keine-2021]
* [pancheva-zubizarreta-2018]
-/

@[expose] public section

namespace AdamsonZompi2025

open Agreement Examples BejarRezac2003
open BejarRezac2003.Nominal (HasFirstOrSecond dat caseless)

/-! ### The pronouns and the examples -/

/-- The entry of a pronoun in the file of its language. -/
def Examples.Lexeme.entry : Lexeme → PersonalPronoun
  | .io => Italian.Pronouns.io
  | .tu => Italian.Pronouns.tu
  | .lui => Italian.Pronouns.lui
  | .lei => Italian.Pronouns.lei
  | .leiPolite => Italian.Pronouns.lei_formal
  | .tiRefl => { toPronoun := Italian.Pronouns.ti_refl.toPronoun }
  | .si => { toPronoun := Italian.Pronouns.si.toPronoun }
  | .el => Spanish.Pronouns.el
  | .ella => Spanish.Pronouns.ella
  | .ellos => Spanish.Pronouns.ellos
  | .usted => Spanish.Pronouns.usted
  | .du => German.Pronouns.du
  | .er => German.Pronouns.er
  | .es => German.Pronouns.es
  | .ihr => German.Pronouns.ihr
  | .sie => German.Pronouns.sie_pl
  | .siePolite => German.Pronouns.sie_formal

/-- The gender of a referent. -/
def Examples.Referent.gender : Referent → UD.Gender
  | .male => .Masc
  | .female => .Fem

/-- The agreement features that the glosses of the words of a span name. -/
def glossed (x : Example) (s : Datum.Span) : Features := fun f ↦
  (s.words x.datum).findSome? fun w ↦ w.features.agreement f

/-- The spans of an example with a given label. -/
def spans (x : Example) (l : SpanLabel) : List Datum.Span :=
  x.datum.spans.filter (label? · = some l)

/-- The bundle of a nominal: the bundle `f` of a pronoun, and a third person with the number and
gender of the gloss otherwise. -/
def nominal (f : PersonalPronoun → Features) (x : Example) (s : Datum.Span) : Features :=
  match lexeme? s with
  | some k => f k.entry
  | none => (glossed x s).set .person .third

/-- The pronouns in the language files of the paper's three languages. -/
def inventories : List (Glottocode × Finset PersonalPronoun) :=
  [(.italian, Italian.Pronouns.personal ∪ {Lexeme.tiRefl.entry, Lexeme.si.entry}),
    (.spanish, Spanish.Pronouns.personal), (.german, German.Pronouns.personal)]

-- Each pronoun an example names is in the inventory of its language.
theorem entry_mem_inventories : ∀ x : Example, ∀ s ∈ x.datum.spans, ∀ k ∈ lexeme? s,
    ∃ i ∈ x.datum.byLanguage inventories, k.entry ∈ i := by
  decide +kernel

-- The gloss of a pronoun never clashes with what its entry agrees as.
theorem phiCompat_glossed : ∀ x : Example, ∀ s ∈ x.datum.spans, ∀ k ∈ lexeme? s,
    (glossed x s).PhiCompat k.entry.agreement := by
  decide +kernel

/-! ### The configurations -/

/-- The Strong grammar of the Person Case Constraint excludes a first or second person accusative
beside any dative. -/
def Strong (_d a : Features) : Prop := ¬ HasFirstOrSecond a

/-- The Weak grammar excludes a first or second person accusative beside a third person
dative. -/
def Weak (d a : Features) : Prop := HasFirstOrSecond a → HasFirstOrSecond d

instance (d a : Features) : Decidable (Strong d a) := inferInstanceAs (Decidable (¬ _))

instance (d a : Features) : Decidable (Weak d a) := inferInstanceAs (Decidable (_ → _))

theorem Strong.weak {d a : Features} (h : Strong d a) : Weak d a := fun ha ↦ absurd ha h

/-- The judgment of a dative and an accusative clitic: speakers divide where the two grammars
differ. -/
def hierarchy (d a : Features) : Judgment.Band :=
  if Strong d a then .accepted else if Weak d a then .divided else .rejected

/-- A bundle with the gender of its referent where it has none of its own. -/
def fillGender (b : Features) (g : Option UD.Gender) : Features :=
  Function.update b .gender ((b .gender).or g)

/-- The verb `t` realizes the first or second person and the plural of the predicate `p`. -/
def Realizes (t p : Features) : Prop :=
  (HasFirstOrSecond p → t.person = p.person) ∧
    (p .number = some .plural → t .number = some .plural)

instance (t p : Features) : Decidable (Realizes t p) := inferInstanceAs (Decidable (_ ∧ _))

/-- The judgment predicted for an example whose configuration consults the bundle `f` of each
pronoun; none for an example of no configuration. -/
def predict (f : PersonalPronoun → Features) (x : Example) : Option Judgment.Band := do
  let one (l : SpanLabel) := (spans x l).head?
  let φ (l : SpanLabel) := (one l).map (nominal f x)
  let target := (one .target).map (glossed x)
  match ← x.environment with
  | .verb => return .ofProp ((← target).PhiCompat (← φ .subject))
  | .reflexive => return .ofProp ((← φ .reflexive).PhiCompat (← φ .subject))
  | .order =>
    return .ofProp ((← one .accusative).start < (← one .locative).start ↔
      HasFirstOrSecond (← φ .accusative))
  | .participle =>
    let a ← φ .accusative
    return .ofProp ((← target) .gender = fillGender a (x.referent.map (·.gender)) .gender ∨
      HasFirstOrSecond a ∧ (← target) .gender = some .Masc)
  | .adjective =>
    return .ofProp ((← target) .gender =
      fillGender (← φ .subject) (x.referent.map (·.gender)) .gender)
  | .cluster | .causative => return hierarchy (← φ .dative) (← φ .accusative)
  | .coordination =>
    let ps ← ((spans x .conjunct).map (nominal f x)).mapM (·.person)
    return .ofProp ((← target).person = some (ps.foldr (· ⊔ ·) ⊥))
  | .identity => return .ofProp (Realizes (← target) (← φ .predicate))
  | .separated => return .accepted

/-- The bundle a configuration consults: the cell a pronoun is used for, or the bundle it
agrees as. -/
def bundle : Environment → PersonalPronoun → Features
  | .cluster | .causative | .coordination | .adjective | .separated => (·.cell)
  | .verb | .reflexive | .order | .participle | .identity => (·.agreement)

/-- The bundle a configuration does not consult. -/
def otherBundle : Environment → PersonalPronoun → Features
  | .cluster | .causative | .coordination | .adjective | .separated => (·.agreement)
  | .verb | .reflexive | .order | .participle | .identity => (·.cell)

/-- Every example of the ten configurations has the judgment predicted from the bundle its
configuration consults. -/
theorem predict_bundle : ∀ x : Example, ∀ e ∈ x.environment,
    predict (bundle e) x = some x.datum.judgment.band := by
  decide +kernel

-- The examples of no configuration: three with an attitude holder, and one lone clitic.
theorem environment_eq_none_iff : ∀ x : Example,
    x.environment = none ↔ x ∈ [Example.ex_37, .ex_38, .ex_39, .ex_42] := by
  decide +kernel

/-- In each configuration but the one without a cluster, the other bundle gives some example the
wrong judgment. -/
theorem exists_predict_otherBundle_ne : ∀ e : Environment, e ≠ .separated →
    ∃ x : Example, x.environment = some e ∧
      predict (otherBundle e) x ≠ some x.datum.judgment.band := by
  decide +kernel

/-! ### Neither bundle alone -/

/-- No condition on the bundles the two clitics agree as describes the Person Case Constraint:
*glie la hanno affidata* is acceptable with *la* 'her' and not with polite *La* 'you'. -/
theorem not_exists_cluster_agreement : ¬ ∃ r : Features → Features → Judgment.Band,
    ∀ x : Example, x.environment = some .cluster →
      ∀ d ∈ x.lexemes .dative, ∀ a ∈ x.lexemes .accusative,
        x.datum.judgment.band = r d.entry.agreement a.entry.agreement := by
  rintro ⟨r, h⟩
  have h₁ := h .ex_2b rfl .lui (by decide) .lei (by decide)
  have h₂ := h .ex_17 rfl .lui (by decide) .leiPolite (by decide)
  have he : Lexeme.lei.entry.agreement = Lexeme.leiPolite.entry.agreement := by decide
  rw [he, ← h₂] at h₁
  exact absurd h₁ (by decide)

/-- No condition on the cell of the subject describes the agreement of the verb: *è* is
unacceptable with *tu* and acceptable with polite *Lei*, which fill the same cell. -/
theorem not_exists_verb_cell : ¬ ∃ r : Features → Features → Judgment.Band,
    ∀ x : Example, x.environment = some .verb →
      ∀ s ∈ x.lexemes .subject, ∀ t ∈ spans x .target,
        x.datum.judgment.band = r s.entry.cell (glossed x t) := by
  rintro ⟨r, h⟩
  have h₁ := h .ex_7a_3sg rfl .tu (by decide) ⟨1, 1, "target", none⟩ (by decide)
  have h₂ := h .ex_8a rfl .leiPolite (by decide) ⟨1, 1, "target", none⟩ (by decide)
  have hc : Lexeme.tu.entry.cell = Lexeme.leiPolite.entry.cell := by decide
  have hg : glossed .ex_7a_3sg ⟨1, 1, "target", none⟩ =
    glossed .ex_8a ⟨1, 1, "target", none⟩ := by decide
  rw [hc, hg, ← h₂] at h₁
  exact absurd h₁ (by decide)

/-! ### Béjar and Rezac's derivation -/

-- The Strong grammar is the Person Licensing Condition on a double object construction.
theorem strong_iff_plc (d a : Features) :
    Strong d a ↔ PLC (v.derive [dat d, caseless a]) :=
  (doc_plc_iff d a).symm

/-- A theme that is polite *Lei* satisfies the Person Licensing Condition when the derivation is
given the bundle it agrees as, and violates it when given its cell. -/
theorem plc_leiPolite (d : Features) :
    PLC (v.derive [dat d, caseless Italian.Pronouns.lei_formal.agreement]) ∧
      ¬ PLC (v.derive [dat d, caseless Italian.Pronouns.lei_formal.cell]) := by
  rw [doc_plc_iff, doc_plc_iff]
  decide

/-! ### The prediction for other languages -/

/-- (40): where the constraint consults the cell, a pronoun used for the second person is
restricted as the familiar second person is, whatever it agrees as. -/
theorem hierarchy_cell_congr {p q : PersonalPronoun} (h : p.cell.person = q.cell.person)
    (d : Features) : hierarchy d p.cell = hierarchy d q.cell := by
  simp only [hierarchy, Strong, Weak, HasFirstOrSecond, h]

end AdamsonZompi2025
