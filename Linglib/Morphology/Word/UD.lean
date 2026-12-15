/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Basic.PEquiv
public import Linglib.Morphology.Word.Features

/-!
# Universal Dependencies annotation of tokens

The annotation guidelines say which tag a value of person, number, case, tense or verb form is
written as, so realization, a map from the analytical inventories to the tags, is the map the
guidelines fix, and ingestion, from the tags back to the values, is read off it. Person, tense and
verb form realize injectively, and their ingestion is the partial inverse. Clusivity realizes
bijectively. Number realizes partially, the annotation having no tag for five values, and
realization and ingestion of number are a partial equivalence. Every case realizes as a tag, the
oblique as `Acc` and the purposive as `Cau`, so ingestion inverts realization away from these two.
The kind of a participle realizes as a tense tag, which the guidelines use to tell the kinds of
participle apart, so the tense tag of a participle ingests as its kind and not as a tense. The
analytical inventories have no value for the zero and the fourth person, four tags of number, five
of case, three of tense and four of verb form. A token's features realize as an annotation, which
leaves the written-token flags and the features a token does not record unset, and an annotation
ingests as features, which drops them.

## Main definitions

* `Person.toUD`, `Clusivity.toUD`, `Number.toUD`, `Case.toUD`, `Tense.toUD`, `VerbForm.toUD`,
  `Participle.toUD`: realization as tags.
* `Person.fromUD`, `Clusivity.fromUD`, `Number.fromUD`, `Case.fromUD`, `Tense.fromUD`,
  `VerbForm.fromUD`, `Participle.fromUD`: ingestion of tags.
* `Person.toUDEmbedding`, `Tense.toUDEmbedding`, `VerbForm.toUDEmbedding`,
  `Participle.toUDEmbedding`: realization as embeddings.
* `Clusivity.toUDEquiv`: realization and ingestion of clusivity, an equivalence.
* `Number.toUDPEquiv`: realization and ingestion of number, a partial equivalence.
* `Word.Features.toUD`, `Word.Features.ofUD`: realization and ingestion of a token's
  features.

## Main results

* `Person.isPartialInv_fromUD`, `Tense.isPartialInv_fromUD`, `VerbForm.isPartialInv_fromUD`,
  `Participle.isPartialInv_fromUD`: ingestion is the partial inverse of realization.
* `Case.fromUD_eq_some_iff`: a tag ingests as a case exactly when the case realizes as the tag
  and is neither the oblique nor the purposive.
* `Case.fromUD_toUD`: ingestion after realization is the identity except on the oblique and the
  purposive.
* `Word.Features.ofUD_toUD`: for a token whose participle kind, if any, is on a participle that
  carries no tense, ingestion after realization is the identity except at case and number.

## Implementation notes

The guidelines tag the oblique of a language with only a direct and an oblique case `Acc`, whose
gloss is *accusative / oblique*, and tag the purposive `Cau`, whose gloss is *causative /
motivative / purposive*. Ingestion returns the value each gloss names first. A row can be matched
against a value either way: its tag ingests as the value, or the value realizes as its tag. The
two agree except at the oblique and the purposive, where only realization matches.

## References

* [de-marneffe-zeman-2021]
-/

@[expose] public section

/-! ### Person -/

namespace Person

/-- Realization as a person tag. -/
def toUD : Person → UD.Person
  | .first => .first
  | .second => .second
  | .third => .third

/-- Ingest a person tag; the zero and the fourth person have no value. -/
def fromUD : UD.Person → Option Person
  | .first => some .first
  | .second => some .second
  | .third => some .third
  | _ => none

theorem isPartialInv_fromUD : Function.IsPartialInv toUD fromUD := by
  intro p u; cases p <;> cases u <;> decide

@[simp] theorem fromUD_toUD (p : Person) : fromUD p.toUD = some p := isPartialInv_fromUD.eq p

/-- Realization of person, an embedding. -/
@[simps] def toUDEmbedding : Person ↪ UD.Person := ⟨toUD, isPartialInv_fromUD.injective⟩

end Person

/-! ### Clusivity -/

namespace Clusivity

/-- Realization as a clusivity tag. -/
def toUD : Clusivity → UD.Clusivity
  | .inclusive => .In
  | .exclusive => .Ex

/-- Ingest a clusivity tag. -/
def fromUD : UD.Clusivity → Clusivity
  | .In => .inclusive
  | .Ex => .exclusive

/-- Realization and ingestion of clusivity are inverse. -/
def toUDEquiv : Clusivity ≃ UD.Clusivity where
  toFun := toUD
  invFun := fromUD
  left_inv c := by cases c <;> rfl
  right_inv u := by cases u <;> rfl

end Clusivity

/-! ### Number -/

namespace Number

/-- Realize as an annotation; general, minimal, augmented, unit augmented and global plural
have no tag. -/
def toUD : Number → Option UD.Number
  | .general => none
  | .singular => some .Sing
  | .dual => some .Dual
  | .trial => some .Tri
  | .paucal => some .Pauc
  | .plural => some .Plur
  | .greaterPaucal => some .Grpa
  | .greaterPlural => some .Grpl
  | .minimal => none
  | .augmented => none
  | .unitAugmented => none
  | .globalPlural => none

/-- Ingest an annotation; the inverse, collective, count and plurale tantum tags have no value. -/
def fromUD : UD.Number → Option Number
  | .Sing => some .singular
  | .Plur => some .plural
  | .Dual => some .dual
  | .Tri => some .trial
  | .Pauc => some .paucal
  | .Grpa => some .greaterPaucal
  | .Grpl => some .greaterPlural
  | .Inv => none
  | .Coll => none
  | .Count => none
  | .Ptan => none

/-- Realization and ingestion of number are a partial equivalence: a value has a tag exactly when
that tag ingests as the value. -/
def toUDPEquiv : Number ≃. UD.Number where
  toFun := toUD
  invFun := fromUD
  inv a b := by cases a <;> cases b <;> decide

end Number

/-! ### Case -/

namespace Case

/-- Realize as an annotation. -/
def toUD : Case → UD.Case
  | .nom => .Nom
  | .acc => .Acc
  | .gen => .Gen
  | .dat => .Dat
  | .inst => .Ins
  | .loc => .Loc
  | .voc => .Voc
  | .abl => .Abl
  | .erg => .Erg
  | .abs => .Abs
  | .obl => .Acc
  | .part => .Par
  | .ess => .Ess
  | .transl => .Tra
  | .com => .Com
  | .ade => .Ade
  | .ine => .Ine
  | .ill => .Ill
  | .ela => .Ela
  | .all => .All
  | .sub => .Sub
  | .sup => .Sup
  | .del => .Del
  | .ter => .Ter
  | .tem => .Tem
  | .caus => .Cau
  | .ben => .Ben
  | .perl => .Per
  | .abess => .Abe
  | .purp => .Cau
  | .cmpr => .Cmp

/-- Ingest an annotation; the considerative, distributive, equative, additive and lative tags
have no value. -/
def fromUD : UD.Case → Option Case
  | .Abs => some .abs
  | .Acc => some .acc
  | .Erg => some .erg
  | .Nom => some .nom
  | .Abe => some .abess
  | .Ben => some .ben
  | .Cau => some .caus
  | .Com => some .com
  | .Dat => some .dat
  | .Gen => some .gen
  | .Ins => some .inst
  | .Par => some .part
  | .Tem => some .tem
  | .Tra => some .transl
  | .Voc => some .voc
  | .Abl => some .abl
  | .Ade => some .ade
  | .All => some .all
  | .Del => some .del
  | .Ela => some .ela
  | .Ess => some .ess
  | .Ill => some .ill
  | .Ine => some .ine
  | .Loc => some .loc
  | .Per => some .perl
  | .Sub => some .sub
  | .Sup => some .sup
  | .Ter => some .ter
  | .Cmp => some .cmpr
  | .Cns | .Dis | .Equ | .Add | .Lat => none

/-- Ingestion after realization returns the oblique as the accusative, the purposive as the
causal, and every other case unchanged. -/
theorem fromUD_toUD (c : Case) :
    fromUD c.toUD = some (if c = .obl then .acc else if c = .purp then .caus else c) := by
  cases c <;> rfl

theorem fromUD_eq_some_iff {u : UD.Case} {c : Case} :
    fromUD u = some c ↔ c.toUD = u ∧ c ≠ .obl ∧ c ≠ .purp := by
  cases u <;> cases c <;> decide

end Case

/-! ### Tense -/

namespace Tense

/-- Realization as a tense tag. -/
def toUD : Tense → UD.Tense
  | .past => .Past
  | .present => .Pres
  | .future => .Fut

/-- Ingest a tense tag; the imperfect, the non-future and the pluperfect have no value. -/
def fromUD : UD.Tense → Option Tense
  | .Past => some .past
  | .Pres => some .present
  | .Fut => some .future
  | .Imp | .Nfut | .Pqp => none

theorem isPartialInv_fromUD : Function.IsPartialInv toUD fromUD := by
  intro t u; cases t <;> cases u <;> decide

@[simp] theorem fromUD_toUD (t : Tense) : fromUD t.toUD = some t := isPartialInv_fromUD.eq t

/-- Realization of tense, an embedding. -/
@[simps] def toUDEmbedding : Tense ↪ UD.Tense := ⟨toUD, isPartialInv_fromUD.injective⟩

end Tense

/-! ### Verb form -/

namespace VerbForm

/-- Realization as a verb form tag. -/
def toUD : VerbForm → UD.VerbForm
  | .finite => .Fin
  | .infinitive => .Inf
  | .participle => .Part
  | .converb => .Conv

/-- Ingest a verb form tag; the gerundive, the gerund, the supine and the verbal noun have no
value. -/
def fromUD : UD.VerbForm → Option VerbForm
  | .Fin => some .finite
  | .Inf => some .infinitive
  | .Part => some .participle
  | .Conv => some .converb
  | .Gdv | .Ger | .Sup | .Vnoun => none

theorem isPartialInv_fromUD : Function.IsPartialInv toUD fromUD := by
  intro v u; cases v <;> cases u <;> decide

@[simp] theorem fromUD_toUD (v : VerbForm) : fromUD v.toUD = some v := isPartialInv_fromUD.eq v

/-- Realization of verb form, an embedding. -/
@[simps] def toUDEmbedding : VerbForm ↪ UD.VerbForm := ⟨toUD, isPartialInv_fromUD.injective⟩

end VerbForm

/-! ### Participle -/

namespace Participle

/-- Realization of the kind of a participle as a tense tag. -/
def toUD : Participle → UD.Tense
  | .present => .Pres
  | .past => .Past

/-- Ingest the tense tag of a participle as its kind; the other tense tags have no value. -/
def fromUD : UD.Tense → Option Participle
  | .Pres => some .present
  | .Past => some .past
  | .Fut | .Imp | .Nfut | .Pqp => none

theorem isPartialInv_fromUD : Function.IsPartialInv toUD fromUD := by
  intro k u; cases k <;> cases u <;> decide

@[simp] theorem fromUD_toUD (k : Participle) : fromUD k.toUD = some k := isPartialInv_fromUD.eq k

/-- Realization of the kind of a participle, an embedding. -/
@[simps] def toUDEmbedding : Participle ↪ UD.Tense := ⟨toUD, isPartialInv_fromUD.injective⟩

end Participle

/-! ### Tokens -/

namespace Word.Features

/-- The annotation of a token's features; the foreign, abbreviation and typo flags of the
written token, and the features a token does not record, stay unset. -/
def toUD (f : Features) : UD.MorphFeatures where
  pronType := f .pronType
  poss := (f .poss).isSome
  reflex := (f .reflex).isSome
  gender := f .gender
  number := (f .number).bind Number.toUD
  case := (f .case).map Case.toUD
  definite := f .definiteness
  verbForm := (f .verbForm).map VerbForm.toUD
  mood := f .mood
  tense := ((f .tense).map Tense.toUD).or ((f .participle).map Participle.toUD)
  voice := f .voice
  polarity := f .polarity
  person := (f .person).map Person.toUD
  clusivity := (f .clusivity).map Clusivity.toUD

/-- The features an annotation ingests as. -/
def ofUD (m : UD.MorphFeatures) : Features
  | .person => m.person.bind Person.fromUD
  | .clusivity => m.clusivity.map Clusivity.fromUD
  | .number => m.number.bind Number.fromUD
  | .gender => m.gender
  | .case => m.case.bind Case.fromUD
  | .definiteness => m.definite
  | .pronType => m.pronType
  | .poss => if m.poss then some () else none
  | .reflex => if m.reflex then some () else none
  | .verbForm => m.verbForm.bind VerbForm.fromUD
  | .participle => if m.verbForm = some .Part then m.tense.bind Participle.fromUD else none
  | .tense => if m.verbForm = some .Part then none else m.tense.bind Tense.fromUD
  | .mood => m.mood
  | .voice => m.voice
  | .polarity => m.polarity

/-- Ingestion inverts realization except at case and number, for a token whose participle kind, if
any, is on a participle that carries no tense: the oblique case returns as the accusative and the
purposive as the causal, and a number value without a tag returns as `none`. -/
theorem ofUD_toUD (f : Features) (hk : f .participle ≠ none → f .verbForm = some .participle)
    (ht : f .verbForm = some .participle → f .tense = none) (t : Feature) :
    ofUD (toUD f) t =
      match t with
      | .case => (f .case).map fun c ↦ if c = .obl then .acc else if c = .purp then .caus else c
      | .number => (f .number).bind fun n ↦ if n.toUD = none then none else some n
      | t => f t := by
  have hv : (f .verbForm).map VerbForm.toUD = some .Part ↔ f .verbForm = some .participle := by
    rcases f .verbForm with - | v <;> [simp; (cases v <;> simp [VerbForm.toUD])]
  cases t
  case person => rcases h : f .person with - | p <;> simp only [ofUD, toUD, h] <;>
    [rfl; (cases p <;> rfl)]
  case clusivity => rcases h : f .clusivity with - | c <;> simp only [ofUD, toUD, h] <;>
    [rfl; (cases c <;> rfl)]
  case number => rcases h : f .number with - | n <;> simp only [ofUD, toUD, h] <;>
    [rfl; (cases n <;> rfl)]
  case case => rcases h : f .case with - | c <;> simp only [ofUD, toUD, h] <;>
    [rfl; (cases c <;> rfl)]
  case verbForm => rcases h : f .verbForm with - | v <;> simp [ofUD, toUD, h]
  case participle =>
    by_cases h : f .verbForm = some .participle
    · rcases hp : f .participle with - | k <;> simp [ofUD, toUD, VerbForm.toUD, h, ht h, hp]
    · simp [ofUD, toUD, hv, h, not_not.mp (mt hk h)]
  case tense =>
    by_cases h : f .verbForm = some .participle
    · simp [ofUD, toUD, VerbForm.toUD, h, ht h]
    · rcases h' : f .tense with - | u <;> simp [ofUD, toUD, hv, h, h', not_not.mp (mt hk h)]
  case poss => rcases h : f .poss with - | ⟨⟩ <;> simp only [ofUD, toUD, h] <;> rfl
  case reflex => rcases h : f .reflex with - | ⟨⟩ <;> simp only [ofUD, toUD, h] <;> rfl
  all_goals rfl

end Word.Features
