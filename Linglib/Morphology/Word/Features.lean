/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.UD.Features
public import Linglib.Syntax.Category.Verb.Form
public import Linglib.Syntax.Category.Verb.Tense
public import Linglib.Syntax.Feature.Case.Basic
public import Linglib.Syntax.Feature.Number.Basic
public import Linglib.Syntax.Feature.Person.Defs

/-!
# Token features

The morphosyntactic features a word token carries: person, number, case, tense, verb form and the
kind of a participle, valued in the analytical inventories `Person`, `Number`, `Case`, `Tense`,
`VerbForm` and `Participle`, and gender, definiteness, pronoun type, possessivity, reflexivity,
mood, voice and polarity, valued in the Universal Dependencies tags. Tense is a feature of finite
forms and the kind of a participle a feature of participles. Gender has no analytical inventory, a
language's genders being its own; the other tag-valued features keep the tags until an analytical
inventory exists. Clusivity is a feature beside person, valued in `Clusivity`, and the foreign-word,
abbreviation and typo flags describe the written token rather than its morphosyntax and stay in the
annotation record. A token's features give each feature a value or none, a partial function on the
features; the Universal Dependencies annotation of a token is the matter of
`Morphology/Word/UD.lean`.

## Main declarations

* `Word.Feature`, `Word.Feature.Value`: the features and their value types.
* `Word.Features`: the bundle, with the constructor `Features.of` naming the values it
  specifies.
* `Word.Features.IsWh`: an interrogative or relative pro-form.

## References

* [de-marneffe-zeman-2021]
-/

@[expose] public section

namespace Word

/-- The morphosyntactic features of a token. -/
inductive Feature where
  | person | clusivity | number | gender | case | definiteness | pronType | poss | reflex
  | verbForm | participle | tense | mood | voice | polarity
  deriving DecidableEq, Repr, Fintype

/-- A feature takes its values in the analytical inventory for person, number, case, tense, verb
form and participle and in the Universal Dependencies tags otherwise, possessivity and reflexivity
being privative. -/
abbrev Feature.Value : Feature → Type
  | .person => Person
  | .clusivity => Clusivity
  | .number => Number
  | .gender => UD.Gender
  | .case => Case
  | .definiteness => UD.Definite
  | .pronType => UD.PronType
  | .poss => Unit
  | .reflex => Unit
  | .verbForm => VerbForm
  | .participle => Participle
  | .tense => Tense
  | .mood => UD.Mood
  | .voice => UD.Voice
  | .polarity => UD.Polarity

instance (t : Feature) : DecidableEq t.Value := by cases t <;> exact inferInstance

instance (t : Feature) : Repr t.Value := by cases t <;> exact inferInstance

/-- A token's features give each feature a value or none. -/
abbrev Features := (f : Feature) → Option f.Value

namespace Features

/-- The bundle specifying the named values and nothing else. -/
def of (person : Option Person := none) (number : Option Number := none)
    (gender : Option UD.Gender := none) (case : Option Case := none)
    (definiteness : Option UD.Definite := none) (pronType : Option UD.PronType := none)
    (poss : Option Unit := none) (reflex : Option Unit := none)
    (verbForm : Option VerbForm := none) (participle : Option Participle := none)
    (tense : Option Tense := none) (mood : Option UD.Mood := none)
    (voice : Option UD.Voice := none) (polarity : Option UD.Polarity := none)
    (clusivity : Option Clusivity := none) : Features
  | .person => person
  | .clusivity => clusivity
  | .number => number
  | .gender => gender
  | .case => case
  | .definiteness => definiteness
  | .pronType => pronType
  | .poss => poss
  | .reflex => reflex
  | .verbForm => verbForm
  | .participle => participle
  | .tense => tense
  | .mood => mood
  | .voice => voice
  | .polarity => polarity

instance : Repr Features where
  reprPrec f _ :=
    repr (f .person, f .clusivity, f .number, f .gender, f .case, f .definiteness, f .pronType,
      f .poss, f .reflex, f .verbForm, f .participle, f .tense, f .mood, f .voice, f .polarity)

/-- The token is an interrogative or relative pro-form. -/
def IsWh (f : Features) : Prop := f .pronType = some .Int ∨ f .pronType = some .Rel

instance (f : Features) : Decidable f.IsWh := inferInstanceAs (Decidable (_ ∨ _))

end Features

end Word
