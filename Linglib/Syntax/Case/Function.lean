/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Space.Defs
public import Linglib.Syntax.Case.Basic
public import Linglib.Syntax.Alignment.Role
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Closure

/-!
# Functions of cases and adpositions

A case or an adposition marks a noun phrase for a *function* in the clause, such as recipient,
instrument, or goal of motion. The cases of two languages rarely match, but their functions can be
compared. For example, the datives of two languages are compared by listing the functions that each
one covers.

Each function belongs to a type of case, and a comparative case value is named for the functions
that determine it. Not every function is a semantic role. The core arguments are the coding roles S,
A, and P, and the predicative possessor and the passive agent belong to particular constructions.

A spatial function is a direction with or without a configuration, and the function with none is the
general one. In this sense the illative and the sublative are allatives, which mark motion into an
interior and onto a surface. The functions are ordered by generality, `f ≤ g` if `g` is `f` or
leaves its configuration open.

## Main definitions

* `Case.Function`: the functions.
* `Case.Function.general`: a function with its configuration left open.
* `Case.Function.locative?`: the configuration and the mode of a spatial function.
* `Case.Kind`, `Case.Function.kind`: the types of case, and the type a function belongs to.
* `Case.functions`: the functions a case value is named for.
* `Case.Matches`: a set of functions matches a value.
* `Case.IsMarker`: a marker of the argument roles is a marker of a value.

## Main results

* `Case.functionsEmbedding`: a case value is determined by the functions it is named for.

## Implementation notes

The recipient is the role `R`: the recipient of a transfer verb, together with whatever is coded
like it. The general map of case functions of [malchukov-narrog-2009] also places A, P, T, and R
beside the instrument, the beneficiary, and the possessor.

A function with no name of its own has the name of its case value, as `essive` does. The labels of
the peripheral cases are close enough to semantic roles for this.

A case is grammatical when its primary function is a purely syntactic relation, so the type is
defined on functions, and a language's case of several functions may mark functions of several
types. The passive agent is a syntactic relation, since it may have any role that the subject of the
active has, as in *The boss was hated by everyone*. The vocative and the second of two coordinated
noun phrases are not dependents of a head, and their functions have no type. Blake's table of the
types leaves out the partitive, which is put with the grammatical cases as the case of an object.

The allative and the ablative are named for the general goal and source. Descriptions of the Uralic
languages use the two labels in a narrower sense, for the goal and the source of the exterior, and a
language file states that narrower function.

The nominative, the accusative, the ergative, the absolutive, and the dative are defined by what
they do not mark as well as by what they mark. A dative marks the recipient where it is coded
differently from the theme, and an ergative marks A but neither S nor P. `Case.IsMarker` states both
halves, of one marking of the roles. `Case.Matches` states the first half alone, of a list of
functions, since the functions of a case are collected from many constructions and a case may
contrast with another in one of them and not in the next. No other value is named for an argument
role, and none has markers in the sense of `Case.IsMarker`. The oblique is opposed to the nominative
and is named for no function, so that every case matches it.

## References

* [blake-2001]
* [creissels-2009]
* [haspelmath-2003]
* [haspelmath-2009]
* [haspelmath-2010]
* [haspelmath-2011]
* [haspelmath-2022]
* [huddleston-pullum-2002]
* [malchukov-narrog-2009]
-/

@[expose] public section

namespace Case

open Locative

/-! ### Functions -/

/-- The functions a case or an adposition marks, the nodes of [haspelmath-2003]'s maps of dative
and of instrumental functions among them. -/
inductive Function where
  /-- A core argument or an object of a transfer verb, the recipient as `R`. -/
  | argument (r : ArgumentRole)
  /-- Location at a place, or motion to, from, or past it, in a configuration of it, or in one left
  open. -/
  | spatial (l : Option Configuration) (d : Direction)
  /-- The limit a motion or a time reaches (*as far as*, *until*). -/
  | terminative
  /-- The possessor in a noun phrase (*Adam's apple*). -/
  | possessor
  /-- The possessor as a predicate (French *Ce chien est à moi* 'This dog is mine'). -/
  | predicativePossessor
  /-- The possessor coded as a dependent of the verb (French *On lui a cassé la jambe* 'They
  broke his leg'). -/
  | externalPossessor
  /-- The experiencer of a mental state (*This seems outrageous to me*). -/
  | experiencer
  /-- The one for whose benefit the action is done (*I'll buy a bike for you*). -/
  | beneficiary
  /-- The one in whose judgment a property holds, the *dativus judicantis* (German *Das ist mir
  zu warm* 'That's too warm for me'). -/
  | judicantis
  /-- The purpose of an action (*I left early to get home in time*). -/
  | purpose
  /-- The cause of a situation (*because of the mosquitoes*). -/
  | cause
  /-- The instrument of an action (*with a nutcracker*). -/
  | instrumental
  /-- The material or the means of an action (*load the cart with bricks*). -/
  | material
  /-- The companion (*with Don Quijote*). -/
  | comitative
  /-- A companion that takes active part in the action (*fought with Y*). -/
  | coAgent
  /-- The second of two coordinated noun phrases (Nkore-Kiga *emeeza n'entebe* 'a table and a
  chair'). -/
  | conjunctive
  /-- The agent of a passive (*bitten by dogs*). -/
  | passiveAgent
  /-- The time of a situation. -/
  | temporal
  /-- The standard of a comparison (*than X*). -/
  | comparative
  /-- A temporary state or capacity (*as an X*). -/
  | essive
  /-- The state changed into (*into an X*). -/
  | translative
  /-- What the situation lacks (*without X*). -/
  | abessive
  /-- A part or an indeterminate quantity of the referent. -/
  | partitive
  /-- The addressee called. -/
  | vocative
  deriving DecidableEq, Repr, Fintype

/-- The types of case, by the relation that is a case's primary function. -/
inductive Kind where
  /-- A grammatical case marks a purely syntactic relation, as of a core argument or an adnominal
  possessor. -/
  | grammatical
  /-- A spatial case marks location, source, destination, or path, alone or with another notion. -/
  | spatial
  /-- A semantic case marks another semantic relation, as of an instrument or a companion. -/
  | semantic
  deriving DecidableEq, Repr, Fintype

namespace Function

/-- `f ≤ g` when `f` is an instance of `g`: the same function, or a spatial function of which `g`
leaves the configuration open. -/
instance : PartialOrder Function where
  le f g := f = g ∨ ∃ l d, f = spatial l d ∧ g = spatial none d
  le_refl _ := .inl rfl
  le_trans := by
    rintro f g h (rfl | ⟨l, d, rfl, rfl⟩) (rfl | ⟨l', d', h', rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨l', d', h', rfl⟩
    · exact .inr ⟨l, d, rfl, rfl⟩
    · cases h'
      exact .inr ⟨l, _, rfl, rfl⟩
  le_antisymm := by
    rintro f g (rfl | ⟨l, d, rfl, rfl⟩) (h | ⟨l', d', h', h⟩)
    · rfl
    · rfl
    · exact h.symm
    · cases h'
      exact h

theorem le_def {f g : Function} : f ≤ g ↔ f = g ∨ ∃ l d, f = spatial l d ∧ g = spatial none d :=
  .rfl

instance : DecidableLE Function := fun _ _ ↦ decidable_of_iff' _ le_def

/-- The general form of a function: a spatial function with its configuration left open, and every
other function itself. -/
def general : Function → Function
  | spatial _ d => spatial none d
  | f => f

/-- Taking the general form is a closure operator: it is the greatest function a function is an
instance of. -/
@[simps!]
def generalClosure : ClosureOperator Function :=
  .mk₂ general
    (fun f ↦ by cases f <;> first | exact le_rfl | exact .inr ⟨_, _, rfl, rfl⟩)
    (by
      rintro f g (rfl | ⟨l, d, rfl, h⟩)
      · cases g <;> exact le_rfl
      · exact h.symm ▸ le_rfl)

/-- The configuration and the mode of a spatial function, a terminative path for the terminative
and the basic mode of its direction for every other. -/
def locative? : Function → Option Locative
  | spatial l d => some ⟨l, d.mode⟩
  | terminative => some ⟨none, .directional .terminative⟩
  | _ => none

/-- The direction of a spatial function, the goal for the terminative. -/
def direction? (f : Function) : Option Direction := f.locative?.map (·.mode.direction)

@[simp] theorem direction?_spatial (l : Option Configuration) (d : Direction) :
    (spatial l d).direction? = some d := by
  simp [direction?, locative?]

/-- The type of case a function belongs to. -/
def kind : Function → Option Kind
  | argument _ | possessor | passiveAgent | partitive => some .grammatical
  | spatial _ _ | terminative => some .spatial
  | predicativePossessor | externalPossessor | experiencer | beneficiary | judicantis | purpose
  | cause | instrumental | material | comitative | coAgent | temporal | comparative | essive
  | translative | abessive => some .semantic
  | conjunctive | vocative => none

theorem kind_eq_spatial_iff {f : Function} : f.kind = some .spatial ↔ f.locative?.isSome := by
  cases f <;> simp [kind, locative?]

end Function

/-! ### Case values -/

/-- The functions a comparative case value is named for. -/
def functions : Case → Finset Function
  | nom => {.argument .S, .argument .A}
  | acc => {.argument .P}
  | erg => {.argument .A}
  | abs => {.argument .S, .argument .P}
  | obl => ∅
  | dat => {.argument .R}
  | gen => {.possessor}
  | voc => {.vocative}
  | part => {.partitive}
  | inst => {.instrumental}
  | com => {.comitative}
  | ben => {.beneficiary}
  | caus => {.cause}
  | purp => {.purpose}
  | tem => {.temporal}
  | cmpr => {.comparative}
  | ess => {.essive}
  | transl => {.translative}
  | abess => {.abessive}
  | ter => {.terminative}
  | loc => {.spatial none .place}
  | all => {.spatial none .goal}
  | abl => {.spatial none .source}
  | perl => {.spatial none .route}
  | ine => {.spatial (some .interior) .place}
  | ill => {.spatial (some .interior) .goal}
  | ela => {.spatial (some .interior) .source}
  | sup => {.spatial (some .surface) .place}
  | sub => {.spatial (some .surface) .goal}
  | del => {.spatial (some .surface) .source}
  | ade => {.spatial (some .exterior) .place}

/-- A comparative case value is determined by the functions it is named for. -/
@[simps]
def functionsEmbedding : Case ↪ Finset Function := ⟨functions, by decide⟩

/-- A case or an adposition with the functions `fs` *matches* a comparative value when it marks each
function the value is named for or an instance of it. The Finnish allative, which marks motion onto
a surface and the recipient, matches both the allative and the dative. -/
def Matches (c : Case) (fs : Finset Function) : Prop := ∀ f ∈ c.functions, ∃ g ∈ fs, g ≤ f

instance (c : Case) (fs : Finset Function) : Decidable (c.Matches fs) :=
  inferInstanceAs (Decidable (∀ f ∈ c.functions, ∃ g ∈ fs, g ≤ f))

/-- Under a marking `m` of the argument roles, `k` is a *marker* of a comparative value when it
marks a role the value is named for and, of the roles compared with that one, exactly those the
value is named for. S, A, and P are compared with one another, and R with T. So a nominative marker
marks S and A but not P ([haspelmath-2022] (1)), and a dative marker R but not T ([haspelmath-2010]
(2)). -/
def IsMarker {κ : Type*} (c : Case) (m : ArgumentRole → κ) (k : κ) : Prop :=
  ∃ r, m r = k ∧ .argument r ∈ c.functions ∧
    ∀ r', (r' ∈ ArgumentRole.core ↔ r ∈ ArgumentRole.core) →
      (m r' = k ↔ .argument r' ∈ c.functions)

instance {κ : Type*} [DecidableEq κ] (c : Case) (m : ArgumentRole → κ) (k : κ) :
    Decidable (c.IsMarker m k) :=
  inferInstanceAs (Decidable (∃ _, _ ∧ _))

end Case
