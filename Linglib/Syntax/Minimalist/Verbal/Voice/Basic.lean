/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

/-!
# Voice heads

A Voice head introduces or fails to introduce the external argument of the verbal phrase it
takes, as Kratzer proposed. Alexiadou, Anagnostopoulou and Schäfer classify the heads on two
dimensions. Thematic Voice introduces an external-argument variable with an instruction for
interpreting it, and expletive Voice introduces none. Active Voice bears a D-feature and projects
a specifier, and non-active Voice does not, so that its variable, if any, is existentially bound.
A head here carries two variables, each optional: its argument, which a DP in its specifier
saturates, and its implicit argument, which it binds existentially. Every cell of the typology has
[at most one of them](##Minimalist.Voice.Head.AtMostOneVariable); a head with both is a Voice
head that introduces one argument and leaves another implicit. A head may also check the
accusative Case that v otherwise checks. It has a value besides its variables, active or
non-active by default, which a flavor of Voice such as the reflexive overrides, and two heads with
different values clash under ellipsis.

## Main definitions

* `Minimalist.Voice.Value`: the values of a Voice head.
* `Minimalist.Voice.Head`: a Voice head, its variables with its D-feature, Case checking and value.
* `Minimalist.Voice.Head.IsThematic`, `Minimalist.Voice.Head.AssignsTheta`,
  `Minimalist.Voice.Head.IsPhasal`: the predicates on a head.
* `Minimalist.Voice.agentive`, `Minimalist.Voice.anticausative`, `Minimalist.Voice.middle`,
  `Minimalist.Voice.passive`: the named cells.
* `Minimalist.Voice.reflexive`: reflexive Voice, in the cell of `agentive` with its own value.

## Implementation notes

* The passive is the thematic non-active cell, its agent implicit, with the Finnish impersonal in
  the same cell. Collins's passive Voice, which assigns no θ-role and checks Case, is an expletive
  active head that checks Case.
* A head with both variables lies outside the typology. Elkins, Royer and Scott analyse three
  passive suffixes of Mam as such heads: each introduces a theme in its specifier and binds an
  agent or a causer, so that the theme of a Mam passive is not an argument of the verb.
* Reflexive, reciprocal and antipassive voices are not cells of their own: they are what a
  θ-assigning head derives with its internal argument implicit, oblique or absent. A reflexive
  flavor of Voice, in the cell of `agentive`, differs from it in `value` ([beslin-2026]).
* Phasehood is that of Chomsky's v*, a θ-assigning active head. A study that separates the phase
  head v from Voice reads its own v off the Voice head below it.
* Cuervo's inchoatives have no Voice at all, and the event structure below Voice is
  `Minimalist.LittleV`.

## References

* [alexiadou-anagnostopoulou-schaefer-2015]
* [beavers-udayana-2022]
* [beslin-2026]
* [chomsky-2001]
* [collins-2005]
* [cuervo-2003]
* [elkins-royer-scott-2026]
* [kratzer-1996]
* [munoz-perez-2026]
-/
@[expose] public section

namespace Minimalist.Voice

/-! ### The cell -/

/-- The instruction a thematic Voice head gives for interpreting a variable
([alexiadou-anagnostopoulou-schaefer-2015]). -/
inductive Instruction where
  /-- The agent. -/
  | agent
  /-- The causer, which brings an event about without control over it. -/
  | causer
  /-- The holder of a state. -/
  | holder
  /-- The theme, which only a head outside the typology introduces ([elkins-royer-scott-2026]). -/
  | theme
  deriving DecidableEq, Repr

/-- The values of a Voice head, a multivalued feature: two heads with different values clash under
ellipsis ([merchant-2013], [ranero-2021], [beslin-2026]). -/
inductive Value where
  | active
  | nonActive
  | reflexive
  | antipassive
  deriving DecidableEq, Repr

/-- A Voice head, with its variables, its per-construction properties, and its value. -/
@[ext]
structure Head where
  /-- The instruction for the variable a DP in the specifier saturates, `none` when no DP there
  receives a θ-role. -/
  argument : Option Instruction
  /-- The instruction for the variable the head binds existentially, `none` when it binds none. -/
  implicitArgument : Option Instruction := none
  /-- The head bears D and projects a specifier. -/
  hasD : Bool
  /-- Checks the accusative Case that v otherwise checks, as [collins-2005]'s passive Voice
  does. -/
  checksCase : Bool := false
  /-- The value, active or non-active as the head bears D unless a flavor overrides it. -/
  value : Value := if hasD then .active else .nonActive
  deriving DecidableEq, Repr

namespace Head

variable (v : Head)

/-! ### Predicate API -/

/-- The head is thematic when it has a variable, and so has semantics. -/
def IsThematic : Prop := v.argument.isSome = true ∨ v.implicitArgument.isSome = true

/-- Projects a specifier. -/
def HasD : Prop := v.hasD = true

/-- The head binds an implicit argument. -/
def HasImplicitArgument : Prop := v.implicitArgument.isSome = true

/-- Assigns a θ-role to a DP in its specifier. -/
def AssignsTheta : Prop := v.argument.isSome = true

/-- Checks Case. -/
def ChecksCase : Prop := v.checksCase = true

/-- The head is a phase head, [chomsky-2001]'s v*, when it assigns a θ-role and is active. -/
def IsPhasal : Prop := v.AssignsTheta ∧ v.HasD

/-- A thematic head projects a specifier exactly when a DP there saturates its argument, as in
[alexiadou-anagnostopoulou-schaefer-2015]'s grid; a head may diverge, and stating the divergence
makes it explicit. -/
def DCoherent : Prop := v.IsThematic → v.hasD = v.argument.isSome

/-- The head has at most one variable, as every cell of
[alexiadou-anagnostopoulou-schaefer-2015]'s grid has. -/
def AtMostOneVariable : Prop := v.argument = none ∨ v.implicitArgument = none

instance : Decidable v.IsThematic := inferInstanceAs (Decidable (_ ∨ _))
instance : Decidable v.HasD := inferInstanceAs (Decidable (_ = _))
instance : Decidable v.HasImplicitArgument := inferInstanceAs (Decidable (_ = _))
instance : Decidable v.AssignsTheta := inferInstanceAs (Decidable (_ = _))
instance : Decidable v.ChecksCase := inferInstanceAs (Decidable (_ = _))
instance : Decidable v.IsPhasal := inferInstanceAs (Decidable (_ ∧ _))
instance : Decidable v.DCoherent := inferInstanceAs (Decidable (_ → _))
instance : Decidable v.AtMostOneVariable := inferInstanceAs (Decidable (_ ∨ _))

theorem AssignsTheta.isThematic {v : Head} (h : v.AssignsTheta) : v.IsThematic := .inl h

theorem IsPhasal.assignsTheta {v : Head} (h : v.IsPhasal) : v.AssignsTheta := h.1

end Head

/-! ### The named cells -/

/-- Thematic active Voice introducing an agent, the transitive and unergative head v*. -/
def agentive : Head := { argument := some .agent, hasD := true }

/-- Expletive active Voice, with no variable and a specifier for a marker such as Romance *se*,
the marked anticausative ([munoz-perez-2026]). -/
def anticausative : Head := { argument := none, hasD := true }

/-- Expletive non-active Voice, with neither variable nor specifier, the dispositional middle. -/
def middle : Head := { argument := none, hasD := false }

/-- Thematic non-active Voice, its agent existentially bound and implicit, the passive. -/
def passive : Head := { argument := none, implicitArgument := some .agent, hasD := false }

/-- Reflexive Voice, introducing an agent as active Voice does, with a value of its own. -/
def reflexive : Head := { agentive with value := .reflexive }

end Minimalist.Voice
