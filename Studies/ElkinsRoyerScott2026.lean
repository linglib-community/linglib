/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.Verbal.Voice.Denotation
public import Linglib.Languages.Mayan.Mam.Voice
public import Linglib.Data.Examples.ElkinsRoyerScott2026

/-!
# Elkins, Royer and Scott 2026: directionals and argument structure in Mam

[elkins-royer-scott-2026] observe that in Mam a transitive verb and an underived unaccusative
need a directional, that an unergative never does, and that an antipassive or a passive verb
mostly does not. They sever the verb from both of its arguments. A root is a property of events,
a directional introduces the theme, ⟦DIR⟧ = λx.λe. dir(e) ∧ THEME(e) = x, and the agentive Voice
head introduces the agent, so a clause needs a directional when it has a theme that nothing else
introduces. Three of the four passives of Mam dispense with the directional, and on their
analysis the Voice heads of those passives introduce the theme themselves while binding an agent
or a causer. Each of these heads has two variables, its argument and an implicit argument. The
fourth passive, in *-b'aj*, keeps the directional, and its head binds an agent and introduces
nothing.

The Voice heads of the analysis are Minimalist Voice heads, and their meanings are the library's
denotations of those heads. Passivization is then restricted to roots compatible with an agent
and a theme, and the prediction holds on every example of Elkins, Royer and Scott except those of
*il* 'see'.

## Main definitions

* `ElkinsRoyerScott2026.head`: the Voice head of each voice of the examples.
* `ElkinsRoyerScott2026.dir`: the directional as an introducer of the theme.
* `ElkinsRoyerScott2026.Examples.Example.NeedsDirectional`: a clause has a theme that its Voice
  head does not introduce.

## Main statements

* `ElkinsRoyerScott2026.not_atMostOneVariable_passAgent`: the agentive passive head has two
  variables.
* `ElkinsRoyerScott2026.hasImplicitArgument_head_iff`: a Voice head of the analysis has an
  implicit argument exactly when its voice is a passivization.
* `ElkinsRoyerScott2026.not_passAgent_and_of_agent`: a root incompatible with an agent has no
  passive in *-Vt*.
* `ElkinsRoyerScott2026.exists_passCauser_and_of_agent`: the analysis does not exclude a passive
  in *-j* of a root incompatible with an agent.
* `ElkinsRoyerScott2026.predicted_iff`: the prediction holds on every example but those of *il*
  'see'.

## Implementation notes

The roles are relations, where Elkins, Royer and Scott write them as functions, AGENT(e) = y.
The domain conditions of their passive entries, as in λx.λe: ∃y[y = AGENT(e)]. THEME(e) = x, are
conjuncts, as in the library's denotation of a head with an implicit argument. A head records
which role its implicit argument bears and not the restriction of the passives in *-njtz* and
*-b'aj* to an implicit argument that is not a participant of the speech act, so those two
denotations are defined here and shown to strengthen the denotations of their heads. Elkins,
Royer and Scott adopt the analysis of the antipassive in which no theme is present, while the
library's antipassive voice keeps the initial patient in participant structure as an oblique. The
composition of the extended verb phrase by Event Identification, (38)–(41), is not formalized.

## TODO

Compose the extended verb phrase of (38)–(41), the root, the directional and the agentive head,
once the Voice denotations rest on Event Identification in the composition substrate.

## References

* [elkins-royer-scott-2026]
* [scott-2023]
-/

@[expose] public section

namespace ElkinsRoyerScott2026

open Minimalist.Voice (Head Instruction)
open Interpreter (Domains)
open Examples (Example)

/-! ### The Voice heads -/

/-- AGT, the agentive head of the transitive, the unergative and the antipassive, *-n* (55): it
introduces the agent. -/
def agt : Head := Minimalist.Voice.agentive

/-- PASS.1 of *-Vt* (51a): it introduces the theme and binds an agent. -/
def passAgent : Head :=
  { argument := some .theme, implicitArgument := some .agent, hasD := true, value := .nonActive }

/-- PASS.1 of *-j* and *-njtz* (51b, c): it introduces the theme and binds a causer. -/
def passCauser : Head := { passAgent with implicitArgument := some .causer }

/-- PASS.2 of *-b'aj* (51d): it introduces nothing and binds an agent, the library's passive
head. -/
def passBaj : Head := Minimalist.Voice.passive

/-- UNAC, the null head of the unaccusative (58): it introduces nothing and binds nothing. -/
def unac : Head := Minimalist.Voice.middle

/-- The Voice head of each voice of the examples. -/
def head : Examples.Voice → Head
  | .agentive => agt
  | .passiveVt => passAgent
  | .passiveJ | .passiveNjtz => passCauser
  | .passiveBaj => passBaj
  | .unaccusative => unac

/-- The Mam voice of each passive of the examples. -/
def mamVoice : Examples.Voice → Option _root_.Voice
  | .passiveVt => some Mam.vtPassive
  | .passiveJ => some Mam.jPassive
  | .passiveNjtz => some Mam.njtzPassive
  | .passiveBaj => some Mam.bajPassive
  | .agentive | .unaccusative => none

theorem not_atMostOneVariable_passAgent : ¬ passAgent.AtMostOneVariable := by decide

theorem not_atMostOneVariable_passCauser : ¬ passCauser.AtMostOneVariable := by decide

/-- Every Voice head of the analysis has a specifier exactly when it introduces an argument. -/
theorem dCoherent_head (v : Examples.Voice) : (head v).DCoherent := by
  cases v <;> decide

/-- A Voice head of the analysis has an implicit argument exactly when its voice is a
passivization, the one dimension on which the Minimalist head and the typological voice agree. -/
theorem hasImplicitArgument_head_iff (v : Examples.Voice) :
    (head v).HasImplicitArgument ↔ ∃ w ∈ mamVoice v, w.IsPassivization := by
  cases v <;> decide

/-! ### Denotations -/

section Denotation

variable {M : Domains} (ρ : Instruction → M.entity → M.eventuality → Prop)

theorem denote_agt : agt.denote ρ = ρ .agent := rfl

theorem denote_passAgent :
    passAgent.denote ρ = fun x e ↦ ρ .theme x e ∧ ∃ y, ρ .agent y e := rfl

theorem denote_passCauser :
    passCauser.denote ρ = fun x e ↦ ρ .theme x e ∧ ∃ y, ρ .causer y e := rfl

theorem denote_passBaj : passBaj.denote ρ = fun e ↦ ∃ y, ρ .agent y e := rfl

theorem denote_unac : unac.denote ρ = id := rfl

/-- ⟦DIR⟧ (30): the directional introduces the theme of an event that has the direction `d`. -/
def dir (d : M.eventuality → Prop) (x : M.entity) (e : M.eventuality) : Prop :=
  d e ∧ ρ .theme x e

variable (part : M.entity → Prop)

/-- ⟦-njtz⟧ (51c): the theme of an event with a causer that is not a participant of the speech
act, `part`. -/
def njtz (x : M.entity) (e : M.eventuality) : Prop :=
  ρ .theme x e ∧ ∃ y, ρ .causer y e ∧ ¬ part y

/-- ⟦-b'aj⟧ (51d): an event with an agent that is not a participant of the speech act. -/
def baj (e : M.eventuality) : Prop := ∃ y, ρ .agent y e ∧ ¬ part y

theorem passCauser_of_njtz {x : M.entity} {e : M.eventuality} (h : njtz ρ part x e) :
    passCauser.denote ρ x e :=
  ⟨h.1, h.2.imp fun _ ↦ And.left⟩

theorem passBaj_of_baj {e : M.eventuality} (h : baj ρ part e) : passBaj.denote ρ e :=
  h.imp fun _ ↦ And.left

end Denotation

/-! ### Passivization

A passive verb is its root's property of events met by the passive head's denotation. Only a root
compatible with an agent and a theme has a passive in *-Vt*: an unaccusative root is incompatible
with an agent, and an unergative root with a theme. -/

section Passivization

variable {M : Domains} (ρ : Instruction → M.entity → M.eventuality → Prop)
  {r : M.eventuality → Prop}

/-- The agent the passive head binds is an agent of an event of the root. -/
theorem passAgent_and_iff (x : M.entity) (e : M.eventuality) :
    (passAgent.denote ρ x e ∧ r e) ↔ ρ .theme x e ∧ ∃ y, ρ .agent y e ∧ r e := by
  simp only [denote_passAgent, and_assoc, exists_and_right]

/-- A root incompatible with an agent, as an unaccusative root is, has no passive in *-Vt*. -/
theorem not_passAgent_and_of_agent (hr : ∀ y e, ρ .agent y e → ¬ r e) (x : M.entity)
    (e : M.eventuality) : ¬ (passAgent.denote ρ x e ∧ r e) :=
  fun ⟨⟨_, y, hy⟩, he⟩ ↦ hr y e hy he

/-- A root incompatible with an agent has no passive in *-b'aj*. -/
theorem not_passBaj_and_of_agent (hr : ∀ y e, ρ .agent y e → ¬ r e) (e : M.eventuality) :
    ¬ (passBaj.denote ρ e ∧ r e) :=
  fun ⟨⟨y, hy⟩, he⟩ ↦ hr y e hy he

/-- A root incompatible with a theme, as an unergative root is, has no passive in *-Vt*. -/
theorem not_passAgent_and_of_theme (hr : ∀ x e, ρ .theme x e → ¬ r e) (x : M.entity)
    (e : M.eventuality) : ¬ (passAgent.denote ρ x e ∧ r e) :=
  fun ⟨⟨hx, _⟩, he⟩ ↦ hr x e hx he

/-- A root incompatible with a theme has no passive in *-j* or *-njtz*. -/
theorem not_passCauser_and_of_theme (hr : ∀ x e, ρ .theme x e → ¬ r e) (x : M.entity)
    (e : M.eventuality) : ¬ (passCauser.denote ρ x e ∧ r e) :=
  fun ⟨⟨hx, _⟩, he⟩ ↦ hr x e hx he

/-- A root incompatible with a theme takes no directional that introduces one, so the directional
of an unergative is the lexical directional (34), a property of events alone. -/
theorem not_dir_and_of_theme (hr : ∀ x e, ρ .theme x e → ¬ r e) (d : M.eventuality → Prop)
    (x : M.entity) (e : M.eventuality) : ¬ (dir ρ d x e ∧ r e) :=
  fun ⟨⟨_, hx⟩, he⟩ ↦ hr x e hx he

/-- A root compatible with an agent and a theme, as a transitive root is, has a passive in *-Vt*
at any event of the root with an agent and the theme. -/
theorem passAgent_and_of_agent_theme {x y : M.entity} {e : M.eventuality} (hx : ρ .theme x e)
    (hy : ρ .agent y e) (he : r e) : passAgent.denote ρ x e ∧ r e :=
  ⟨⟨hx, y, hy⟩, he⟩

end Passivization

/-- The analysis does not exclude a passive in *-j* of a root incompatible with an agent: in a
model in which every eventuality has a causer and a theme and none an agent, the passive in *-j*
of a root true of every eventuality is true of one. Elkins, Royer and Scott leave open whether
*tz'aq* 'fall', an unaccusative root that takes a causative, has a passive in *-j*. -/
theorem exists_passCauser_and_of_agent :
    ∃ (M : Domains) (ρ : Instruction → M.entity → M.eventuality → Prop)
      (r : M.eventuality → Prop), (∀ y e, ρ .agent y e → ¬ r e) ∧
        ∃ x e, passCauser.denote ρ x e ∧ r e :=
  ⟨{ entity := Unit }, fun i _ _ ↦ i ≠ .agent, fun _ ↦ True, fun _ _ h _ ↦ h rfl, (), (),
    ⟨nofun, (), nofun⟩, trivial⟩

/-! ### The prediction on the examples -/

/-- The clause types with a theme: the transitive, the unaccusative and the passive. The
unergative has none, and so has the antipassive, on the analysis Elkins, Royer and Scott adopt. -/
def HasTheme : Examples.Construction → Prop
  | .transitive | .unaccusative | .passive => True
  | .unergative | .antipassive => False

instance : DecidablePred HasTheme := fun c ↦ by cases c <;> unfold HasTheme <;> infer_instance

/-- An example needs a directional when its clause has a theme that its Voice head does not
introduce. -/
def _root_.ElkinsRoyerScott2026.Examples.Example.NeedsDirectional (x : Example) : Prop :=
  ∃ c ∈ x.construction, HasTheme c ∧ ∀ v ∈ x.voice, (head v).argument ≠ some .theme

instance (x : Example) : Decidable x.NeedsDirectional :=
  inferInstanceAs (Decidable (∃ c ∈ x.construction, _))

/-- The prediction: an example is acceptable exactly when it has a directional or needs none. -/
def Predicted (x : Example) : Prop :=
  x.datum.judgment = .acceptable ↔ x.directional = some .present ∨ ¬ x.NeedsDirectional

instance : DecidablePred Predicted := fun _ ↦ inferInstanceAs (Decidable (_ ↔ _))

/-- The prediction holds on every example but the two of *il* 'see', which never takes a
directional, a root Elkins, Royer and Scott set aside as idiosyncratic. -/
theorem predicted_iff (x : Example) : Predicted x ↔ x ∉ [.ex_15, .ex_15_dir] := by
  cases x <;> decide +kernel

end ElkinsRoyerScott2026
