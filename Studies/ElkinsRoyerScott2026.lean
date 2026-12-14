/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.Verbal.Voice.Denotation
public import Linglib.Languages.Mayan.Mam.Verbs
public import Linglib.Data.Examples.ElkinsRoyerScott2026

/-!
# Elkins, Royer and Scott 2026: directionals and argument structure in Mam

[elkins-royer-scott-2026] observe that in Mam a transitive verb and an underived unaccusative
need a directional, that an unergative never does, and that an antipassive or a passive verb
mostly does not. They sever the verb from both of its arguments. A root is a property of events,
a directional introduces the theme, ⟦DIR⟧ = λx.λe. dir(e) ∧ THEME(e) = x, and the agentive Voice
head introduces the agent, so a clause needs a directional when it has a theme that nothing else
introduces. The one exception is the root *il* 'see', whose lexical entry already includes its
theme. Of the four passives they discuss, three dispense with the directional, and on their
analysis the Voice heads of those passives introduce the theme in their specifier while binding
an agent or a causer. Each of these heads has two variables, its argument and an implicit
argument. The fourth passive, in *-b'aj*, keeps the directional, and its head binds an agent and
introduces nothing.

The Voice heads of the analysis are Minimalist Voice heads, and their meanings are the library's
denotations of those heads. A passive in *-Vt* is then confined to roots compatible with an agent
and a theme, while nothing in the analysis confines a passive in *-j* to roots compatible with an
agent. Over the recorded examples the prediction fails only where a directional is added to *il*,
a ban that Elkins, Royer and Scott leave unexplained.

## Main definitions

* `ElkinsRoyerScott2026.head`: the Voice head of each voice of the examples.
* `ElkinsRoyerScott2026.Compatible`: some event of a root has a participant in a role.
* `ElkinsRoyerScott2026.Examples.Example.NeedsDirectional`: a clause has a theme that neither its
  Voice head nor its root introduces.

## Main statements

* `ElkinsRoyerScott2026.not_atMostOneVariable_passAgent`: the agentive passive head has two
  variables.
* `ElkinsRoyerScott2026.compatible_of_denote_passAgent`: a root with a passive in *-Vt* is
  compatible with an agent and a theme.
* `ElkinsRoyerScott2026.exists_denote_passCauser_and_not_compatible_agent`: a root incompatible
  with an agent may have a passive in *-j*.
* `ElkinsRoyerScott2026.predicted_iff`: the prediction holds on every recorded example but one.

## Implementation notes

The roles are relations, where Elkins, Royer and Scott write them as functions, AGENT(e) = y.
The domain conditions of their passive entries, as in λx.λe: ∃y[y = AGENT(e)]. THEME(e) = x, are
conjuncts, as in the library's denotation of a head with an implicit argument. A head records
which role its implicit argument bears and not the restriction of the passives in *-njtz* and
*-b'aj* to an implicit argument that is not a participant of the speech act, so those two
denotations are defined here and shown to strengthen the denotations of their heads. Elkins,
Royer and Scott adopt the analysis of the antipassive in which no theme is present, while the
library's antipassive voice keeps the initial patient in participant structure as an oblique. The
root of an example is read off the morphemes of its glossed words.

## TODO

State the composition of the passive heads with the verb phrase, by Event Identification for the
heads that introduce the theme and by predicate modification for *-b'aj* (fn. 16), and the
extended verb phrase of (38)–(41), from the composition rules of the Voice denotations.

## References

* [elkins-royer-scott-2026]
* [scott-2023]
* [chomsky-2001]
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

/-- PASS.1 of *-Vt* (51a): it introduces the theme in its specifier (52) and binds an agent. -/
def passAgent : Head :=
  { argument := some .theme, implicitArgument := some .agent, hasD := true, value := .nonActive }

/-- PASS.1 of *-j* and *-njtz* (51b, c): it introduces the theme in its specifier and binds a
causer. -/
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

theorem not_atMostOneVariable_passAgent : ¬ passAgent.AtMostOneVariable := by decide

theorem not_atMostOneVariable_passCauser : ¬ passCauser.AtMostOneVariable := by decide

/-- Every Voice head of the analysis has a specifier exactly when it introduces an argument. -/
theorem dCoherent_head (v : Examples.Voice) : (head v).DCoherent := by
  cases v <;> decide

/-- The passive heads that introduce the theme are phase heads by the library's criterion, a
θ-role assigned to a specifier, which does not read the voice, although [chomsky-2001]'s v* is
the head of a verb with an external argument and these heads have none. -/
theorem isPhasal_passAgent : passAgent.IsPhasal := by decide

theorem isPhasal_passCauser : passCauser.IsPhasal := by decide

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

theorem denote_passCauser_of_njtz {x : M.entity} {e : M.eventuality} (h : njtz ρ part x e) :
    passCauser.denote ρ x e :=
  ⟨h.1, h.2.imp fun _ ↦ And.left⟩

theorem denote_passBaj_of_baj {e : M.eventuality} (h : baj ρ part e) : passBaj.denote ρ e :=
  h.imp fun _ ↦ And.left

end Denotation

/-! ### Passivization

A passive verb is its root's property of events met by the passive head's denotation. Only a root
compatible with an agent and a theme has a passive in *-Vt* (p. 29): an unaccusative root is
incompatible with an agent, and an unergative root with a theme. -/

section Passivization

variable {M : Domains} (ρ : Instruction → M.entity → M.eventuality → Prop)
  {r : M.eventuality → Prop}

/-- A root is compatible with a role when some event of the root has a participant in that
role. -/
def Compatible (r : M.eventuality → Prop) (i : Instruction) : Prop := ∃ x e, ρ i x e ∧ r e

/-- A root with a passive in *-Vt* is compatible with an agent and a theme. -/
theorem compatible_of_denote_passAgent (h : ∃ x e, passAgent.denote ρ x e ∧ r e) :
    Compatible ρ r .agent ∧ Compatible ρ r .theme :=
  let ⟨x, e, ⟨hx, y, hy⟩, he⟩ := h
  ⟨⟨y, e, hy, he⟩, ⟨x, e, hx, he⟩⟩

/-- A root with a passive in *-j* or *-njtz* is compatible with a causer and a theme. -/
theorem compatible_of_denote_passCauser (h : ∃ x e, passCauser.denote ρ x e ∧ r e) :
    Compatible ρ r .causer ∧ Compatible ρ r .theme :=
  let ⟨x, e, ⟨hx, y, hy⟩, he⟩ := h
  ⟨⟨y, e, hy, he⟩, ⟨x, e, hx, he⟩⟩

/-- A root with a passive in *-b'aj* is compatible with an agent. -/
theorem compatible_agent_of_denote_passBaj (h : ∃ e, passBaj.denote ρ e ∧ r e) :
    Compatible ρ r .agent :=
  let ⟨e, ⟨y, hy⟩, he⟩ := h
  ⟨y, e, hy, he⟩

/-- A root that takes a directional introducing a theme is compatible with a theme, so the
directional of an unergative is the lexical directional (34), a property of events alone. -/
theorem compatible_theme_of_dir {d : M.eventuality → Prop} (h : ∃ x e, dir ρ d x e ∧ r e) :
    Compatible ρ r .theme :=
  let ⟨x, e, ⟨_, hx⟩, he⟩ := h
  ⟨x, e, hx, he⟩

end Passivization

/-- A root incompatible with an agent may have a passive in *-j*: in a model in which every
eventuality has a causer and a theme and none has an agent, the root true of every eventuality
has one. Elkins, Royer and Scott leave open whether *tz'aq* 'fall', an unaccusative root that
takes a causative, has a passive in *-j* (fn. 17). -/
theorem exists_denote_passCauser_and_not_compatible_agent :
    ∃ (M : Domains) (ρ : Instruction → M.entity → M.eventuality → Prop)
      (r : M.eventuality → Prop),
        (∃ x e, passCauser.denote ρ x e ∧ r e) ∧ ¬ Compatible ρ r .agent :=
  ⟨{ entity := Unit }, fun i _ _ ↦ i ≠ .agent, fun _ ↦ True,
    ⟨(), (), ⟨nofun, (), nofun⟩, trivial⟩, fun ⟨_, _, h, _⟩ ↦ h rfl⟩

/-! ### The prediction on the examples -/

/-- The clause types with a theme: the transitive, the unaccusative and the passive. The
unergative has none, and so has the antipassive, on the analysis Elkins, Royer and Scott
adopt. -/
def HasTheme (c : Examples.Construction) : Prop :=
  c = .transitive ∨ c = .unaccusative ∨ c = .passive

instance : DecidablePred HasTheme := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

namespace Examples.Example

/-- An example has the root of `v` when a morpheme of one of its glossed words has the form
of `v`. -/
def HasRoot (x : Example) (v : Verb) : Prop :=
  ∃ w ∈ x.datum.glossedWords, ∃ m ∈ w.glossedMorphemes, m.morpheme = v.form.toList

instance (x : Example) (v : Verb) : Decidable (x.HasRoot v) :=
  inferInstanceAs (Decidable (∃ w ∈ x.datum.glossedWords, _))

/-- An example needs a directional when its clause has a theme that neither its Voice head nor
its root introduces. The root *il* 'see' is the one root whose entry includes its theme (43). -/
def NeedsDirectional (x : Example) : Prop :=
  ∃ c ∈ x.construction, HasTheme c ∧ (∀ v ∈ x.voice, (head v).argument ≠ some .theme) ∧
    ¬ x.HasRoot Mam.Verbs.il

instance (x : Example) : Decidable x.NeedsDirectional :=
  inferInstanceAs (Decidable (∃ c ∈ x.construction, _))

/-- The prediction: an example is acceptable exactly when it has a directional or needs none. -/
def Predicted (x : Example) : Prop :=
  x.datum.judgment = .acceptable ↔ x.directional = some .present ∨ ¬ x.NeedsDirectional

instance : DecidablePred Predicted := fun _ ↦ inferInstanceAs (Decidable (_ ↔ _))

end Examples.Example

/-- The prediction holds on every recorded example but the one that adds a directional to *il*
'see'. The analysis predicts that *il* needs no directional, and why it cannot take one is left
unexplained. -/
theorem predicted_iff (x : Example) : x.Predicted ↔ x ≠ .ex_15_dir := by
  cases x <;> decide +kernel

end ElkinsRoyerScott2026
