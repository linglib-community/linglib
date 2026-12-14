/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.Verbal.Voice.Basic
public import Linglib.Semantics.ArgumentStructure.EventIdentification
public import Linglib.Semantics.Composition.Rules
public import Linglib.Semantics.Composition.Mode
public import Linglib.Semantics.Composition.Sorts

/-!
# The denotation of Voice

Every Voice head has a semantic type and a denotation, read off its variables. A head with an
argument denotes the relation its instruction names between the individual it introduces and an
eventuality, of type `⟨e,⟨v,t⟩⟩`. If the head also binds an implicit argument, the relation is
conjoined at the eventuality with the existential closure of the implicit argument. A head with
only an implicit argument, the passive, denotes that closure, a predicate of eventualities of
type `⟨v,t⟩`. Expletive Voice adds no semantics to the verb phrase it combines with and denotes
the identity on predicates of eventualities. The relations are a model's, one per instruction, so
a study that interprets a Minimalist object supplies the model, not the head's meaning.

If the verb phrase denotes a predicate of eventualities, the one rule that applies to a head
with an argument is [Event Identification](##Minimalist.Voice.binary_thematic), which [adds its
argument](##Minimalist.Voice.funMap_thematic). The one rule that applies to the passive head is
[Predicate Modification](##Minimalist.Voice.binary_implicit), and the one rule that applies to an
expletive head is [Functional Application](##Minimalist.Voice.binary_expletive). In none of these
compositions is the external argument an argument of the verb.

## References

* [kratzer-1996]
* [alexiadou-anagnostopoulou-schaefer-2015]
-/

@[expose] public section

namespace Minimalist.Voice

open ManySorted Interpreter ArgumentStructure

/-- The semantic type of a Voice head with the given argument and implicit argument. -/
def tyOf : Option Instruction → Option Instruction → Ty Base
  | some _, _ => .evt
  | none, some _ => .vt
  | none, none => .vt ⇒ .vt

variable {M : Domains} (ρ : Instruction → M.entity → M.eventuality → Prop)

/-- The denotation of a Voice head with the given argument and implicit argument, in a model `ρ`
of the instructions. -/
def valOf : (a b : Option Instruction) → (tyOf a b).Dom M.Dom
  | some i, none => ρ i
  | some i, some j => fun x e ↦ ρ i x e ∧ ∃ y, ρ j y e
  | none, some j => fun e ↦ ∃ y, ρ j y e
  | none, none => id

/-- The semantic type of a Voice head: `⟨e,⟨v,t⟩⟩` with an argument, `⟨v,t⟩` with only an
implicit argument, and `⟨⟨v,t⟩,⟨v,t⟩⟩` for expletive Voice. -/
def Head.ty (h : Head) : Ty Base := tyOf h.argument h.implicitArgument

/-- A Voice head with an argument of instruction `i` denotes the model's relation `ρ i`, conjoined
with `λe. ∃y, ρ j y e` when it binds an implicit argument of instruction `j`; a head with only an
implicit argument denotes that existential closure; expletive Voice denotes the identity
([alexiadou-anagnostopoulou-schaefer-2015]). -/
def Head.denote (h : Head) : h.ty.Dom M.Dom := valOf ρ h.argument h.implicitArgument

/-- The rules by which a Voice head composes with its verb phrase: Functional Application,
Predicate Modification, and Event Identification of a relation of individuals to eventualities
with a predicate of eventualities ([kratzer-1996]). -/
abbrev grammar : ManySorted.Language (Ty Base) :=
  (application.sum predicateModification).sum (eventIdentification .e .v)

/-- A head with an argument and a predicate of eventualities combine by Event Identification and
no other rule. -/
theorem binary_thematic (i : Instruction) (j : Option Instruction) :
    (typeDriven grammar).binary () (tyOf (some i) j) .vt = [⟨.evt, .inr .left⟩] :=
  rfl

/-- Event Identification gives the head's relation conjoined with the verb phrase's predicate at
the eventuality, the individual left open. -/
theorem funMap_thematic (i : Instruction) (P : M.eventuality → Prop) :
    EventIdentification.eval M.Dom (.left (x := .e) (s := .v))
      (valOf ρ (some i) none) P = eventIdentification (ρ i) P :=
  rfl

/-- A head with only an implicit argument and a predicate of eventualities combine by Predicate
Modification and no other rule. -/
theorem binary_implicit (j : Instruction) :
    (typeDriven grammar).binary () (tyOf none (some j)) .vt = [⟨.vt, .inl (.inr .pm)⟩] :=
  rfl

/-- An expletive head takes a predicate of eventualities by Functional Application and no other
rule. -/
theorem binary_expletive :
    (typeDriven grammar).binary () (tyOf none none) .vt = [⟨.vt, .inl (.inl .fa)⟩] :=
  rfl

end Minimalist.Voice
