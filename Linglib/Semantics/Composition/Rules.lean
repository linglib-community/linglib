module

public import Linglib.Semantics.Composition.Effect
public import Linglib.Semantics.Composition.Basic
public import Linglib.Semantics.ArgumentStructure.EventIdentification
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# The basic rules of composition

Three rules combine sisters without effects. *Functional Application* applies one sister to the
other, in either order, as in *Mary smokes*. *Predicate Modification* intersects two predicates of
one type, as in *gray cat*. Kratzer's *Event Identification* combines a relation of individuals to
events with a predicate of events. Each is a language over the types, with a structure on the
domains of the types and the list of the rules that apply to two types.

In an intensional semantics a predicate may take a world or a situation after its individual
argument, and *gray cat* is the intersection of two such predicates at each individual and
situation. *Generalized Predicate Modification* conjoins two functions of one type whenever the
type is *conjoinable*, that is, ends in `t`, by the pointwise meet on its domain. At a type of
predicates it is Predicate Modification.

## Main results

* `Interpreter.GeneralizedPredicateModification.eval_eq_predicateModification`: at a type of
  predicates the general rule is predicate modification.
* `Interpreter.length_binaryRules_application_sum_predicateModification_le_one`: no two of
  application and predicate modification apply to the same daughters.

## Main definitions

* `Interpreter.Application`, `Interpreter.application`: functional application.
* `Interpreter.PredicateModification`, `Interpreter.predicateModification`: predicate modification.
* `Interpreter.Ty.Conjoinable`: the types that end in `t`.
* `Interpreter.GeneralizedPredicateModification`,
  `Interpreter.generalizedPredicateModification`: predicate modification at the conjoinable types.
* `Interpreter.EventIdentification`, `Interpreter.eventIdentification`: event identification, whose
  meaning is `ArgumentStructure.eventIdentification`.

## References

* [heim-kratzer-1998]
* [partee-rooth-1983]
* [kratzer-1996]
* [bumford-charlow-2026]
-/

@[expose] public section

open ManySorted

namespace Interpreter

variable {B : Type}

/-- Functional application, forward and backward. -/
inductive Application : Ty B → Ty B → Ty B → Type
  /-- Forward application. -/
  | fa {a b : Ty B} : Application (a ⇒ b) a b
  /-- Backward application. -/
  | ba {a b : Ty B} : Application a (a ⇒ b) b

/-- Predicate modification, the conjunction of two predicates of one type. -/
inductive PredicateModification : Ty B → Ty B → Ty B → Type
  /-- Predicate modification. -/
  | pm {a : Ty B} : PredicateModification (a ⇒ .t) (a ⇒ .t) (a ⇒ .t)

/-- The meaning of application. -/
@[simp] def Application.eval (D : B → Type) :
    {l r u : Ty B} → Application l r u → l.Dom D → r.Dom D → u.Dom D
  | _, _, _, .fa, f, x => f x
  | _, _, _, .ba, x, f => f x

/-- The meaning of predicate modification, the intersective modifier that the first predicate is
applied to the second. -/
@[simp] def PredicateModification.eval (D : B → Type) :
    {l r u : Ty B} → PredicateModification l r u → l.Dom D → r.Dom D → u.Dom D
  | _, _, _, @PredicateModification.pm _ a, p, q =>
    Modifier.intersective (α := a.Dom D → Prop) p q

/-- Whichever daughter is a function of the other's type applies to it. -/
def Application.rules [DecidableEq B] (l r : Ty B) : List (Σ u, Application l r u) :=
  (match l with
    | .fn a b => if h : a = r then [⟨b, h ▸ .fa⟩] else []
    | _ => []) ++
  match r with
    | .fn a b => if h : a = l then [⟨b, h ▸ .ba⟩] else []
    | _ => []

theorem Application.mem_rules [DecidableEq B] {l r u : Ty B} (m : Application l r u) :
    ⟨u, m⟩ ∈ Application.rules l r := by
  cases m <;> simp [Application.rules]

/-- Two predicates of one type are conjoined. -/
def PredicateModification.rules [DecidableEq B] (l r : Ty B) :
    List (Σ u, PredicateModification l r u) :=
  match l with
  | .fn a .t => if h : r = (a ⇒ .t) then [⟨a ⇒ .t, by subst h; exact .pm⟩] else []
  | _ => []

theorem PredicateModification.mem_rules [DecidableEq B] {l r u : Ty B}
    (m : PredicateModification l r u) : ⟨u, m⟩ ∈ PredicateModification.rules l r := by
  cases m; simp [PredicateModification.rules]

/-- Functional Application, as a language over the types. -/
@[reducible] def application : Language (Ty B) := .mk₂ (fun _ _ ↦ PEmpty) Application

/-- Predicate Modification, as a language over the types. -/
@[reducible] def predicateModification : Language (Ty B) :=
  .mk₂ (fun _ _ ↦ PEmpty) PredicateModification

instance (D : B → Type) : (application (B := B)).Structure (Ty.Dom D) :=
  .mk₂ nofun (Application.eval D)

instance (D : B → Type) : (predicateModification (B := B)).Structure (Ty.Dom D) :=
  .mk₂ nofun (PredicateModification.eval D)

instance [DecidableEq B] : (application (B := B)).LocallyFinite :=
  .mk₂ (fun _ ↦ []) Application.rules nofun Application.mem_rules

instance [DecidableEq B] : (predicateModification (B := B)).LocallyFinite :=
  .mk₂ (fun _ ↦ []) PredicateModification.rules nofun PredicateModification.mem_rules

@[simp] theorem symbols_application [DecidableEq B] (l r : Ty B) :
    Language.LocallyFinite.symbols (L := application) (.prod (.of l) (.of r)) =
      Application.rules l r := rfl

@[simp] theorem symbols_application_of [DecidableEq B] (a : Ty B) :
    Language.LocallyFinite.symbols (L := application) (.of a) = [] := rfl

@[simp] theorem symbols_predicateModification_of [DecidableEq B] (a : Ty B) :
    Language.LocallyFinite.symbols (L := predicateModification) (.of a) = [] := rfl

@[simp] theorem symbols_predicateModification [DecidableEq B] (l r : Ty B) :
    Language.LocallyFinite.symbols (L := predicateModification) (.prod (.of l) (.of r)) =
      PredicateModification.rules l r := rfl

theorem Ty.ne_fn_self (a b : Ty B) : a ≠ (a ⇒ b) := fun h ↦ by
  have := congrArg Ty.size h
  simp only [Ty.size] at this
  omega

theorem Ty.ne_fn_fn_self (a b c d : Ty B) (h : a = (c ⇒ d)) : c ≠ (a ⇒ b) := fun h' ↦ by
  have := congrArg Ty.size h
  have := congrArg Ty.size h'
  simp only [Ty.size] at *
  omega

/-- At most one rule of application and predicate modification applies to two types: a type is
not a function of itself, nor of a function of itself. -/
theorem length_binaryRules_application_sum_predicateModification_le_one [DecidableEq B]
    (l r : Ty B) :
    (Language.LocallyFinite.binaryRules (L := application.sum predicateModification)
      l r).length ≤ 1 := by
  simp only [Language.LocallyFinite.symbols_sum, symbols_application,
    symbols_predicateModification, Application.rules, PredicateModification.rules,
    List.length_append, List.length_map]
  rcases l with _ | _ | ⟨a, b⟩ | _ <;> rcases r with _ | _ | ⟨c, d⟩ | _ <;>
    (try rcases b with _ | _ | _ | _) <;> simp <;> split_ifs <;> simp <;>
    first
    | exact Ty.ne_fn_fn_self _ _ _ _ (by assumption) (by assumption)
    | (obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact Ty.ne_fn_self _ _ (by assumption))

/-! ### The rule for given daughters -/

section Selection

private theorem Ty.ne_fn_fn (a b c : Ty B) : a ≠ ((a ⇒ b) ⇒ c) := fun h ↦ by
  have := congrArg Ty.size h
  simp only [Ty.size] at this
  omega

private theorem Ty.fn_ne_self (a b : Ty B) : (a ⇒ b) ≠ a := (Ty.ne_fn_self a b).symm

variable [DecidableEq B]

/-- A function and its argument combine by forward application alone. -/
@[simp] theorem Application.rules_fa (a b : Ty B) :
    Application.rules (a ⇒ b) a = [⟨b, .fa⟩] := by
  cases a <;> simp [Application.rules, Ty.ne_fn_fn]

/-- An argument and its function combine by backward application alone. -/
@[simp] theorem Application.rules_ba (a b : Ty B) :
    Application.rules a (a ⇒ b) = [⟨b, .ba⟩] := by
  cases a <;> simp [Application.rules, Ty.ne_fn_fn]

/-- Two predicates of one type do not apply to one another. -/
@[simp] theorem Application.rules_self (a : Ty B) :
    Application.rules (a ⇒ .t) (a ⇒ .t) = [] := by
  simp [Application.rules, Ty.ne_fn_self]

/-- Two predicates of one type combine by predicate modification. -/
@[simp] theorem PredicateModification.rules_self (a : Ty B) :
    PredicateModification.rules (a ⇒ .t) (a ⇒ .t) = [⟨a ⇒ .t, .pm⟩] := by
  simp [PredicateModification.rules]

/-- A function and its argument are not two predicates of one type. -/
@[simp] theorem PredicateModification.rules_fn_left (a b : Ty B) :
    PredicateModification.rules (a ⇒ b) a = [] := by
  rcases b with _ | _ | _ | _ <;> simp [PredicateModification.rules, Ty.ne_fn_self]

@[simp] theorem PredicateModification.rules_fn_right (a b : Ty B) :
    PredicateModification.rules a (a ⇒ b) = [] := by
  rcases a with _ | _ | ⟨a', _ | _ | _ | _⟩ | _ <;>
    simp [PredicateModification.rules, Ty.fn_ne_self]

end Selection

/-! ### Modification at the conjoinable types -/

/-- A type is conjoinable when it ends in `t` ([partee-rooth-1983]). -/
def Ty.Conjoinable : Ty B → Prop
  | .t => True
  | .fn _ b => b.Conjoinable
  | .comp (.R _) b => b.Conjoinable
  | .base _ | .comp .S _ | .comp (.W _) _ | .comp (.C _) _ | .comp .M _ => False

instance Ty.decidableConjoinable : DecidablePred (Ty.Conjoinable (B := B))
  | .t => .isTrue trivial
  | .fn _ b => Ty.decidableConjoinable b
  | .comp (.R _) b => Ty.decidableConjoinable b
  | .base _ | .comp .S _ | .comp (.W _) _ | .comp (.C _) _ | .comp .M _ => .isFalse id

/-- The domain of a conjoinable type carries the pointwise complete Boolean algebra
([partee-rooth-1983]). -/
@[instance_reducible]
def Ty.Dom.completeBooleanAlgebra (D : B → Type) :
    (ty : Ty B) → ty.Conjoinable → CompleteBooleanAlgebra (ty.Dom D)
  | .t, _ => inferInstanceAs (CompleteBooleanAlgebra Prop)
  | .fn _ b, h => letI := completeBooleanAlgebra D b h; inferInstance
  | .comp (.R _) b, h => letI := completeBooleanAlgebra D b h; inferInstance
  | .base _, h | .comp .S _, h | .comp (.W _) _, h | .comp (.C _) _, h | .comp .M _, h => h.elim

/-- Generalized predicate modification, the conjunction of two functions of one conjoinable
type. -/
inductive GeneralizedPredicateModification : Ty B → Ty B → Ty B → Type
  /-- Generalized predicate modification. -/
  | pm {a b : Ty B} (h : b.Conjoinable) :
    GeneralizedPredicateModification (a ⇒ b) (a ⇒ b) (a ⇒ b)

/-- The meaning of generalized predicate modification, the pointwise meet. -/
def GeneralizedPredicateModification.eval (D : B → Type) : {l r u : Ty B} →
    GeneralizedPredicateModification l r u → l.Dom D → r.Dom D → u.Dom D
  | _, _, _, @pm _ _ b h, p, q => letI := Ty.Dom.completeBooleanAlgebra D b h; fun x ↦ p x ⊓ q x

/-- At a type of predicates the general rule is predicate modification. -/
theorem GeneralizedPredicateModification.eval_eq_predicateModification (D : B → Type) {a : Ty B}
    (p q : (a ⇒ .t).Dom D) : eval D (.pm (a := a) (b := .t) trivial) p q =
      PredicateModification.eval D .pm p q := rfl

/-- Two functions of one conjoinable type are conjoined. -/
def GeneralizedPredicateModification.rules [DecidableEq B] (l r : Ty B) :
    List (Σ u, GeneralizedPredicateModification l r u) :=
  match l with
  | .fn a b =>
    if h : r = (a ⇒ b) ∧ b.Conjoinable then
      [⟨a ⇒ b, by obtain ⟨rfl, h⟩ := h; exact .pm h⟩]
    else []
  | _ => []

theorem GeneralizedPredicateModification.mem_rules [DecidableEq B] {l r u : Ty B}
    (m : GeneralizedPredicateModification l r u) :
    ⟨u, m⟩ ∈ GeneralizedPredicateModification.rules l r := by
  cases m with
  | pm h => simp [GeneralizedPredicateModification.rules, h]

/-- Generalized Predicate Modification, as a language over the types. -/
@[reducible] def generalizedPredicateModification : Language (Ty B) :=
  .mk₂ (fun _ _ ↦ PEmpty) GeneralizedPredicateModification

instance (D : B → Type) : (generalizedPredicateModification (B := B)).Structure (Ty.Dom D) :=
  .mk₂ nofun (GeneralizedPredicateModification.eval D)

instance [DecidableEq B] : (generalizedPredicateModification (B := B)).LocallyFinite :=
  .mk₂ (fun _ ↦ []) GeneralizedPredicateModification.rules nofun
    GeneralizedPredicateModification.mem_rules

@[simp] theorem symbols_generalizedPredicateModification [DecidableEq B] (l r : Ty B) :
    Language.LocallyFinite.symbols (L := generalizedPredicateModification)
      (.prod (.of l) (.of r)) = GeneralizedPredicateModification.rules l r := rfl

/-- At most one rule of application and generalized predicate modification applies to two types. -/
theorem length_binaryRules_application_sum_generalizedPredicateModification_le_one
    [DecidableEq B] (l r : Ty B) :
    (Language.LocallyFinite.binaryRules (L := application.sum generalizedPredicateModification)
      l r).length ≤ 1 := by
  simp only [Language.LocallyFinite.symbols_sum, symbols_application,
    symbols_generalizedPredicateModification, Application.rules,
    GeneralizedPredicateModification.rules, List.length_append, List.length_map]
  rcases l with _ | _ | ⟨a, b⟩ | _ <;> rcases r with _ | _ | ⟨c, d⟩ | _ <;> simp <;>
    split_ifs <;> simp <;>
    first
    | exact Ty.ne_fn_fn_self _ _ _ _ (by assumption) (by assumption)
    | (obtain ⟨⟨rfl, rfl⟩, _⟩ := ‹_ ∧ _›; exact Ty.ne_fn_self _ _ (by assumption))

section Selection

variable [DecidableEq B]

/-- Two functions of one conjoinable type combine by generalized predicate modification. -/
@[simp] theorem GeneralizedPredicateModification.rules_self {a b : Ty B} (h : b.Conjoinable) :
    GeneralizedPredicateModification.rules (a ⇒ b) (a ⇒ b) = [⟨a ⇒ b, .pm h⟩] := by
  simp [GeneralizedPredicateModification.rules, h]

/-- A function and its argument are not two functions of one type. -/
@[simp] theorem GeneralizedPredicateModification.rules_fn_left (a b : Ty B) :
    GeneralizedPredicateModification.rules (a ⇒ b) a = [] := by
  simp [GeneralizedPredicateModification.rules, Ty.ne_fn_self]

@[simp] theorem GeneralizedPredicateModification.rules_fn_right (a b : Ty B) :
    GeneralizedPredicateModification.rules a (a ⇒ b) = [] := by
  cases a <;> simp [GeneralizedPredicateModification.rules, Ty.fn_ne_self]

/-- Two functions of one type do not apply to one another. -/
theorem Application.rules_fn_self (a b : Ty B) : Application.rules (a ⇒ b) (a ⇒ b) = [] := by
  simp [Application.rules, Ty.ne_fn_self]

end Selection

/-- Event identification, for individuals of type `x` and events of type `s`: a relation of
individuals to events and a predicate of events are conjoined at the event. -/
inductive EventIdentification (x s : Ty B) : Ty B → Ty B → Ty B → Type
  /-- Event identification, the relation on the left. -/
  | left : EventIdentification x s (x ⇒ s ⇒ .t) (s ⇒ .t) (x ⇒ s ⇒ .t)
  /-- Event identification, the relation on the right. -/
  | right : EventIdentification x s (s ⇒ .t) (x ⇒ s ⇒ .t) (x ⇒ s ⇒ .t)

/-- The meaning of event identification. -/
def EventIdentification.eval (D : B → Type) {x s : Ty B} :
    {l r u : Ty B} → EventIdentification x s l r u → l.Dom D → r.Dom D → u.Dom D
  | _, _, _, .left, f, g => ArgumentStructure.eventIdentification f g
  | _, _, _, .right, g, f => ArgumentStructure.eventIdentification f g

/-- A relation of individuals to events is identified with a predicate of events, in either
order. -/
def EventIdentification.rules [DecidableEq B] (x s l r : Ty B) :
    List (Σ u, EventIdentification x s l r u) :=
  (if h : l = (x ⇒ s ⇒ .t) ∧ r = (s ⇒ .t) then
    [⟨x ⇒ s ⇒ .t, by obtain ⟨rfl, rfl⟩ := h; exact .left⟩]
  else []) ++
  if h : l = (s ⇒ .t) ∧ r = (x ⇒ s ⇒ .t) then
    [⟨x ⇒ s ⇒ .t, by obtain ⟨rfl, rfl⟩ := h; exact .right⟩]
  else []

theorem EventIdentification.mem_rules [DecidableEq B] {x s l r u : Ty B}
    (m : EventIdentification x s l r u) : ⟨u, m⟩ ∈ EventIdentification.rules x s l r := by
  cases m <;> simp [EventIdentification.rules]

/-- Event Identification, as a language over the types. -/
@[reducible] def eventIdentification (x s : Ty B) : Language (Ty B) :=
  .mk₂ (fun _ _ ↦ PEmpty) (EventIdentification x s)

instance (x s : Ty B) (D : B → Type) : (eventIdentification x s).Structure (Ty.Dom D) :=
  .mk₂ nofun (EventIdentification.eval D)

instance [DecidableEq B] (x s : Ty B) : (eventIdentification x s).LocallyFinite :=
  .mk₂ (fun _ ↦ []) (EventIdentification.rules x s) nofun EventIdentification.mem_rules

@[simp] theorem symbols_eventIdentification [DecidableEq B] (x s l r : Ty B) :
    Language.LocallyFinite.symbols (L := eventIdentification x s) (.prod (.of l) (.of r)) =
      EventIdentification.rules x s l r := rfl

end Interpreter
