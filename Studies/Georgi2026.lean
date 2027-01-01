module

public import Linglib.Core.ModelTheory.ManySorted.Semantics
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.ModelTheory.Semantics

/-!
# Georgi (2026): Variables and general compositionality

The linguistic context of an occurrence of an expression is what remains of the larger expression
when the occurrence is removed. In $∃xFx$, $∃xFy$, and $∃yFx$, the last variable of the first has
the same context as that of the second, and not as that of the third. An austere context records
only the rules and argument places on the way to the occurrence, so it does not tell the first from
the third.

Here the context of a part of a first-order formula is given by the sequence of variables that the
quantifiers above it bind. An expression in the context of $n$ variables denotes an $n$-place
function: a bound variable denotes the projection to the last place where it stands in the
sequence, a free variable or a constant denotes a constant function, and a quantifier removes the
last argument. No assignment of values to variables is shifted.

Each syntactic rule denotes one function on values, the same in every context, so this semantics is
generally compositional. At the empty sequence it gives a formula the truth conditions of Tarski's
semantics. The bound variables of a formula serve only to say which argument
is meant: in a context of $n$ variables, a formula denotes what the corresponding formula of mathlib
with $n$ indexed variables does, so alphabetic variants are synonymous. A variable of the
context that does not occur in a formula can be replaced by another without effect.

If atomic formulas are made false wherever a given variable is bound, the last property is lost. The
resulting semantics is compositional within each context and not across contexts, and it is made
generally compositional by adding the context to the value of an expression.

## Implementation notes

The linguistic context `c_L` is a function on `Fin n`, as the values of indexed variables are in
mathlib, and the partial assignment `c_G` is a function to `Option D`. An `n`-place function is a
function of a tuple. Values carry their number of places, and an undefined expression has the value
`none`.

The variable after a quantifier is an argument of the quantifier rule, in a context of a type of its
own where nothing has a value. If it were evaluated in the context of the quantified formula, the
formulas $∃xφ$ and $∃zψ$ would have different parts at that place, and general compositionality
would not make alphabetic variants synonymous. A variable is turned into a term by a rule.

The source gives the atomic formulas of the altered semantics the identity function on the domain
as their value where the given variable is bound. Here they are false there, with the same number of
places. The source says that the altered semantics preserves, or can be made to preserve, general
compositionality. The two theorems about `blind` separate these.

Two distinct variables have different values in a context where one of them is the last bound only
if the domain has two members, which is assumed.

Agreement with Tarski's semantics and with the formulas of mathlib is stated for total assignments
`c_G`.

## References

* [georgi-2026]
* [pagin-westerstahl-2010]
* [pickel-rabern-2016]
-/

@[expose] public section

open ManySorted ManySorted.Language FirstOrder
open FirstOrder.Language.Structure (RelMap)

namespace Georgi2026

local infixl:67 " ⌢ " => Fin.snoc (α := fun _ ↦ _)

variable {𝓛 : FirstOrder.Language.{0, 0}} {Var D : Type}

/-! ### Linguistic contexts -/

section ContextTyping

open Term

variable {S : Type} {L : ManySorted.Language.{0, 0} S} {α : S → Type} {E : S → Type} {K : Type}

/-- A *context typing* gives the type of the context of each immediate part of a complex
expression, from the type of the context of the whole. -/
structure ContextTyping (L : ManySorted.Language.{0, 0} S) (α : S → Type) (K : Type) where
  /-- The type of the context of the part at a place. -/
  child {σ : Signature S} {t : S} (f : L.Functions σ t) (r : L.Term α σ) {s : S}
    (p : σ.Place s) (k : K) : K
  /-- The context of a part does not depend on the part. -/
  child_congr {σ : Signature S} {t : S} (f : L.Functions σ t) {r r' : L.Term α σ} {s : S}
    (p : σ.Place s) (k : K)
    (h : ∀ {s' : S} (q : σ.Place s'), (⟨s', q⟩ : Sigma σ.Place) ≠ ⟨s, p⟩ → proj q r = proj q r') :
    child f r p k = child f r' p k

namespace ContextTyping

variable (T : ContextTyping L α K)

/-- A context typing is *austere* if the type of the context of a part depends on the rule and the
place of the part, and not on the other parts. -/
def IsAustere : Prop :=
  ∀ ⦃σ : Signature S⦄ ⦃t : S⦄ (f : L.Functions σ t) (r r' : L.Term α σ) ⦃s : S⦄ (p : σ.Place s),
    T.child f r p = T.child f r' p

/-- A meaning relative to context types is *generally compositional* if two expressions built by
one rule, each in a context of its own, have the same value whenever their parts do. -/
def IsGenerallyCompositional (μ : ∀ ⦃s : S⦄, K → L.Term α (.of s) → E s) : Prop :=
  ∀ ⦃σ : Signature S⦄ ⦃t : S⦄ (f : L.Functions σ t) (r r' : L.Term α σ) (k k' : K),
    (∀ {s : S} (p : σ.Place s),
      μ (T.child f r p k) (proj p r) = μ (T.child f r' p k') (proj p r')) →
    μ k (func f r) = μ k' (func f r')

/-- A meaning is generally compositional *within* contexts if two expressions built by one rule,
in contexts of one type, have the same value whenever their parts do. -/
def IsGenerallyCompositionalWithin (μ : ∀ ⦃s : S⦄, K → L.Term α (.of s) → E s) : Prop :=
  ∀ ⦃σ : Signature S⦄ ⦃t : S⦄ (f : L.Functions σ t) (r r' : L.Term α σ) (k : K),
    (∀ {s : S} (p : σ.Place s),
      μ (T.child f r p k) (proj p r) = μ (T.child f r' p k) (proj p r')) →
    μ k (func f r) = μ k (func f r')

variable {T} {μ : ∀ ⦃s : S⦄, K → L.Term α (.of s) → E s}

-- If the contexts of the parts determine the context of the whole, then a meaning that is generally
-- compositional within contexts becomes generally compositional when the context type is recorded
-- in the value.
theorem IsGenerallyCompositionalWithin.pair (h : T.IsGenerallyCompositionalWithin μ)
    (hT : ∀ ⦃σ : Signature S⦄ ⦃t : S⦄ (f : L.Functions σ t) (r r' : L.Term α σ) (k k' : K),
      (∀ {s : S} (p : σ.Place s), T.child f r p k = T.child f r' p k') → k = k') :
    T.IsGenerallyCompositional (E := fun s ↦ K × E s) fun _ k t ↦ (k, μ k t) := by
  intro σ t f r r' k k' H
  obtain rfl := hT f r r' k k' fun p ↦ congrArg Prod.fst (H p)
  exact Prod.ext rfl (h f r r' k fun p ↦ congrArg Prod.snd (H p))

end ContextTyping

end ContextTyping

/-! ### The language -/

/-- The categories of expressions. -/
inductive Cat
  /-- A variable. -/
  | var
  /-- A variable or a constant. -/
  | term
  /-- A formula. -/
  | form

/-- The two quantifiers. -/
inductive Quant
  /-- The existential quantifier. -/
  | ex
  /-- The universal quantifier. -/
  | all

/-- The second-order functions `e_M` and `a_M` that the quantifiers denote. -/
def Quant.eval : Quant → (D → Prop) → Prop
  | .ex, P => ∃ d, P d
  | .all, P => ∀ d, P d

/-- The syntactic rules, over the one-place and two-place predicates of `𝓛`. -/
inductive Rule (𝓛 : FirstOrder.Language.{0, 0}) : Signature Cat → Cat → Type
  /-- A variable is a term. -/
  | ofVar : Rule 𝓛 (.of .var) .term
  /-- A one-place predicate with its argument. -/
  | pred₁ (π : 𝓛.Relations 1) : Rule 𝓛 (.of .term) .form
  /-- A two-place predicate with its arguments. -/
  | pred₂ (π : 𝓛.Relations 2) : Rule 𝓛 (.prod (.of .term) (.of .term)) .form
  /-- Negation. -/
  | neg : Rule 𝓛 (.of .form) .form
  /-- Conjunction. -/
  | conj : Rule 𝓛 (.prod (.of .form) (.of .form)) .form
  /-- A quantifier with a variable and a formula. -/
  | quant (q : Quant) : Rule 𝓛 (.prod (.of .var) (.of .form)) .form

/-- The language whose symbols are the syntactic rules. -/
@[reducible] def grammar (𝓛 : FirstOrder.Language.{0, 0}) : ManySorted.Language.{0, 0} Cat :=
  ⟨Rule 𝓛⟩

/-- The lexical items: the variables, and the constants of `𝓛`. -/
@[reducible] def Atom (𝓛 : FirstOrder.Language.{0, 0}) (Var : Type) : Cat → Type
  | .var => Var
  | .term => 𝓛.Constants
  | .form => Empty

/-- The expressions of a category. -/
abbrev Expr (𝓛 : FirstOrder.Language.{0, 0}) (Var : Type) (s : Cat) : Type :=
  (grammar 𝓛).Term (Atom 𝓛 Var) (.of s)

/-- The variable that an expression of category `var` is. -/
def name : Expr 𝓛 Var .var → Var
  | .var x => x

/-- The variables that occur in an expression, those after quantifiers included. -/
def vars : {σ : Signature Cat} → (grammar 𝓛).Term (Atom 𝓛 Var) σ → Set Var
  | .of .var, .var x => {x}
  | .of .term, .var _ => ∅
  | _, .func _ r => vars r
  | _, .prod a b => vars a ∪ vars b
  | _, .nil => ∅

/-- A variable as a term. -/
abbrev v (x : Var) : Expr 𝓛 Var .term := .func .ofVar (.var x)

/-- The formula with a quantifier, its variable, and its scope. -/
abbrev bind (q : Quant) (x : Var) (φ : Expr 𝓛 Var .form) : Expr 𝓛 Var .form :=
  .func (.quant q) (.prod (.var x) φ)

/-! ### Linguistic contexts -/

section Contexts

variable {K : Type} (T : ContextTyping (grammar 𝓛) (Atom 𝓛 Var) K) (π : 𝓛.Relations 1)

/-- The type of the context of the last variable of `∃xπy`, when the formula is in a context of
type `k`. -/
def lastVar (x y : Var) (k : K) : K :=
  T.child .ofVar (.var y) .here (T.child (.pred₁ π) (v y) .here
    (T.child (.quant .ex) (.prod (.var x) (.func (.pred₁ π) (v y))) (.right .here) k))

-- The last variables of $∃xFx$ and $∃xFy$ have the same context.
theorem lastVar_congr (x y y' : Var) (k : K) : lastVar T π x y k = lastVar T π x y' k := by
  unfold lastVar
  rw [T.child_congr (.quant .ex) (r' := .prod (.var x) (.func (.pred₁ π) (v y'))) (.right .here),
    T.child_congr (.pred₁ π) (r' := v y') .here, T.child_congr .ofVar (r' := .var y') .here]
  · rintro _ ⟨⟩ hq; exact absurd rfl hq
  · rintro _ ⟨⟩ hq; exact absurd rfl hq
  · rintro _ (_ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) hq
    · rfl
    · exact absurd rfl hq

-- The last variables of $∃xFx$ and $∃yFx$ have the same austere context.
theorem lastVar_eq_of_isAustere {T : ContextTyping (grammar 𝓛) (Atom 𝓛 Var) K}
    (hT : T.IsAustere) (x x' y : Var) (k : K) : lastVar T π x y k = lastVar T π x' y k := by
  unfold lastVar
  rw [hT (.quant .ex) _ (.prod (.var x') (.func (.pred₁ π) (v y)))]

/-- The types of contexts: a partial assignment `c_G` with the sequence `c_L` of variables bound so
far, and the place of the variable after a quantifier. -/
inductive Context (Var D : Type)
  /-- The place of a term or a formula. -/
  | scope {n : ℕ} (g : Var → Option D) (c : Fin n → Var)
  /-- The place of the variable after a quantifier. -/
  | binder

/-- The type of the context of a part, from the rule, the parts, and the type of the context of
the whole. -/
def Context.child {σ : Signature Cat} {t s : Cat} : Rule 𝓛 σ t →
    (grammar 𝓛).Term (Atom 𝓛 Var) σ → σ.Place s → Context Var D → Context Var D
  | .quant _, _, .left _, _ => .binder
  | .quant _, .prod x _, .right _, .scope g c => .scope g (c ⌢ name x)
  | _, _, _, k => k

/-- The context typing in which a quantifier adds its variable to the sequence of its scope. -/
def boundTyping (𝓛 : FirstOrder.Language.{0, 0}) (Var D : Type) :
    ContextTyping (grammar 𝓛) (Atom 𝓛 Var) (Context Var D) where
  child f r _ p k := k.child f r p
  child_congr f r r' s p k h := by
    cases f <;> try rfl
    cases r with | prod x φ =>
    cases r' with | prod x' φ' =>
    cases p with
    | left p => rfl
    | right p =>
      obtain rfl : x = x' := h (.left .here) (by rintro ⟨⟩)
      cases p; cases k <;> rfl

-- The sequence of bound variables separates the last variables of $∃xFx$ and $∃yFx$.
theorem lastVar_boundTyping_ne {x x' : Var} (h : x ≠ x') (y : Var) (g : Var → Option D) {n : ℕ}
    (c : Fin n → Var) : lastVar (boundTyping 𝓛 Var D) π x y (.scope g c) ≠
      lastVar (boundTyping 𝓛 Var D) π x' y (.scope g c) := fun H ↦ by
  change Context.scope g (c ⌢ x) = .scope g (c ⌢ x') at H
  injection H with _ _ hc
  exact h (Fin.snoc_injective2 (α := fun _ ↦ Var) hc).2

end Contexts

/-! ### Denotations -/

/-- The values of a category: truth values for formulas, individuals for terms. -/
@[reducible] def Val (D : Type) : Cat → Type
  | .form => Prop
  | _ => D

/-- The clauses in which the semantics below differ. -/
structure Clauses (Var D : Type) where
  /-- The place of a sequence that a variable is bound at, if it is. -/
  resolve {n : ℕ} (c : Fin n → Var) (x : Var) : Option (Fin n)
  /-- The value of an atomic formula in a context, from its value under (S1). -/
  atomic {n : ℕ} (c : Fin n → Var) (p : (Fin n → D) → Prop) : (Fin n → D) → Prop

section Denotation

variable [𝓛.Structure D]

/-- (D1), (D2), (S1)–(S4): the denotation of an expression in the context of a partial assignment
and a sequence of `n` bound variables, an `n`-place function. -/
def den (C : Clauses Var D) (g : Var → Option D) :
    {s : Cat} → Expr 𝓛 Var s → {n : ℕ} → (Fin n → Var) → Option ((Fin n → D) → Val D s)
  | .var, .var x, _, c => match C.resolve c x with
    | some i => some fun o ↦ o i
    | none => (g x).map fun d _ ↦ d
  | .term, .var a, _, _ => some fun _ ↦ (a : D)
  | _, .func .ofVar x, _, c => den C g x c
  | _, .func (.pred₁ π) t, _, c => (den C g t c).map fun a ↦ C.atomic c fun o ↦ RelMap π ![a o]
  | _, .func (.pred₂ π) (.prod t u), _, c => (den C g t c).bind fun a ↦ (den C g u c).map fun b ↦
      C.atomic c fun o ↦ RelMap π ![a o, b o]
  | _, .func .neg φ, _, c => (den C g φ c).map fun p o ↦ ¬ p o
  | _, .func .conj (.prod φ ψ), _, c =>
    (den C g φ c).bind fun p ↦ (den C g ψ c).map fun q o ↦ p o ∧ q o
  | _, .func (.quant q) (.prod x φ), _, c =>
    (den C g φ (c ⌢ name x)).map fun p o ↦ q.eval fun d ↦ p (o ⌢ d)

/-- The number of variables bound in a context. -/
def Context.arity : Context Var D → ℕ
  | .scope (n := n) _ _ => n
  | .binder => 0

/-- The denotation of an expression in a context. -/
def denIn (C : Clauses Var D) {s : Cat} : (k : Context Var D) → Expr 𝓛 Var s →
    Option ((Fin k.arity → D) → Val D s)
  | .scope g c, t => den C g t c
  | .binder, _ => none

/-- The value of an expression in a context: its denotation with the number of its places. -/
def value (C : Clauses Var D) ⦃s : Cat⦄ (k : Context Var D) (t : Expr 𝓛 Var s) :
    Option (Σ n : ℕ, (Fin n → D) → Val D s) :=
  (denIn C k t).map (Sigma.mk _)

/-! ### General compositionality -/

/-- The functions on values that the rules denote, the same in every context. -/
@[instance_reducible] def rules (𝓛 : FirstOrder.Language.{0, 0}) (D : Type) [𝓛.Structure D] :
    (grammar 𝓛).Structure fun s ↦ Option (Σ n : ℕ, (Fin n → D) → Val D s) where
  funMap
    | .ofVar, x => x
    | .pred₁ π, t => t.map fun ⟨n, a⟩ ↦ ⟨n, fun o ↦ RelMap π ![a o]⟩
    | .pred₂ π, (t, u) => t.bind fun ⟨n, a⟩ ↦ u.bind fun ⟨m, b⟩ ↦
        if h : m = n then some ⟨n, fun o ↦ RelMap π ![a o, b (o ∘ Fin.cast h)]⟩ else none
    | .neg, φ => φ.map fun ⟨n, p⟩ ↦ ⟨n, fun o ↦ ¬ p o⟩
    | .conj, (φ, ψ) => φ.bind fun ⟨n, p⟩ ↦ ψ.bind fun ⟨m, q⟩ ↦
        if h : m = n then some ⟨n, fun o ↦ p o ∧ q (o ∘ Fin.cast h)⟩ else none
    | .quant q, (_, φ) => φ.bind fun
        | ⟨0, _⟩ => none
        | ⟨n + 1, p⟩ => some ⟨n, fun o ↦ q.eval fun d ↦ p (o ⌢ d)⟩

-- The value of a complex expression in a context is that of the rule at the values of the parts in
-- theirs.
theorem value_func {C : Clauses Var D} (hC : ∀ {n : ℕ} (c : Fin n → Var) p, C.atomic c p = p)
    {σ : Signature Cat} {t : Cat} (f : Rule 𝓛 σ t) (r : (grammar 𝓛).Term (Atom 𝓛 Var) σ)
    (k : Context Var D) (a : σ.Interpret fun s ↦ Option (Σ n : ℕ, (Fin n → D) → Val D s))
    (ha : ∀ {s : Cat} (p : σ.Place s),
      p.val a = value C ((boundTyping 𝓛 Var D).child f r p k) (Term.proj p r)) :
    value C k (.func f r) = (rules 𝓛 D).funMap f a := by
  cases f with
  | ofVar | pred₁ | neg =>
    rcases k with ⟨g, c⟩ | _
    · obtain rfl : a = (den C g r c).map (Sigma.mk _) := ha .here
      simp only [value, denIn, den, hC]
      cases den C g r c <;> rfl
    · obtain rfl : a = none := ha .here
      rfl
  | pred₂ | conj =>
    cases r with | prod t u =>
    obtain ⟨a, b⟩ := a
    rcases k with ⟨g, c⟩ | _
    · obtain rfl : a = (den C g t c).map (Sigma.mk _) := ha (.left .here)
      obtain rfl : b = (den C g u c).map (Sigma.mk _) := ha (.right .here)
      simp only [value, denIn, den, hC]
      cases den C g t c <;> cases den C g u c <;> first | rfl | (symm; exact dite_eq_left rfl)
    · obtain rfl : a = none := ha (.left .here)
      rfl
  | quant q =>
    cases r with | prod x φ =>
    obtain ⟨a, b⟩ := a
    rcases k with ⟨g, c⟩ | _
    · obtain rfl : b = (den C g φ (c ⌢ name x)).map (Sigma.mk _) := ha (.right .here)
      simp only [value, denIn, den]
      cases den C g φ (c ⌢ name x) <;> rfl
    · obtain rfl : b = none := ha (.right .here)
      rfl

/-- Whatever place a variable is bound at, the semantics with the clause (S1) for atomic formulas
is generally compositional. -/
theorem isGenerallyCompositional_value {C : Clauses Var D}
    (hC : ∀ {n : ℕ} (c : Fin n → Var) p, C.atomic c p = p) :
    (boundTyping 𝓛 Var D).IsGenerallyCompositional (value C) := fun σ _ f r r' k k' h ↦ by
  obtain ⟨a, ha⟩ : ∃ a : σ.Interpret fun s ↦ Option (Σ n : ℕ, (Fin n → D) → Val D s),
      ∀ {s : Cat} (p : σ.Place s),
        p.val a = value C ((boundTyping 𝓛 Var D).child f r p k) (Term.proj p r) := by
    cases f with
    | ofVar | pred₁ | neg => exact ⟨_, fun p ↦ by cases p; rfl⟩
    | pred₂ | conj | quant => exact ⟨(_, _), fun p ↦ by rcases p with _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl⟩
  rw [value_func hC f r k a ha, value_func hC f r' k' a fun p ↦ (ha p).trans (h p)]

-- Whatever the clauses, the semantics is generally compositional within contexts.
theorem isGenerallyCompositionalWithin_value (C : Clauses Var D) :
    (boundTyping 𝓛 Var D).IsGenerallyCompositionalWithin (value C) := by
  intro σ t f r r' k H
  have inj {s : Cat} {k : Context Var D} {t u : Expr 𝓛 Var s} (h : value C k t = value C k u) :
      denIn C k t = denIn C k u := Option.map_injective sigma_mk_injective h
  cases k with
  | binder => rfl
  | scope g c =>
  refine congrArg (Option.map (Sigma.mk _)) ?_
  cases f with
  | ofVar | pred₁ | neg =>
    have h : den C g r c = den C g r' c := inj (H .here)
    simp only [denIn, den, h]
  | pred₂ | conj =>
    cases r with | prod a b =>
    cases r' with | prod a' b' =>
    have h : den C g a c = den C g a' c := inj (H (.left .here))
    have h' : den C g b c = den C g b' c := inj (H (.right .here))
    simp only [denIn, den, h, h']
  | quant =>
    cases r with | prod x φ =>
    cases r' with | prod x' φ' =>
    have h : den C g φ (c ⌢ name x) = den C g φ' (c ⌢ name x') :=
      Option.map_injective sigma_mk_injective (H (.right .here))
    simp only [denIn, den, h]

-- Whatever the clauses, the semantics becomes generally compositional when the context is added
-- to the value.
theorem isGenerallyCompositional_pair (C : Clauses Var D) :
    (boundTyping 𝓛 Var D).IsGenerallyCompositional
      (E := fun s ↦ Context Var D × Option (Σ n : ℕ, (Fin n → D) → Val D s))
      fun _ k t ↦ (k, value C k t) := by
  refine (isGenerallyCompositionalWithin_value C).pair fun σ t f r r' k k' h ↦ ?_
  cases f with
  | ofVar | pred₁ | neg => exact h .here
  | pred₂ | conj => exact h (.left .here)
  | quant =>
    cases r with | prod x φ =>
    cases r' with | prod x' φ' =>
    have H := h (.right .here)
    rcases k with ⟨g, c⟩ | _ <;> rcases k' with ⟨g', c'⟩ | _ <;> try cases H
    · injection H with hn hg hc
      obtain rfl := Nat.succ.inj hn
      rw [hg, (Fin.snoc_injective2 (α := fun _ ↦ Var) (eq_of_heq hc)).1]
    · rfl

/-! ### Binding from the inside out and from the outside in -/

variable [DecidableEq Var]

/-- The last place where a variable stands in a sequence. -/
def innermost {n : ℕ} (c : Fin n → Var) (x : Var) : Option (Fin n) :=
  (Finset.univ.filter fun i ↦ c i = x).max

/-- The first place where a variable stands in a sequence. -/
def outermost {n : ℕ} (c : Fin n → Var) (x : Var) : Option (Fin n) :=
  (Finset.univ.filter fun i ↦ c i = x).min

theorem innermost_eq_some {n : ℕ} {c : Fin n → Var} {x : Var} {i : Fin n} :
    innermost c x = some i ↔ c i = x ∧ ∀ j, c j = x → j ≤ i := by
  constructor
  · intro h
    exact ⟨(Finset.mem_filter.1 (Finset.mem_of_max h)).2, fun j hj ↦
      Finset.le_max_of_eq (by simpa using hj) h⟩
  · rintro ⟨h, H⟩
    obtain ⟨j, hj⟩ := Finset.max_of_mem (s := Finset.univ.filter fun i ↦ c i = x) (a := i)
      (by simpa)
    have hj' := (Finset.mem_filter.1 (Finset.mem_of_max hj)).2
    exact hj.trans (congrArg some ((H j hj').antisymm (Finset.le_max_of_eq (by simpa) hj)))

theorem outermost_eq_some {n : ℕ} {c : Fin n → Var} {x : Var} {i : Fin n} :
    outermost c x = some i ↔ c i = x ∧ ∀ j, c j = x → i ≤ j := by
  constructor
  · intro h
    exact ⟨(Finset.mem_filter.1 (Finset.mem_of_min h)).2, fun j hj ↦
      Finset.min_le_of_eq (by simpa using hj) h⟩
  · rintro ⟨h, H⟩
    obtain ⟨j, hj⟩ := Finset.min_of_mem (s := Finset.univ.filter fun i ↦ c i = x) (a := i)
      (by simpa)
    have hj' := (Finset.mem_filter.1 (Finset.mem_of_min hj)).2
    exact hj.trans (congrArg some ((Finset.min_le_of_eq (by simpa) hj).antisymm (H j hj')))

theorem innermost_snoc {n : ℕ} (c : Fin n → Var) (x y : Var) :
    innermost (c ⌢ y) x =
      if y = x then some (Fin.last n) else (innermost c x).map Fin.castSucc := by
  split_ifs with h
  · exact innermost_eq_some.2 ⟨by simp [h], fun j _ ↦ Fin.le_last j⟩
  · ext i
    simp only [innermost_eq_some, Option.map_eq_some_iff]
    refine Fin.lastCases (by simp [h, Fin.castSucc_ne_last]) (fun i ↦ ?_) i
    simp [Fin.forall_fin_succ', h]

theorem outermost_snoc {n : ℕ} (c : Fin n → Var) (x y : Var) :
    outermost (c ⌢ y) x = ((outermost c x).map Fin.castSucc).or
      (if y = x then some (Fin.last n) else none) := by
  rcases h : outermost c x with _ | i
  · have h' : ∀ j, c j ≠ x := fun j hj ↦ by
      obtain ⟨b, hb⟩ := Finset.min_of_mem (s := Finset.univ.filter fun i ↦ c i = x) (a := j)
        (by simpa)
      exact Option.some_ne_none b (hb.symm.trans h)
    split_ifs with hy
    · exact outermost_eq_some.2 ⟨by simp [hy], Fin.lastCases (by simp) fun j hj ↦
        absurd (by simpa using hj) (h' j)⟩
    · refine Option.eq_none_iff_forall_ne_some.2 (Fin.lastCases ?_ fun j ↦ ?_) <;>
        simp [outermost_eq_some, hy, h']
  · obtain ⟨hi, H⟩ := outermost_eq_some.1 h
    exact outermost_eq_some.2 ⟨by simpa using hi, Fin.lastCases (fun _ ↦ Fin.le_last _) fun j hj ↦
      by simpa using H j (by simpa using hj)⟩

/-- The semantics of the source, where a variable is bound by the nearest quantifier. -/
def insideOut : Clauses Var D := ⟨innermost, fun _ p ↦ p⟩

/-- (D2∗): the semantics where a variable is bound by the farthest quantifier. -/
def outsideIn : Clauses Var D := ⟨outermost, fun _ p ↦ p⟩

/-- The semantics where atomic formulas are false if the variable `z` is bound, after (S1′). -/
def blind (z : Var) : Clauses Var D := ⟨innermost, fun c p o ↦ z ∉ Set.range c ∧ p o⟩

theorem den_snoc_self (x : Var) (g : Var → Option D) {n : ℕ} (c : Fin n → Var) :
    den insideOut g (v x : Expr 𝓛 Var .term) (c ⌢ x) = some fun o ↦ o (Fin.last n) := by
  simp only [den, insideOut, innermost_snoc, ite_true]

theorem den_snoc_ne [Nontrivial D] {x y : Var} (h : x ≠ y) (g : Var → Option D) {n : ℕ}
    (c : Fin n → Var) : den insideOut g (v x : Expr 𝓛 Var .term) (c ⌢ x) ≠
      den insideOut g (v y : Expr 𝓛 Var .term) (c ⌢ x) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  rw [den_snoc_self]
  simp only [den, insideOut, innermost_snoc, ite_eq_right h]
  intro H
  rcases hi : innermost c y with _ | i <;> simp only [hi, Option.map_none, Option.map_some] at H
  · rcases hg : g y with _ | d <;> simp only [hg, Option.map_none, Option.map_some] at H
    · cases H
    · have H := congrFun (Option.some.inj H)
      exact hab ((H fun _ ↦ a).trans (H fun _ ↦ b).symm)
  · have := congrFun (Option.some.inj H) ((fun _ ↦ a) ⌢ b)
    simp at this
    exact hab this.symm

-- The alphabetic variants $∃x∀y\,Rxy$ and $∃z∀u\,Rzu$ are synonymous in every context.
theorem den_alphabetic_variant (π : 𝓛.Relations 2) {x y z u : Var} (hxy : x ≠ y) (hzu : z ≠ u)
    (g : Var → Option D) {n : ℕ} (c : Fin n → Var) :
    den insideOut g (bind .ex x (bind .all y (.func (.pred₂ π) (.prod (v x) (v y))))) c =
      den insideOut g (bind .ex z (bind .all u (.func (.pred₂ π) (.prod (v z) (v u))))) c := by
  simp [den, insideOut, name, innermost_snoc, hxy.symm, hzu.symm]

/-! ### Agreement with Tarski's semantics -/

/-- The values of Tarski's semantics: functions of an assignment of individuals to variables. -/
@[reducible] def TVal (Var D : Type) : Cat → Type
  | .var => Var
  | .term => (Var → D) → D
  | .form => (Var → D) → Prop

/-- Tarski's semantics, where a quantifier shifts the assignment. -/
@[instance_reducible] def tarski (𝓛 : FirstOrder.Language.{0, 0}) (Var D : Type) [DecidableEq Var]
    [𝓛.Structure D] :
    (grammar 𝓛).Structure (TVal Var D) where
  funMap
    | .ofVar, x => fun w ↦ w x
    | .pred₁ π, t => fun w ↦ RelMap π ![t w]
    | .pred₂ π, (t, u) => fun w ↦ RelMap π ![t w, u w]
    | .neg, φ => fun w ↦ ¬ φ w
    | .conj, (φ, ψ) => fun w ↦ φ w ∧ ψ w
    | .quant q, (x, φ) => fun w ↦ q.eval fun d ↦ φ (Function.update w x d)

/-- The values of the lexical items in Tarski's semantics. -/
def atomVal : ∀ {s : Cat}, Atom 𝓛 Var s → TVal Var D s
  | .var, x => x
  | .term, a => fun _ ↦ (a : D)

/-- The value of an expression in Tarski's semantics. -/
def sat {s : Cat} (t : Expr 𝓛 Var s) : TVal Var D s := t.realize (tarski 𝓛 Var D) atomVal

/-- The assignment that gives the variables of a sequence the values `o` and the others
those of `w`. -/
def override {n : ℕ} (c : Fin n → Var) (w : Var → D) (o : Fin n → D) (x : Var) : D :=
  ((innermost c x).map o).getD (w x)

theorem override_snoc {n : ℕ} (c : Fin n → Var) (w : Var → D) (o : Fin n → D) (x : Var) (d : D) :
    override (c ⌢ x) w (o ⌢ d) = Function.update (override c w o) x d := by
  funext y
  rcases eq_or_ne y x with rfl | h
  · simp [override, innermost_snoc]
  · rw [Function.update_of_ne h, override, override, innermost_snoc, ite_eq_right h.symm]
    cases innermost c y <;> simp

theorem den_var (w : Var → D) {n : ℕ} (c : Fin n → Var) : ∀ x : Expr 𝓛 Var .var,
    den insideOut (some ∘ w) x c = some fun o ↦ override c w o (name x)
  | .var x => by
    simp only [den, insideOut, name]
    unfold override
    cases innermost c x <;> rfl

theorem den_term (w : Var → D) {n : ℕ} (c : Fin n → Var) : ∀ t : Expr 𝓛 Var .term,
    den insideOut (some ∘ w) t c = some fun o ↦ sat t (override c w o)
  | .var a => by rw [den]; rfl
  | .func .ofVar (.var x) => by rw [den, den_var]; rfl

theorem den_form (w : Var → D) : ∀ (φ : Expr 𝓛 Var .form) {n : ℕ} (c : Fin n → Var),
    den insideOut (some ∘ w) φ c = some fun o ↦ sat φ (override c w o)
  | .func (.pred₁ π) t, _, c => by rw [den, den_term]; rfl
  | .func (.pred₂ π) (.prod t u), _, c => by rw [den, den_term, den_term]; rfl
  | .func .neg φ, _, c => by rw [den, den_form w φ]; rfl
  | .func .conj (.prod φ ψ), _, c => by rw [den, den_form w φ, den_form w ψ]; rfl
  | .func (.quant q) (.prod (.var x) φ), _, c => by
    rw [den, den_form w φ]; simp only [Option.map_some, name, override_snoc]; rfl

/-! ### Agreement with indexed variables -/

/-- The term of mathlib in which the variables bound in a sequence are indices. -/
def toTerm {n : ℕ} (c : Fin n → Var) : Expr 𝓛 Var .term → 𝓛.Term (Var ⊕ Fin n)
  | .var a => FirstOrder.Language.Constants.term a
  | .func .ofVar x => .var ((innermost c (name x)).elim (.inl (name x)) .inr)

/-- The formula of mathlib in which the variables bound in a sequence, and by quantifiers, are
indices. -/
def toFormula : Expr 𝓛 Var .form → {n : ℕ} → (Fin n → Var) → 𝓛.BoundedFormula Var n
  | .func (.pred₁ π) t, _, c => π.boundedFormula₁ (toTerm c t)
  | .func (.pred₂ π) (.prod t u), _, c => π.boundedFormula₂ (toTerm c t) (toTerm c u)
  | .func .neg φ, _, c => ∼(toFormula φ c)
  | .func .conj (.prod φ ψ), _, c => toFormula φ c ⊓ toFormula ψ c
  | .func (.quant .ex) (.prod x φ), _, c => ∃'(toFormula φ (c ⌢ name x))
  | .func (.quant .all) (.prod x φ), _, c => ∀'(toFormula φ (c ⌢ name x))

theorem realize_toTerm (w : Var → D) {n : ℕ} (c : Fin n → Var) (o : Fin n → D) :
    ∀ t : Expr 𝓛 Var .term, (toTerm c t).realize (Sum.elim w o) = sat t (override c w o)
  | .var a => by simp [toTerm]; rfl
  | .func .ofVar (.var x) => by
    change _ = override c w o x
    simp only [toTerm, name, override, FirstOrder.Language.Term.realize_var]
    cases innermost c x <;> rfl

theorem realize_toFormula (w : Var → D) : ∀ (φ : Expr 𝓛 Var .form) {n : ℕ} (c : Fin n → Var)
    (o : Fin n → D), (toFormula φ c).Realize w o ↔ sat φ (override c w o)
  | .func (.pred₁ π) t, _, c, o => by
    rw [toFormula, FirstOrder.Language.BoundedFormula.realize_rel₁, realize_toTerm]; rfl
  | .func (.pred₂ π) (.prod t u), _, c, o => by
    rw [toFormula, FirstOrder.Language.BoundedFormula.realize_rel₂, realize_toTerm,
      realize_toTerm]; rfl
  | .func .neg φ, _, c, o => by
    rw [toFormula, FirstOrder.Language.BoundedFormula.realize_not, realize_toFormula w φ]; rfl
  | .func .conj (.prod φ ψ), _, c, o => by
    rw [toFormula, FirstOrder.Language.BoundedFormula.realize_inf, realize_toFormula w φ,
      realize_toFormula w ψ]; rfl
  | .func (.quant .ex) (.prod (.var x) φ), _, c, o => by
    simp only [toFormula, FirstOrder.Language.BoundedFormula.realize_ex, realize_toFormula w φ,
      name, override_snoc]; rfl
  | .func (.quant .all) (.prod (.var x) φ), _, c, o => by
    simp only [toFormula, FirstOrder.Language.BoundedFormula.realize_all, realize_toFormula w φ,
      name, override_snoc]; rfl

/-- In the context of no bound variables, a formula is true exactly when it is in Tarski's
semantics. -/
theorem den_closed (φ : Expr 𝓛 Var .form) (w : Var → D) :
    den insideOut (some ∘ w) φ ![] = some fun _ ↦ sat φ w := by
  rw [den_form]
  refine congrArg some (funext fun o ↦ congrArg (sat φ) (funext fun x ↦ ?_))
  have : innermost (![] : Fin 0 → Var) x = none := rfl
  simp [override, this]

/-- In the context of `n` bound variables, a formula denotes what its counterpart with `n` indexed
variables does. -/
theorem den_eq_realize (w : Var → D) (φ : Expr 𝓛 Var .form) {n : ℕ} (c : Fin n → Var) :
    den insideOut (some ∘ w) φ c = some ((toFormula φ c).Realize w) := by
  rw [den_form]; exact congrArg some (funext fun o ↦ propext (realize_toFormula w φ c o).symm)

-- Alphabetic variants, the formulas with the same counterpart, are synonymous.
theorem den_eq_of_toFormula_eq {φ ψ : Expr 𝓛 Var .form} {n : ℕ} {c c' : Fin n → Var}
    (h : toFormula φ c = toFormula ψ c') (w : Var → D) :
    den insideOut (some ∘ w) φ c = den insideOut (some ∘ w) ψ c' := by
  rw [den_eq_realize, den_eq_realize, h]

/-! ### Vacuity -/

/-- Where a variable is bound in a longer sequence depends on where it is bound in the sequence
without the last variable, up to a map between places. -/
def Liftable (C : Clauses Var D) : Prop :=
  ∀ ⦃n m : ℕ⦄ (c : Fin n → Var) (c' : Fin m → Var) (ι : Fin n → Fin m) (y x : Var),
    C.resolve c' x = (C.resolve c x).map ι →
      C.resolve (c' ⌢ y) x = (C.resolve (c ⌢ y) x).map ((Fin.castSucc ∘ ι) ⌢ Fin.last m)

theorem liftable_insideOut : Liftable (insideOut : Clauses Var D) := fun n m c c' ι y x h ↦ by
  simp only [insideOut] at h ⊢
  rw [innermost_snoc, innermost_snoc, h]
  split_ifs <;> cases innermost c x <;> simp

theorem liftable_outsideIn : Liftable (outsideIn : Clauses Var D) := fun n m c c' ι y x h ↦ by
  simp only [outsideIn] at h ⊢
  rw [outermost_snoc, outermost_snoc, h]
  split_ifs <;> cases outermost c x <;> simp

theorem snoc_comp_lift {n m : ℕ} (o : Fin m → D) (d : D) (ι : Fin n → Fin m) :
    (o ⌢ d) ∘ ((Fin.castSucc ∘ ι) ⌢ Fin.last m) = (o ∘ ι) ⌢ d := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp

omit [DecidableEq Var] in
theorem den_rename {C : Clauses Var D} (hC : ∀ {n : ℕ} (c : Fin n → Var) p, C.atomic c p = p)
    (hl : Liftable C) (g : Var → Option D) : ∀ {s : Cat} (t : Expr 𝓛 Var s) {n m : ℕ}
      (c : Fin n → Var) (c' : Fin m → Var) (ι : Fin n → Fin m),
      (∀ x ∈ vars t, C.resolve c' x = (C.resolve c x).map ι) →
      den C g t c' = (den C g t c).map fun f o ↦ f (o ∘ ι)
  | .var, .var x, _, _, c, c', ι, h => by
    simp only [den, h x rfl]
    cases C.resolve c x
    · cases g x <;> rfl
    · rfl
  | .term, .var a, _, _, c, c', ι, h => by simp only [den]; rfl
  | _, .func .ofVar x, _, _, c, c', ι, h => by
    simpa only [den] using den_rename hC hl g x c c' ι h
  | _, .func (.pred₁ π) t, _, _, c, c', ι, h => by
    rw [den, den, den_rename hC hl g t c c' ι h]; simp [hC, Function.comp_def]
  | _, .func (.pred₂ π) (.prod t u), _, _, c, c', ι, h => by
    rw [den, den, den_rename hC hl g t c c' ι fun x hx ↦ h x (.inl hx),
      den_rename hC hl g u c c' ι fun x hx ↦ h x (.inr hx)]
    cases den C g t c <;> cases den C g u c <;> simp [hC]
  | _, .func .neg φ, _, _, c, c', ι, h => by
    rw [den, den, den_rename hC hl g φ c c' ι h]; simp [Function.comp_def]
  | _, .func .conj (.prod φ ψ), _, _, c, c', ι, h => by
    rw [den, den, den_rename hC hl g φ c c' ι fun x hx ↦ h x (.inl hx),
      den_rename hC hl g ψ c c' ι fun x hx ↦ h x (.inr hx)]
    cases den C g φ c <;> cases den C g ψ c <;> simp
  | _, .func (.quant q) (.prod y φ), _, _, c, c', ι, h => by
    rw [den, den, den_rename hC hl g φ (c ⌢ name y) (c' ⌢ name y) _ fun x hx ↦
      hl c c' ι _ x (h x (.inr hx))]
    cases den C g φ (c ⌢ name y) <;> simp [snoc_comp_lift]

theorem den_congr {s : Cat} (t : Expr 𝓛 Var s) (g : Var → Option D) {n : ℕ} {c c' : Fin n → Var}
    (h : ∀ i, c' i = c i ∨ c i ∉ vars t ∧ c' i ∉ vars t) :
    den insideOut g t c' = den insideOut g t c := by
  rw [den_rename (fun _ _ ↦ rfl) liftable_insideOut g t c c' id fun x hx ↦ ?_]
  · simp
  · have : (Finset.univ.filter fun i ↦ c' i = x) = Finset.univ.filter fun i ↦ c i = x := by
      ext i
      rcases h i with h | ⟨h, h'⟩
      · simp [h]
      · simp [ne_of_mem_of_not_mem hx h |>.symm, ne_of_mem_of_not_mem hx h' |>.symm]
    simp [insideOut, innermost, this]

-- Theorem 1: a context may have `α₂` for `α₁` at any places, for a formula where neither
-- occurs.
theorem den_replace (φ : Expr 𝓛 Var .form) {α₁ α₂ : Var} (h₁ : α₁ ∉ vars φ) (h₂ : α₂ ∉ vars φ)
    (g : Var → Option D) {n : ℕ} {c c' : Fin n → Var}
    (h : ∀ i, c' i = c i ∨ c i = α₁ ∧ c' i = α₂) :
    den insideOut g φ c' = den insideOut g φ c :=
  den_congr φ g fun i ↦ (h i).imp_right fun ⟨h, h'⟩ ↦ ⟨h ▸ h₁, h' ▸ h₂⟩

/-- A formula has the same value under quantifiers that bind variables not occurring in it. -/
theorem vacuity (φ : Expr 𝓛 Var .form) {α₁ α₂ : Var} (h₁ : α₁ ∉ vars φ) (h₂ : α₂ ∉ vars φ)
    (g : Var → Option D) {n : ℕ} (c : Fin n → Var) :
    den insideOut g φ (c ⌢ α₁) = den insideOut g φ (c ⌢ α₂) :=
  den_replace φ h₂ h₁ g (Fin.lastCases (by simp) (by simp))

-- If variables are bound from the outside in, a quantifier in the scope of another that binds the
-- same variable is vacuous.
theorem den_outsideIn_bind [Nonempty D] (q : Quant) (x : Var) (φ : Expr 𝓛 Var .form)
    (g : Var → Option D) {n : ℕ} (c : Fin n → Var) (hx : x ∈ Set.range c) :
    den outsideIn g (bind q x φ) c = den outsideIn g φ c := by
  rw [den, name, den_rename (fun _ _ ↦ rfl) liftable_outsideIn g φ c (c ⌢ x) Fin.castSucc]
  · cases den outsideIn g φ c <;> cases q <;> simp [Function.comp_def, Quant.eval]
  · intro y _
    simp only [outsideIn, outermost_snoc]
    obtain ⟨i, hi⟩ := hx
    split_ifs with h
    · obtain ⟨j, hj⟩ := Finset.min_of_mem (s := Finset.univ.filter fun i ↦ c i = y) (a := i)
        (by simp [hi, h])
      have : outermost c y = some j := hj
      simp [this]
    · simp

/-! ### Formulas sensitive to a variable that does not occur in them -/

private theorem innermost_last (x z : Var) : innermost ![z, x] x = some 1 :=
  innermost_eq_some.2 ⟨rfl, fun j _ ↦ Fin.le_last j⟩

/-- The semantics where atomic formulas are false if `z` is bound is not generally compositional. -/
theorem not_isGenerallyCompositional_blind (π : 𝓛.Relations 1) (hπ : ∃ a : D, RelMap π ![a])
    {x z : Var} (hx : x ≠ z) :
    ¬ (boundTyping 𝓛 Var D).IsGenerallyCompositional (value (blind z)) := fun h ↦ by
  have H := h (.pred₁ π) (v x) (v x) (.scope (fun _ ↦ none) ![z, x])
    (.scope (fun _ ↦ none) ![x, x]) fun p ↦ ?_
  · obtain ⟨a, ha⟩ := hπ
    simp only [value, denIn, den, blind, innermost_last, Option.map_some, Option.some.injEq] at H
    have := congrFun (eq_of_heq (Sigma.mk.inj H).2) fun _ ↦ a
    simp [hx.symm, ha] at this
  · cases p
    change Option.map _ (den _ _ (v x) ![z, x]) = Option.map _ (den _ _ (v x) ![x, x])
    simp only [den, blind, innermost_last]
    rfl

-- In that semantics $Fx$ has different values in the scope of a quantifier that binds `z` and of
-- one that binds another variable.
theorem den_blind_ne (π : 𝓛.Relations 1) (hπ : ∃ a : D, RelMap π ![a]) {x y z : Var}
    (hx : x ≠ z) (hy : y ≠ z) (g : Var → Option D) :
    den (blind z) g (.func (.pred₁ π) (v x)) (![x] ⌢ z) ≠
      den (blind z) g (.func (.pred₁ π) (v x)) (![x] ⌢ y) := fun H ↦ by
  obtain ⟨a, ha⟩ := hπ
  have i₀ : innermost ![x] x = some 0 := innermost_eq_some.2 ⟨rfl, fun j _ ↦ Fin.le_last j⟩
  have hz : z ∉ Set.range (![x] ⌢ y) := by
    rintro ⟨i, hi⟩
    revert hi
    refine Fin.lastCases (by simpa using hy) (fun i ↦ ?_) i
    simpa using hx
  simp only [den, blind, innermost_snoc, i₀, ite_eq_right hx.symm] at H
  have hz' : z ∈ Set.range (![x] ⌢ z) := ⟨Fin.last 1, by simp⟩
  split_ifs at H <;>
  · have := congrFun (Option.some.inj H) fun _ ↦ a
    simp only [hz, hz', ha, not_true_eq_false, not_false_eq_true, false_and, and_self] at this
    exact this.mpr trivial

end Denotation

end Georgi2026
