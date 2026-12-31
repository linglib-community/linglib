module

public import Linglib.Semantics.Composition.PredicateAbstraction
public import Linglib.Semantics.Composition.Readings
public import Linglib.Semantics.Composition.Rules

/-!
# Type-driven interpretation of a constituent structure

Heim and Kratzer's interpretation of a logical form, for any language of rules: at each node the
rules that apply to the types of its daughters, abstraction over its index at a binder, and at a
trace the value the assignment gives its index. A lexicon says what typed items each word may be,
and the meanings of a structure are functions of an assignment. The meanings of a node come from
those of its daughters, and a binder's are the functions of the value its index is given. A
syntactic theory interprets its objects through their constituent structures.

## Main definitions

* `ConstituentStructure.derive`: the derivations of a structure over a language of rules with
  abstraction, its traces variables.
* `ConstituentStructure.interpret`: their values, relative to an assignment.
* `ConstituentStructure.interpretations`: the meanings of a structure when a word may be any of a
  set of items.

## Main results

* `ConstituentStructure.interpret_binder`: a binder's meanings are the functions of the value its
  index is given.
* `ConstituentStructure.interpret_bin`: a binary node's meanings are those of the rules that apply
  to its daughters.

## References

* [heim-kratzer-1998]
* [klein-sag-1985]
-/

@[expose] public section

open ManySorted Interpreter

namespace Interpreter

variable {B : Type}

/-- The leaves of a derivation of a tree are a typed item of a word, or a trace, of the type of its
index. -/
inductive Leaf (W : Ty B → Type) (Γ : ℕ → Ty B) : Ty B → Type
  /-- An item of a word. -/
  | word {a : Ty B} (x : W a) : Leaf W Γ a
  /-- A trace with index `n`. -/
  | trace (n : ℕ) : Leaf W Γ (Γ n)

variable {W : Ty B → Type} {Γ : ℕ → Ty B} {D : B → Type}

/-- The value of a leaf relative to an assignment: an item's value, and for a trace the value
the assignment gives its index. -/
def Leaf.val (ρ : ∀ {a : Ty B}, W a → (∀ n, (Γ n).Dom D) → a.Dom D) :
    {a : Ty B} → Leaf W Γ a → (∀ n, (Γ n).Dom D) → a.Dom D
  | _, .word x => ρ x
  | _, .trace n => fun g ↦ g n

/-- The leaves a word or a trace may be. -/
def Leaf.lex {Lx : Type} (lex : Lx → List (Σ a, W a)) (Γ : ℕ → Ty B) :
    Lx ⊕ ℕ → List (Σ a, Leaf W Γ a)
  | .inl w => (lex w).map fun ⟨a, x⟩ ↦ ⟨a, .word x⟩
  | .inr n => [⟨Γ n, .trace n⟩]

/-- The leaves a word or a trace may be, when a word may be any of a set of items. -/
def Leaf.lexSet {Lx : Type} (lex : Lx → Set (Σ a, W a)) (Γ : ℕ → Ty B) :
    Lx ⊕ ℕ → Set (Σ a, Leaf W Γ a)
  | .inl w => (fun p ↦ ⟨p.1, .word p.2⟩) '' lex w
  | .inr n => {⟨Γ n, .trace n⟩}

end Interpreter

namespace ConstituentStructure

variable {B Lx : Type} {W : Ty B → Type} {D : B → Type}

/-- The derivations of a structure over a language of rules with abstraction over indices typed by
`Γ`: at each node the rules that apply to the types of its daughters, and at a binder abstraction
over its index. -/
def derive (L : Language.{0, 0} (Ty B)) [L.LocallyFinite] (Γ : ℕ → Ty B)
    (lex : Lx → List (Σ a, W a)) (s : ConstituentStructure Node (Lx ⊕ ℕ)) :
    List (Σ a, (L.withAbstraction Γ).Deriv (Leaf W Γ) a) :=
  ((typeDriven L).withAbstraction Γ).derivs (Leaf.lex lex Γ) s

/-- The meanings of a structure over a language of rules, at domains `D`, with abstraction over
indices typed by `Γ`, relative to an assignment of values to the indices: the values of its
derivations, an item's value being what `ρ` gives it. -/
def interpret (L : Language.{0, 0} (Ty B)) (D : B → Type) [L.LocallyFinite]
    [M : L.Structure (Ty.Dom D)] (Γ : ℕ → Ty B)
    (ρ : ∀ {a : Ty B}, W a → (∀ n, (Γ n).Dom D) → a.Dom D) (lex : Lx → List (Σ a, W a))
    (s : ConstituentStructure Node (Lx ⊕ ℕ)) : List (Σ a : Ty B, (∀ n, (Γ n).Dom D) → a.Dom D) :=
  ((typeDriven L).withAbstraction Γ).values
    (Language.withAbstraction.structure (Assignments.total D Γ)) (Leaf.val ρ) (Leaf.lex lex Γ) s

/-- The meanings of a structure when a word may be any of a set of items: the values of its
derivations over a language of rules with abstraction, relative to an assignment. -/
def interpretations (L : Language.{0, 0} (Ty B)) (D : B → Type) [L.LocallyFinite]
    [M : L.Structure (Ty.Dom D)] (Γ : ℕ → Ty B)
    (ρ : ∀ {a : Ty B}, W a → (∀ n, (Γ n).Dom D) → a.Dom D) (lex : Lx → Set (Σ a, W a))
    (s : ConstituentStructure Node (Lx ⊕ ℕ)) : Set (Σ a : Ty B, (∀ n, (Γ n).Dom D) → a.Dom D) :=
  ((typeDriven L).withAbstraction Γ).readings
    (Language.withAbstraction.structure (Assignments.total D Γ)) (Leaf.val ρ) (Leaf.lexSet lex Γ) s

variable (L : Language.{0, 0} (Ty B)) [L.LocallyFinite] [M : L.Structure (Ty.Dom D)]
  (Γ : ℕ → Ty B) (ρ : ∀ {a : Ty B}, W a → (∀ n, (Γ n).Dom D) → a.Dom D)

section Lists

variable (lex : Lx → List (Σ a, W a))

/-- A word's meanings are the values of the items it may be. -/
@[simp] theorem interpret_word (w : Lx) :
    (word w).interpret L D Γ ρ lex = (lex w).map fun ⟨a, x⟩ ↦ ⟨a, ρ x⟩ := by
  simp [interpret, Leaf.lex, Leaf.val, Function.comp_def]

/-- A trace means the value the assignment gives its index. -/
@[simp] theorem interpret_tr (n : ℕ) :
    (tr n).interpret L D Γ ρ lex = [⟨Γ n, fun g ↦ g n⟩] := by
  simp [interpret, Leaf.lex, Leaf.val]

/-- A binder's meanings are the functions of the value its index is given. -/
@[simp] theorem interpret_binder (n : ℕ) (s : ConstituentStructure Node (Lx ⊕ ℕ)) :
    (binder n s).interpret L D Γ ρ lex = (s.interpret L D Γ ρ lex).map fun ⟨a, x⟩ ↦
      ⟨Γ n ⇒ a, fun g v ↦ x (Function.update g n v)⟩ := by
  simp [interpret, Interpreter.withAbstraction, typeDriven, Language.withAbstraction.structure,
    Assignments.total, List.map_eq_flatMap]

/-- The meanings of a binary node are those of the rules that apply to the types of its
daughters, at the meanings of its daughters. -/
@[simp] theorem interpret_bin (s₁ s₂ : ConstituentStructure Node (Lx ⊕ ℕ)) :
    (bin s₁ s₂).interpret L D Γ ρ lex = (s₁.interpret L D Γ ρ lex).flatMap fun ⟨a, x⟩ ↦
      (s₂.interpret L D Γ ρ lex).flatMap fun ⟨b, y⟩ ↦
        (Language.LocallyFinite.binaryRules (L := L) a b).map fun ⟨u, f⟩ ↦
          ⟨u, fun g ↦ M.funMap f (x g, y g)⟩ := by
  simp [interpret, Interpreter.withAbstraction, typeDriven, Language.withAbstraction.structure,
    Function.comp_def]

/-! ### Structures with one meaning -/

section Singleton

variable {L Γ ρ lex} {s₁ s₂ : ConstituentStructure Node (Lx ⊕ ℕ)} {a b : Ty B}

theorem interpret_word_eq {w : Lx} {x : W a} (h : lex w = [⟨a, x⟩]) :
    (word w).interpret L D Γ ρ lex = [⟨a, ρ x⟩] := by
  simp [h]

theorem interpret_binder_eq (n : ℕ) {f : (∀ n, (Γ n).Dom D) → a.Dom D}
    (h : s₁.interpret L D Γ ρ lex = [⟨a, f⟩]) :
    (binder n s₁).interpret L D Γ ρ lex =
      [⟨Γ n ⇒ a, fun g v ↦ f (Function.update g n v)⟩] := by
  simp [h]

/-- If one rule applies to two structures with one meaning each, then so does their combination. -/
theorem interpret_bin_eq {u : Ty B} {f : L.Binary a b u} {x : (∀ n, (Γ n).Dom D) → a.Dom D}
    {y : (∀ n, (Γ n).Dom D) → b.Dom D} (h₁ : s₁.interpret L D Γ ρ lex = [⟨a, x⟩])
    (h₂ : s₂.interpret L D Γ ρ lex = [⟨b, y⟩])
    (h : Language.LocallyFinite.binaryRules (L := L) a b = [⟨u, f⟩]) :
    (bin s₁ s₂).interpret L D Γ ρ lex = [⟨u, fun g ↦ M.funMap f (x g, y g)⟩] := by
  simp [h₁, h₂, h]

variable [DecidableEq B] {L' : Language.{0, 0} (Ty B)} [L'.LocallyFinite]
  [L'.Structure (Ty.Dom D)] {f : (∀ n, (Γ n).Dom D) → (a ⇒ b).Dom D}
  {x : (∀ n, (Γ n).Dom D) → a.Dom D}

/-- Functional Application, where no other rule applies. -/
theorem interpret_fa
    (h₁ : s₁.interpret (application.sum L') D Γ ρ lex = [⟨a ⇒ b, f⟩])
    (h₂ : s₂.interpret (application.sum L') D Γ ρ lex = [⟨a, x⟩])
    (h : Language.LocallyFinite.binaryRules (L := L') (a ⇒ b) a = [] := by first | rfl | simp) :
    (bin s₁ s₂).interpret (application.sum L') D Γ ρ lex = [⟨b, fun g ↦ f g (x g)⟩] := by
  simp_all

/-- Functional Application with the function on the right, where no other rule applies. -/
theorem interpret_ba
    (h₁ : s₁.interpret (application.sum L') D Γ ρ lex = [⟨a, x⟩])
    (h₂ : s₂.interpret (application.sum L') D Γ ρ lex = [⟨a ⇒ b, f⟩])
    (h : Language.LocallyFinite.binaryRules (L := L') a (a ⇒ b) = [] := by first | rfl | simp) :
    (bin s₁ s₂).interpret (application.sum L') D Γ ρ lex = [⟨b, fun g ↦ f g (x g)⟩] := by
  simp_all

end Singleton

end Lists

/-! ### A lexicon of sets -/

section Sets

variable (lex : Lx → Set (Σ a, W a))

/-- A word's meanings are the values of the items it may be. -/
@[simp] theorem interpretations_word (w : Lx) :
    (word w).interpretations L D Γ ρ lex = (fun p ↦ ⟨p.1, ρ p.2⟩) '' lex w := by
  simp [interpretations, Leaf.lexSet, Leaf.val, Set.image_image]

/-- A trace means the value the assignment gives its index. -/
@[simp] theorem interpretations_tr (n : ℕ) :
    (tr n).interpretations L D Γ ρ lex = {⟨Γ n, fun g ↦ g n⟩} := by
  simp [interpretations, Leaf.lexSet, Leaf.val]

variable {L Γ ρ lex} {d : Σ a : Ty B, (∀ n, (Γ n).Dom D) → a.Dom D}

/-- A binder's meanings are the functions of the value its index is given. -/
theorem mem_interpretations_binder {n : ℕ} {s : ConstituentStructure Node (Lx ⊕ ℕ)} :
    d ∈ (binder n s).interpretations L D Γ ρ lex ↔ ∃ d₁ ∈ s.interpretations L D Γ ρ lex,
      d = ⟨Γ n ⇒ d₁.1, fun g v ↦ d₁.2 (Function.update g n v)⟩ := by
  simp [interpretations, mem_readings_unary, Interpreter.withAbstraction, typeDriven,
    Language.withAbstraction.structure, Assignments.total]

/-- The meanings of a binary node are those of the rules of the language, at the meanings of its
daughters. -/
theorem mem_interpretations_bin {s₁ s₂ : ConstituentStructure Node (Lx ⊕ ℕ)} :
    d ∈ (bin s₁ s₂).interpretations L D Γ ρ lex ↔
      ∃ d₁ ∈ s₁.interpretations L D Γ ρ lex, ∃ d₂ ∈ s₂.interpretations L D Γ ρ lex,
        ∃ (u : Ty B) (f : L.Binary d₁.1 d₂.1 u),
          d = ⟨u, fun g ↦ M.funMap f (d₁.2 g, d₂.2 g)⟩ := by
  simp only [interpretations, mem_readings_binary, Interpreter.withAbstraction, typeDriven,
    List.mem_map]
  constructor
  · rintro ⟨d₁, h₁, d₂, h₂, _, ⟨⟨u, f⟩, -, rfl⟩, rfl⟩
    exact ⟨d₁, h₁, d₂, h₂, u, f, rfl⟩
  · rintro ⟨d₁, h₁, d₂, h₂, u, f, rfl⟩
    exact ⟨d₁, h₁, d₂, h₂, _, ⟨⟨u, f⟩, Language.LocallyFinite.mem_symbols _, rfl⟩, rfl⟩

end Sets

end ConstituentStructure
