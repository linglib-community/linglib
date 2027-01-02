module

public import Linglib.Core.ModelTheory.ManySorted.LogicalRelation
public import Linglib.Semantics.Composition.Effect
public import Linglib.Semantics.Composition.Basic

/-!
# Predicate abstraction

Heim and Kratzer interpret a constituent relative to an assignment. The index that a moved phrase
leaves *abstracts* over the value the assignment gives it, so the sister of *who* in *who Mary saw*
denotes the property of being seen by Mary.

A language with predicate abstraction is the sum of a language of rules and abstraction over each
index. In its structure sisters combine at one assignment, and an abstract is a function of the
value that the assignment is modified to give the index.

## Main definitions

* `Interpreter.PredicateAbstraction`, `Interpreter.abstraction`: abstraction over an index.
* `ManySorted.Language.withAbstraction`: a language of rules with predicate abstraction.
* `ManySorted.Language.withAbstraction.structure`: values relative to an assignment.
* `Interpreter.withAbstraction`: an interpreter that admits abstraction at an index.
* `ManySorted.Language.withAbstraction.realize_subst`: substitution for a trace is evaluation at a
  modified assignment.

## References

* [heim-kratzer-1998]
-/

@[expose] public section

open ManySorted

namespace Interpreter

variable {B ι : Type} {Γ : ι → Ty B} {L : Language.{0, 0} (Ty B)}

/-- Predicate abstraction, for indices typed by `Γ`: over an index, a constituent of any type is
a function of the values of the index's type. -/
inductive PredicateAbstraction (Γ : ι → Ty B) : Ty B → Ty B → Type
  /-- Abstraction over the index `n`. -/
  | index (n : ι) (b : Ty B) : PredicateAbstraction Γ b (Γ n ⇒ b)

/-- Abstraction over indices typed by `Γ`, as a language over the types. -/
@[reducible] def abstraction (Γ : ι → Ty B) : Language.{0, 0} (Ty B) :=
  .mk₂ (PredicateAbstraction Γ) fun _ _ _ ↦ PEmpty

/-- The index a symbol of abstraction abstracts over. -/
def abstraction.index {σ : Signature (Ty B)} {u : Ty B} (f : (abstraction Γ).Functions σ u) : ι :=
  Language.mk₂Cases (motive := fun _ _ _ ↦ ι) (fun | .index n _ => n) nofun f

end Interpreter

/-- A language of rules with predicate abstraction over indices typed by `Γ`. -/
abbrev ManySorted.Language.withAbstraction {B ι : Type} (L : Language.{0, 0} (Interpreter.Ty B))
    (Γ : ι → Interpreter.Ty B) : Language.{0, 0} (Interpreter.Ty B) :=
  L.sum (Interpreter.abstraction Γ)

namespace Interpreter

variable {B ι : Type} [DecidableEq ι] {Γ : ι → Ty B}

/-- Abstraction relative to an assignment: the abstract over an index is the function of the value
the assignment is modified to give it. -/
@[instance_reducible] def abstraction.structure (D : B → Type) (Γ : ι → Ty B) :
    (abstraction Γ).Structure fun a ↦ (∀ n, (Γ n).Dom D) → a.Dom D :=
  .mk₂ (fun | .index n _, body => fun g v ↦ body (Function.update g n v)) nofun

@[simp] theorem abstraction.funMap_index (D : B → Type) (n : ι) (b : Ty B)
    (body : (∀ n, (Γ n).Dom D) → b.Dom D) :
    (abstraction.structure D Γ).funMap (σ := .of b) (t := Γ n ⇒ b)
        (PredicateAbstraction.index n b) body =
      fun g v ↦ body (Function.update g n v) := rfl

end Interpreter

namespace ManySorted.Language.withAbstraction

open Interpreter

variable {B ι : Type} [DecidableEq ι] {L : Language.{0, 0} (Ty B)} {D D' : B → Type}

/-- The values of a language with predicate abstraction relative to an assignment: the rules of
the language apply at one assignment, and the abstract over an index is the function of the
value the assignment is modified to give it. -/
@[instance_reducible] def «structure» (D : B → Type) [M : L.Structure (Ty.Dom D)] (Γ : ι → Ty B) :
    (L.withAbstraction Γ).Structure fun a ↦ (∀ n, (Γ n).Dom D) → a.Dom D :=
  (M.pi _).sum (abstraction.structure D Γ)

variable {Γ : ι → Ty B}

/-- A logical relation between two structures for a language that relates the functions taking
related values to related values is one between the structures relative to assignments that give
each index related values. -/
theorem isLogicalRel [M : L.Structure (Ty.Dom D)] [M' : L.Structure (Ty.Dom D')]
    {R : ∀ a : Ty B, a.Dom D → a.Dom D' → Prop} (h : M.IsLogicalRel M' R)
    (hlam : ∀ {a b : Ty B} (F : (a ⇒ b).Dom D) (F' : (a ⇒ b).Dom D'),
      (∀ v v', R a v v' → R b (F v) (F' v')) → R (a ⇒ b) F F') :
    (withAbstraction.structure D (M := M) Γ).IsLogicalRel (withAbstraction.structure D' (M := M') Γ)
      fun a v v' ↦ ∀ g g', (∀ n, R (Γ n) (g n) (g' n)) → R a (v g) (v' g') :=
  (h.pi _).sum (.mk₂
    (fun
      | .index n _ => fun _ _ hb g g' hg ↦ hlam _ _ fun v v' hv ↦ hb _ _ fun m ↦ by
        obtain rfl | hm := eq_or_ne m n
        · simpa using hv
        · simpa [hm] using hg m)
    nofun)

/-! ### Substitution and raising

A derivation with another substituted for a trace has the value the derivation has at the
assignment modified to give the trace's index the value of what is substituted. Raising a
constituent of the bound type is therefore β-expansion and changes nothing: scope is taken only
where the trace is of another type than what moved. -/

section Raising

variable {W : Ty B → Type}

/-- The indices a derivation abstracts over. -/
def binders : {σ : Signature (Ty B)} → (L.withAbstraction Γ).Term W σ → Set ι
  | _, .var _ => ∅
  | _, .func (.inr f) r => insert (abstraction.index f) (binders r)
  | _, .func (.inl _) r => binders r
  | _, .prod a b => binders a ∪ binders b
  | _, .nil => ∅

variable [M : L.Structure (Ty.Dom D)] (ρ : ∀ {a : Ty B}, W a → (∀ n, (Γ n).Dom D) → a.Dom D)
  (θ : ∀ {a : Ty B}, W a → (L.withAbstraction Γ).Deriv W a) (n : ι)
  (val : (∀ n, (Γ n).Dom D) → (Γ n).Dom D)

/-- Substitution in a derivation is evaluation at a modified assignment: where each item's
substitute has the value the item has once the assignment gives the index `n` the value `val`,
and the derivation abstracts over no index that is `n` or that `val` depends on, the derivation
has, with the substitutes for its items, the value it has at the assignment so modified. -/
theorem realize_subst
    (hθ : ∀ {a : Ty B} (w : W a) (g : ∀ n, (Γ n).Dom D),
      (θ w).realize (withAbstraction.structure D Γ) ρ g = ρ w (Function.update g n (val g)))
    {σ : Signature (Ty B)} (d : (L.withAbstraction Γ).Term W σ)
    (hd : ∀ m ∈ binders d, m ≠ n ∧ ∀ g u, val (Function.update g m u) = val g)
    (g : ∀ n, (Γ n).Dom D) :
    Signature.Interpret.app ((d.subst θ).realize (withAbstraction.structure D Γ) ρ) g =
      Signature.Interpret.app (d.realize (withAbstraction.structure D Γ) ρ)
        (Function.update g n (val g)) := by
  induction d generalizing g with
  | var w => exact hθ w g
  | nil => rfl
  | prod a b iha ihb =>
    exact Prod.ext (iha (fun k hk ↦ hd k (.inl hk)) g) (ihb (fun k hk ↦ hd k (.inr hk)) g)
  | @func σ' u f r ih =>
    cases f with
    | inl f =>
      show M.funMap f _ = M.funMap f _
      rw [ih (fun k hk ↦ hd k hk) g]
    | inr f =>
      cases σ' with
      | nil => exact nomatch f
      | prod σ₁ σ₂ => cases σ₁ <;> cases σ₂ <;> exact nomatch f
      | of a =>
        cases f with
        | index m b =>
          have hm := hd m (Set.mem_insert _ _)
          show (fun v ↦ (r.subst θ).realize _ ρ (Function.update g m v)) =
            fun v ↦ r.realize _ ρ (Function.update (Function.update g n (val g)) m v)
          funext v
          have := ih (fun k hk ↦ hd k (Set.mem_insert_of_mem _ hk)) (Function.update g m v)
          rw [Signature.Interpret.app_of, Signature.Interpret.app_of] at this
          rw [this, hm.2, Function.update_comm hm.1.symm]

/-- Raising is β-expansion: where a rule applies an abstract to a value of the bound type by
substitution, a constituent of that type combined with the abstract over the index of its
traces has the value of the derivation with the constituent in their place. -/
theorem realize_raise {b : Ty B} (ba : L.Binary (Γ n) (Γ n ⇒ b) b)
    (hβ : ∀ (v : (Γ n).Dom D) (F : (Γ n ⇒ b).Dom D), M.funMap ba (v, F) = F v)
    (a : (L.withAbstraction Γ).Deriv W (Γ n))
    (hθ : ∀ {c : Ty B} (w : W c) (g : ∀ n, (Γ n).Dom D),
      (θ w).realize (withAbstraction.structure D Γ) ρ g =
        ρ w (Function.update g n (a.realize (withAbstraction.structure D Γ) ρ g)))
    (d : (L.withAbstraction Γ).Deriv W b)
    (hd : ∀ m ∈ binders d, m ≠ n ∧ ∀ g u,
      a.realize (withAbstraction.structure D Γ) ρ (Function.update g m u) =
        a.realize (withAbstraction.structure D Γ) ρ g) :
    (Deriv.binary (L := L.withAbstraction Γ) (.inl ba) a
      (Deriv.unary (Language.Sum.inr (PredicateAbstraction.index n b)) d)).realize
        (withAbstraction.structure D Γ) ρ =
      (d.subst θ).realize (withAbstraction.structure D Γ) ρ := by
  funext g
  have := realize_subst ρ θ n _ hθ d hd g
  rw [Signature.Interpret.app_of, Signature.Interpret.app_of] at this
  rw [this]
  exact hβ _ _

end Raising

end ManySorted.Language.withAbstraction

namespace Interpreter

variable {B ι : Type} {L : Language.{0, 0} (Ty B)}

/-- An interpreter with predicate abstraction: an index admits abstraction over it, and any
other node what the interpreter admits. -/
def withAbstraction (I : Interpreter L (Node ι)) (Γ : ι → Ty B) :
    Interpreter (L.withAbstraction Γ) (Node ι) where
  unary
    | .index n, b => [⟨Γ n ⇒ b, Language.Sum.inr (PredicateAbstraction.index n b)⟩]
    | k, b => (I.unary k b).map fun ⟨c, s⟩ ↦ ⟨c, .inl s⟩
  binary k l r := (I.binary k l r).map fun ⟨u, m⟩ ↦ ⟨u, .inl m⟩

end Interpreter
