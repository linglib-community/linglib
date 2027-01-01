module

public import Linglib.Core.ModelTheory.ManySorted.Semantics

/-!
# Compositionality

A meaning assigns a value to each term of a many-sorted language, the terms being the complex
expressions that a grammar builds by its rules from lexical items. It is *compositional* if the
value of a complex expression is determined by the rule and the values of the immediate parts.
Equivalently, the rules denote functions on values, and the value of an expression is computed
from those of its lexical items.

The value of an expression may also depend on its linguistic context, which is its position in a
larger expression. A *context typing* sorts linguistic contexts into types, so that the type of the
context of a complex expression determines the types of the contexts of its parts. A meaning
relative to context types is *generally compositional* if the value of a complex expression in a
context is determined by the rule and the values of the parts in theirs, even for two
expressions in contexts of different types. Equivalently, the rules denote functions that do not
depend on the context, and context types affect the value of an expression only through its lexical
items. If the two contexts must have the same type, the condition is weaker, and the functions may
depend on the type.

## Main definitions

* `ManySorted.Language.IsCompositional`: a meaning is compositional.
* `ManySorted.Language.ContextTyping`: the types of the contexts of the parts of an expression.
* `ManySorted.Language.ContextTyping.IsAustere`: the type of the context of a part depends only on
  the rule and the place of the part.
* `ManySorted.Language.ContextTyping.IsGenerallyCompositional`: a meaning relative to context
  types is generally compositional.
* `ManySorted.Language.ContextTyping.IsGenerallyCompositionalWithin`: the same for two
  expressions in contexts of one type.
* `ManySorted.Language.ContextTyping.annotate`: an expression with the type of its context
  recorded at each lexical item.

## Main results

* `ManySorted.Language.isCompositional_realize`: the value of a term in a structure is a
  compositional meaning.
* `ManySorted.Language.isCompositional_iff_exists_structure`: a meaning is compositional exactly
  when it is the value of a term in some structure.
* `ManySorted.Language.ContextTyping.isGenerallyCompositional_iff_exists_structure`: a meaning is
  generally compositional exactly when it is the value of the annotated expression in some
  structure.
* `ManySorted.Language.ContextTyping.IsGenerallyCompositionalWithin.pair`: if the contexts of the
  parts determine the context of the whole, then recording the context type in the value makes a
  meaning that is generally compositional within contexts generally compositional.
* `ManySorted.Language.ContextTyping.IsGenerallyCompositionalWithin.isCompositional_swap`: over an
  austere typing, the function from context types to values is a compositional meaning.

## Implementation notes

A context typing is given by the function that takes the type of the context of a complex
expression to those of its parts. [georgi-2026] starts from a partition of the linguistic contexts
and obtains the function from it. The law `child_congr` says that the context of a part does not
depend on which expression fills the place, as it does not when the context is what remains of the
larger expression once the part is removed.

Meanings are total. A meaning that is undefined at some expressions takes values in `Option`,
where two undefined expressions count as having the same value.

## References

* [georgi-2026]
* [montague-1970]
* [pagin-westerstahl-2010]
-/

@[expose] public section

universe u v w x y

namespace ManySorted.Language

open Term

variable {S : Type u} {L : Language.{u, v} S} {α : S → Type w} {D : S → Type x} {K : Type y}

/-! ### Compositional meanings -/

/-- A meaning is *compositional* if two expressions built by one rule have the same value whenever
their parts do, place by place. -/
def IsCompositional (μ : ∀ ⦃s : S⦄, L.Term α (.of s) → D s) : Prop :=
  ∀ ⦃σ : Signature S⦄ ⦃t : S⦄ (f : L.Functions σ t) (r r' : L.Term α σ),
    (∀ {s : S} (p : σ.Place s), μ (proj p r) = μ (proj p r')) → μ (func f r) = μ (func f r')

/-- The value of a term in a structure is a compositional meaning. -/
theorem isCompositional_realize (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) :
    IsCompositional fun _ (t : L.Term α (.of _)) ↦ t.realize M ρ :=
  fun _ _ f r r' h ↦ congrArg (M.funMap f) <| Signature.Interpret.ext fun p ↦ by
    simpa only [realize_proj] using h p

/-- A *context typing* gives the type of the context of each immediate part of a complex
expression, from the type of the context of the whole. -/
structure ContextTyping (L : Language.{u, v} S) (α : S → Type w) (K : Type y) where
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
def IsGenerallyCompositional (μ : ∀ ⦃s : S⦄, K → L.Term α (.of s) → D s) : Prop :=
  ∀ ⦃σ : Signature S⦄ ⦃t : S⦄ (f : L.Functions σ t) (r r' : L.Term α σ) (k k' : K),
    (∀ {s : S} (p : σ.Place s),
      μ (T.child f r p k) (proj p r) = μ (T.child f r' p k') (proj p r')) →
    μ k (func f r) = μ k' (func f r')

/-- A meaning is generally compositional *within* contexts if two expressions built by one rule,
in contexts of one type, have the same value whenever their parts do. -/
def IsGenerallyCompositionalWithin (μ : ∀ ⦃s : S⦄, K → L.Term α (.of s) → D s) : Prop :=
  ∀ ⦃σ : Signature S⦄ ⦃t : S⦄ (f : L.Functions σ t) (r r' : L.Term α σ) (k : K),
    (∀ {s : S} (p : σ.Place s),
      μ (T.child f r p k) (proj p r) = μ (T.child f r' p k) (proj p r')) →
    μ k (func f r) = μ k (func f r')

variable {T} {μ : ∀ ⦃s : S⦄, K → L.Term α (.of s) → D s}

theorem IsGenerallyCompositional.within (h : T.IsGenerallyCompositional μ) :
    T.IsGenerallyCompositionalWithin μ :=
  fun _ _ f r r' k ↦ h f r r' k k

/-- A meaning that does not depend on the context is generally compositional exactly when it is
compositional. -/
theorem isGenerallyCompositional_const_iff [Nonempty K] {ν : ∀ ⦃s : S⦄, L.Term α (.of s) → D s} :
    T.IsGenerallyCompositional (fun s _ ↦ ν (s := s)) ↔ IsCompositional ν :=
  ⟨fun h _ _ f r r' ↦ h f r r' (Classical.arbitrary K) (Classical.arbitrary K),
    fun h _ _ f r r' _ _ ↦ h f r r'⟩

/-- If the contexts of the parts determine the context of the whole, then a meaning that is
generally compositional within contexts becomes generally compositional when the context type is
recorded in the value. -/
theorem IsGenerallyCompositionalWithin.pair (h : T.IsGenerallyCompositionalWithin μ)
    (hT : ∀ ⦃σ : Signature S⦄ ⦃t : S⦄ (f : L.Functions σ t) (r r' : L.Term α σ) (k k' : K),
      (∀ {s : S} (p : σ.Place s), T.child f r p k = T.child f r' p k') → k = k') :
    T.IsGenerallyCompositional (D := fun s ↦ K × D s) fun _ k t ↦ (k, μ k t) := by
  intro σ t f r r' k k' H
  obtain rfl := hT f r r' k k' fun p ↦ congrArg Prod.fst (H p)
  exact Prod.ext rfl (h f r r' k fun p ↦ congrArg Prod.snd (H p))

/-- Over an austere typing, a meaning that is generally compositional within contexts is a
compositional meaning whose values are functions of the context type. -/
theorem IsGenerallyCompositionalWithin.isCompositional_swap
    (h : T.IsGenerallyCompositionalWithin μ) (hT : T.IsAustere) :
    IsCompositional (D := fun s ↦ K → D s) fun _ t k ↦ μ k t :=
  fun _ _ f r r' H ↦ funext fun k ↦ h f r r' k fun p ↦ by
    rw [hT f r r' p]; exact congrFun (H p) _

/-! ### Annotated expressions -/

variable (T)

/-- The expression with the type of its context recorded at each lexical item, given the type of
the context at each place of its shape. -/
def annotate : {σ : Signature S} → (∀ {s : S}, σ.Place s → K) → L.Term α σ →
    L.Term (fun s ↦ K × α s) σ
  | _, c, var x => var (c .here, x)
  | _, c, func f r => func f (annotate (fun p ↦ T.child f r p (c .here)) r)
  | _, c, prod a b => prod (annotate (fun p ↦ c (.left p)) a) (annotate (fun p ↦ c (.right p)) b)
  | _, _, nil => nil

theorem proj_annotate {σ : Signature S} {s : S} (p : σ.Place s) (c : ∀ {s : S}, σ.Place s → K)
    (t : L.Term α σ) : proj p (T.annotate c t) = T.annotate (fun _ ↦ c p) (proj p t) := by
  induction p with
  | here =>
    have : @c = fun _ _ ↦ c .here := by funext _ q; cases q; rfl
    exact congrArg (fun c' : ∀ s, Signature.Place _ s → K ↦ T.annotate (fun {s} ↦ c' s) t) this
  | left p ih => cases t with | prod a b => exact ih _ a
  | right p ih => cases t with | prod a b => exact ih _ b

/-- An expression without its annotation has the value of the annotated one when the values of
lexical items ignore the annotation. -/
theorem realize_annotate_snd (M : L.Structure D) (ρ : ∀ {s : S}, α s → D s) {σ : Signature S}
    (c : ∀ {s : S}, σ.Place s → K) (t : L.Term α σ) :
    (T.annotate c t).realize M (fun x ↦ ρ x.2) = t.realize M ρ := by
  induction t with
  | var x => rfl
  | func f r ih => exact congrArg (M.funMap f) (ih _)
  | prod a b iha ihb => exact Prod.ext (iha _) (ihb _)
  | nil => rfl

variable {T}

/-- A meaning is generally compositional exactly when it is the value of the annotated expression
in some structure, so that the context bears only on the values of lexical items. -/
theorem isGenerallyCompositional_iff_exists_structure [∀ s, Nonempty (D s)] :
    T.IsGenerallyCompositional μ ↔ ∃ M : L.Structure D, ∀ {s : S} (k : K) (t : L.Term α (.of s)),
      μ k t = (T.annotate (fun _ ↦ k) t).realize M fun x ↦ μ x.1 (var x.2) := by
  classical
  constructor
  · intro h
    let M : L.Structure D := ⟨fun {σ t} f a ↦
      if H : ∃ (r : L.Term α σ) (k : K), ∀ {s : S} (p : σ.Place s),
        p.val a = μ (T.child f r p k) (proj p r)
      then μ H.choose_spec.choose (func f H.choose) else Classical.arbitrary _⟩
    have hM {σ : Signature S} {t : S} (f : L.Functions σ t) (r : L.Term α σ) (k : K)
        (a : σ.Interpret D) (ha : ∀ {s : S} (p : σ.Place s),
          p.val a = μ (T.child f r p k) (proj p r)) : M.funMap f a = μ k (func f r) := by
      have H : ∃ (r : L.Term α σ) (k : K), ∀ {s : S} (p : σ.Place s),
        p.val a = μ (T.child f r p k) (proj p r) := ⟨r, k, ha⟩
      refine (dite_eq_left H).trans (h f _ _ _ _ fun p ↦ ?_)
      rw [← H.choose_spec.choose_spec p, ha p]
    refine ⟨M, fun {s} k t ↦ ?_⟩
    suffices ∀ {σ : Signature S} (t : L.Term α σ) (c : ∀ {s : S}, σ.Place s → K) {s : S}
        (p : σ.Place s), p.val ((T.annotate c t).realize M fun x ↦ μ x.1 (var x.2)) =
          μ (c p) (proj p t) from (this t (fun _ ↦ k) .here).symm
    intro σ t
    induction t with
    | var x => intro c s p; cases p; rfl
    | func f r ih => intro c s p; cases p; exact hM f r _ _ fun p ↦ ih _ p
    | prod a b iha ihb =>
      intro c s p
      cases p with
      | left p => exact iha _ p
      | right p => exact ihb _ p
    | nil => intro c s p; cases p
  · rintro ⟨M, hM⟩ σ t f r r' k k' H
    rw [hM, hM]
    refine congrArg (M.funMap f) (Signature.Interpret.ext fun p ↦ ?_)
    rw [← realize_proj, ← realize_proj, proj_annotate, proj_annotate, ← hM, ← hM]
    exact H p

end ContextTyping

/-- A meaning is compositional exactly when it is the value of a term in some structure. -/
theorem isCompositional_iff_exists_structure [∀ s, Nonempty (D s)]
    {μ : ∀ ⦃s : S⦄, L.Term α (.of s) → D s} :
    IsCompositional μ ↔ ∃ M : L.Structure D, ∀ {s : S} (t : L.Term α (.of s)),
      μ t = t.realize M fun x ↦ μ (var x) := by
  let T : ContextTyping L α Unit := ⟨fun _ _ _ _ k ↦ k, fun _ _ _ _ _ _ _ ↦ rfl⟩
  rw [← T.isGenerallyCompositional_const_iff, T.isGenerallyCompositional_iff_exists_structure]
  simp only [T.realize_annotate_snd _ fun {s} (x : α s) ↦ μ (var x), forall_const]

end ManySorted.Language
