/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Control.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Image

/-!
# Meanings with alternatives

A *meaning with alternatives* is a pair of an ordinary denotation and a set of alternatives. In *Ann
likes BEN* the ordinary denotation is the proposition that Ann likes Ben, and the alternatives are
the propositions that Ann likes `x`, for each individual `x`. Two such meanings compose by applying
the ordinary values to each other and collecting the applications of alternative functions to
alternative arguments.

A meaning is *Given* if its only alternative is its ordinary value.

## Main definitions

* `WithAlternatives`: an ordinary value together with a set of alternatives.
* `WithAlternatives.unfeatured`, `WithAlternatives.focused`: the meanings of an unfocused and of an
  F-marked expression.
* `WithAlternatives.WellFormed`: the alternatives include the ordinary value.
* `WithAlternatives.Given`: the alternatives have collapsed to a singleton.
* `WithAlternatives.map₂`: binary composition.

## Main results

* `WithAlternatives.mem_alternatives_seq`: Hamblin functional application.
* `WithAlternatives.Given.alternatives_seq`: a Given function contributes only its ordinary value.

## Implementation notes

The monad lives in one universe; binary composition across universes is `WithAlternatives.map₂`,
the same composition with `Set.image2` as its alternatives.

## References

* [rooth-1985]
* [rooth-1992]
* [kratzer-selkirk-2020]
-/

@[expose] public section

/-- A **meaning with alternatives** is an ordinary denotation together with the alternatives that
the expression evokes ([rooth-1992]). -/
@[ext]
structure WithAlternatives (α : Type*) where
  /-- The denotation the expression would have with no focus on it. -/
  ordinary : α
  /-- The alternatives the expression evokes. Rooth's containment constraint, that they include
  the ordinary value, is the predicate `WellFormed` rather than a field, since a strong restriction
  in Büring's unalternative semantics excludes that value. -/
  alternatives : Set α

/-- The meaning of an expression without a focus feature evokes only its ordinary value. -/
def WithAlternatives.unfeatured {α : Type*} (x : α) : WithAlternatives α :=
  { ordinary := x, alternatives := {x} }

@[simp] theorem WithAlternatives.unfeatured_ordinary {α : Type*} (x : α) :
    (WithAlternatives.unfeatured x).ordinary = x := rfl

@[simp] theorem WithAlternatives.unfeatured_alternatives {α : Type*} (x : α) :
    (WithAlternatives.unfeatured x).alternatives = {x} := rfl

/-- The meaning of an F-marked expression evokes every value of its type ([rooth-1992]). -/
def WithAlternatives.focused {α : Type*} (x : α) : WithAlternatives α :=
  { ordinary := x, alternatives := Set.univ }

@[simp] theorem WithAlternatives.focused_ordinary {α : Type*} (x : α) :
    (WithAlternatives.focused x).ordinary = x := rfl

@[simp] theorem WithAlternatives.focused_alternatives {α : Type*} (x : α) :
    (WithAlternatives.focused x).alternatives = Set.univ := rfl

/-! ### Composition

The unit `pure` is `unfeatured`, and `<$>` and `<*>` are the recursive clauses of the
two-dimensional semantics. -/

namespace WithAlternatives

universe u
variable {α β : Type u}

instance : Monad WithAlternatives where
  pure := unfeatured
  bind m f := ⟨(f m.ordinary).ordinary, ⋃ a ∈ m.alternatives, (f a).alternatives⟩

instance : LawfulMonad WithAlternatives := LawfulMonad.mk'
  (id_map := fun m => by
    cases m; simp [Functor.map, unfeatured])
  (pure_bind := fun x f => by
    simp [bind, pure, unfeatured])
  (bind_assoc := fun m f g => by
    cases m; simp [bind])

@[simp] theorem ordinary_pure (x : α) : (pure x : WithAlternatives α).ordinary = x := rfl

@[simp] theorem ordinary_bind (m : WithAlternatives α) (f : α → WithAlternatives β) :
    (m >>= f).ordinary = (f m.ordinary).ordinary := rfl

@[simp] theorem ordinary_map (f : α → β) (m : WithAlternatives α) :
    (f <$> m).ordinary = f m.ordinary := rfl

@[simp] theorem ordinary_seq (mf : WithAlternatives (α → β)) (ma : WithAlternatives α) :
    (mf <*> ma).ordinary = mf.ordinary ma.ordinary := rfl

@[simp] theorem mem_alternatives_map {f : α → β} {m : WithAlternatives α} {b : β} :
    b ∈ (f <$> m).alternatives ↔ ∃ a ∈ m.alternatives, f a = b := by
  simp [Functor.map, unfeatured, eq_comm]

/-- **Hamblin functional application**: the alternatives of an application are the applications of
an alternative function to an alternative argument. -/
@[simp] theorem mem_alternatives_seq {mf : WithAlternatives (α → β)} {ma : WithAlternatives α}
    {b : β} :
    b ∈ (mf <*> ma).alternatives ↔ ∃ g ∈ mf.alternatives, ∃ a ∈ ma.alternatives, g a = b := by
  simp [Seq.seq, unfeatured, eq_comm]

theorem alternatives_map_focused (f : α → β) (x : α) :
    (f <$> focused x).alternatives = Set.range f := by
  ext b; simp [focused]

/-! ### The alternatives as a morphism into the `Set` applicative

With the laws above these exhibit the monad as a span `Id ⟵ WithAlternatives ⟶ Set`: ordinary
denotation and alternative set are its two structure-preserving projections. -/

theorem alternatives_pure (a : α) : (pure a : WithAlternatives α).alternatives = {a} := by
  ext b; simp [pure, unfeatured]

theorem alternatives_seq (mf : WithAlternatives (α → β)) (ma : WithAlternatives α) :
    (mf <*> ma).alternatives = mf.alternatives.seq ma.alternatives := by
  ext b; simp only [mem_alternatives_seq, Set.mem_seq_iff]

theorem alternatives_bind (m : WithAlternatives α) (f : α → WithAlternatives β) :
    (m >>= f).alternatives = {b | ∃ a ∈ m.alternatives, b ∈ (f a).alternatives} := by
  ext b; simp [Bind.bind, bind]

/-- Hamblin composition does not depend on the order in which the daughters are composed, since
both dimensions, `Id` and `Set`, are commutative. -/
instance : CommApplicative WithAlternatives where
  commutative_prod a b := by
    refine WithAlternatives.ext rfl (Set.ext fun p ↦ ?_)
    simp only [mem_alternatives_seq, mem_alternatives_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, x, hx, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩

theorem seq_eq_bind_seq_pure (mf : WithAlternatives (α → β)) (mx : WithAlternatives α) :
    mf <*> mx = mx >>= fun x ↦ mf <*> pure x := by
  have h := CommApplicative.commutative_map mf mx (f := fun g x ↦ g x)
  simp only [id_map', seq_eq_bind_map, bind_map_left] at h
  simp only [seq_eq_bind_map, map_pure, bind_pure_comp]
  exact h

/-- A meaning is **well-formed** if its alternatives contain its ordinary value. -/
def WellFormed (m : WithAlternatives α) : Prop := m.ordinary ∈ m.alternatives

theorem WellFormed.unfeatured (x : α) :
    (WithAlternatives.unfeatured x).WellFormed := rfl

theorem WellFormed.focused (x : α) : (WithAlternatives.focused x).WellFormed := Set.mem_univ x

theorem WellFormed.bind {m : WithAlternatives α} {f : α → WithAlternatives β}
    (hm : m.WellFormed) (hf : ∀ a, (f a).WellFormed) :
    (m >>= f).WellFormed :=
  Set.mem_biUnion hm (hf _)

theorem WellFormed.map {f : α → β} {m : WithAlternatives α} (hm : m.WellFormed) :
    (f <$> m).WellFormed :=
  hm.bind fun a => WellFormed.unfeatured (f a)

theorem WellFormed.seq {mf : WithAlternatives (α → β)} {ma : WithAlternatives α}
    (hf : mf.WellFormed) (ha : ma.WellFormed) : (mf <*> ma).WellFormed :=
  mem_alternatives_seq.2 ⟨_, hf, _, ha, rfl⟩

/-! ### Givenness -/

/-- A meaning is **Given** with respect to `a` if its alternatives are `{a}`. -/
def Given (m : WithAlternatives α) (a : α) : Prop := m.alternatives = {a}

theorem Given.unfeatured (x : α) : (unfeatured x).Given x :=
  unfeatured_alternatives x

theorem alternatives_seq_eq_univ {mf : WithAlternatives (α → β)} {ma : WithAlternatives α}
    (hf : mf.alternatives = Set.univ) (ha : ma.alternatives.Nonempty) :
    (mf <*> ma).alternatives = Set.univ :=
  let ⟨a, ha⟩ := ha
  Set.eq_univ_of_forall fun b ↦ mem_alternatives_seq.2 ⟨fun _ ↦ b, hf ▸ Set.mem_univ _, a, ha, rfl⟩

/-- The alternatives of an application of a Given function are the values of the function at the
alternatives of the argument. -/
theorem Given.alternatives_seq {mf : WithAlternatives (α → β)} {f : α → β}
    (h : mf.Given f) (ma : WithAlternatives α) :
    (mf <*> ma).alternatives = f '' ma.alternatives := by
  ext b
  simp only [mem_alternatives_seq, Set.mem_image]
  constructor
  · rintro ⟨g, hg, a, ha, rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp (h ▸ hg)
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f, h ▸ rfl, a, ha, rfl⟩

end WithAlternatives

/-! ### Binary composition -/

namespace WithAlternatives

variable {α β γ : Type*} {f : α → β → γ} {a : WithAlternatives α} {b : WithAlternatives β}

theorem not_given_of_nontrivial {m : WithAlternatives α} (h : m.alternatives.Nontrivial)
    (x : α) : ¬ m.Given x :=
  h.ne_singleton

/-- **Binary composition** by `f` applies `f` to the ordinary values and to each pair of
alternatives. -/
def map₂ (f : α → β → γ) (a : WithAlternatives α) (b : WithAlternatives β) :
    WithAlternatives γ :=
  ⟨f a.ordinary b.ordinary, Set.image2 f a.alternatives b.alternatives⟩

@[simp] theorem ordinary_map₂ (f : α → β → γ) (a : WithAlternatives α) (b : WithAlternatives β) :
    (map₂ f a b).ordinary = f a.ordinary b.ordinary := rfl

@[simp] theorem alternatives_map₂ (f : α → β → γ) (a : WithAlternatives α)
    (b : WithAlternatives β) :
    (map₂ f a b).alternatives = Set.image2 f a.alternatives b.alternatives := rfl

theorem WellFormed.map₂ (ha : a.WellFormed) (hb : b.WellFormed) : (map₂ f a b).WellFormed :=
  Set.mem_image2_of_mem ha hb

universe u in
theorem map₂_eq_seq {α β γ : Type u} (f : α → β → γ) (a : WithAlternatives α)
    (b : WithAlternatives β) : map₂ f a b = f <$> a <*> b := by
  refine WithAlternatives.ext rfl (Set.ext fun c ↦ ?_)
  simp only [alternatives_map₂, Set.mem_image2, mem_alternatives_seq, mem_alternatives_map]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, y, hy, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

end WithAlternatives
