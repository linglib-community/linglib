module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Affectedness

A predicate *affects* a theme to one of four degrees, according to how specific it is about the
theme's change along a scale. *Eat the apple* says that the apple reached a final state, *cool the
soup* that the soup changed by some amount, and *wipe the table* only that it could have changed. A
predicate may entail that the theme reaches a goal the predicate fixes (a quantized change), that
the theme reaches some goal (a non-quantized change), that the theme is related to a scale without
necessarily changing (potential for change), or nothing about change at all. Each degree is an
existential generalization of the one above it, over the goal, over the result, and over the scalar
relation, so a predicate that has one degree has every weaker one. The degree of affectedness of a
predicate is the strongest degree it has.

The goal of a quantized change may depend on the theme, as the goal of *eat* is the size of what is
eaten, but not on the event: `∀ x, ∃ g, ∀ e` against the `∀ x e, ∃ g` of a non-quantized change. The
non-quantized changes are the joins of quantized ones, and a non-quantized change is quantized when
the events of each theme all reach one goal.

## Main definitions

* `ArgumentStructure.AffectednessDegree`: the four degrees, ordered by strength.
* `ArgumentStructure.QuantizedChange`: the predicate entails that the theme reaches a goal it fixes.
* `ArgumentStructure.NonQuantizedChange`: the predicate entails that the theme reaches some goal.
* `ArgumentStructure.PotentialChange`: the predicate relates the theme to a scale.
* `ArgumentStructure.AffectednessDegree.Holds`: the condition each degree names.
* `ArgumentStructure.affectedness`: the strongest degree a predicate has.

## Main results

* `ArgumentStructure.nonQuantizedChange_iff_exists_iSup`: a non-quantized change is a join of
  quantized changes.
* `ArgumentStructure.NonQuantizedChange.exists_quantizedChange_iff`: a non-quantized change is
  quantized exactly when the events of each theme all reach one goal.
* `ArgumentStructure.AffectednessDegree.holds_antitone`: each degree entails every weaker one.
* `ArgumentStructure.le_affectedness_iff`: a predicate has the degrees at most as strong as its
  degree of affectedness.
* `ArgumentStructure.affectedness_antitone`: a predicate that entails another is at least as
  affecting.
* `ArgumentStructure.exists_affectedness_eq`: every degree is the degree of some predicate.

## Implementation notes

* A predicate `φ x e` comes with its scalar θ-relation `θ x s e`, relating its theme to a scale in
  an event, and a result relation `R x s g e`, the theme reaching the state `g` on the scale `s`.
  Beavers defines the result only together with the predicate's scalar relation, so the result
  conditions conjoin the two, and every step of the hierarchy is then existential generalization.
* Potential for change is lexical data, not a consequence of the predicate's truth conditions.
  Beavers's existential over θ-relations is trivial unless it ranges over the predicate's own roles,
  so the scalar relation `θ` is a parameter, and any predicate has potential for change under
  `θ := fun _ _ _ ↦ True`. For the same reason the unspecified degree holds of every predicate.
* The goal of a quantized change is a function `g : α → G` of the theme, since Beavers defines the
  degrees for a given theme. A predicate such as *break*, with one goal for all themes, has a
  constant function.
* Beavers binds the event existentially and states the degrees of a sentence. Here they are stated
  of a relation between themes and events.

## References

* [beavers-2011]
-/

@[expose] public section

namespace ArgumentStructure

/-! ### The degrees -/

/-- The degrees of affectedness, weakest first ([beavers-2011] (62)). -/
inductive AffectednessDegree where
  /-- Nothing is entailed about change, as for the object of *see* or *ponder*. -/
  | unspecified
  /-- The theme is related to a scale without necessarily changing, as for *hit* or *wipe*. -/
  | potential
  /-- The theme reaches some goal on a scale, as for *widen* or *cool*. -/
  | nonquantized
  /-- The theme reaches a goal the predicate fixes, as for *break* or *destroy*. -/
  | quantized
  deriving DecidableEq, Fintype, Repr, Inhabited

namespace AffectednessDegree

/-- The strength of a degree is its position in the chain. -/
def strength : AffectednessDegree → ℕ
  | .unspecified => 0
  | .potential => 1
  | .nonquantized => 2
  | .quantized => 3

theorem strength_injective : Function.Injective strength :=
  fun a b ↦ by cases a <;> cases b <;> simp [strength]

instance : LinearOrder AffectednessDegree := .lift' strength strength_injective

theorem le_iff_strength_le {a b : AffectednessDegree} : a ≤ b ↔ a.strength ≤ b.strength :=
  Iff.rfl

/-- The strength of a degree, as an order embedding into the natural numbers. -/
def strengthOrderEmbedding : AffectednessDegree ↪o ℕ :=
  ⟨⟨strength, strength_injective⟩, le_iff_strength_le.symm⟩

@[simp] theorem coe_strengthOrderEmbedding : ⇑strengthOrderEmbedding = strength := rfl

instance : OrderBot AffectednessDegree where
  bot := .unspecified
  bot_le a := by cases a <;> decide

end AffectednessDegree

/-! ### The affectedness conditions -/

section Conditions

variable {α S G β : Type*} (θ : α → S → β → Prop) (R : α → S → G → β → Prop)
  (φ : α → β → Prop)

/-- A predicate effects a **quantized change** to the goals `g` when every event of it relates its
theme `x` to a scale on which the theme reaches `g x` ([beavers-2011] (60a)). -/
def QuantizedChange (g : α → G) : Prop := ∀ x e, φ x e → ∃ s, θ x s e ∧ R x s (g x) e

/-- A predicate effects a **non-quantized change** when every event of it relates its theme to a
scale on which the theme reaches some goal ([beavers-2011] (60b)). -/
def NonQuantizedChange : Prop := ∀ x e, φ x e → ∃ s, θ x s e ∧ ∃ g, R x s g e

/-- A predicate gives its theme **potential for change** when every event of it relates the theme
to a scale ([beavers-2011] (60c)). -/
def PotentialChange : Prop := ∀ x e, φ x e → ∃ s, θ x s e

variable {θ R φ}

theorem QuantizedChange.nonQuantizedChange {g : α → G} (h : QuantizedChange θ R φ g) :
    NonQuantizedChange θ R φ :=
  fun x e hx ↦ let ⟨s, hs, hg⟩ := h x e hx; ⟨s, hs, g x, hg⟩

theorem NonQuantizedChange.potentialChange (h : NonQuantizedChange θ R φ) :
    PotentialChange θ φ :=
  fun x e hx ↦ let ⟨s, hs, _⟩ := h x e hx; ⟨s, hs⟩

theorem nonQuantizedChange_iSup_iff {ι : Sort*} {ψ : ι → α → β → Prop} :
    NonQuantizedChange θ R (⨆ i, ψ i) ↔ ∀ i, NonQuantizedChange θ R (ψ i) :=
  iSup_le_iff (a := fun x e ↦ ∃ s, θ x s e ∧ ∃ g, R x s g e)

/-- A predicate effects a non-quantized change exactly when it is a join of predicates that each
effect a quantized change to one goal for all themes. -/
theorem nonQuantizedChange_iff_exists_iSup :
    NonQuantizedChange θ R φ ↔
      ∃ ψ : G → α → β → Prop, (∀ g, QuantizedChange θ R (ψ g) fun _ ↦ g) ∧ φ = ⨆ g, ψ g := by
  refine ⟨fun h ↦ ⟨fun g x e ↦ φ x e ∧ ∃ s, θ x s e ∧ R x s g e, fun _ _ _ ↦ And.right, ?_⟩, ?_⟩
  · ext x e
    simp only [iSup_apply, iSup_Prop_eq, exists_and_left]
    exact ⟨fun hx ↦ ⟨hx, let ⟨s, hs, g, hg⟩ := h x e hx; ⟨g, s, hs, hg⟩⟩, And.left⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact nonQuantizedChange_iSup_iff.2 fun g ↦ (hψ g).nonQuantizedChange

/-- Under a quantized change to `g`, a quantity of the theme and the event that each result fixes
at its goal has the value `g x` at every event of the predicate with the theme `x`. -/
theorem QuantizedChange.eq_of_result {f : α → β → G} {g : α → G} (h : QuantizedChange θ R φ g)
    (hR : ∀ x s e, θ x s e → R x s (g x) e → f x e = g x) {x : α} {e : β} (hx : φ x e) :
    f x e = g x :=
  let ⟨s, hs, hg⟩ := h x e hx
  hR x s e hs hg

/-- When each result fixes a quantity `f` of the theme and the event at its goal, a non-quantized
change is quantized exactly when `f` takes one value on the events of each theme. -/
theorem NonQuantizedChange.exists_quantizedChange_iff [Nonempty G] {f : α → β → G}
    (h : NonQuantizedChange θ R φ) (hR : ∀ x s g e, θ x s e → R x s g e → f x e = g) :
    (∃ g, QuantizedChange θ R φ g) ↔ ∀ ⦃x e e'⦄, φ x e → φ x e' → f x e = f x e' := by
  refine ⟨fun ⟨g, hg⟩ x e e' hx hx' ↦ ?_, fun hf ↦ ?_⟩
  · have hR' x s e := hR x s (g x) e
    exact (hg.eq_of_result hR' hx).trans (hg.eq_of_result hR' hx').symm
  · have (x : α) : ∃ g, ∀ e, φ x e → f x e = g := by
      by_cases hx : ∃ e, φ x e
      · exact let ⟨e₀, h₀⟩ := hx; ⟨f x e₀, fun _ he ↦ hf he h₀⟩
      · exact ⟨Classical.arbitrary G, fun e he ↦ (hx ⟨e, he⟩).elim⟩
    choose g hg using this
    refine ⟨g, fun x e hx ↦ ?_⟩
    obtain ⟨s, hs, g', hg'⟩ := h x e hx
    exact ⟨s, hs, (hR x s g' e hs hg').symm.trans (hg x e hx) ▸ hg'⟩

variable (θ R φ)

/-- The condition an affectedness degree names is a quantized change to some goal, a non-quantized
change, potential for change, or nothing ([beavers-2011] (60)). -/
def AffectednessDegree.Holds : AffectednessDegree → Prop
  | .unspecified => True
  | .potential => PotentialChange θ φ
  | .nonquantized => NonQuantizedChange θ R φ
  | .quantized => ∃ g, QuantizedChange θ R φ g

/-- Each degree entails every weaker one, the Affectedness Hierarchy ([beavers-2011] (62)). -/
theorem AffectednessDegree.holds_antitone : Antitone (AffectednessDegree.Holds θ R φ) := by
  intro d d' h
  cases d <;> cases d' <;> first
    | exact absurd h (by decide)
    | exact fun _ ↦ trivial
    | exact id
    | exact fun ⟨_, hq⟩ ↦ hq.nonQuantizedChange
    | exact NonQuantizedChange.potentialChange
    | exact fun ⟨_, hq⟩ ↦ hq.nonQuantizedChange.potentialChange

variable {θ R φ} in
theorem AffectednessDegree.Holds.of_le {ψ : α → β → Prop} (h : φ ≤ ψ) :
    ∀ {d}, AffectednessDegree.Holds θ R ψ d → AffectednessDegree.Holds θ R φ d
  | .unspecified, hd => hd
  | .potential, hd => fun x e hx ↦ hd x e (h x e hx)
  | .nonquantized, hd => fun x e hx ↦ hd x e (h x e hx)
  | .quantized, ⟨g, hd⟩ => ⟨g, fun x e hx ↦ hd x e (h x e hx)⟩

end Conditions

/-! ### The degree of a predicate -/

section Degree

variable {α S G β : Type*} (θ : α → S → β → Prop) (R : α → S → G → β → Prop)
  (φ : α → β → Prop)

open Classical in
/-- The degree of affectedness of a predicate is the strongest degree it has ([beavers-2011]
(63)). -/
noncomputable def affectedness : AffectednessDegree :=
  ({d | AffectednessDegree.Holds θ R φ d} : Finset AffectednessDegree).sup id

variable {θ R φ}

open Classical in
/-- A predicate has exactly the degrees at most as strong as its degree of affectedness. -/
theorem le_affectedness_iff {d : AffectednessDegree} :
    d ≤ affectedness θ R φ ↔ AffectednessDegree.Holds θ R φ d := by
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.le_sup (f := id) (by simpa using h)⟩
  obtain ⟨d', hd', he⟩ := Finset.exists_mem_eq_sup
    ({d | AffectednessDegree.Holds θ R φ d} : Finset AffectednessDegree)
    ⟨.unspecified, by simp [AffectednessDegree.Holds]⟩ id
  exact AffectednessDegree.holds_antitone θ R φ (h.trans he.le) (Finset.mem_filter.1 hd').2

theorem affectedness_eq_iff {d : AffectednessDegree} :
    affectedness θ R φ = d ↔ ∀ d', AffectednessDegree.Holds θ R φ d' ↔ d' ≤ d := by
  simp only [← le_affectedness_iff]
  exact ⟨fun h _ ↦ h ▸ Iff.rfl, eq_of_forall_le_iff⟩

variable (θ R) in
/-- A predicate that entails another is at least as affecting. -/
theorem affectedness_antitone : Antitone (affectedness θ R) :=
  fun _ _ h ↦ le_affectedness_iff.2 ((le_affectedness_iff.1 le_rfl).of_le h)

variable (θ R) in
/-- The degree of affectedness, as a monotone map from predicates under reverse entailment. -/
noncomputable def affectednessOrderHom : (α → β → Prop)ᵒᵈ →o AffectednessDegree :=
  ⟨affectedness θ R ∘ OrderDual.ofDual, (affectedness_antitone θ R).dual_left⟩

@[simp] theorem affectednessOrderHom_apply (φ : (α → β → Prop)ᵒᵈ) :
    affectednessOrderHom θ R φ = affectedness θ R φ.ofDual :=
  rfl

/-- Every degree is the degree of affectedness of some predicate, so no two degrees coincide. -/
theorem exists_affectedness_eq (d : AffectednessDegree) :
    ∃ (θ : Unit → Unit → Bool → Prop) (R : Unit → Unit → Bool → Bool → Prop)
      (φ : Unit → Bool → Prop), affectedness θ R φ = d := by
  cases d
  on_goal 1 => refine ⟨fun _ _ _ ↦ False, fun _ _ _ _ ↦ False, fun _ _ ↦ True, ?_⟩
  on_goal 2 => refine ⟨fun _ _ _ ↦ True, fun _ _ _ _ ↦ False, fun _ _ ↦ True, ?_⟩
  on_goal 3 => refine ⟨fun _ _ _ ↦ True, fun _ _ g e ↦ g = e, fun _ _ ↦ True, ?_⟩
  on_goal 4 => refine ⟨fun _ _ _ ↦ True, fun _ _ _ _ ↦ True, fun _ _ ↦ True, ?_⟩
  all_goals
    refine affectedness_eq_iff.2 fun d ↦ ?_
    cases d <;> simp [AffectednessDegree.Holds, QuantizedChange, NonQuantizedChange,
      PotentialChange, AffectednessDegree.le_iff_strength_le, AffectednessDegree.strength]

end Degree

end ArgumentStructure
