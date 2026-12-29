module

public import Linglib.Semantics.Modification.Basic
public import Linglib.Semantics.Polarity.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.UpperLower.Closure

/-!
# Degree comparison

A *comparison* is one of the five relations `=`, `≥`, `>`, `≤`, and `<` between a measured value and
a threshold, which numerals, measure phrases, and comparatives share. It selects an interval of the
scale, and the entities that a measure `μ` sends into the interval form the set
`μ ⁻¹' c.interval n`.

## Main definitions

* `Comparison`: the five comparisons.
* `Comparison.IsStrict`: a comparison that excludes its threshold.
* `Comparison.interval`: the interval that a comparison selects at a threshold.
* `Comparison.modifier`: a comparison as a modifier of sets of degrees.
* `Comparison.dual`: the comparison on the reversed scale.

## Main results

* `Comparison.isExtensive_modifier_iff`: the modifier of a comparison is extensive iff the
  comparison is not strict.
* `Comparison.rel_dual`: the dual comparison exchanges its arguments.
* `Comparison.preimage_interval`: an order embedding of the scale preserves comparisons.

## Implementation notes

Strictness belongs to the comparison and not to its interval. Over the integers *fewer than 11*
and *at most 10* select the same numbers.

Kennedy and Rett take strictness to separate the Class A numeral modifiers of Nouwen from Class B,
Rett setting the superlatives aside. Nouwen, and Geurts and Nouwen, reject this reading of the
modifiers as the naive view, the latter giving *at least* and *at most* a modal meaning.

## References

* [kennedy-2015]
* [kennedy-2007]
* [nouwen-2010]
* [geurts-nouwen-2007]
* [rett-2015a]
-/

@[expose] public section

/-- A **comparison** is an ordering relation between a measured value and a threshold. The bare and
modified numerals of [kennedy-2015] differ only in this relation (73), as do the comparative and
equative of [rett-2015a] (33). -/
inductive Comparison where
  /-- The relation `μ x = n` of a bare numeral (73a). -/
  | eq
  /-- The relation `μ x ≥ n` of *at least `n`* (42a). -/
  | ge
  /-- The relation `μ x > n` of *more than `n`* (41a). -/
  | gt
  /-- The relation `μ x ≤ n` of *at most `n`* (42b). -/
  | le
  /-- The relation `μ x < n` of *fewer than `n`* (41b). -/
  | lt
  deriving DecidableEq, Repr, Inhabited

namespace Comparison

variable {α β : Type*}

/-- A comparison is **strict** if it excludes its threshold, as `>` and `<` do. -/
def IsStrict : Comparison → Prop
  | .gt | .lt => True
  | _         => False

instance : DecidablePred IsStrict
  | .gt | .lt => .isTrue trivial
  | .eq | .ge | .le => .isFalse not_false

section Preorder

variable [Preorder α]

/-- The order relation that a comparison stands for. -/
def Rel : Comparison → α → α → Prop
  | .eq => (· = ·) | .ge => (· ≥ ·) | .gt => (· > ·)
  | .le => (· ≤ ·) | .lt => (· < ·)

/-- The **interval** of a comparison at the threshold `n` is `{n}`, `[n, ∞)`, `(n, ∞)`, `(-∞, n]`,
or `(-∞, n)`. -/
def interval (c : Comparison) (n : α) : Set α := {a | c.Rel a n}

variable (c : Comparison) (a n : α)

@[simp] theorem interval_eq : Comparison.eq.interval n = {n} := rfl
@[simp] theorem interval_ge : Comparison.ge.interval n = Set.Ici n := rfl
@[simp] theorem interval_gt : Comparison.gt.interval n = Set.Ioi n := rfl
@[simp] theorem interval_le : Comparison.le.interval n = Set.Iic n := rfl
@[simp] theorem interval_lt : Comparison.lt.interval n = Set.Iio n := rfl

@[simp] theorem rel_eq : Comparison.eq.Rel a n ↔ a = n := Iff.rfl
@[simp] theorem rel_ge : Comparison.ge.Rel a n ↔ n ≤ a := Iff.rfl
@[simp] theorem rel_gt : Comparison.gt.Rel a n ↔ n < a := Iff.rfl
@[simp] theorem rel_le : Comparison.le.Rel a n ↔ a ≤ n := Iff.rfl
@[simp] theorem rel_lt : Comparison.lt.Rel a n ↔ a < n := Iff.rfl

@[simp] theorem mem_interval : a ∈ c.interval n ↔ c.Rel a n := Iff.rfl

instance decidableRel [DecidableEq α] [DecidableLE α] [DecidableLT α] :
    Decidable (c.Rel a n) :=
  match c with
  | .eq => inferInstanceAs (Decidable (a = n))
  | .ge => inferInstanceAs (Decidable (n ≤ a))
  | .gt => inferInstanceAs (Decidable (n < a))
  | .le => inferInstanceAs (Decidable (a ≤ n))
  | .lt => inferInstanceAs (Decidable (a < n))

instance decidableMemInterval [DecidableEq α] [DecidableLE α] [DecidableLT α] :
    Decidable (a ∈ c.interval n) :=
  decidableRel c a n

/-- The interval of a comparison contains its threshold iff the comparison is not strict, which
separates the inclusive and exclusive orderings of [kennedy-2015] (4). -/
@[simp] theorem self_mem_interval_iff : n ∈ c.interval n ↔ ¬ c.IsStrict := by
  cases c <;> simp [IsStrict]

/-! ### Comparisons as modifiers

A comparison acts on a set of degrees through the intervals it selects at the members of the set. A
modified numeral is this modifier applied to the two-sided meaning of the bare numeral. *At least*
is the upward closure, *at most* the downward closure, and *exactly* the identity. -/

/-- The modifier given by a comparison sends a set of degrees to the union of the intervals that the
comparison selects at its members. -/
def modifier (c : Comparison) : Modifier (Set α) := fun s ↦ ⋃ n ∈ s, c.interval n

@[simp] theorem modifier_singleton (c : Comparison) (n : α) : c.modifier {n} = c.interval n :=
  Set.biUnion_singleton n c.interval

theorem modifier_ge (s : Set α) : Comparison.ge.modifier s = upperClosure s :=
  (coe_upperClosure s).symm

theorem modifier_le (s : Set α) : Comparison.le.modifier s = lowerClosure s :=
  (coe_lowerClosure s).symm

theorem modifier_eq : (Comparison.eq.modifier : Modifier (Set α)) = id :=
  funext Set.biUnion_of_singleton

/-- The modifier of a comparison is extensive iff the comparison is not strict. -/
theorem isExtensive_modifier_iff [Nonempty α] (c : Comparison) :
    Modifier.IsExtensive (c.modifier : Modifier (Set α)) ↔ ¬ c.IsStrict :=
  ⟨fun h ↦ (c.self_mem_interval_iff (Classical.arbitrary α)).1 (by simpa using h {_}),
    fun h _ n hn ↦ Set.mem_biUnion hn ((c.self_mem_interval_iff n).2 h)⟩

theorem disjoint_modifier_singleton_iff [Nonempty α] (c : Comparison) :
    (∀ n : α, Disjoint (c.modifier {n}) {n}) ↔ c.IsStrict := by
  simp [-mem_interval]

end Preorder

/-- The interval of a comparison is convex. -/
instance ordConnected_interval [PartialOrder α] (c : Comparison) (n : α) :
    (c.interval n).OrdConnected := by
  cases c <;> simp only [interval_eq, interval_ge, interval_gt, interval_le, interval_lt] <;>
    infer_instance

/-! ### The antonymous comparison

Polar antonyms measure the same degrees under inverse orderings, an observation that
[kennedy-2007] traces to Sapir. Its note 29 leaves open whether degrees are points, as they are
here, or intervals. -/

/-- The **dual** of a comparison is the comparison on the reversed scale, which turns `>` into `<`
and `≥` into `≤` and fixes `=`. -/
def dual : Comparison → Comparison
  | .eq => .eq
  | .ge => .le
  | .gt => .lt
  | .le => .ge
  | .lt => .gt

@[simp] theorem dual_eq : Comparison.eq.dual = .eq := rfl
@[simp] theorem dual_ge : Comparison.ge.dual = .le := rfl
@[simp] theorem dual_gt : Comparison.gt.dual = .lt := rfl
@[simp] theorem dual_le : Comparison.le.dual = .ge := rfl
@[simp] theorem dual_lt : Comparison.lt.dual = .gt := rfl

theorem dual_involutive : Function.Involutive dual := fun c ↦ by cases c <;> rfl

@[simp] theorem dual_dual (c : Comparison) : c.dual.dual = c := dual_involutive c

/-- The negative polarity sends a comparison to its dual, since the negative member of an antonym
pair measures on the reversed scale. Thus *shorter* is `Polarity.negative • Comparison.gt`. -/
instance : MulAction Polarity Comparison :=
  .ofEndHom (Polarity.lift ⟨dual, dual_involutive.comp_self⟩)

@[simp] theorem negative_smul (c : Comparison) : Polarity.negative • c = c.dual := rfl

section Dual

variable [Preorder α] (c : Comparison)

/-- The dual comparison exchanges its arguments, so *a is taller than b* iff *b is shorter than a*
([kennedy-2007] (60)). -/
theorem rel_dual (a b : α) : c.dual.Rel a b ↔ c.Rel b a := by
  cases c <;> simp only [dual, Rel, eq_comm]

theorem interval_dual (n : α) :
    c.dual.interval n = OrderDual.toDual ⁻¹' c.interval (OrderDual.toDual n) := by
  cases c <;> rfl

end Dual

/-! ### Change of scale -/

section Comp

variable [Preorder α] [Preorder β]

theorem rel_map_iff (f : α ↪o β) (c : Comparison) {a n : α} :
    c.Rel (f a) (f n) ↔ c.Rel a n := by
  cases c <;> simp [Rel, f.lt_iff_lt, f.le_iff_le, f.injective.eq_iff]

/-- An order embedding `f` of the scale pulls the interval at `f n` back to the interval at `n`. -/
theorem preimage_interval (f : α ↪o β) (c : Comparison) (n : α) :
    f ⁻¹' c.interval (f n) = c.interval n :=
  Set.ext fun _ ↦ rel_map_iff f c

end Comp

section CompLinear

variable [LinearOrder α]

theorem interval_injective (c : Comparison) : Function.Injective (c.interval : α → Set α) := by
  cases c
  exacts [Set.singleton_injective, Set.Ici_injective, Set.Ioi_injective, Set.Iic_injective,
    Set.Iio_injective]

theorem preimage_interval_eq_iff (g : α ≃o α) (c : Comparison) (n : α) :
    g ⁻¹' c.interval n = c.interval n ↔ Function.IsFixedPt g n := by
  have h : g ⁻¹' c.interval n = c.interval (g.symm n) := by
    simpa using preimage_interval g.toOrderEmbedding c (g.symm n)
  rw [h, c.interval_injective.eq_iff, g.symm_apply_eq, eq_comm]
  rfl

theorem forall_preimage_interval_eq_iff (g : α ≃o α) (c : Comparison) :
    (∀ n, g ⁻¹' c.interval n = c.interval n) ↔ g = OrderIso.refl α := by
  simp only [preimage_interval_eq_iff, Function.IsFixedPt]
  refine ⟨fun h ↦ OrderIso.ext (funext h), ?_⟩
  rintro rfl n
  rfl

end CompLinear

end Comparison
