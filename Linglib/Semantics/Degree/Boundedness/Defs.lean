module

public import Mathlib.Tactic.DeriveFintype
public import Linglib.Semantics.Polarity.Basic

/-!
# Scale boundedness

The degrees of a gradable predicate form a *scale*, a linear order, and the *boundedness* of the
scale is which of a least and a greatest degree it has. An open scale has neither, as for *tall*. A
lower closed scale has a minimum and no maximum, as for *bent*, and an upper closed scale a maximum
and no minimum, as for *certain*. A closed scale has both, as for *full*.

The negative member of an antonym pair measures on the same degrees in the reverse order, which
exchanges the endpoints. The scale of *straight* has a maximum and no minimum, since that of *bent*
has a minimum and no maximum.

A maximizer such as *completely* or *fully* is acceptable with a predicate whose scale has a
maximum.

Examples [kennedy-mcnally-2005]: (25a); (26a); (27a); (28a)

*Completely* and *totally* also have a use close to that of *very*, as in *totally intrigued*, which
does not entail that the end of a scale is reached.

## Main definitions

* `Boundedness`: which of a minimum and a maximum a scale has.
* `Boundedness.dual`: the boundedness with its ends exchanged, by which the negative polarity acts.
* `Boundedness.withMin`: a boundedness with a minimum adjoined.

## Implementation notes

A lexical entry stores the tag, since a record field cannot hold an `OrderTop` instance. The file
has only what a lexical entry needs, and the tag is read off an order in a file of its own.

## References

* [kennedy-mcnally-2005]
* [kennedy-2007]
-/

@[expose] public section

/-- The **boundedness** of a scale is which of a minimum and a maximum it has
([kennedy-mcnally-2005] (23), [kennedy-2007] (59)). An open end may approach a value without
reaching it or be unbounded, which the boundedness does not record. -/
inductive Boundedness where
  /-- Neither endpoint, as for *tall*. -/
  | open_
  /-- A minimum and no maximum, as for *bent*. -/
  | lowerClosed
  /-- A maximum and no minimum, as for *certain*. -/
  | upperClosed
  /-- Both endpoints, as for *full*. -/
  | closed
  deriving DecidableEq, Repr, Fintype

namespace Boundedness

/-! ### Endpoints -/

/-- The scale has a minimum. -/
def HasMin : Boundedness → Prop
  | .lowerClosed | .closed => True
  | .open_ | .upperClosed => False

/-- The scale has a maximum. -/
def HasMax : Boundedness → Prop
  | .upperClosed | .closed => True
  | .open_ | .lowerClosed => False

instance : DecidablePred HasMin
  | .open_ | .upperClosed => isFalse id
  | .lowerClosed | .closed => isTrue trivial

instance : DecidablePred HasMax
  | .open_ | .lowerClosed => isFalse id
  | .upperClosed | .closed => isTrue trivial

@[ext] theorem ext {b c : Boundedness} (hmin : b.HasMin ↔ c.HasMin) (hmax : b.HasMax ↔ c.HasMax) :
    b = c := by
  revert hmin hmax; cases b <;> cases c <;> decide

/-! ### The ends exchanged -/

/-- The **dual** of a boundedness exchanges its ends, giving the boundedness of the antonym's scale.
-/
def dual : Boundedness → Boundedness
  | .open_ => .open_
  | .lowerClosed => .upperClosed
  | .upperClosed => .lowerClosed
  | .closed => .closed

@[simp] theorem hasMin_dual {b : Boundedness} : b.dual.HasMin ↔ b.HasMax := by
  cases b <;> exact Iff.rfl

@[simp] theorem hasMax_dual {b : Boundedness} : b.dual.HasMax ↔ b.HasMin := by
  cases b <;> exact Iff.rfl

theorem dual_involutive : Function.Involutive dual := fun b ↦ by cases b <;> rfl

@[simp] theorem dual_dual (b : Boundedness) : b.dual.dual = b := dual_involutive b

/-- The negative polarity exchanges the ends of a scale, and the positive polarity leaves them. -/
instance : MulAction Polarity Boundedness :=
  .ofEndHom (Polarity.lift ⟨dual, dual_involutive.comp_self⟩)

@[simp] theorem negative_smul (b : Boundedness) : Polarity.negative • b = b.dual := rfl

/-! ### A minimum adjoined -/

/-- The boundedness `b.withMin` is `b` with a minimum adjoined. It is the boundedness of the degrees
from some degree on. -/
def withMin : Boundedness → Boundedness
  | .open_ | .lowerClosed => .lowerClosed
  | .upperClosed | .closed => .closed

@[simp] theorem hasMin_withMin (b : Boundedness) : b.withMin.HasMin := by cases b <;> trivial

@[simp] theorem hasMax_withMin {b : Boundedness} : b.withMin.HasMax ↔ b.HasMax := by
  cases b <;> exact Iff.rfl

end Boundedness
