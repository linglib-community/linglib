module

public import Linglib.Semantics.Polarity.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Tactic.DeriveFintype

/-!
# Modal force and flavor

A *modal force* is a quantificational strength, necessity, weak necessity, or possibility, ordered
by strength. A *modal flavor* is a source of modality, epistemic, deontic, teleological, bouletic,
or circumstantial, after Kratzer, and a force-flavor pair is one point of the space of modal
meanings. English *must* has the force of necessity and may be epistemic or deontic.

## Main definitions

* `QuantificationalForce`, existential or universal, with its dual and the action of `Polarity`;
  `ModalForce.quantificational` reads a force's.
* `ModalForce`, with the strength order `possibility < weakNecessity < necessity`.
* `ModalFlavor` and the pair type `ForceFlavor`.

## References

* [kratzer-1981]
* [von-fintel-iatridou-2008]
* [rubinstein-2014]
* [agha-jeretic-2022]
* [agha-jeretic-2026]
* [imel-guo-steinert-threlkeld-2026]
* [kuhn-ramdani-2026]
* [zeijlstra-2007]
* [nauze-2008]
* [matthewson-2016]
-/

@[expose] public section

/-! ### Modal force -/

/-- The quantificational force of a modal: existential or universal quantification over its
domain of worlds. -/
inductive QuantificationalForce where
  | existential
  | universal
  deriving DecidableEq, Repr, Inhabited, Fintype

namespace QuantificationalForce

/-- The strength of a quantificational force, existential the weaker. -/
def rank : QuantificationalForce → ℕ
  | existential => 0
  | universal => 1

/-- Quantificational forces are ordered by strength: over a nonempty domain a universal claim
entails the existential one. -/
instance : LinearOrder QuantificationalForce := LinearOrder.lift' rank (by decide)

instance : BoundedOrder QuantificationalForce where
  top := universal
  le_top := by decide
  bot := existential
  bot_le := by decide

/-- The dual exchanges the two forces, as negation does: what is not possible is necessarily
not. -/
def dual : QuantificationalForce → QuantificationalForce
  | existential => universal
  | universal => existential

theorem dual_involutive : Function.Involutive dual := by rintro (_ | _) <;> rfl

@[simp] theorem dual_dual (q : QuantificationalForce) : q.dual.dual = q := dual_involutive q

theorem dual_ne (q : QuantificationalForce) : q.dual ≠ q := by cases q <;> decide

/-- A polarity acts on quantificational forces, the negative polarity taking the dual. -/
instance : MulAction Polarity QuantificationalForce :=
  .ofEndHom (Polarity.lift ⟨dual, dual_involutive.comp_self⟩)

@[simp] theorem negative_smul (q : QuantificationalForce) : Polarity.negative • q = q.dual := rfl

end QuantificationalForce

/-- A modal force is a quantificational strength. Weak necessity, *ought* and *should*, lies
between necessity and possibility ([von-fintel-iatridou-2008]); whether it quantifies
universally over a narrower domain ([von-fintel-iatridou-2008]), compares alternatives
([rubinstein-2014]) or predicates of a plurality of worlds ([agha-jeretic-2022]) is open
([agha-jeretic-2026]). -/
inductive ModalForce where
  | necessity
  | weakNecessity
  | possibility
  deriving DecidableEq, Repr, Inhabited, Fintype

namespace ModalForce

/-- The strength of a force, possibility the weakest. -/
def rank : ModalForce → ℕ
  | possibility => 0
  | weakNecessity => 1
  | necessity => 2

/-- Forces are ordered by strength: a necessity claim entails the weak necessity claim, which
entails the possibility claim. -/
instance : LinearOrder ModalForce := LinearOrder.lift' rank (by decide)

instance : BoundedOrder ModalForce where
  top := necessity
  le_top := by decide
  bot := possibility
  bot_le := by decide

/-- The quantificational force of a force, weak necessity quantifying universally
([von-fintel-iatridou-2008]). -/
def quantificational : ModalForce → QuantificationalForce
  | possibility => .existential
  | weakNecessity | necessity => .universal

theorem monotone_quantificational : Monotone quantificational := by
  intro f g h
  cases f <;> cases g <;> first | exact absurd h (by decide) | decide

end ModalForce

/-! ### Modal flavor -/

/-- A modal flavor is the source of a modal claim: an epistemic or a circumstantial modal base,
or a circumstantial base ordered by what the law requires or what someone wants
([kratzer-1981]), or by someone's goals, as in *You have to take the bus to get to the airport*.
This last, teleological modality, is a flavor of its own: more modals express exactly it and
deontic modality than exactly it and circumstantial modality ([kuhn-ramdani-2026]). -/
inductive ModalFlavor where
  | epistemic
  | deontic
  | teleological
  | bouletic
  | circumstantial
  deriving DecidableEq, Repr, Inhabited, Fintype

/-- A force-flavor pair is one point of the modal semantic space of
[imel-guo-steinert-threlkeld-2026], which has two forces and three flavors; weak necessity
([agha-jeretic-2026]) and teleological and bouletic flavor ([kuhn-ramdani-2026]) extend the space
to fifteen points. -/
abbrev ForceFlavor := ModalForce × ModalFlavor

/-- The force of a force-flavor pair. -/
abbrev ForceFlavor.force : ForceFlavor → ModalForce := Prod.fst

/-- The flavor of a force-flavor pair. -/
abbrev ForceFlavor.flavor : ForceFlavor → ModalFlavor := Prod.snd
