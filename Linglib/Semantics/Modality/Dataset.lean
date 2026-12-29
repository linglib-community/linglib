module

public import Linglib.Data.ForceFlavor.Schema
public import Linglib.Semantics.Modality.ModalItem

/-!
# Modal items from the force-flavor dataset

The Cross-linguistic Dataset of Force-Flavor Combinations in Modal Elements records elicited
judgments on which forces and flavors a modal expression has. Each expression of the dataset gives a
modal item, from which a language file takes the meanings of its modals. The dataset's *strong* and
*weak* forces are necessity and possibility, and its flavors are those of `ModalFlavor`.

## Main definitions

* `Data.ForceFlavor.Force.toModalForce`, `Data.ForceFlavor.Flavor.toModalFlavor`: the modal force
  and flavor of the dataset's labels.
* `Data.ForceFlavor.Judgments.meaning`: the force-flavor pairs accepted of an expression.
* `ModalItem.ofExpression`: the modal item of an expression, with what it expresses in positive
  contexts.

## Implementation notes

A `ModalItem` lists what a modal can express. The dataset leaves most combinations undetermined, so
a pair missing from the meaning of an item read from it is one that no speaker offered, whether or
not the modal can express it; the rejected pairs are in the dataset's entry.

## References

* [uegaki-etal-2025]
-/

@[expose] public section

namespace Data.ForceFlavor

/-- The modal force of a force of the dataset, *strong* being necessity and *weak* possibility. -/
def Force.toModalForce : Force → ModalForce
  | .strong => .necessity
  | .weakNecessity => .weakNecessity
  | .weak => .possibility

theorem Force.toModalForce_injective : Function.Injective toModalForce := by decide

/-- The modal flavor of a flavor of the dataset. -/
def Flavor.toModalFlavor : Flavor → ModalFlavor
  | .epistemic => .epistemic
  | .deontic => .deontic
  | .teleological => .teleological
  | .circumstantial => .circumstantial
  | .bouletic => .bouletic

theorem Flavor.toModalFlavor_injective : Function.Injective toModalFlavor := by decide

/-- The force-flavor pairs accepted of an expression. -/
def Judgments.meaning (j : Judgments) : Finset _root_.ForceFlavor :=
  (j.accepted.map (Prod.map Force.toModalForce Flavor.toModalFlavor)).toFinset

theorem Judgments.mem_meaning {j : Judgments} {f : Force} {fl : Flavor} :
    (f.toModalForce, fl.toModalFlavor) ∈ j.meaning ↔ (f, fl) ∈ j.accepted := by
  simp [meaning, Force.toModalForce_injective.eq_iff, Flavor.toModalFlavor_injective.eq_iff]

end Data.ForceFlavor

/-- The modal item of an expression of the dataset, with the force-flavor pairs accepted of it in
positive contexts. -/
def ModalItem.ofExpression (e : Data.ForceFlavor.Expression) : ModalItem where
  form := e.form
  meaning := e.positive.meaning
