module

public import Linglib.Data.ForceFlavor.Schema
public import Linglib.Semantics.Modality.ModalItem

/-!
# Modal items from the force-flavor dataset

This file reads an expression of the Cross-linguistic Dataset of Force-Flavor Combinations in Modal
Elements as a modal item, so that a language file can take the meanings of its modals from the
elicited judgments. The dataset's *strong* and *weak* forces are necessity and possibility, and its
flavors are those of `ModalFlavor`.

## Main definitions

* `Data.ForceFlavor.Force.equivModalForce`, `Data.ForceFlavor.Flavor.equivModalFlavor`: the
  dataset's labels as modal forces and flavors.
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

/-- The dataset's forces are the modal forces, *strong* being necessity and *weak* possibility. -/
def Force.equivModalForce : Force ≃ ModalForce where
  toFun
    | .strong => .necessity
    | .weakNecessity => .weakNecessity
    | .weak => .possibility
  invFun
    | .necessity => .strong
    | .weakNecessity => .weakNecessity
    | .possibility => .weak
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- The dataset's flavors are the modal flavors. -/
def Flavor.equivModalFlavor : Flavor ≃ ModalFlavor where
  toFun
    | .epistemic => .epistemic
    | .deontic => .deontic
    | .teleological => .teleological
    | .circumstantial => .circumstantial
    | .bouletic => .bouletic
  invFun
    | .epistemic => .epistemic
    | .deontic => .deontic
    | .teleological => .teleological
    | .circumstantial => .circumstantial
    | .bouletic => .bouletic
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

/-- The force-flavor pairs accepted of an expression. -/
def Judgments.meaning (j : Judgments) : Finset _root_.ForceFlavor :=
  (j.accepted.map (Prod.map Force.equivModalForce Flavor.equivModalFlavor)).toFinset

theorem Judgments.mem_meaning {j : Judgments} {f : Force} {fl : Flavor} :
    (f.equivModalForce, fl.equivModalFlavor) ∈ j.meaning ↔ (f, fl) ∈ j.accepted := by
  simp [meaning]

end Data.ForceFlavor

/-- The modal item of an expression of the dataset, with the force-flavor pairs accepted of it in
positive contexts. -/
def ModalItem.ofExpression (e : Data.ForceFlavor.Expression) : ModalItem where
  form := e.form
  meaning := e.positive.meaning
