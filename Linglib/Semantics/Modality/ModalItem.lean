module

public import Linglib.Semantics.Modality.ForceFlavor

/-!
# Modal items

A modal item pairs a form with the force-flavor pairs it can express, the representation of a
modal's meaning in Imel, Guo, and Steinert-Threlkeld's analysis of modal typology. A modal
auxiliary's entry extends it and a modal adverb's instantiates it directly. Two items form a Horn
scale when they differ in quantificational force and share a flavor.

## Main definitions

* `ModalItem`, with the forces and the flavors it expresses, `ModalItem.forces`,
  `ModalItem.quantificationalForces`, and `ModalItem.flavors`.
* `ModalItem.Scalemates`: two items form a Horn scale, with `ModalItem.scalemateForces`, the
  forces of an item's scalemates in an inventory.

## References

* [imel-guo-steinert-threlkeld-2026]
* [deal-2011]
* [grano-2026]
* [nauze-2008]
-/

@[expose] public section

/-! ### Modal items -/

/-- A modal item is the shared core of an expression carrying modal meaning, which
`ModalAuxiliary` extends and which a modal adverb's entry instantiates directly. -/
structure ModalItem where
  form : String
  /-- The force-flavor pairs the item can express, in an upward-entailing context, or, for an
  item confined to non-affirmative contexts, as English auxiliary *need* and *dare* are, in the
  contexts that admit it. -/
  meaning : Finset ForceFlavor
  deriving DecidableEq

namespace ModalItem

/-- The forces a modal item expresses. -/
def forces (m : ModalItem) : Finset ModalForce := m.meaning.image Prod.fst

/-- The flavours a modal item expresses. -/
def flavors (m : ModalItem) : Finset ModalFlavor := m.meaning.image Prod.snd

/-- A modal item is epistemic when it expresses no other flavour. -/
def Epistemic (m : ModalItem) : Prop := m.flavors ⊆ {.epistemic}

instance : DecidablePred Epistemic :=
  fun m ↦ inferInstanceAs (Decidable (m.flavors ⊆ {.epistemic}))

/-- The forces a modal item expresses under a flavour. -/
def forcesOf (m : ModalItem) (fl : ModalFlavor) : Finset ModalForce :=
  (m.meaning.filter (·.flavor = fl)).image Prod.fst

/-- The quantificational forces a modal item expresses, its weak necessity quantifying universally:
the two-way scale of necessity and possibility along which [nauze-2008] and [matthewson-2016]
compare modal systems. -/
def quantificationalForces (m : ModalItem) : Finset QuantificationalForce :=
  m.forces.image ModalForce.quantificational

/-- Two modals are scalemates, forming a Horn scale, when their lexical quantificational forces
`lex` differ and they share a flavour: only quantifiers over the same domain form a scale
([deal-2011] §2.1). A modal with a weaker scalemate leaves the weaker force to it
([grano-2026] §4.5). -/
def Scalemates (lex : ModalItem → QuantificationalForce) (m m' : ModalItem) : Prop :=
  lex m ≠ lex m' ∧ ∃ fl ∈ m.flavors, fl ∈ m'.flavors

/-- A modal has a scalemate in an inventory. -/
def HasScalemate (lex : ModalItem → QuantificationalForce) (L : List ModalItem)
    (m : ModalItem) : Prop :=
  ∃ m' ∈ L, Scalemates lex m m'

/-- The lexical forces of a modal's scalemates in an inventory, the forces of the alternatives
to its use. -/
def scalemateForces (lex : ModalItem → QuantificationalForce) (L : List ModalItem)
    (m : ModalItem) : Set QuantificationalForce :=
  {q | ∃ m' ∈ L, Scalemates lex m m' ∧ lex m' = q}

theorem scalemateForces_nonempty {lex : ModalItem → QuantificationalForce} {L : List ModalItem}
    {m : ModalItem} : (scalemateForces lex L m).Nonempty ↔ HasScalemate lex L m :=
  ⟨fun ⟨_, m', hm, hs, _⟩ ↦ ⟨m', hm, hs⟩, fun ⟨m', hm, hs⟩ ↦ ⟨lex m', m', hm, hs, rfl⟩⟩

instance (lex : ModalItem → QuantificationalForce) (m m' : ModalItem) :
    Decidable (Scalemates lex m m') :=
  inferInstanceAs (Decidable (_ ∧ ∃ _ ∈ _, _))

instance (lex : ModalItem → QuantificationalForce) (L : List ModalItem) (m : ModalItem) :
    Decidable (HasScalemate lex L m) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

instance (lex : ModalItem → QuantificationalForce) (L : List ModalItem) (m : ModalItem) :
    DecidablePred (· ∈ scalemateForces lex L m) := fun _ ↦
  inferInstanceAs (Decidable (∃ _ ∈ _, _ ∧ _))

end ModalItem
