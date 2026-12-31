module

public import Linglib.Semantics.Reference.Definite.Description
public import Linglib.Semantics.Quantifier.Basic
public import Mathlib.Order.Minimal

/-!
# Covert type shifts

A bare nominal denotes a property, and it becomes an argument by a *covert type shift*, which makes
a quantifier of the property. The definite shift ι gives the unique member, the existential shift ∃
quantifies over the members, and kind formation ∩ gives a kind, of which a predicate of objects
holds through its instances. The bare plural in *dogs bark* undergoes ∩, and the bare noun of
Mandarin can undergo ι.

Among the shifts available to it a bare nominal takes the highest-ranked. Chierchia ranks ∩ above ι
and ∃, and Dayal ranks both ∩ and ι above ∃.

## Main definitions

* `CovertShift`: the covert type shifts.
* `CovertShift.quantifier`: the quantifier that a shift makes of a restrictor.

## Main results

* `CovertShift.maximalFor_eq_down_iff`, `CovertShift.maximalFor_ne_exists_iff`: the shifts that
  Chierchia's and Dayal's rankings select among those available.

## Implementation notes

A two-tier ranking is the predicate of its upper tier, with `Prop` ordered by implication, so a
shift applies if it is `MaximalFor` the ranking among the available ones. Chierchia's ranking is
`(· = .down)` and Dayal's is `(· ≠ .exists)`. The anaphoric definite ι^x of Jenks postdates both
rankings, and Moroney is the first to make it a covert shift. It introduces no quantificational
force, so Dayal's ranking puts it with ∩ and ι, and Chierchia's with ι.

The quantifier of ∩ is taken at one situation and does not record that ∩ is undefined for some
nominals.

## References

* [chierchia-1998]
* [dayal-2004]
* [jenks-2018]
* [moroney-2021]
-/

@[expose] public section

/-- The **covert type shifts** are kind formation ∩, the definite ι, and the existential ∃ of
[chierchia-1998], and the anaphoric definite ι^x of [jenks-2018]. -/
inductive CovertShift where
  | down
  | iota
  | iotaAnaphoric
  | exists
  deriving DecidableEq, Repr, Fintype

/-! ### The quantifier of a shift -/

namespace CovertShift

variable {E W : Type}

/-- The **quantifier of a covert shift** at a restrictor. The shifts ι and ι^x give the individual
of the definite, ∃ gives the existential over the restrictor, and ∩ gives the existential over the
parts of its largest member. -/
def quantifier [PartialOrder E] (τ : CovertShift) (R : (ℕ → E) → W → Set E) (d : ℕ) :
    (ℕ → E) → W → Quantifier E :=
  match τ with
  | .iota => (Definite.maximal R).quantifier
  | .iotaAnaphoric => (Definite.anaphoric R d).quantifier
  | .exists => fun g s ↦ Quantifier.Det.some (R g s)
  | .down => fun g s V ↦ ∃ x ∈ Definite.maximal R g s, Quantifier.Det.some (Set.Iic x) V

/-! ### The shift a ranking selects -/

private theorem maximalFor_prop_iff {ι : Type*} {P T : ι → Prop} {i : ι} :
    MaximalFor P T i ↔ P i ∧ (T i ∨ ∀ j, P j → ¬ T j) :=
  ⟨fun ⟨hi, h⟩ ↦ ⟨hi, or_iff_not_imp_left.2 fun hT _ hj hTj ↦ hT (h hj (fun _ ↦ hTj) hTj)⟩,
    fun ⟨hi, h⟩ ↦ ⟨hi, fun j hj _ hTj ↦ h.resolve_right fun h' ↦ h' j hj hTj⟩⟩

variable {A : CovertShift → Prop} {τ : CovertShift}

theorem maximalFor_eq_down_iff :
    MaximalFor A (· = .down) τ ↔ A τ ∧ (τ = .down ∨ ¬ A .down) := by
  rw [maximalFor_prop_iff]
  exact and_congr_right fun _ ↦ or_congr_right
    ⟨fun h hd ↦ h _ hd rfl, fun h _ hj hd ↦ h (hd ▸ hj)⟩

theorem maximalFor_ne_exists_iff :
    MaximalFor A (· ≠ .exists) τ ↔ A τ ∧ (τ ≠ .exists ∨ ∀ σ, A σ → σ = .exists) := by
  simp [maximalFor_prop_iff]

instance [DecidablePred A] : DecidablePred (MaximalFor A (· = CovertShift.down)) := fun _ ↦
  decidable_of_iff _ maximalFor_eq_down_iff.symm

instance [DecidablePred A] : DecidablePred (MaximalFor A (· ≠ CovertShift.exists)) := fun _ ↦
  decidable_of_iff _ maximalFor_ne_exists_iff.symm

end CovertShift
