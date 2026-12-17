module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Order.Concept
public import Mathlib.Order.UpperLower.Basic

/-!
# Thematic roles

A predicate with one argument singled out, such as `x` murders someone in `e`, entails various
things of that argument: that `x` is sentient, that `x` acts volitionally, that `x` causes a change.
Given a vocabulary `F` of entailments and the predicate `I f` that each expresses, we define the
thematic role of a predicate `φ` as the set `{f | φ ≤ I f}` of the entailments it has. The role of a
group of predicates consists of the entailments they share, and it is the role of their join. If
`F` is ordered by entailment, so that `I` is antitone, every role is a lower set.

In neo-Davidsonian semantics a role is instead a relation between an individual and an event, and
a verb is a predicate of events: `R x e` holds when `e` is an event of the verb and each argument
`x i` bears the role labelled `ℓ i` to `e`. We show that a relation whose events each have one
tuple of arguments can be written this way exactly when arguments with the same label are always
the same individual. It can in particular when no two arguments share a label.

## Main definitions

* `ArgumentStructure.thematicRole`: the entailments of a predicate.
* `ArgumentStructure.IsNeoDavidsonian`: a relation is a predicate of events conjoined with a
  relation to the event for each labelled argument.

## Main results

* `ArgumentStructure.gc_thematicRole`: a predicate has the entailments in `s` iff it entails their
  meet.
* `ArgumentStructure.thematicRole_iSup`: the role of a join is the intersection of the roles.
* `ArgumentStructure.isLowerSet_thematicRole`: a role is closed under entailment.
* `ArgumentStructure.isNeoDavidsonian_iff`: the relations with a neo-Davidsonian form, among those
  whose events each have one tuple of arguments.

## Implementation notes

* The predicates are the elements of any order `P`, read as entailment. For a relation between
  individuals and events `P` is `α → β → Prop`, and for entailment in every model it is a type of
  functions on models.
* The vocabulary is a parameter. With `F := P` and `I := id` the role is everything the predicate
  entails, and a theory of roles chooses a smaller `F`. Restricting the vocabulary along `g` takes
  the preimage of the role under `g`.
* For `r φ f := φ ≤ I f`, the role of a set of predicates is its `upperPolar r`.

## References

* [dowty-1991]
* [davidson-1967]
* [parsons-1990]
-/

@[expose] public section

open OrderDual Set

namespace ArgumentStructure

/-! ### Roles as sets of entailments -/

section Role

variable {F F' P : Type*} {ι : Sort*} {f : F} {φ ψ : P}

/-- The thematic role of a predicate `φ`, in a vocabulary of entailments interpreted by `I`, is the
set of the entailments that `φ` has ([dowty-1991], p. 552). -/
def thematicRole [LE P] (I : F → P) (φ : P) : Set F := {f | φ ≤ I f}

@[simp]
theorem mem_thematicRole [LE P] {I : F → P} : f ∈ thematicRole I φ ↔ φ ≤ I f := .rfl

theorem thematicRole_comp [LE P] (I : F → P) (g : F' → F) (φ : P) :
    thematicRole (I ∘ g) φ = g ⁻¹' thematicRole I φ :=
  rfl

theorem thematicRole_anti [Preorder P] (I : F → P) : Antitone (thematicRole I) :=
  fun _ _ h _ hf ↦ h.trans hf

/-- If the vocabulary is ordered by entailment, a role is closed under entailment. -/
theorem isLowerSet_thematicRole [Preorder F] [Preorder P] {I : F → P} (hI : Antitone I) (φ : P) :
    IsLowerSet (thematicRole I φ) :=
  fun _ _ h hf ↦ hf.trans (hI h)

/-- A predicate that conjoins two others has the entailments of both. -/
theorem thematicRole_union_subset [SemilatticeInf P] (I : F → P) (φ ψ : P) :
    thematicRole I φ ∪ thematicRole I ψ ⊆ thematicRole I (φ ⊓ ψ) :=
  union_subset (thematicRole_anti I inf_le_left) (thematicRole_anti I inf_le_right)

@[simp]
theorem thematicRole_sup [SemilatticeSup P] (I : F → P) (φ ψ : P) :
    thematicRole I (φ ⊔ ψ) = thematicRole I φ ∩ thematicRole I ψ :=
  ext fun _ ↦ sup_le_iff

variable [CompleteLattice P] (I : F → P)

/-- A predicate has all the entailments in a set exactly when it entails their meet. -/
theorem gc_thematicRole :
    GaloisConnection (fun s ↦ toDual (⨅ f ∈ s, I f)) (thematicRole I ∘ ofDual) :=
  fun _ _ ↦ le_iInf₂_iff

/-- The role of a join is the set of entailments its members share. -/
@[simp]
theorem thematicRole_iSup (φ : ι → P) :
    thematicRole I (⨆ i, φ i) = ⋂ i, thematicRole I (φ i) :=
  ext fun _ ↦ by simp

theorem upperPolar_eq_thematicRole_sSup (s : Set P) :
    upperPolar (fun φ f ↦ φ ≤ I f) s = thematicRole I (sSup s) :=
  ext fun _ ↦ sSup_le_iff.symm

end Role

/-! ### Roles as relations to events -/

section NeoDavidsonian

variable {ι E V L : Type*} {R : (ι → E) → V → Prop} {ℓ : ι → L}

/-- A relation `R` of arguments to an event is neo-Davidsonian in the labels `ℓ` when it conjoins a
predicate of the event with a relation `θ (ℓ i)` of each argument to the event. -/
def IsNeoDavidsonian (R : (ι → E) → V → Prop) (ℓ : ι → L) : Prop :=
  ∃ (K : V → Prop) (θ : L → E → V → Prop), ∀ x e, R x e ↔ K e ∧ ∀ i, θ (ℓ i) (x i) e

/-- In a neo-Davidsonian relation, arguments with the same label can be permuted. -/
theorem IsNeoDavidsonian.comp_perm_iff (h : IsNeoDavidsonian R ℓ) (σ : Equiv.Perm ι)
    (hσ : ∀ i, ℓ (σ i) = ℓ i) (x : ι → E) (e : V) : R (x ∘ σ) e ↔ R x e := by
  obtain ⟨K, θ, h⟩ := h
  rw [h, h, ← σ.forall_congr_right (q := fun i ↦ θ (ℓ i) (x i) e)]
  simp [hσ]

/-- If each event has one tuple of arguments, a relation is neo-Davidsonian exactly when arguments
with the same label are always the same individual. -/
theorem isNeoDavidsonian_iff (hR : ∀ e, {x | R x e}.Subsingleton) :
    IsNeoDavidsonian R ℓ ↔ ∀ ⦃x e⦄, R x e → ∀ ⦃i j⦄, ℓ i = ℓ j → x i = x j := by
  classical
  refine ⟨fun h x e hx i j hij ↦ ?_, fun h ↦ ⟨fun e ↦ ∃ x, R x e,
    fun l a e ↦ ∃ x, R x e ∧ ∃ i, ℓ i = l ∧ x i = a, fun y e ↦
    ⟨fun hy ↦ ⟨⟨y, hy⟩, fun i ↦ ⟨y, hy, i, rfl, rfl⟩⟩, fun ⟨⟨x, hx⟩, hy⟩ ↦ ?_⟩⟩⟩
  · have hσ : ∀ k, ℓ (Equiv.swap i j k) = ℓ k := fun k ↦ by
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂
      exacts [h₁ ▸ hij.symm, h₂ ▸ hij, rfl]
    simpa using congrFun (hR e hx ((h.comp_perm_iff _ hσ x e).2 hx)) i
  · obtain rfl : y = x := funext fun i ↦
      let ⟨x', hx', j, hj, hy'⟩ := hy i
      hy' ▸ hR e hx' hx ▸ h hx' hj
    exact hx

/-- If each event has one tuple of arguments and no two arguments share a label, then a relation is
neo-Davidsonian ([dowty-1991], n. 7). -/
theorem isNeoDavidsonian_of_injective (hR : ∀ e, {x | R x e}.Subsingleton)
    (hℓ : Function.Injective ℓ) : IsNeoDavidsonian R ℓ :=
  (isNeoDavidsonian_iff hR).2 fun _ _ _ _ _ h ↦ congrArg _ (hℓ h)

end NeoDavidsonian

end ArgumentStructure
