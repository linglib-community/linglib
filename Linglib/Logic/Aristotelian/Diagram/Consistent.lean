module

public import Linglib.Core.Order.Partition.Finpartition
public import Linglib.Logic.Aristotelian.Diagram.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting

/-!
# Consistent polarity assignments and the canonical diagram

The Aristotelian relations are binary, so they see the minterms of a diagram only through pairs of
literals. A polarity assignment is *consistent* if no two of its literals are contradictory or
contrary. Every nonzero minterm is at a consistent assignment, so the number of consistent
assignments bounds the number of cells of the diagrams that are Aristotelian isomorphic to a given
one. The *canonical* diagram, which reads the corners on the consistent assignments, attains the
bound.

## Main definitions

* `Aristotelian.Consistent`: consistent polarity assignments.
* `Aristotelian.canonical`: the canonical diagram.
* `Aristotelian.AristotelianIso.toCanonical`: a diagram is Aristotelian isomorphic to its canonical
  diagram.

## Main results

* `Aristotelian.AristotelianIso.card_parts_minterms_le`,
  `Aristotelian.card_parts_minterms_canonical`: the bound on the number of cells, and its
  attainment.

## Implementation notes

Two literals are contradictory or contrary exactly when they are disjoint
(`disjoint_iff_isCompl_or_isContrary`), so `Consistent` states Demey's condition by mathlib's
`Set.Intersecting`. Demey argues informally that his consistent conjunctions form the largest
partition an Aristotelian family can induce; `card_parts_minterms_canonical` proves it.

## References

* [demey-2018]
* [demey-smessaert-2024]
-/

@[expose] public section

namespace Aristotelian

variable {ι ι' ι'' α α' α'' : Type*} [BooleanAlgebra α] [BooleanAlgebra α'] [BooleanAlgebra α'']
  {φ : ι → α} {φ' : ι' → α'} {φ'' : ι'' → α''}

/-! ### Consistency with the Aristotelian relations -/

section Consistent

/-- A minterm lies below each of its literals. -/
theorem minterm_le_literal [Fintype ι] (σ : ι → Bool) (i : ι) :
    minterm φ σ ≤ literal (φ i) (σ i) :=
  Finset.inf_le (Finset.mem_univ i)

/-- A polarity assignment `σ` is **consistent** with the Aristotelian relations of `φ` when no
two of its literals are contradictory or contrary, that is disjoint ([demey-2018] Section 4,
[demey-smessaert-2024] Definition 9). -/
def Consistent (φ : ι → α) (σ : ι → Bool) : Prop :=
  (Set.range fun i ↦ literal (φ i) (σ i)).Intersecting

variable {σ : ι → Bool}

theorem consistent_iff :
    Consistent φ σ ↔ ∀ i j, ¬ Disjoint (literal (φ i) (σ i)) (literal (φ j) (σ j)) := by
  simp [Consistent, Set.Intersecting]

instance [Fintype ι] [DecidableRel (Disjoint : α → α → Prop)] : DecidablePred (Consistent φ) :=
  fun _ ↦ decidable_of_iff' _ consistent_iff

/-- Consistency depends only on the Aristotelian relations. -/
theorem AristotelianIso.consistent_comp_iff (e : AristotelianIso φ φ') :
    Consistent (φ' ∘ e) σ ↔ Consistent φ σ := by
  simp only [consistent_iff, Function.comp_apply, e.disjoint_literal_iff]

variable [Fintype ι]

/-- A nonzero minterm is at a consistent assignment ([demey-2018] Section 4). -/
theorem consistent_of_minterm_ne_bot (h : minterm φ σ ≠ ⊥) : Consistent φ σ :=
  consistent_iff.2 fun i j hd ↦ h <| le_bot_iff.1 <|
    (le_inf (minterm_le_literal σ i) (minterm_le_literal σ j)).trans hd.le_bot

/-- A consistent assignment whose literals all lie above one of two of them has a nonzero
minterm: the minterm is the meet of those two literals, which are not disjoint
([demey-smessaert-2024] Section 5). -/
theorem minterm_ne_bot_of_consistent {i j : ι} (hσ : Consistent φ σ)
    (h : ∀ k, literal (φ i) (σ i) ≤ literal (φ k) (σ k) ∨
      literal (φ j) (σ j) ≤ literal (φ k) (σ k)) :
    minterm φ σ ≠ ⊥ := fun h0 ↦ consistent_iff.1 hσ i j <| disjoint_iff_inf_le.2 <|
  (Finset.le_inf fun k _ ↦ (h k).elim inf_le_left.trans inf_le_right.trans).trans_eq h0

variable (e : AristotelianIso φ φ')

/-- The nonzero minterms of a diagram are at assignments consistent with the Aristotelian
relations of any diagram Aristotelian isomorphic to it. -/
theorem AristotelianIso.consistent_of_minterm_ne_bot (h : minterm (φ' ∘ e) σ ≠ ⊥) :
    Consistent φ σ :=
  e.consistent_comp_iff.1 (Aristotelian.consistent_of_minterm_ne_bot h)

/-- A consistent assignment of `φ` whose literals all lie above one of two of them has a nonzero
minterm in every diagram Aristotelian isomorphic to `φ`. -/
theorem AristotelianIso.minterm_ne_bot_of_consistent {i j : ι} (hσ : Consistent φ σ)
    (h : ∀ k, literal (φ i) (σ i) ≤ literal (φ k) (σ k) ∨
      literal (φ j) (σ j) ≤ literal (φ k) (σ k)) :
    minterm (φ' ∘ e) σ ≠ ⊥ :=
  Aristotelian.minterm_ne_bot_of_consistent (e.consistent_comp_iff.2 hσ) fun k ↦
    (h k).imp (e.literal_le_literal_iff _ _ _ _).2 (e.literal_le_literal_iff _ _ _ _).2

section Card

open Finset

variable [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [DecidableEq α']
  [DecidablePred (Consistent φ)]

omit [Fintype ι'] [DecidableEq ι'] in
private theorem filter_minterm_ne_bot_subset :
    (univ.filter fun σ ↦ minterm (φ' ∘ e.toEquiv) σ ≠ ⊥) ⊆ univ.filter (Consistent φ) :=
  fun _ hσ ↦ mem_filter.2 ⟨mem_univ _, e.consistent_of_minterm_ne_bot (mem_filter.1 hσ).2⟩

include e in
/-- A diagram Aristotelian isomorphic to `φ` has at most as many nonzero minterms as `φ` has
consistent assignments ([demey-2018] Section 4). -/
theorem AristotelianIso.card_parts_minterms_le :
    #(Finpartition.minterms φ').parts ≤ #(univ.filter (Consistent φ)) := by
  rw [← Finpartition.parts_minterms_comp_equiv e.toEquiv, Finpartition.card_parts_minterms]
  exact card_le_card (filter_minterm_ne_bot_subset e)

/-- A diagram Aristotelian isomorphic to `φ` with as many nonzero minterms as `φ` has consistent
assignments has its nonzero minterms exactly at them. -/
theorem AristotelianIso.minterm_ne_bot_iff_of_card_eq
    (h : #(Finpartition.minterms φ').parts = #(univ.filter (Consistent φ))) :
    minterm (φ' ∘ e) σ ≠ ⊥ ↔ Consistent φ σ := by
  have := eq_of_subset_of_card_le (filter_minterm_ne_bot_subset e) <| by
    rw [← h, ← Finpartition.parts_minterms_comp_equiv e.toEquiv,
      Finpartition.card_parts_minterms]
  simpa using congrArg (σ ∈ ·) this

end Card

end Consistent

/-! ### The canonical diagram -/

section Canonical

variable (φ) in
/-- The **canonical diagram** of `φ` reads its corners on the assignments consistent with it,
the `i`-th corner being the set of those that make `i` true. -/
def canonical (i : ι) : Set {σ : ι → Bool // Consistent φ σ} := {σ | σ.1 i = true}

theorem literal_canonical (i : ι) (a : Bool) : literal (canonical φ i) a = {σ | σ.1 i = a} := by
  cases a <;> ext <;> simp [canonical]

variable [Fintype ι] {σ : ι → Bool}

theorem mem_minterm_canonical {τ : {σ : ι → Bool // Consistent φ σ}} :
    τ ∈ minterm (canonical φ) σ ↔ τ.1 = σ := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · have := minterm_le_literal (φ := canonical φ) σ i h
    rwa [literal_canonical] at this
  · refine Set.singleton_subset_iff.1 (Finset.le_inf fun i _ ↦ ?_)
    change {τ} ⊆ literal (canonical φ i) (σ i)
    rw [literal_canonical, Set.singleton_subset_iff]
    exact congrFun h i

/-- The canonical diagram has a nonzero minterm at every consistent assignment. -/
theorem minterm_canonical_ne_bot_iff : minterm (canonical φ) σ ≠ ⊥ ↔ Consistent φ σ := by
  rw [Set.bot_eq_empty, Set.ne_empty_iff_nonempty]
  exact ⟨fun ⟨τ, hτ⟩ ↦ mem_minterm_canonical.1 hτ ▸ τ.2,
    fun h ↦ ⟨⟨σ, h⟩, mem_minterm_canonical.2 rfl⟩⟩

variable [DecidableEq ι]

/-- Two literals of the canonical diagram are disjoint iff those of `φ` are: two literals of `φ`
that are not disjoint meet a nonzero minterm, which is at a consistent assignment. -/
theorem disjoint_literal_canonical_iff (a b : Bool) (i j : ι) :
    Disjoint (literal (canonical φ i) a) (literal (canonical φ j) b) ↔
      Disjoint (literal (φ i) a) (literal (φ j) b) := by
  rw [literal_canonical, literal_canonical, Set.disjoint_left]
  refine ⟨fun h ↦ by_contra fun hd ↦ ?_,
    fun hd τ hi hj ↦ consistent_iff.1 τ.2 i j (by rwa [hi, hj])⟩
  obtain ⟨σ, hσ⟩ := exists_not_disjoint_minterm (φ := φ) (disjoint_iff.not.1 hd)
  have hne : minterm φ σ ≠ ⊥ := fun h0 ↦ hσ (h0 ▸ disjoint_bot_right)
  have hpol (k : ι) (c : Bool) (hk : literal (φ i) a ⊓ literal (φ j) b ≤ literal (φ k) c) :
      σ k = c := by_contra fun hc ↦ hσ <| Disjoint.mono_left hk <|
    ((disjoint_literal_of_ne hc).mono_left (minterm_le_literal σ k)).symm
  exact h (a := ⟨σ, consistent_of_minterm_ne_bot hne⟩) (hpol i a inf_le_left)
    (hpol j b inf_le_right)

variable (φ) in
/-- A diagram is Aristotelian isomorphic to its canonical diagram. -/
def AristotelianIso.toCanonical : AristotelianIso φ (canonical φ) :=
  ofDisjointLiteral (.refl ι) disjoint_literal_canonical_iff

variable (φ) in
open Finset in
open scoped Classical in
/-- The canonical diagram has as many nonzero minterms as `φ` has consistent assignments, so the
bound of `AristotelianIso.card_parts_minterms_le` is attained: the largest number of cells of a
diagram Aristotelian isomorphic to `φ` is its number of consistent assignments
([demey-2018] Section 4). -/
theorem card_parts_minterms_canonical [DecidablePred (Consistent φ)] :
    #(Finpartition.minterms (canonical φ)).parts = #(univ.filter (Consistent φ)) := by
  rw [Finpartition.card_parts_minterms]
  exact congrArg card (filter_congr fun _ _ ↦ minterm_canonical_ne_bot_iff)

end Canonical

end Aristotelian
