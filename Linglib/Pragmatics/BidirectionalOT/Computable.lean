module

public import Linglib.Pragmatics.BidirectionalOT.Basic

/-!
# Strong and weak bidirection on finite generators

The strongly optimal and the super-optimal pairs of a `Finset` of pairs, computed when the
preferences are decidable, so that equality with a literal `Finset` is closed by `decide`.

## Main definitions

* `BidirectionalOT.strongOptimal`, `BidirectionalOT.superoptimal`: the two sets as `Finset`s.

## Main results

* `BidirectionalOT.coe_superoptimal`: the computation yields the super-optimal pairs.

## Implementation notes

The squared blocking step is iterated from `pairs` with `pairs.card` as fuel and an early exit,
so it needs no convergence hypothesis and `decide` stays shallow.

## References

* [blutner-2000]
* [jaeger-2002]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

open Preferences

/-! ### Computable forms -/

section Finset

variable (pairs : Finset (F × M)) (P : Preferences F M)
  [DecidableRel P.speaker] [DecidableRel P.hearer] {S : Finset (F × M)} {p : F × M}

/-- The pairs of `pairs` that `S` does not block. -/
def unblockedFinset (S : Finset (F × M)) : Finset (F × M) :=
  pairs.filter fun p ↦ ∀ q ∈ S, ¬ P.any q p

variable {pairs P} in
@[simp] theorem mem_unblockedFinset :
    p ∈ unblockedFinset pairs P S ↔ p ∈ pairs ∧ ∀ q ∈ S, ¬ P.any q p :=
  Finset.mem_filter

@[simp] theorem coe_unblockedFinset :
    (↑(unblockedFinset pairs P S) : Set (F × M)) = ↑pairs ∩ upperPolar P.anyᶜ ↑S :=
  Finset.coe_filter _ _

theorem unblockedFinset_subset : unblockedFinset pairs P S ⊆ pairs := Finset.filter_subset _ _

theorem unblockedFinset_antitone : Antitone (unblockedFinset pairs P) := fun _ _ hST _ hp ↦
  mem_unblockedFinset.2 ⟨(mem_unblockedFinset.1 hp).1,
    fun q hq ↦ (mem_unblockedFinset.1 hp).2 q (hST hq)⟩

/-- Strong bidirection, computably. -/
def strongOptimal : Finset (F × M) := unblockedFinset pairs P pairs

variable {pairs P} in
@[simp] theorem mem_strongOptimal :
    p ∈ strongOptimal pairs P ↔ p ∈ pairs ∧ ∀ q ∈ pairs, ¬ P.any q p :=
  mem_unblockedFinset

theorem coe_strongOptimal : (↑(strongOptimal pairs P) : Set (F × M)) = strongOptimalSet ↑pairs P :=
  coe_unblockedFinset pairs P

variable [DecidableEq F] [DecidableEq M]

/-- The squared blocking step iterated from `S` until it is fixed, at most `n` times; the
computation behind `superoptimal`. -/
def superoptimalAux (S : Finset (F × M)) : ℕ → Finset (F × M)
  | 0 => S
  | n + 1 =>
    if unblockedFinset pairs P (unblockedFinset pairs P S) = S then S
    else superoptimalAux (unblockedFinset pairs P (unblockedFinset pairs P S)) n

variable {pairs P} in
/-- The iteration ends at a fixed set when started, with as many steps as elements, from a set the
step shrinks. -/
private theorem superoptimalAux_fixed {n : ℕ}
    (hS : unblockedFinset pairs P (unblockedFinset pairs P S) ⊆ S) (hn : S.card ≤ n) :
    unblockedFinset pairs P (unblockedFinset pairs P (superoptimalAux pairs P S n)) =
      superoptimalAux pairs P S n := by
  induction n generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact Finset.subset_empty.1 hS
  | succ n ih =>
    rw [superoptimalAux]
    split_ifs with h
    · exact h
    · refine ih (unblockedFinset_antitone pairs P (unblockedFinset_antitone pairs P hS)) ?_
      have := Finset.card_lt_card (hS.ssubset_of_ne h)
      omega

variable {pairs P} in
/-- The iteration stays above the super-optimal pairs. -/
private theorem superoptimalSet_subset_superoptimalAux (h : superoptimalSet ↑pairs P ⊆ ↑S)
    (n : ℕ) : superoptimalSet ↑pairs P ⊆ ↑(superoptimalAux pairs P S n) := by
  induction n generalizing S with
  | zero => exact h
  | succ n ih =>
    rw [superoptimalAux]
    split_ifs
    · exact h
    · refine ih ?_
      rw [coe_unblockedFinset, coe_unblockedFinset]
      exact (blockingSq ↑pairs P).map_gfp.symm.le.trans ((blockingSq ↑pairs P).monotone h)

/-- The super-optimal pairs, computably: the squared blocking step iterated from `pairs` until
fixed, which happens within `pairs.card` steps. Equality with a literal `Finset` is closed by
`decide`. -/
def superoptimal : Finset (F × M) := superoptimalAux pairs P pairs pairs.card

theorem coe_superoptimal : (↑(superoptimal pairs P) : Set (F × M)) = superoptimalSet ↑pairs P := by
  have hfix := superoptimalAux_fixed (unblockedFinset_subset pairs P) (le_refl pairs.card)
  refine le_antisymm (le_gfp _ (le_of_eq ?_))
    (superoptimalSet_subset_superoptimalAux (superoptimalSet_subset _ _) _)
  simpa [superoptimal] using congrArg (fun s : Finset (F × M) ↦ (↑s : Set (F × M))) hfix.symm

theorem superoptimal_subset : superoptimal pairs P ⊆ pairs := by
  rw [← Finset.coe_subset, coe_superoptimal]
  exact superoptimalSet_subset _ _

theorem strongOptimal_subset_superoptimal : strongOptimal pairs P ⊆ superoptimal pairs P := by
  rw [← Finset.coe_subset, coe_strongOptimal, coe_superoptimal]
  exact strongOptimalSet_subset_superoptimalSet _ _

end Finset

/-- The fixed-point equation of a harmony, computably. A finite set of harmonies is well-founded
once the order is a preorder. -/
theorem mem_superoptimal [Preorder α] [DecidableEq F] [DecidableEq M] [DecidableLT α]
    (pairs : Finset (F × M)) (f : F × M → α) {p : F × M} :
    p ∈ superoptimal pairs (ofHarmony f) ↔
      p ∈ pairs ∧ ∀ q ∈ superoptimal pairs (ofHarmony f), ¬ (ofHarmony f).any q p := by
  rw [← Finset.mem_coe, coe_superoptimal,
    mem_superoptimalSet _ _ (wellFoundedOn_ofHarmony (pairs.finite_toSet.image f).isWF),
    Finset.mem_coe, ← coe_superoptimal]
  exact Iff.rfl


end BidirectionalOT
