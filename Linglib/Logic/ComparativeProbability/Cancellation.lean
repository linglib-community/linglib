module

public import Linglib.Logic.ComparativeProbability.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Scott's cancellation condition

This file defines Scott's cancellation condition. Two families of events `x₀, …, xₙ` and
`y₀, …, yₙ` are *balanced* when every state lies in as many `xᵢ` as `yᵢ`, that is, when the
indicator functions of the two families have the same sum,
`∑ i, (x i).indicator 1 = ∑ i, (y i).indicator 1`. Cancellation says that when the families are
balanced and `xᵢ ≿ yᵢ` for every `i > 0`, then `y₀ ≿ x₀`.

A relation satisfying cancellation is reflexive, transitive and qualitatively additive, so a
nontrivial total one that puts every set above `∅` satisfies de Finetti's axioms.

Generalized cancellation lets the concluding pair be repeated: when the families `x` and `y`,
with `xᵢ ≿ yᵢ` for every `i`, are balanced once `k + 1` copies of `X` join the first and of `Y`
the second, then `Y ≿ X`. It implies cancellation, and the two agree for a total relation.

## Main definitions

* `ComparativeProbability.Cancellation`: Scott's cancellation condition.
* `ComparativeProbability.GeneralizedCancellation`: generalized finite cancellation.

## Main results

* `ComparativeProbability.Cancellation.isPreorder`,
  `ComparativeProbability.Cancellation.isQualitativeAdditive`: cancellation alone gives a
  qualitatively additive preorder.
* `ComparativeProbability.Cancellation.isQualitativeProbability`: cancellation gives de Finetti's
  axioms.
* `ComparativeProbability.generalizedCancellation_iff_cancellation`: for a total relation
  generalized cancellation is cancellation.

## Implementation notes

Balance is an equation in `W → ℕ`, the form in which [scott-1964] states it for vectors of the
space of real functions on the atoms. Natural-number coefficients lose nothing, since each side
counts sets, and leave instances to `decide` and `omega`.

This file mentions no measure. That measures satisfy cancellation, and the converse on a finite
carrier, are in `Scott.lean`.

## References

* [scott-1964]
* [kraft-pratt-seidenberg-1959]
* [rios-insua-1992]
* [alon-lehrer-2014]
* [harrison-trainor-holliday-icard-2016]
-/

@[expose] public section

namespace ComparativeProbability

variable {W : Type*} {r : Set W → Set W → Prop}

/-- **Scott's cancellation condition** (4_B): whenever every state lies in as many of
`x₀, …, xₙ` as of `y₀, …, yₙ`, and `xᵢ ≿ yᵢ` for every `i > 0`, then `y₀ ≿ x₀`
([scott-1964], p. 246). -/
def Cancellation (r : Set W → Set W → Prop) : Prop :=
  ∀ (n : ℕ) (x y : Fin (n + 1) → Set W),
    ∑ i, (x i).indicator 1 = ∑ i, (y i).indicator (1 : W → ℕ) →
      (∀ i : Fin n, r (x i.succ) (y i.succ)) → r (y 0) (x 0)

/-! ### De Finetti's axioms from cancellation -/

/-- A relation satisfying cancellation is a preorder. -/
theorem Cancellation.isPreorder (h : Cancellation r) : IsPreorder (Set W) r where
  refl A := h 0 ![A] ![A] rfl nofun
  trans A B C hab hbc := h 2 ![C, A, B] ![A, B, C]
    (funext fun s ↦ by
      simp only [Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; omega)
    (fun i ↦ by fin_cases i; exacts [hab, hbc])

/-- A relation satisfying cancellation is qualitatively additive. -/
theorem Cancellation.isQualitativeAdditive (h : Cancellation r) : IsQualitativeAdditive r where
  rel_iff_sdiff A B :=
    ⟨fun hab ↦ h 1 ![B \ A, A] ![A \ B, B] (funext fun s ↦ by
        by_cases hA : s ∈ A <;> by_cases hB : s ∈ B <;> simp [Fin.sum_univ_succ, hA, hB])
        (fun i ↦ by fin_cases i; exact hab),
      fun hd ↦ h 1 ![B, A \ B] ![A, B \ A] (funext fun s ↦ by
        by_cases hA : s ∈ A <;> by_cases hB : s ∈ B <;> simp [Fin.sum_univ_succ, hA, hB])
        (fun i ↦ by fin_cases i; exact hd)⟩

/-- Cancellation gives de Finetti's axioms to a nontrivial total relation that puts every set at
least as high as `∅`. These are the conditions of Scott's theorem ([scott-1964], p. 246). -/
theorem Cancellation.isQualitativeProbability [IsNontrivial r] [Std.Total r]
    (h : Cancellation r) (hnn : ∀ A, r A ∅) : IsQualitativeProbability r :=
  have := h.isPreorder
  have := h.isQualitativeAdditive
  { rel_bot' := hnn }

/-! ### Generalized cancellation -/

/-- **Generalized finite cancellation**: if families `x` and `y` with `x i ≿ y i` for every `i`
are balanced once `k + 1` copies of `X` are added to the first and of `Y` to the second, then
`Y ≿ X`. This is property P of [rios-insua-1992] (p. 89) and axiom P4 of [alon-lehrer-2014]
(p. 480) for relations that need not be total, in the form of
[harrison-trainor-holliday-icard-2016] (p. 160). -/
def GeneralizedCancellation (r : Set W → Set W → Prop) : Prop :=
  ∀ (n k : ℕ) (x y : Fin n → Set W) (X Y : Set W),
    ∑ i, (x i).indicator 1 + (k + 1) • X.indicator 1 =
        ∑ i, (y i).indicator 1 + (k + 1) • Y.indicator (1 : W → ℕ) →
      (∀ i, r (x i) (y i)) → r Y X

/-- Generalized cancellation with one copy of the concluding comparison is cancellation. -/
theorem GeneralizedCancellation.cancellation {r : Set W → Set W → Prop}
    (h : GeneralizedCancellation r) : Cancellation r := by
  intro n x y hbal hprem
  refine h n 0 (fun i ↦ x i.succ) (fun i ↦ y i.succ) (x 0) (y 0) (funext fun s ↦ ?_) hprem
  have := congrFun hbal s
  simp only [Fin.sum_univ_succ, Finset.sum_apply] at this
  simp only [Finset.sum_apply, Pi.add_apply, zero_add, one_smul]
  omega

/-- A total relation satisfying cancellation satisfies generalized cancellation: if `Y ≿ X`
failed, `X ≿ Y` would hold, and its copies join the premises. -/
theorem Cancellation.generalizedCancellation {r : Set W → Set W → Prop} [Std.Total r]
    (h : Cancellation r) : GeneralizedCancellation r := by
  intro n k x y X Y hbal hprem
  by_contra hYX
  have hXY : r X Y := (total_of r X Y).resolve_right hYX
  refine hYX (h (n + k) (Fin.cons X (Fin.append x fun _ ↦ X))
    (Fin.cons Y (Fin.append y fun _ ↦ Y)) (funext fun s ↦ ?_) fun i ↦ ?_)
  · have := congrFun hbal s
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    linarith
  · simp only [Fin.cons_succ]
    induction i using Fin.addCases with
    | left i => simpa using hprem i
    | right i => simpa using hXY

theorem generalizedCancellation_iff_cancellation {r : Set W → Set W → Prop} [Std.Total r] :
    GeneralizedCancellation r ↔ Cancellation r :=
  ⟨GeneralizedCancellation.cancellation, Cancellation.generalizedCancellation⟩

/-- Generalized cancellation for families indexed by any finite type. -/
theorem GeneralizedCancellation.of_fintype {r : Set W → Set W → Prop}
    (h : GeneralizedCancellation r) {ι : Type*} [Fintype ι] (k : ℕ) (x y : ι → Set W)
    (X Y : Set W)
    (hbal : ∑ i, (x i).indicator 1 + (k + 1) • X.indicator 1 =
      ∑ i, (y i).indicator 1 + (k + 1) • Y.indicator (1 : W → ℕ))
    (hprem : ∀ i, r (x i) (y i)) : r Y X := by
  let e := Fintype.equivFin ι
  have hsum (z : ι → Set W) : ∑ i, (z (e.symm i)).indicator (1 : W → ℕ) =
      ∑ i, (z i).indicator (1 : W → ℕ) := Equiv.sum_comp e.symm fun i ↦ (z i).indicator 1
  refine h _ k (fun i ↦ x (e.symm i)) (fun i ↦ y (e.symm i)) X Y ?_ fun i ↦ hprem _
  rw [hsum x, hsum y]
  exact hbal

end ComparativeProbability
