/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.List.Infix
public import Linglib.Core.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Data.List.ReduceOption
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Lists as a measurable space, and measures on lists

A list is its length together with its entries, so the lists over a measurable space `α` are the
sum over `n` of the powers `Fin n → α`, and we give them the σ-algebra of that sum. A set of lists
is measurable when for every `n` the tuples of length `n` that spell one of its members form a
measurable set, and a function out of lists is measurable when it is measurable on the lists of
each length. A right fold is measurable, jointly in the list and the initial value, when its step
is, so appending lists is measurable. Over a countable alphabet with measurable singletons the
σ-algebra is discrete.

Under a measure on lists the integral of the length plus one is the sum over `n` of the measures of
the lists of length at least `n`. Over a countable alphabet those lists are partitioned by their
prefix of length `n` into cylinders, the sets of lists beginning with a given list, so the integral
is also the total measure of the cylinders.

## Main definitions

* `List.instMeasurableSpace`: the σ-algebra on lists.
* `MeasurableEquiv.listEquivSigmaTuple`: `List α ≃ᵐ Σ n, Fin n → α`.

## Main results

* `measurable_list_iff`: measurability out of lists is checked at each length.
* `Measurable.listFoldr`: a right fold with a measurable step is measurable.
* `List.measurableEmbedding_append_left`: prefixing a list is a measurable embedding.
* `MeasureTheory.Measure.lintegral_length_add_one`: the integral of the length plus one is the sum
  of the measures of the lists of length at least `n`.
* `MeasureTheory.Measure.tsum_measure_cylinder_length`: the cylinders of the lists of length `n`
  have total measure the measure of the lists of length at least `n`.
* `MeasureTheory.Measure.tsum_measure_cylinder`: the cylinders have total measure the integral of
  the length plus one.
-/

@[expose] public section

open Function MeasureTheory
open scoped ENNReal

variable {α β γ : Type*} [MeasurableSpace α]

/-! ### The σ-algebra on lists -/

instance List.instMeasurableSpace : MeasurableSpace (List α) :=
  .map List.equivSigmaTuple.symm inferInstance

theorem measurableSet_list_iff {s : Set (List α)} :
    MeasurableSet s ↔ ∀ n, MeasurableSet {x : Fin n → α | List.ofFn x ∈ s} :=
  measurableSet_sigma_iff

theorem measurable_list_iff {_ : MeasurableSpace γ} {f : List α → γ} :
    Measurable f ↔ ∀ n, Measurable fun x : Fin n → α ↦ f (List.ofFn x) :=
  measurable_sigma_iff (f := f ∘ List.equivSigmaTuple.symm)

@[fun_prop]
theorem measurable_ofFn {n : ℕ} : Measurable (List.ofFn : (Fin n → α) → List α) :=
  measurable_list_iff.1 measurable_id n

/-- A list is its length together with its entries. -/
def MeasurableEquiv.listEquivSigmaTuple : List α ≃ᵐ Σ n, Fin n → α where
  toEquiv := List.equivSigmaTuple
  measurable_toFun s hs := by
    change MeasurableSet (List.equivSigmaTuple.symm ⁻¹' (List.equivSigmaTuple ⁻¹' s))
    rwa [Equiv.symm_preimage_preimage]
  measurable_invFun := measurable_sigma_iff.2 fun _ ↦ measurable_ofFn

theorem measurable_list_prod_iff [MeasurableSpace β] {_ : MeasurableSpace γ}
    {f : List α × β → γ} :
    Measurable f ↔ ∀ n, Measurable fun p : (Fin n → α) × β ↦ f (List.ofFn p.1, p.2) := by
  rw [← (MeasurableEquiv.listEquivSigmaTuple.symm.prodCongr (.refl β)).measurable_comp_iff,
    measurable_sigma_prod_iff]
  rfl

instance List.instMeasurableSingletonClass [MeasurableSingletonClass α] :
    MeasurableSingletonClass (List α) :=
  ⟨fun l ↦ by
    have := MeasurableEquiv.listEquivSigmaTuple.measurable
      (measurableSet_singleton (MeasurableEquiv.listEquivSigmaTuple l))
    rwa [← Set.image_singleton, ← MeasurableEquiv.coe_toEquiv, Equiv.preimage_image] at this⟩

/-! ### Operations on lists -/

@[fun_prop]
theorem measurable_length : Measurable (List.length : List α → ℕ) :=
  measurable_list_iff.2 fun n ↦ by simp

@[fun_prop]
theorem measurable_head? : Measurable (List.head? : List α → Option α) :=
  measurable_list_iff.2 fun
    | 0 => by simp
    | n + 1 => by
      simp only [List.ofFn_succ, List.head?_cons]
      fun_prop

@[fun_prop]
theorem measurable_tail : Measurable (List.tail : List α → List α) :=
  measurable_list_iff.2 fun
    | 0 => by simp
    | n + 1 => by
      simp only [List.ofFn_succ, List.tail_cons]
      exact measurable_ofFn.comp (.of_eval fun i ↦ measurable_pi_apply i.succ)

theorem measurable_cons : Measurable fun p : α × List α ↦ p.1 :: p.2 := by
  refine (measurable_list_prod_iff (f := fun p : List α × α ↦ p.2 :: p.1)).2 (fun n ↦ ?_)
    |>.comp measurable_swap
  have : Measurable fun p : (Fin n → α) × α ↦ (Fin.cons p.2 p.1 : Fin (n + 1) → α) :=
    .of_eval fun i ↦ by cases i using Fin.cases <;> simp <;> fun_prop
  simpa [Function.comp_def] using measurable_ofFn.comp this

/-- A right fold is measurable, jointly in the list and the initial value, when its step is. -/
theorem Measurable.listFoldr [MeasurableSpace β] {f : α → β → β} (hf : Measurable (uncurry f)) :
    Measurable fun p : List α × β ↦ p.1.foldr f p.2 :=
  measurable_list_prod_iff.2 fun n ↦ by
    induction n with
    | zero => simpa using measurable_snd
    | succ n ih =>
      simp only [List.ofFn_succ, List.foldr_cons]
      have h : Measurable fun p : (Fin (n + 1) → α) × β ↦ ((fun i ↦ p.1 (Fin.succ i)), p.2) := by
        fun_prop
      exact hf.comp ((measurable_fst.eval (a := 0)).prodMk (ih.comp h))

theorem measurable_append : Measurable fun p : List α × List α ↦ p.1 ++ p.2 := by
  simpa using Measurable.listFoldr (α := α) (f := List.cons) measurable_cons

theorem measurable_concat : Measurable fun p : List α × α ↦ p.1 ++ [p.2] :=
  measurable_append.comp <| measurable_fst.prodMk <|
    measurable_cons.comp (measurable_snd.prodMk (measurable_const (a := [])))

@[fun_prop]
theorem measurable_append_left (c : List α) : Measurable (c ++ · : List α → List α) :=
  measurable_append.comp measurable_prodMk_left

@[fun_prop]
theorem measurable_reduceOption : Measurable (List.reduceOption : List (Option α) → List α) := by
  have : Measurable (uncurry fun (o : Option α) (l : List α) ↦ o.elim l (· :: l)) :=
    measurable_option_prod_iff.2 ⟨measurable_id, measurable_cons⟩
  convert (Measurable.listFoldr this).comp (measurable_prodMk_right (y := [])) using 1
  ext1 l
  induction l with
  | nil => rfl
  | cons o l ih => cases o <;> simp_all

namespace List

variable [MeasurableSingletonClass α]

theorem measurableEmbedding_cons (a : α) : MeasurableEmbedding (a :: · : List α → List α) where
  injective := cons_injective
  measurable := measurable_cons.comp measurable_prodMk_left
  measurableSet_image' s hs := by
    convert (measurable_head? (measurableSet_singleton (some a))).inter (measurable_tail hs)
    ext l
    cases l <;> simp [and_comm, eq_comm]

theorem measurableEmbedding_append_left : ∀ c : List α, MeasurableEmbedding (c ++ ·)
  | [] => .id
  | a :: c => (measurableEmbedding_cons a).comp (measurableEmbedding_append_left c)

theorem measurableSet_cylinder (x : List α) : MeasurableSet x.cylinder :=
  range_append_left x ▸ (measurableEmbedding_append_left x).measurableSet_range

end List

namespace MeasureTheory.Measure

variable (μ : Measure (List α))

/-! ### Length -/

/-- The integral of the length plus one is the sum over `n` of the measures of the lists of length
at least `n`. -/
theorem lintegral_length_add_one :
    ∫⁻ y, (y.length : ℝ≥0∞) + 1 ∂μ = ∑' n, μ {y | n ≤ y.length} := by
  have h (n : ℕ) : MeasurableSet {y : List α | n ≤ y.length} :=
    measurable_length (measurableSet_Ici (a := n))
  simp_rw [← lintegral_indicator_one (μ := μ) (h _)]
  rw [← lintegral_tsum fun n ↦ (measurable_one.indicator (h n)).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (y.length + 1)) fun n hn ↦
      Set.indicator_of_notMem (by simpa using hn) _,
    Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem (by simpa [Nat.lt_succ_iff] using hn) _]
  simp

/-! ### Cylinders -/

variable [MeasurableSingletonClass α]

/-- The pullback of a measure along `c ++ ·` gives the cylinder of `w` the measure of the cylinder
of `c ++ w`. -/
theorem comap_append_left_cylinder (c w : List α) :
    μ.comap (c ++ ·) w.cylinder = μ (c ++ w).cylinder := by
  rw [(List.measurableEmbedding_append_left c).comap_apply, List.image_append_cylinder]

theorem comap_append_left_univ (c : List α) : μ.comap (c ++ ·) Set.univ = μ c.cylinder := by
  simpa using μ.comap_append_left_cylinder c []

variable [Countable α]

/-- The lists of length at least `n` are partitioned by their prefix of length `n`. -/
theorem tsum_measure_cylinder_length (n : ℕ) :
    ∑' x : {x : List α // x.length = n}, μ x.1.cylinder = μ {y | n ≤ y.length} := by
  rw [show {y : List α | n ≤ y.length} = List.take n ⁻¹' {x | x.length = n} by ext; simp,
    ← tsum_measure_preimage_singleton (Set.to_countable _) fun _ _ ↦ .of_discrete]
  exact tsum_congr fun x ↦ by rw [← x.1.take_preimage_singleton, x.2]

/-- The total measure of the cylinders is the integral of the number of prefixes, the length plus
one. -/
theorem tsum_measure_cylinder :
    ∑' x : List α, μ x.cylinder = ∫⁻ y, (y.length : ℝ≥0∞) + 1 ∂μ := by
  rw [lintegral_length_add_one, ← (Equiv.sigmaFiberEquiv List.length).tsum_eq, tsum_sigma']
  exact tsum_congr μ.tsum_measure_cylinder_length

end MeasureTheory.Measure
