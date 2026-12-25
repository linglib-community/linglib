/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Probability.Kernel.Composition.Lemmas
public import Linglib.Core.Probability.Kernel.IonescuTulcea.Maps
public import Linglib.Core.Probability.ProductMeasure
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Sequences drawn from a prediction rule

A *prediction rule* gives, after every finite sequence of draws, the distribution of the next
draw: a family of kernels `κ n : Kernel (Fin n → α) α` ([pitman-2006] p. 45 and p. 58).
`seqLaw κ n` is the law of the first `n` draws, built one draw at a time: the empty sequence,
then the joint law `seqLaw κ n ⊗ₘ κ n` of the sequence so far and the next draw, appended with
`Fin.snoc`. On a space with measurable singletons the mass of a sequence is the product, along
the sequence, of the probability of each draw given the ones before it.

For Markov kernels the law of the whole sequence is mathlib's Ionescu-Tulcea trajectory measure
`ProbabilityTheory.Kernel.trajMeasure`, started at the law of the first draw. Its first `n`
terms have the law `seqLaw κ n`, the next term has the conditional law `κ n` given them, and it
is the only measure on sequences with these laws of the first terms.

## Main definitions

* `ProbabilityTheory.seqLaw κ n`: the law of the first `n` draws of the prediction rule `κ`.
* `ProbabilityTheory.seqTrajectory κ`: the law of the whole sequence of draws.

## Main results

* `ProbabilityTheory.isProbabilityMeasure_seqLaw`: a Markov prediction rule gives probability
  laws.
* `ProbabilityTheory.seqLaw_succ_map_init`: forgetting the last draw leaves the law of the draws
  before it.
* `ProbabilityTheory.seqLaw_succ_singleton_snoc`, `ProbabilityTheory.seqLaw_singleton`: the chain
  rule for the mass of a sequence.
* `ProbabilityTheory.integral_seqLaw_succ`: the chain rule for expectations.
* `ProbabilityTheory.seqTrajectory_map_fin`: the first draws of the whole sequence have the law
  of the first draws.
* `ProbabilityTheory.seqTrajectory_map_prodMk`: the joint law of the first draws and the next.
* `ProbabilityTheory.seqTrajectory_inter`: the probability that the next draw falls in a set,
  jointly with an event of the first draws.
* `ProbabilityTheory.eq_seqTrajectory`: the law of the whole sequence is determined by the laws
  of its first draws.

## Implementation notes

Mathlib indexes a trajectory up to time `n` by `Finset.Iic n`, starts it from a law on the state
at time `0`, and allows the state space to vary with time. Here every draw lies in one space and
a finite sequence is a function on `Fin n`, the form in which sequences are counted, permuted and
extended by `Fin.snoc`; the rule at the empty sequence is the law of the first draw. The rule
is carried to mathlib's indexing only to define `seqTrajectory`, and every result is stated on
sequences. `seqLaw` is
defined by its own recursion, not as a marginal of the trajectory measure, so that it and its
chain rules need only s-finite kernels.

## References

* [pitman-2006]
-/

@[expose] public section

open MeasureTheory Finset Preorder ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {κ : (n : ℕ) → Kernel (Fin n → α) α}

theorem measurable_snoc_prod {n : ℕ} :
    Measurable fun p : (Fin n → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → α) :=
  .of_eval fun i ↦ by
    cases i using Fin.lastCases with
    | last => simpa using measurable_snd
    | cast i => simpa using measurable_fst.eval

variable (κ) in
/-- The law of the first `n` draws of the sequence with prediction rule `κ`: each draw is
sampled from `κ` at the sequence so far and appended to it. -/
noncomputable def seqLaw : (n : ℕ) → Measure (Fin n → α)
  | 0 => Measure.dirac default
  | n + 1 => (seqLaw n ⊗ₘ κ n).map fun p ↦ Fin.snoc p.1 p.2

@[simp] theorem seqLaw_zero : seqLaw κ 0 = Measure.dirac default := by
  rw [seqLaw]

theorem seqLaw_succ (n : ℕ) :
    seqLaw κ (n + 1) = (seqLaw κ n ⊗ₘ κ n).map fun p ↦ Fin.snoc p.1 p.2 := by
  rw [seqLaw]

theorem sFinite_seqLaw [∀ n, IsSFiniteKernel (κ n)] : ∀ n, SFinite (seqLaw κ n)
  | 0 => by rw [seqLaw_zero]; infer_instance
  | n + 1 => by
    have := sFinite_seqLaw n
    rw [seqLaw_succ]; infer_instance

instance [∀ n, IsSFiniteKernel (κ n)] (n : ℕ) : SFinite (seqLaw κ n) := sFinite_seqLaw n

theorem isProbabilityMeasure_seqLaw [∀ n, IsMarkovKernel (κ n)] :
    ∀ n, IsProbabilityMeasure (seqLaw κ n)
  | 0 => by rw [seqLaw_zero]; infer_instance
  | n + 1 => by
    have := isProbabilityMeasure_seqLaw n
    rw [seqLaw_succ]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snoc_prod.aemeasurable).2 inferInstance

instance [∀ n, IsMarkovKernel (κ n)] (n : ℕ) : IsProbabilityMeasure (seqLaw κ n) :=
  isProbabilityMeasure_seqLaw n

/-- Forgetting the last draw leaves the law of the draws before it. -/
theorem seqLaw_succ_map_init [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (seqLaw κ (n + 1)).map Fin.init = seqLaw κ n := by
  have hinit : Measurable (Fin.init : (Fin (n + 1) → α) → Fin n → α) :=
    .of_eval fun i ↦ measurable_pi_apply i.castSucc
  rw [seqLaw_succ, Measure.map_map hinit measurable_snoc_prod,
    show (Fin.init ∘ fun p : (Fin n → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → α)) = Prod.fst
      from funext fun p ↦ Fin.init_snoc .., ← Measure.fst, Measure.fst_compProd]

/-- The chain rule for expectations: integrating over the first `n + 1` draws integrates the next
draw against the prediction rule, then the first `n`. -/
theorem integral_seqLaw_succ [∀ n, IsSFiniteKernel (κ n)] {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin (n + 1) → α) → E}
    (hf : Integrable f (seqLaw κ (n + 1))) :
    ∫ s, f s ∂seqLaw κ (n + 1) = ∫ s, ∫ x, f (Fin.snoc s x) ∂κ n s ∂seqLaw κ n := by
  rw [seqLaw_succ] at hf ⊢
  rw [integral_map measurable_snoc_prod.aemeasurable hf.aestronglyMeasurable]
  exact Measure.integral_compProd
    ((integrable_map_measure hf.aestronglyMeasurable measurable_snoc_prod.aemeasurable).1 hf)

section Singleton

variable [MeasurableSingletonClass α] [∀ n, IsSFiniteKernel (κ n)]

/-- The chain rule, one draw at a time: appending `c` to `s` multiplies its mass by the
probability of drawing `c` after `s`. -/
theorem seqLaw_succ_singleton_snoc {n : ℕ} (s : Fin n → α) (c : α) :
    seqLaw κ (n + 1) {Fin.snoc s c} = seqLaw κ n {s} * κ n s {c} := by
  rw [seqLaw_succ, Measure.map_apply measurable_snoc_prod (measurableSet_singleton _),
    show (fun p : (Fin n → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → α)) ⁻¹' {Fin.snoc s c} =
        {s} ×ˢ {c} from Set.ext fun p ↦ by
      simp [Prod.ext_iff, Fin.snoc_injective2.eq_iff],
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- The chain rule: the mass of a sequence is the product of the probability of each draw given
the draws before it. -/
theorem seqLaw_singleton : ∀ {n : ℕ} (x : Fin n → α),
    seqLaw κ n {x} = ∏ i : Fin n, κ i (Fin.take i i.2.le x) {x i}
  | 0, x => by simp [Subsingleton.elim x default]
  | n + 1, x => by
    conv_lhs => rw [← Fin.snoc_init_self x]
    rw [seqLaw_succ_singleton_snoc, seqLaw_singleton, Fin.prod_univ_castSucc]
    rfl

end Singleton

/-! ### The whole sequence -/

section Traj

variable (κ) in
/-- The prediction rule read on trajectories: after the draws at times `0, …, n`, the law of the
draw at time `n + 1`. This is an auxiliary construction for `seqTrajectory`. -/
noncomputable def trajRule (n : ℕ) : Kernel (Π _ : Iic n, α) α :=
  (κ (n + 1)).comap (trajEquivFin n) (trajEquivFin n).measurable

variable [∀ n, IsMarkovKernel (κ n)]

instance (n : ℕ) : IsMarkovKernel (trajRule κ n) := by
  unfold trajRule; infer_instance

variable (κ) in
/-- The law of the whole sequence of draws of the prediction rule `κ`: the Ionescu–Tulcea
trajectory measure started at the first draw. -/
noncomputable def seqTrajectory : Measure (ℕ → α) :=
  Kernel.trajMeasure (κ 0 default) (trajRule κ)

instance : IsProbabilityMeasure (seqTrajectory κ) := by
  unfold seqTrajectory; infer_instance

private theorem fin_eq_trajEquivFin_comp_frestrictLe (n : ℕ) :
    (fun (x : ℕ → α) (i : Fin (n + 1)) ↦ x i) = trajEquivFin n ∘ frestrictLe n :=
  funext fun x ↦ funext fun i ↦ by simp [frestrictLe]

private theorem seqTrajectory_map_prodMk_of_map_fin {n : ℕ}
    (h : (seqTrajectory κ).map (fun x (i : Fin n) ↦ x i) = seqLaw κ n) :
    (seqTrajectory κ).map (fun x ↦ (fun i : Fin n ↦ x i, x n)) = seqLaw κ n ⊗ₘ κ n := by
  cases n with
  | zero =>
    have hg : Measurable fun y : Π _ : Iic 0, α ↦
        ((default : Fin 0 → α), y ⟨0, mem_Iic.2 le_rfl⟩) :=
      measurable_prodMk_left.comp (measurable_pi_apply _)
    rw [seqLaw_zero, Measure.dirac_compProd,
      show (fun x : ℕ → α ↦ ((fun i : Fin 0 ↦ x i), x 0)) =
          (fun y : Π _ : Iic 0, α ↦ ((default : Fin 0 → α), y ⟨0, mem_Iic.2 le_rfl⟩)) ∘
            frestrictLe 0 from funext fun x ↦ Prod.ext (Subsingleton.elim _ _) rfl,
      ← Measure.map_map hg (measurable_frestrictLe 0), seqTrajectory,
      Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map hg (by fun_prop)]
    rfl
  | succ m =>
    rw [← h, fin_eq_trajEquivFin_comp_frestrictLe,
      ← Measure.map_map (trajEquivFin m).measurable (measurable_frestrictLe m),
      Measure.map_compProd_comap _ _ (trajEquivFin m).measurable,
      show (κ (m + 1)).comap _ (trajEquivFin m).measurable = trajRule κ m from rfl,
      seqTrajectory, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl

/-- The first `n` draws of the whole sequence have the law of the first `n` draws. -/
theorem seqTrajectory_map_fin : ∀ n, (seqTrajectory κ).map (fun x (i : Fin n) ↦ x i) = seqLaw κ n
  | 0 => by
    rw [seqLaw_zero, Subsingleton.elim (fun (x : ℕ → α) (i : Fin 0) ↦ x i) fun _ ↦ default,
      Measure.map_const, measure_univ, one_smul]
  | n + 1 => by
    rw [seqLaw_succ, ← seqTrajectory_map_prodMk_of_map_fin (seqTrajectory_map_fin n),
      Measure.map_map measurable_snoc_prod (by fun_prop)]
    congr 1
    ext x i
    cases i using Fin.lastCases <;> simp

/-- Under the law of the whole sequence, the first `n` draws and the next one have the joint law of
the first `n` draws and the prediction rule after them. -/
theorem seqTrajectory_map_prodMk (n : ℕ) :
    (seqTrajectory κ).map (fun x ↦ (fun i : Fin n ↦ x i, x n)) = seqLaw κ n ⊗ₘ κ n :=
  seqTrajectory_map_prodMk_of_map_fin (seqTrajectory_map_fin n)

/-- The next draw falls in `T`, jointly with an event `S` of the first `n`, with the integral over
that event of the probability the prediction rule gives `T`. -/
theorem seqTrajectory_inter (n : ℕ) {S : Set (Fin n → α)} {T : Set α} (hS : MeasurableSet S)
    (hT : MeasurableSet T) :
    seqTrajectory κ ({x | (fun i : Fin n ↦ x i) ∈ S} ∩ {x | x n ∈ T}) =
      ∫⁻ x in {x | (fun i : Fin n ↦ x i) ∈ S}, κ n (fun i ↦ x i) T ∂seqTrajectory κ := by
  have h := DFunLike.congr_fun (seqTrajectory_map_prodMk (κ := κ) n) (S ×ˢ T)
  rwa [Measure.map_apply (by fun_prop) (hS.prod hT), Measure.compProd_apply_prod hS hT,
    ← seqTrajectory_map_fin, setLIntegral_map hS (Kernel.measurable_coe _ hT) (by fun_prop)] at h

/-- The law of the whole sequence is the only measure on sequences whose first `n` terms have
the law of the first `n` draws, for every `n`. -/
theorem eq_seqTrajectory {μ : Measure (ℕ → α)}
    (h : ∀ n, μ.map (fun x (i : Fin n) ↦ x i) = seqLaw κ n) : μ = seqTrajectory κ :=
  ext_of_map_fin fun n ↦ by rw [h, seqTrajectory_map_fin]

end Traj

end ProbabilityTheory
