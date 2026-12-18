module

public import Linglib.Core.Probability.Kernel.Invariance
public import Linglib.Core.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Probability.ConditionalProbability

/-!
# Maslova (2000): A dynamic approach to the verification of distributional universals

A type-shift process moves each language among the types of a typology, a language of type $T_k$
being of type $T_i$ after a small interval with probability $p(T_k \to T_i)$. Its distributional
universal is its stationary law, the one law that independently changing languages keep once they
reach it, and a law is stationary exactly when the languages leaving each type balance those
entering it. A typology has a universal that gives every type a positive probability exactly when
its types are strongly connected.

The time interval is small, so that a language keeps its type over it with positive probability.
Such a process has a universal exactly when some type is reached from every type, and the
universal is then the law that the type of a language approaches whatever its initial type. A
process that shifts every language at each step has a universal and its languages never forget
their initial type; a process with a path from one type to another and none back has a universal
that its languages approach from either type.

Where the shifts of a coarser typology depend on its own types alone, summing the universal of a
finer typology over each coarse type gives the coarser typology's own universal; for
interdependent typologies that sum is the definition of the coarser universal. Of two types whose
flows to each other balance, the more probable is the one the process leaves for the other with
the lower probability; the flows of a typology of two types always balance, and those of a larger
typology need not.

Splitting and dying that ignore type keep the expected frequency of a type among the surviving
languages at its ancestral frequency.

## Implementation notes

* A typology is a finite type with measurable singletons and its type-shift process a Markov
  kernel; `typeShift P` is the process with transition probabilities `P`. Strong connection is
  irreducibility with respect to the counting measure.
* A distributional universal is defined by stationarity and uniqueness alone. That a language
  keeps its type over the small time interval with positive probability is the hypothesis
  `∀ k, κ k {k} ≠ 0` of the theorems that need it, under which the definition is equivalent to
  independence of the initial type; the processes `absorbing` and `cycle` keep each type with
  probability at least nine tenths, and `alternating` keeps none.
* That the shifts of a coarser typology depend on the coarse type alone is the condition
  `κ (g s) = (κS s).map g` on the coarsening `g` of a finer typology.
* The birth-and-death process enters only through the law of the numbers of descendants of the
  $N_0$ ancestral languages, which need only be exchangeable; independent lineages make it so
  (`integral_frequency_cond_pi`). Where no descendant survives, the frequency is `0 / 0 = 0`, and
  the expectation is taken given survival.
* The expected frequency $f_0$ follows from the independence of splitting and dying from type.
  For many ancestral languages it is the ratio of the expected numbers, which is (A10);
  `integral_frequency_cond` holds exactly, for any exchangeable law.

## TODO

* The tests that compare the distributions within genetic groupings and within areas.
* A process with a type reached from every type has one stationary law whether or not it keeps
  its types with positive probability.
* The Feller–Arley process of the appendix, (A1) to (A9) and (A11) to (A12), and with it the
  variance estimates (4) to (6), Tables 1 to 3 and Figures 1 to 3.
* The estimation of transition probabilities from genetic groupings of small time depth and from
  shifts in progress.

## References

* [maslova-2000]
-/

@[expose] public section

namespace Maslova2000

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Finset Filter
open scoped ENNReal Topology

variable {T : Type*} [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]
  {κ : Kernel T T} {π : Measure T}

/-! ### Type-shift processes and distributional universals -/

/-- The type-shift process with transition probabilities `P k i`, the probability that a language
of type `k` is of type `i` after a small time interval. -/
noncomputable def typeShift (P : T → T → ℝ) : Kernel T T :=
  Kernel.ofFunOfCountable fun k ↦ ∑ i, ENNReal.ofReal (P k i) • Measure.dirac i

theorem typeShift_apply_singleton (P : T → T → ℝ) (k i : T) :
    typeShift P k {i} = ENNReal.ofReal (P k i) :=
  Measure.finsetSum_smul_dirac_singleton

theorem typeShift_real_singleton {P : T → T → ℝ} (hP : ∀ k i, 0 ≤ P k i) (k i : T) :
    (typeShift P k).real {i} = P k i :=
  Measure.finsetSum_ofReal_smul_dirac_real_singleton (hP k) i

theorem isMarkovKernel_typeShift {P : T → T → ℝ} (hP : ∀ k i, 0 ≤ P k i)
    (hrow : ∀ k, ∑ i, P k i = 1) : IsMarkovKernel (typeShift P) :=
  ⟨fun k ↦
    Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac (hP k) (hrow k)⟩

/-- A distributional universal is the stationary law of the type-shift process, the one law that
languages changing independently keep once they reach it. -/
structure IsDistributionalUniversal (κ : Kernel T T) (π : Measure T) : Prop where
  /-- The universal is a probability law on the types. -/
  isProbabilityMeasure : IsProbabilityMeasure π
  /-- One step of the process keeps the universal. -/
  invariant : κ.Invariant π
  /-- Every law that one step of the process keeps is the universal. -/
  eq_of_invariant (ν : Measure T) : IsProbabilityMeasure ν → κ.Invariant ν → ν = π

-- (1): a law is stationary exactly when, for each type, the languages leaving the type balance
-- the languages entering it
theorem invariant_iff_flow [IsMarkovKernel κ] [IsFiniteMeasure π] :
    κ.Invariant π ↔ ∀ i, ∫⁻ k in {i}, κ k {i}ᶜ ∂π = ∫⁻ k in {i}ᶜ, κ k {i} ∂π := by
  refine ⟨fun h i ↦ h.setLIntegral_compl (measurableSet_singleton i), fun h ↦ ?_⟩
  exact Measure.ext_of_singleton fun i ↦
    (comp_apply_eq_iff_setLIntegral_compl (measurableSet_singleton i)).2 (h i)

/-- Strong connection holds exactly when the typology has a distributional universal and the
universal gives every type a positive probability. -/
theorem isIrreducible_iff_exists_isDistributionalUniversal [Nonempty T] [IsMarkovKernel κ] :
    IsIrreducible Measure.count κ ↔ ∃ π, IsDistributionalUniversal κ π ∧ ∀ i, π {i} ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨π, ⟨hπp, hπ, hu⟩, hpos⟩ ↦ ?_⟩
  · obtain ⟨π, hπp, hπ⟩ := exists_isProbabilityMeasure_invariant κ
    exact ⟨π, ⟨hπp, hπ, fun ν _ hν ↦ hν.eq_of_isIrreducible hπ⟩,
      hπ.measure_singleton_ne_zero (IsProbabilityMeasure.ne_zero π)⟩
  · exact isIrreducible_count_of_measure_singleton_ne_zero fun ν hνp hν ↦ hu ν hνp hν ▸ hpos

theorem IsDistributionalUniversal.exists_forall_exists_pow_ne_zero [Nonempty T]
    [IsMarkovKernel κ] (h : IsDistributionalUniversal κ π) : ∃ i, ∀ k, ∃ n, (κ ^ n) k {i} ≠ 0 :=
  exists_forall_exists_pow_apply_singleton_ne_zero fun μ ν hμp hνp hμ hν ↦
    (h.eq_of_invariant μ hμp hμ).trans (h.eq_of_invariant ν hνp hν).symm

-- a process that keeps each type with positive probability has a distributional universal
-- exactly when some type is reached from every type
theorem exists_isDistributionalUniversal_iff [Nonempty T] [IsMarkovKernel κ]
    (hκ : ∀ k, κ k {k} ≠ 0) :
    (∃ π, IsDistributionalUniversal κ π) ↔ ∃ i, ∀ k, ∃ n, (κ ^ n) k {i} ≠ 0 := by
  refine ⟨fun ⟨π, hπ⟩ ↦ hπ.exists_forall_exists_pow_ne_zero, fun ⟨i, hi⟩ ↦ ?_⟩
  obtain ⟨π, hπp, hπ⟩ := exists_isProbabilityMeasure_invariant κ
  exact ⟨π, hπp, hπ, fun ν _ hν ↦ hν.eq_of_exists_pow_apply_singleton_ne_zero hπ (hκ i) hi⟩

/-- For a process that keeps each type with positive probability, the distributional universal is
the law that the type of a language approaches whatever its initial type. -/
theorem isDistributionalUniversal_iff_tendsto [Nonempty T] [IsMarkovKernel κ] [IsFiniteMeasure π]
    (hκ : ∀ k, κ k {k} ≠ 0) :
    IsDistributionalUniversal κ π ↔
      ∀ k i, Tendsto (fun n ↦ ((κ ^ n) k).real {i}) atTop (𝓝 (π.real {i})) := by
  refine ⟨fun h k i ↦ ?_, fun h ↦ ?_⟩
  · have := h.isProbabilityMeasure
    obtain ⟨b, hb⟩ := h.exists_forall_exists_pow_ne_zero
    simpa [Measure.dirac_bind (Kernel.measurable _)] using
      h.invariant.tendsto_pow_comp_real_singleton_of_exists_pow (Measure.dirac k) (hκ b) hb i
  · obtain ⟨ν, hνp, hν⟩ := exists_isProbabilityMeasure_invariant κ
    obtain rfl := hν.eq_of_tendsto_pow_real_singleton h
    exact ⟨hνp, hν, fun μ _ hμ ↦ hμ.eq_of_tendsto_pow_real_singleton h⟩

omit [Fintype T] in
/-- (2): when the shifts of a coarser typology `T` depend on the coarse type alone, its universal
gives each coarse type the sum of what the universal of the finer typology `S` gives to the fine
types inside it. -/
theorem IsDistributionalUniversal.apply_eq_sum [DecidableEq T] {S : Type*} [MeasurableSpace S]
    [Fintype S] [MeasurableSingletonClass S] {κS : Kernel S S} {πS : Measure S} {g : S → T}
    (hg : ∀ s, κ (g s) = (κS s).map g) (hS : IsDistributionalUniversal κS πS)
    (hT : IsDistributionalUniversal κ π) (t : T) : π {t} = ∑ s with g s = t, πS {s} := by
  have := hS.isProbabilityMeasure
  have hgm : Measurable g := measurable_of_countable g
  rw [← hT.eq_of_invariant (πS.map g) inferInstance (hS.invariant.map hgm hg),
    Measure.map_apply hgm (measurableSet_singleton t), sum_measure_singleton, coe_filter]
  congr 1
  ext s
  simp

-- §2.3: when the finer typology keeps each type with positive probability, those sums are the
-- universal of the coarser typology
theorem IsDistributionalUniversal.map [IsMarkovKernel κ] {S : Type*} [MeasurableSpace S]
    [Fintype S] [MeasurableSingletonClass S] {κS : Kernel S S} [IsMarkovKernel κS]
    {πS : Measure S} {g : S → T} (hg : ∀ s, κ (g s) = (κS s).map g) (hgs : g.Surjective)
    (hκS : ∀ s, κS s {s} ≠ 0) (hS : IsDistributionalUniversal κS πS) :
    IsDistributionalUniversal κ (πS.map g) := by
  have := hS.isProbabilityMeasure
  have hgm : Measurable g := measurable_of_countable g
  have : Nonempty S := nonempty_of_isProbabilityMeasure πS
  obtain ⟨b, hb⟩ := hS.exists_forall_exists_pow_ne_zero
  have hle (μ : Measure S) (s : S) : μ {s} ≤ μ.map g {g s} := by
    rw [Measure.map_apply hgm (measurableSet_singleton _)]
    exact measure_mono fun x hx ↦ congrArg g hx
  have hinv := hS.invariant.map hgm hg
  refine ⟨(Measure.isProbabilityMeasure_map_iff hgm.aemeasurable).2 ‹_›, hinv, fun ν _ hν ↦
    hν.eq_of_exists_pow_apply_singleton_ne_zero hinv (b := g b) ?_ fun t ↦ ?_⟩
  · exact fun h0 ↦ hκS b (nonpos_iff_eq_zero.1 ((hle _ b).trans_eq (hg b ▸ h0)))
  · obtain ⟨s, rfl⟩ := hgs t
    obtain ⟨n, hn⟩ := hb s
    exact ⟨n, fun h0 ↦ hn <| nonpos_iff_eq_zero.1 <|
      (hle _ b).trans_eq (pow_apply_map hgm hg n s ▸ h0)⟩

/-! ### Preferred types -/

private theorem lt_of_lt_of_mul_eq_mul {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (h : x * a = y * b) (hab : 0 < a + b) (hlt : y < x) : a < b := by
  by_contra! hge
  have h₁ : b * (x - y) ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hge hx]
  have hb0 : b = 0 :=
    (mul_eq_zero.1 (h₁.antisymm (mul_nonneg hb (sub_nonneg.2 hlt.le)))).resolve_right
      (sub_pos.2 hlt).ne'
  have ha0 : a = 0 := (mul_eq_zero.1 (h.trans (by rw [hb0, mul_zero]))).resolve_left
    (hy.trans_lt hlt).ne'
  linarith

omit [Fintype T] [MeasurableSingletonClass T] in
-- of two types whose flows to each other balance, the more probable is the one the process
-- leaves for the other with the lower probability
theorem lt_iff_of_mul_eq_mul {i j : T}
    (hbal : π.real {i} * (κ i).real {j} = π.real {j} * (κ j).real {i})
    (hπ : 0 < π.real {i} + π.real {j}) (h : 0 < (κ i).real {j} + (κ j).real {i}) :
    π.real {j} < π.real {i} ↔ (κ i).real {j} < (κ j).real {i} :=
  ⟨lt_of_lt_of_mul_eq_mul measureReal_nonneg measureReal_nonneg measureReal_nonneg hbal h,
    lt_of_lt_of_mul_eq_mul measureReal_nonneg measureReal_nonneg measureReal_nonneg
      (by rw [mul_comm, ← hbal, mul_comm]) (by rwa [add_comm])⟩

omit [Fintype T] in
-- p. 313: under detailed balance every two types compare so
theorem lt_iff_of_isReversible [IsMarkovKernel κ] [IsFiniteMeasure π] (hπ : IsReversible κ π)
    {i j : T} (hij : 0 < π.real {i} + π.real {j}) (h : 0 < (κ i).real {j} + (κ j).real {i}) :
    π.real {j} < π.real {i} ↔ (κ i).real {j} < (κ j).real {i} := by
  have h₁ := hπ (measurableSet_singleton i) (measurableSet_singleton j)
  rw [lintegral_singleton, lintegral_singleton] at h₁
  have h₂ := congrArg ENNReal.toReal h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← measureReal_def, ← measureReal_def] at h₂
  exact lt_iff_of_mul_eq_mul (by linarith) hij h

/-- Of two types, the more probable under a stationary law is the one the process leaves with the
lower probability. -/
theorem lt_iff_of_invariant {κ : Kernel Bool Bool} [IsMarkovKernel κ] {π : Measure Bool}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (h : 0 < (κ false).real {true} + (κ true).real {false}) :
    π.real {false} < π.real {true} ↔ (κ true).real {false} < (κ false).real {true} := by
  have hb := invariant_iff_forall_real_singleton.1 hπ true
  have hsum : ∀ ρ : Measure Bool, IsProbabilityMeasure ρ → ρ.real {true} + ρ.real {false} = 1 :=
    fun ρ _ ↦ by
      rw [← probReal_univ (μ := ρ), ← coe_univ, ← sum_measureReal_singleton]
      simp [Fintype.univ_bool, add_comm]
  have hπ1 := hsum π inferInstance
  have hκ1 := hsum (κ true) inferInstance
  simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true,
    sum_insert, sum_singleton] at hb
  refine lt_iff_of_mul_eq_mul ?_ (by linarith) (by rwa [add_comm])
  rw [show (κ true).real {true} = 1 - (κ true).real {false} by linarith] at hb
  linarith

/-! ### Three processes -/

-- a process that never shifts keeps every law, so it has no distributional universal
theorem not_exists_isDistributionalUniversal_id :
    ¬ ∃ π, IsDistributionalUniversal (Kernel.id : Kernel Bool Bool) π := by
  rintro ⟨π, -, -, h⟩
  have h₁ := (h (Measure.dirac true) inferInstance Measure.id_comp).trans
    (h (Measure.dirac false) inferInstance Measure.id_comp).symm
  simpa using congrArg (· {true}) h₁

/-- A process that shifts a language of type `true` to type `false` with probability one twentieth
and never shifts back. -/
noncomputable def absorbing : Kernel Bool Bool :=
  typeShift fun k i ↦ bif k then (bif i then 19 / 20 else 1 / 20) else bif i then 0 else 1

private theorem absorbing_nonneg (k i : Bool) :
    (0 : ℝ) ≤ bif k then (bif i then 19 / 20 else 1 / 20) else bif i then 0 else 1 := by
  cases k <;> cases i <;> norm_num

instance : IsMarkovKernel absorbing :=
  isMarkovKernel_typeShift absorbing_nonneg fun k ↦ by cases k <;> norm_num [Fintype.univ_bool]

private theorem absorbing_self_ne_zero (k : Bool) : absorbing k {k} ≠ 0 := by
  cases k <;> norm_num [absorbing, typeShift_apply_singleton]

-- §2.2: a process with a path from `true` to `false` and none back has a distributional universal
theorem isDistributionalUniversal_absorbing :
    IsDistributionalUniversal absorbing (Measure.dirac false) := by
  have hfalse : absorbing false = Measure.dirac false :=
    Measure.ext_of_singleton fun i ↦ by cases i <;> simp [absorbing, typeShift_apply_singleton]
  have hinv : absorbing.Invariant (Measure.dirac false) := by
    rw [Invariant, Measure.dirac_bind absorbing.measurable, hfalse]
  exact ⟨inferInstance, hinv, fun ν _ hν ↦ hν.eq_of_exists_pow_apply_singleton_ne_zero hinv
    (absorbing_self_ne_zero false) fun k ↦ ⟨1, by
      cases k <;> norm_num [absorbing, typeShift_apply_singleton]⟩⟩

-- §2.2, p. 312: the probability of `true` is zero from `false` and decays from `true`
theorem absorbing_pow_apply_true : ∀ n : ℕ,
    (absorbing ^ n) false {true} = 0 ∧ (absorbing ^ n) true {true} = ENNReal.ofReal (19 / 20) ^ n
  | 0 => by simp [one_def, id_apply]
  | n + 1 => by
    obtain ⟨h₁, h₂⟩ := absorbing_pow_apply_true n
    simp only [pow_succ', Kernel.mul_def, comp_apply, Measure.comp_apply_singleton,
      Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true, sum_insert,
      sum_singleton, h₁, h₂]
    simp [absorbing, typeShift_apply_singleton, mul_comm]

-- the type of a language approaches `false` whatever its initial type
theorem tendsto_absorbing_pow (k i : Bool) :
    Tendsto (fun n ↦ ((absorbing ^ n) k).real {i}) atTop (𝓝 ((Measure.dirac false).real {i})) :=
  (isDistributionalUniversal_iff_tendsto absorbing_self_ne_zero).1
    isDistributionalUniversal_absorbing k i

-- §2.2: but it is not strongly connected
theorem not_isIrreducible_absorbing : ¬ IsIrreducible Measure.count absorbing := fun h ↦ by
  have := h
  exact isDistributionalUniversal_absorbing.invariant.measure_singleton_ne_zero
    (IsProbabilityMeasure.ne_zero _) true (by simp)

/-- A process that shifts every language to the other type at each step. -/
noncomputable def alternating : Kernel Bool Bool :=
  Kernel.deterministic not (measurable_of_countable _)

instance : IsMarkovKernel alternating :=
  inferInstanceAs (IsMarkovKernel (Kernel.deterministic _ _))

private theorem alternating_pow_two_mul (n : ℕ) : alternating ^ (2 * n) = 1 := by
  have h : alternating ^ 2 = 1 := by
    rw [pow_two, Kernel.mul_def, alternating, deterministic_comp_deterministic, one_def, Kernel.id]
    congr 1
    ext b
    simp
  rw [pow_mul, h, one_pow]

-- n. 2: a process that never keeps a type has a distributional universal, and the type of a
-- language depends on its initial type forever
theorem alternating_not_tendsto : (∃ π, IsDistributionalUniversal alternating π) ∧
    ¬ ∃ π : Measure Bool, ∀ k i,
      Tendsto (fun n ↦ ((alternating ^ n) k).real {i}) atTop (𝓝 (π.real {i})) := by
  have hirr : IsIrreducible Measure.count alternating := isIrreducible_count_iff.2 fun a b ↦ by
    by_cases h : a = b
    · exact ⟨0, by simp [h, one_def, id_apply]⟩
    · exact ⟨1, by cases a <;> cases b <;> simp_all [alternating, deterministic_apply]⟩
  refine ⟨(isIrreducible_iff_exists_isDistributionalUniversal.1 hirr).imp fun π h ↦ h.1, ?_⟩
  rintro ⟨π, h⟩
  have h2 : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hc (k : Bool) : (fun n ↦ ((alternating ^ n) k).real {true}) ∘ (fun n : ℕ ↦ 2 * n) =
      fun _ ↦ (Measure.dirac k).real {true} :=
    funext fun n ↦ by simp [alternating_pow_two_mul, one_def, id_apply]
  have h₁ := tendsto_nhds_unique ((h true true).comp h2) (hc true ▸ tendsto_const_nhds)
  have h₀ := tendsto_nhds_unique ((h false true).comp h2) (hc false ▸ tendsto_const_nhds)
  simp at h₁ h₀
  linarith

/-- A three-type process that moves only forward around the cycle `0 → 1 → 2 → 0`, keeping each
type with probability at least nine tenths. -/
noncomputable def cycle : Kernel (Fin 3) (Fin 3) :=
  typeShift ![![19 / 20, 1 / 20, 0], ![0, 9 / 10, 1 / 10], ![1 / 20, 0, 19 / 20]]

private theorem cycle_nonneg (k i : Fin 3) :
    (0 : ℝ) ≤ ![![19 / 20, 1 / 20, 0], ![0, 9 / 10, 1 / 10], ![1 / 20, 0, 19 / 20]] k i := by
  fin_cases k <;> fin_cases i <;> norm_num

instance : IsMarkovKernel cycle :=
  isMarkovKernel_typeShift cycle_nonneg fun k ↦ by fin_cases k <;> norm_num [Fin.sum_univ_three]

private theorem cycle_isIrreducible : IsIrreducible Measure.count cycle := by
  refine isIrreducible_count_iff.2 fun a b ↦ ⟨2, ?_⟩
  set c : Fin 3 := if b = a + 2 then a + 1 else a
  have h₁ : cycle a {c} ≠ 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [c, cycle, typeShift_apply_singleton]
  have h₂ : cycle c {b} ≠ 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [c, cycle, typeShift_apply_singleton]
  exact pow_succ_apply_singleton_ne_zero (n := 1) (by rwa [pow_one]) h₂

-- p. 313: type 0 is more probable than type 1, though the process shifts 0 to 1 and never 1 to 0
theorem cycle_counterexample :
    let π : Measure (Fin 3) :=
      ∑ i, ENNReal.ofReal (![2 / 5, 1 / 5, 2 / 5] i) • Measure.dirac i
    IsDistributionalUniversal cycle π ∧ π.real {1} < π.real {0} ∧
      (cycle 1).real {0} < (cycle 0).real {1} := by
  intro π
  have hw (i : Fin 3) : (0 : ℝ) ≤ ![2 / 5, 1 / 5, 2 / 5] i := by fin_cases i <;> norm_num
  have h1 : ∑ i, (![2 / 5, 1 / 5, 2 / 5] : Fin 3 → ℝ) i = 1 := by norm_num [Fin.sum_univ_three]
  have : IsProbabilityMeasure π :=
    Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac hw h1
  have hπ (i : Fin 3) : π.real {i} = ![2 / 5, 1 / 5, 2 / 5] i :=
    Measure.finsetSum_ofReal_smul_dirac_real_singleton hw i
  have hinv : cycle.Invariant π :=
    invariant_iff_forall_real_singleton.2 fun b ↦ by
      fin_cases b <;> norm_num [Fin.sum_univ_three, hπ,
        cycle, typeShift_real_singleton cycle_nonneg]
  have hirr := cycle_isIrreducible
  refine ⟨⟨inferInstance, hinv, fun ν _ hν ↦ hν.eq_of_isIrreducible hinv⟩, ?_, ?_⟩
  · norm_num [hπ]
  · norm_num [cycle, typeShift_real_singleton cycle_nonneg]

/-! ### Birth and death -/

-- Under an exchangeable law of finitely many nonnegative quantities, each one's share of their
-- total has the same expectation, so the members of `A` take together the fraction `#A / card ι`
-- of the probability that the total is nonzero.
theorem integral_sum_div_sum {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure (ι → α)}
    [IsFiniteMeasure μ] [SMulInvariantMeasure (Equiv.Perm ι)ᵈᵐᵃ (ι → α) μ] {f : α → ℝ}
    (hf : Measurable f) (hf0 : ∀ a, 0 ≤ f a) (A : Finset ι) :
    ∫ x, (∑ i ∈ A, f (x i)) / ∑ i, f (x i) ∂μ =
      #A / Fintype.card ι * μ.real {x | ∑ i, f (x i) ≠ 0} := by
  classical
  set F : ι → (ι → α) → ℝ := fun i x ↦ f (x i) / ∑ j, f (x j)
  have hS : Measurable fun x : ι → α ↦ ∑ i, f (x i) := by fun_prop
  have hFi i : Integrable (F i) μ := by
    refine .of_bound (by fun_prop) 1 (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hf0 _),
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hf0 _)]
    exact div_le_one_of_le₀ (Finset.single_le_sum (fun j _ ↦ hf0 (x j)) (Finset.mem_univ i))
      (Finset.sum_nonneg fun j _ ↦ hf0 _)
  have hswap i j : ∫ x, F i x ∂μ = ∫ x, F j x ∂μ := by
    rw [← integral_smul_eq_self (F j) (g := DomMulAct.mk (Equiv.swap i j))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change _ = f (x (Equiv.swap i j j)) / ∑ k, f (x (Equiv.swap i j k))
    rw [Equiv.swap_apply_right, Equiv.sum_comp (Equiv.swap i j) fun k ↦ f (x k)]
  have htot : ∑ i, ∫ x, F i x ∂μ = μ.real {x | ∑ i, f (x i) ≠ 0} := by
    rw [← integral_finsetSum _ fun i _ ↦ hFi i]
    calc ∫ x, ∑ i, F i x ∂μ = ∫ x, {x | ∑ i, f (x i) ≠ 0}.indicator 1 x ∂μ :=
          integral_congr_ae (.of_forall fun x ↦ ?_)
      _ = _ := integral_indicator_one (hS (measurableSet_singleton 0).compl)
    simp only [F, ← Finset.sum_div]
    by_cases h : ∑ i, f (x i) = 0 <;> simp [Set.indicator, h]
  rw [show (fun x ↦ (∑ i ∈ A, f (x i)) / ∑ i, f (x i)) = fun x ↦ ∑ i ∈ A, F i x from
    funext fun x ↦ Finset.sum_div .., integral_finsetSum _ fun i _ ↦ hFi i]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Finset.eq_empty_of_isEmpty A]
  have i₀ : ι := hι.some
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [fun i ↦ hswap i i₀, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at htot ⊢
  rw [← htot]
  field_simp

/-- (A10): when languages split and die independently of their type, the expected frequency of a
type among the descendants of `N₀` ancestral languages, given that some descendant survives, is its
frequency `#A / N₀` among the ancestors. -/
theorem integral_frequency_cond {N₀ : ℕ} {μ : Measure (Fin N₀ → ℕ)} [IsProbabilityMeasure μ]
    [SMulInvariantMeasure (Equiv.Perm (Fin N₀))ᵈᵐᵃ (Fin N₀ → ℕ) μ] (A : Finset (Fin N₀))
    (hS : μ {x | ∑ i, (x i : ℝ) ≠ 0} ≠ 0) :
    ∫ x, (∑ i ∈ A, (x i : ℝ)) / ∑ i, (x i : ℝ) ∂μ[|{x | ∑ i, (x i : ℝ) ≠ 0}] = #A / N₀ := by
  have hS' : μ.real {x | ∑ i, (x i : ℝ) ≠ 0} ≠ 0 :=
    (ENNReal.toReal_ne_zero).2 ⟨hS, measure_ne_top μ _⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx ↦ by simp [not_not.1 hx], integral_sum_div_sum (f := Nat.cast)
    (measurable_of_countable _) (fun _ ↦ Nat.cast_nonneg _) A, Fintype.card_fin,
    ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
  field_simp

-- (A10) for independent lineages that each leave a descendant with positive probability
theorem integral_frequency_cond_pi {N₀ : ℕ} (hN : N₀ ≠ 0) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : ν {0} ≠ 1) (A : Finset (Fin N₀)) :
    ∫ x, (∑ i ∈ A, (x i : ℝ)) / ∑ i, (x i : ℝ)
      ∂(Measure.pi fun _ : Fin N₀ ↦ ν)[|{x | ∑ i, (x i : ℝ) ≠ 0}] = #A / N₀ := by
  refine integral_frequency_cond A fun h0 ↦ hν ?_
  have hc : {x : Fin N₀ → ℕ | ∑ i, (x i : ℝ) ≠ 0}ᶜ = Set.univ.pi fun _ ↦ {0} := by
    ext x
    simp [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Nat.cast_nonneg (x i)]
  have h1 := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin N₀ ↦ ν)
    (s := {x : Fin N₀ → ℕ | ∑ i, (x i : ℝ) ≠ 0}) (Set.to_countable _).measurableSet
  rw [h0, tsub_zero, hc, Measure.pi_pi, Finset.prod_const, card_univ, Fintype.card_fin] at h1
  by_contra hne
  exact ((pow_lt_one_iff hN).2 (lt_of_le_of_ne prob_le_one hne)).ne h1

end Maslova2000
