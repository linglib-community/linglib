module

public import Linglib.Core.InformationTheory.Entropy.CompProd
public import Linglib.Core.Probability.Kernel.Posterior
public import Linglib.Core.Probability.Kernel.Softmax
public import Linglib.Core.InformationTheory.KullbackLeibler.Tilted
public import Linglib.Core.Order.Pareto
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# The Information Bottleneck for a lexicon

A speaker has a meaning in mind, a distribution over the states of the environment `U`, and names
it with a word; a listener hears the word and forms a meaning of their own. The meanings are a
Markov kernel from `M` to `U`, the source a probability measure on `M` saying how often each meaning
is to be communicated, and the lexicon an encoder, a Markov kernel from `M` to the words `W`. The
listener is the Bayesian decoder, who interprets a word as the posterior mixture of the meanings it
names. This is the communication model of [zaslavsky-kemp-regier-tishby-2018], an instance of the
Information Bottleneck method of [tishby-pereira-bialek-1999].

The complexity of a lexicon is the information its words carry about the meanings, and its accuracy
the information they carry about the environment. The expected divergence of the listener's
interpretation from the speaker's meaning is the information about the environment that the lexicon
loses, so lowering distortion is raising accuracy. The Information Bottleneck objective is
complexity minus `β` times accuracy, and its minimizers are the lexicons that trade the two off
optimally at the rate `β`.

## Main definitions

* `InformationBottleneck.decoder`: the Bayesian listener.
* `InformationBottleneck.complexity`, `InformationBottleneck.accuracy`,
  `InformationBottleneck.distortion`: the three quantities of a lexicon.
* `InformationBottleneck.objective`: complexity minus `β` times accuracy.
* `InformationBottleneck.ibUpdate`, `InformationBottleneck.IsIBOptimum`: the Boltzmann encoder
  built from a lexicon, and the lexicons that are their own Boltzmann encoder.

## Main results

* `InformationBottleneck.distortion_eq`: distortion is the information of the meanings about the
  environment less the accuracy.
* `InformationBottleneck.distortion_le`: no decoder has lower expected distortion than the
  Bayesian one.
* `InformationBottleneck.accuracy_le_complexity`, `InformationBottleneck.accuracy_le_sourceInfo`:
  accuracy is bounded by complexity and by the information of the meanings.
* `InformationBottleneck.not_costPair_lt`: a minimizer of the objective at positive `β` is not
  beaten in both complexity and distortion.
* `InformationBottleneck.objective_const_le`: for `β ≤ 1` a lexicon that ignores the meaning
  minimizes the objective.
* `InformationBottleneck.isIBOptimum_of_forall_objective_le`: for a source and meanings of full
  support, every minimizer of the objective is its own Boltzmann encoder.
* `InformationBottleneck.isIBOptimum_id`: for point-mass meanings, naming each meaning by a word of
  its own is its own Boltzmann encoder at every positive `β`.

## Implementation notes

* The information quantities are the mutual informations `Im[·]` of `InformationTheory`, and
  the distortion the divergences `klDiv` of mathlib. On finite alphabets no positivity assumption
  is needed: a meaning and a word that co-occur make the meaning absolutely continuous with
  respect to the word's interpretation.
* The Boltzmann encoder weighs each word by its marginal probability times
  `exp (−β D[m ‖ m̂_w])` in `ℝ≥0∞`, through `EReal.exp`, so that an infinite divergence gives
  weight zero. For meanings of full support every divergence is finite and each row is the word
  marginal tilted by `−β D[m ‖ m̂_w]`. The characterization of the minimizers applies the Gibbs
  variational principle to each row: the objective plus `β` times the information of the meanings
  is the source average of the negative free energies of the encoder's rows against its own word
  marginal and Bayesian decoder, and at most that average against any other.
* Equation numbers in the docstrings are those of [zaslavsky-kemp-regier-tishby-2018].

## References

* [N. Zaslavsky, C. Kemp, T. Regier and N. Tishby, *Efficient compression in color naming and
  its evolution* (2018)][zaslavsky-kemp-regier-tishby-2018]
* [N. Tishby, F. C. Pereira and W. Bialek, *The information bottleneck method*
  (1999)][tishby-pereira-bialek-1999]
-/

@[expose] public section

namespace InformationBottleneck

open MeasureTheory ProbabilityTheory InformationTheory Finset Real
open scoped ENNReal

variable {U M W : Type*} [MeasurableSpace U] [MeasurableSpace M] [MeasurableSpace W]
  [Fintype M] [MeasurableSingletonClass M] [Nonempty M]
  (meanings : Kernel M U) [IsMarkovKernel meanings] (source : Measure M)
  [IsProbabilityMeasure source] (encoder : Kernel M W) [IsMarkovKernel encoder]

/-! ### The Bayesian listener -/

/-- The listener's interpretation of a word (eq. 1), the posterior mixture of meanings
`m̂_w(u) = ∑ m, q(m | w) m(u)`. -/
noncomputable def decoder : Kernel W U := meanings ∘ₖ (encoder†source)

instance : IsMarkovKernel (decoder meanings source encoder) := by
  unfold decoder; infer_instance

omit [IsMarkovKernel meanings] in
theorem decoder_comp :
    decoder meanings source encoder ∘ₘ (encoder ∘ₘ source) = meanings ∘ₘ source := by
  rw [decoder, ← Measure.comp_assoc, posterior_comp_self]

/-! ### Complexity, accuracy and distortion -/

variable [Fintype U] [Fintype W] [MeasurableSingletonClass U] [MeasurableSingletonClass W]

/-- The complexity of the lexicon, `I_q(M;W)`. -/
noncomputable def complexity : ℝ := Im[source ⊗ₘ encoder]

/-- The accuracy of the lexicon, `I_q(W;U)`, between a word and the listener's interpretation. -/
noncomputable def accuracy : ℝ := Im[(encoder ∘ₘ source) ⊗ₘ decoder meanings source encoder]

/-- The information the meanings carry about the environment, `I(M;U)`, independent of the
encoder. -/
noncomputable def sourceInfo : ℝ := Im[source ⊗ₘ meanings]

/-- The expected distortion `E_q[D[m ‖ m̂_w]]` between the speaker's meaning and the listener's
interpretation (eq. 4). -/
noncomputable def distortion : ℝ :=
  ∫ p, (klDiv (meanings p.1) (decoder meanings source encoder p.2)).toReal ∂(source ⊗ₘ encoder)

omit [Nonempty M] in
/-- Complexity in the paper's form (eq. 2): the source average of the divergence of each
meaning's naming distribution from the word marginal. -/
theorem complexity_eq :
    complexity source encoder
      = ∑ m, source.real {m} * (klDiv (encoder m) (encoder ∘ₘ source)).toReal :=
  measureMutualInfo_compProd encoder source

omit [Nonempty M] in
theorem complexity_const (ν : Measure W) [IsProbabilityMeasure ν] :
    complexity source (Kernel.const M ν) = 0 := by
  rw [complexity, Measure.compProd_const, measureMutualInfo_prod]

omit [Nonempty M] in
-- A lexicon naming each meaning by one word is as complex as its words are uncertain.
theorem complexity_deterministic {f : M → W} (hf : Measurable f) :
    complexity source (Kernel.deterministic f hf) = H[f ; source] :=
  measureMutualInfo_compProd_deterministic source hf

omit [Nonempty M] in
private theorem integral_compProd (f : M × W → ℝ) :
    ∫ p, f p ∂(source ⊗ₘ encoder)
      = ∑ m, source.real {m} * ∑ w, (encoder m).real {w} * f (m, w) := by
  rw [integral_fintype .of_finite, Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Measure.compProd_real_singleton, smul_eq_mul, mul_assoc]

private theorem integral_compProd_eq_sum_posterior (f : M × W → ℝ) :
    ∫ p, f p ∂(source ⊗ₘ encoder)
      = ∑ w, (encoder ∘ₘ source).real {w} * ∑ m, ((encoder†source) w).real {m} * f (m, w) := by
  rw [integral_compProd]
  simp_rw [mul_sum, ← mul_assoc, comp_real_mul_posterior_real encoder source]
  exact sum_comm

omit [Fintype W] [MeasurableSingletonClass W] in
private theorem sum_posterior_toReal_klDiv (w : W) (ν : Measure U) [IsProbabilityMeasure ν]
    (hν : ∀ m, (encoder†source) w {m} ≠ 0 → meanings m ≪ ν) :
    ∑ m, ((encoder†source) w).real {m} * (klDiv (meanings m) ν).toReal
      = ∑ m, ((encoder†source) w).real {m}
          * (klDiv (meanings m) (decoder meanings source encoder w)).toReal
        + (klDiv (decoder meanings source encoder w) ν).toReal := by
  have hd : decoder meanings source encoder w = meanings ∘ₘ (encoder†source) w := rfl
  rw [hd, sum_mul_toReal_klDiv meanings _ ν hν, ← measureMutualInfo_compProd]

/-- Eq. 5: the expected distortion is the information about the environment that the lexicon
loses, `E_q[D[M ‖ M̂]] = I(M;U) − I_q(W;U)`. -/
theorem distortion_eq :
    distortion meanings source encoder
      = sourceInfo meanings source - accuracy meanings source encoder := by
  have hsrc : sourceInfo meanings source
      = ∫ p, (klDiv (meanings p.1) (meanings ∘ₘ source)).toReal ∂(source ⊗ₘ encoder) := by
    rw [sourceInfo, measureMutualInfo_compProd, integral_compProd]
    refine sum_congr rfl fun m _ => ?_
    dsimp only
    rw [← sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]
  rw [eq_sub_iff_add_eq, distortion, hsrc, accuracy, measureMutualInfo_compProd, decoder_comp,
    integral_compProd_eq_sum_posterior, integral_compProd_eq_sum_posterior, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  dsimp only
  obtain hw | hw := eq_or_ne ((encoder ∘ₘ source) {w}) 0
  · simp [measureReal_def, hw]
  rw [← mul_add, sum_posterior_toReal_klDiv meanings source encoder w (meanings ∘ₘ source)
    fun m hm => meanings.absolutelyContinuous_comp source fun h => hm ?_]
  rw [posterior_apply_singleton encoder source hw, h, zero_mul, ENNReal.zero_div]

/-- The Bayesian listener of eq. 1 is optimal: no decoder whose interpretations allow every
state that a meaning allows has lower expected distortion. -/
theorem distortion_le (d : Kernel W U) [IsMarkovKernel d] (hd : ∀ m w, meanings m ≪ d w) :
    distortion meanings source encoder
      ≤ ∫ p, (klDiv (meanings p.1) (d p.2)).toReal ∂(source ⊗ₘ encoder) := by
  rw [distortion, integral_compProd_eq_sum_posterior, integral_compProd_eq_sum_posterior]
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  dsimp only
  rw [sum_posterior_toReal_klDiv meanings source encoder w (d w) fun m _ => hd m w]
  exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-! ### The information plane -/

theorem accuracy_le_sourceInfo : accuracy meanings source encoder ≤ sourceInfo meanings source := by
  have : 0 ≤ distortion meanings source encoder := integral_nonneg fun _ => ENNReal.toReal_nonneg
  linarith [distortion_eq meanings source encoder]

theorem accuracy_le_complexity : accuracy meanings source encoder ≤ complexity source encoder := by
  rw [accuracy, complexity, decoder, ← Measure.parallelComp_comp_compProd,
    ← measureMutualInfo_map_swap (source ⊗ₘ encoder), ← compProd_posterior_eq_map_swap]
  exact measureMutualInfo_parallelComp_id_comp_le _ meanings

/-! ### The Information Bottleneck objective -/

/-- The Information Bottleneck objective (eq. 6), `F_β = I_q(M;W) − β I_q(W;U)`. -/
noncomputable def objective (β : ℝ) : ℝ :=
  complexity source encoder - β * accuracy meanings source encoder

/-- The complexity–distortion cost pair of the lexicon. -/
noncomputable def costPair : ℝ × ℝ :=
  (complexity source encoder, distortion meanings source encoder)

theorem objective_eq_complexity_add_mul_distortion (β : ℝ) :
    objective meanings source encoder β = complexity source encoder
      + β * distortion meanings source encoder - β * sourceInfo meanings source := by
  rw [objective, distortion_eq]
  ring

/-- A minimizer of the objective at `β > 0` lies on the IB curve: no lexicon is both simpler and
less distorting. -/
theorem not_costPair_lt {β : ℝ} (hβ : 0 < β)
    (hmin : ∀ (q : Kernel M W) [IsMarkovKernel q],
      objective meanings source encoder β ≤ objective meanings source q β)
    (q : Kernel M W) [IsMarkovKernel q] :
    ¬ costPair meanings source q < costPair meanings source encoder := fun h ↦ by
  have := hmin q
  rw [objective_eq_complexity_add_mul_distortion, objective_eq_complexity_add_mul_distortion,
    sub_le_sub_iff_right] at this
  exact (strictMono_fst_add_mul_snd hβ h).not_ge this

/-- For `β ≤ 1` a lexicon ignoring the meaning minimizes the objective, so IB optima are informative
only above `β = 1` (eq. 6). -/
theorem objective_const_le (ν : Measure W) [IsProbabilityMeasure ν] {β : ℝ} (hβ : β ≤ 1) :
    objective meanings source (Kernel.const M ν) β ≤ objective meanings source encoder β := by
  have h0 : accuracy meanings source (Kernel.const M ν) = 0 :=
    le_antisymm ((accuracy_le_complexity ..).trans (complexity_const source ν).le)
      (measureMutualInfo_nonneg _)
  have h1 := accuracy_le_complexity meanings source encoder
  have h2 : 0 ≤ accuracy meanings source encoder := measureMutualInfo_nonneg _
  rw [objective, objective, complexity_const, h0]
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h2]

omit [IsMarkovKernel meanings] [Fintype W] [MeasurableSingletonClass W] [Fintype U] in
private theorem absolutelyContinuous_decoder (hmeanings : ∀ m u, meanings m {u} ≠ 0) (m : M)
    (w : W) : meanings m ≪ decoder meanings source encoder w := by
  obtain ⟨m', hm'⟩ : ∃ m', (encoder†source) w {m'} ≠ 0 := by
    by_contra! h
    have := measure_univ (μ := (encoder†source) w)
    rw [← coe_univ, ← sum_measure_singleton, sum_eq_zero fun m' _ ↦ h m'] at this
    exact zero_ne_one this
  refine (le_top.trans_eq (ae_eq_top.2 fun u ↦ ?_).symm).absolutelyContinuous_of_ae
  rw [show decoder meanings source encoder w {u} = _ from
    Kernel.comp_apply_singleton meanings (encoder†source) w u]
  exact fun h ↦ mul_ne_zero hm' (hmeanings m' u) (sum_eq_zero_iff.1 h m' (mem_univ m'))

/-- The right side of eq. 7: the encoder whose row at a meaning weighs each word by its marginal
probability times `exp (−β D[m ‖ m̂_w])`, so that at `β > 0` a word whose interpretation rules
out part of the meaning gets weight zero. -/
noncomputable def ibUpdate (β : ℝ) : Kernel M W :=
  Kernel.gibbs (encoder ∘ₘ source) fun m w ↦
    -(β * (klDiv (meanings m) (decoder meanings source encoder w) : EReal))

-- for meanings of full support every divergence is finite and the update is a tilt
theorem ibUpdate_apply_eq_tilted (hmeanings : ∀ m u, meanings m {u} ≠ 0) (β : ℝ) (m : M) :
    ibUpdate meanings source encoder β m = (encoder ∘ₘ source).tilted
      fun w => -β * (klDiv (meanings m) (decoder meanings source encoder w)).toReal :=
  Kernel.ofWeights_apply_eq_tilted (encoder ∘ₘ source) fun w ↦ by
    beta_reduce
    rw [← EReal.coe_ennreal_toReal (klDiv_ne_top
        (absolutelyContinuous_decoder meanings source encoder hmeanings m w) .of_finite),
      ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe, neg_mul]

theorem isMarkovKernel_ibUpdate (hmeanings : ∀ m u, meanings m {u} ≠ 0) (β : ℝ) :
    IsMarkovKernel (ibUpdate meanings source encoder β) :=
  ⟨fun m => by
    rw [ibUpdate_apply_eq_tilted meanings source encoder hmeanings]
    exact isProbabilityMeasure_tilted .of_finite⟩

/-- The self-consistent form of the Information Bottleneck optima (eq. 7): the encoder is its
own update. -/
def IsIBOptimum (β : ℝ) : Prop := encoder = ibUpdate meanings source encoder β

theorem ibUpdate_real_singleton (hmeanings : ∀ m u, meanings m {u} ≠ 0) (β : ℝ) (m : M)
    (w : W) :
    (ibUpdate meanings source encoder β m).real {w} =
      (encoder ∘ₘ source).real {w}
          * exp (-β * (klDiv (meanings m) (decoder meanings source encoder w)).toReal)
        / ∑ w', (encoder ∘ₘ source).real {w'}
          * exp (-β * (klDiv (meanings m) (decoder meanings source encoder w')).toReal) := by
  rw [ibUpdate_apply_eq_tilted meanings source encoder hmeanings]
  exact tilted_real_singleton _ _ w

/-- For meanings of full support the optimal categories are soft: every meaning gives every word
in use positive probability. -/
theorem IsIBOptimum.real_pos {β : ℝ} (hmeanings : ∀ m u, meanings m {u} ≠ 0)
    (h : IsIBOptimum meanings source encoder β) {w : W} (hw : (encoder ∘ₘ source) {w} ≠ 0)
    (m : M) : 0 < (encoder m).real {w} := by
  rw [DFunLike.congr_fun h m, ibUpdate_apply_eq_tilted meanings source encoder hmeanings]
  exact ENNReal.toReal_pos (fun h0 => hw (absolutelyContinuous_tilted .of_finite h0))
    (measure_ne_top _ _)

omit [Nonempty M] [IsMarkovKernel meanings] [Fintype U] [MeasurableSingletonClass U] in
private theorem neg_sum_integral_sub_toReal_klDiv (q : Kernel M W) [IsMarkovKernel q]
    (ρ : Measure W) (d : Kernel W U) (β : ℝ) :
    -∑ m, source.real {m}
        * (∫ w, -β * (klDiv (meanings m) (d w)).toReal ∂(q m) - (klDiv (q m) ρ).toReal)
      = ∑ m, source.real {m} * (klDiv (q m) ρ).toReal
        + β * ∫ p, (klDiv (meanings p.1) (d p.2)).toReal ∂(source ⊗ₘ q) := by
  rw [integral_compProd, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp only [integral_fintype .of_finite, smul_eq_mul, mul_sum]
  rw [mul_sub, mul_sum, neg_sub, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun w _ => by ring

private theorem objective_add_eq (β : ℝ) :
    objective meanings source encoder β + β * sourceInfo meanings source
      = -∑ m, source.real {m} *
          (∫ w, -β * (klDiv (meanings m) (decoder meanings source encoder w)).toReal ∂(encoder m)
            - (klDiv (encoder m) (encoder ∘ₘ source)).toReal) := by
  rw [neg_sum_integral_sub_toReal_klDiv, ← complexity_eq, ← distortion, distortion_eq, objective]
  ring

private theorem objective_add_le (q : Kernel M W) [IsMarkovKernel q] (ρ : Measure W)
    [IsProbabilityMeasure ρ] (hq : ∀ m, q m ≪ ρ) (d : Kernel W U) [IsMarkovKernel d]
    (hd : ∀ m w, meanings m ≪ d w) {β : ℝ} (hβ : 0 ≤ β) :
    objective meanings source q β + β * sourceInfo meanings source
      ≤ -∑ m, source.real {m}
          * (∫ w, -β * (klDiv (meanings m) (d w)).toReal ∂(q m) - (klDiv (q m) ρ).toReal) := by
  rw [neg_sum_integral_sub_toReal_klDiv, sum_mul_toReal_klDiv q source ρ fun m _ => hq m, objective,
    complexity]
  have h := mul_le_mul_of_nonneg_left (distortion_le meanings source q d hd) hβ
  rw [distortion_eq] at h
  have : 0 ≤ (klDiv (q ∘ₘ source) ρ).toReal := ENNReal.toReal_nonneg
  linarith

/-- Eq. 7: for a source and meanings of full support, every minimizer of the objective at
`β ≥ 0` has the self-consistent Boltzmann form. -/
theorem isIBOptimum_of_forall_objective_le {β : ℝ} (hβ : 0 ≤ β)
    (hsource : ∀ m, source {m} ≠ 0) (hmeanings : ∀ m u, meanings m {u} ≠ 0)
    (hmin : ∀ (q : Kernel M W) [IsMarkovKernel q],
      objective meanings source encoder β ≤ objective meanings source q β) :
    IsIBOptimum meanings source encoder β := by
  have hq (m : M) : encoder m ≪ encoder ∘ₘ source :=
    encoder.absolutelyContinuous_comp source (hsource m)
  -- each row's free energy is at most the log partition function, attained at the Boltzmann row
  have hle (m : M) := integral_sub_toReal_klDiv_le_log_integral_exp (μ := encoder ∘ₘ source)
    (f := fun w => -β * (klDiv (meanings m) (decoder meanings source encoder w)).toReal)
    (hq m) .of_finite .of_finite .of_finite
  have hg (m : M) := toReal_klDiv_tilted_left_self (μ := encoder ∘ₘ source)
    (f := fun w => -β * (klDiv (meanings m) (decoder meanings source encoder w)).toReal)
    .of_finite .of_finite
  -- minimality forces the average to be attained too
  have hsum : ∑ m, source.real {m} * (log (∫ w, exp (-β * (klDiv (meanings m)
        (decoder meanings source encoder w)).toReal) ∂(encoder ∘ₘ source))
      - (∫ w, -β * (klDiv (meanings m) (decoder meanings source encoder w)).toReal ∂(encoder m)
        - (klDiv (encoder m) (encoder ∘ₘ source)).toReal)) ≤ 0 := by
    have := isMarkovKernel_ibUpdate meanings source encoder hmeanings β
    have := objective_add_le meanings source (ibUpdate meanings source encoder β)
      (encoder ∘ₘ source) (fun m => by
        rw [ibUpdate_apply_eq_tilted meanings source encoder hmeanings]
        exact tilted_absolutelyContinuous _ _)
      (decoder meanings source encoder) (absolutelyContinuous_decoder meanings source encoder
        hmeanings) hβ
    simp only [ibUpdate_apply_eq_tilted meanings source encoder hmeanings, hg,
      sub_sub_cancel] at this
    have he := objective_add_eq meanings source encoder β
    simp only [mul_sub, sum_sub_distrib] at he ⊢
    linarith [hmin (ibUpdate meanings source encoder β)]
  refine Kernel.ext fun m => ?_
  rw [ibUpdate_apply_eq_tilted meanings source encoder hmeanings]
  refine (integral_sub_toReal_klDiv_eq_log_integral_exp_iff (hq m) .of_finite .of_finite
    .of_finite).1
    (le_antisymm (hle m) ?_)
  have := (sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg measureReal_nonneg
    (sub_nonneg.2 (hle m))).1 (hsum.antisymm (sum_nonneg fun m _ => mul_nonneg
      measureReal_nonneg (sub_nonneg.2 (hle m)))) m (mem_univ m)
  rw [mul_eq_zero, sub_eq_zero] at this
  exact (this.resolve_left (mt (measureReal_eq_zero_iff (measure_ne_top _ _)).1
    (hsource m))).le

section Hard

variable {α : Type*} [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [Nonempty α]
  (ρ : Measure α) [IsProbabilityMeasure ρ]

/-- Without meanings of full support the Boltzmann form has hard solutions. When each meaning is
a point mass, the encoder naming each meaning by a word of its own is a fixed point of eq. 7 at
every positive `β`, though each meaning gives every other word probability zero. -/
theorem isIBOptimum_id (hρ : ∀ a, ρ {a} ≠ 0) {β : ℝ} (hβ : 0 < β) :
    IsIBOptimum (Kernel.id : Kernel α α) ρ Kernel.id β := by
  classical
  have hpost (w : α) : (Kernel.id†ρ) w = Measure.dirac w := by
    refine Measure.ext_iff_singleton.2 fun c => ?_
    rw [posterior_apply_singleton _ _ (by rw [Measure.id_comp]; exact hρ w),
      Measure.id_comp, Kernel.id_apply]
    by_cases hcw : c = w
    · subst hcw
      rw [Measure.dirac_apply_of_mem (Set.mem_singleton c), mul_one,
        ENNReal.div_self (hρ c) (measure_ne_top _ _)]
    · simp [hcw, Ne.symm hcw]
  have hdec (w : α) : decoder Kernel.id ρ Kernel.id w = Measure.dirac w := by
    rw [decoder, Kernel.id_comp, hpost]
  refine Kernel.ext fun m => ?_
  rw [Kernel.id_apply]
  unfold ibUpdate Kernel.gibbs
  refine (Kernel.ofWeights_apply_eq_dirac (b₀ := m) ?_ ?_ fun w hwm => ?_).symm <;>
    beta_reduce <;> rw [Measure.id_comp, hdec, Kernel.id_apply]
  · simpa using hρ m
  · simp
  · have hac : ¬ Measure.dirac m ≪ Measure.dirac w := fun h => one_ne_zero <|
      (Measure.dirac_apply_of_mem (Set.mem_singleton m)).symm.trans <| h <| by
        rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hwm)]
    simp [klDiv_of_not_ac hac, EReal.coe_mul_top_of_pos hβ]

end Hard

end InformationBottleneck
