module

public import Linglib.Core.InformationTheory.Entropy.CompProd
public import Linglib.Core.Probability.Kernel.Posterior
public import Linglib.Core.Probability.Kernel.Softmax
import Linglib.Core.InformationTheory.RateDistortion
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# The Information Bottleneck for a lexicon

A speaker has a meaning in mind, a distribution over the states of the environment, and names it
with a word. The listener hears the word and forms a meaning by Bayes' rule. A *lexicon* is an
*encoder*, a Markov kernel from meanings to words.

The *complexity* of a lexicon is the information its words carry about the meanings, and its
*accuracy* the information they carry about the environment. A colour lexicon with two words is
simple and inaccurate, and one with a word for each shade is accurate and complex. The *Information
Bottleneck* objective is complexity minus `β` times accuracy, and its minimizers trade the two off
optimally at the rate `β`.

## Main definitions

* `InformationBottleneck.decoder`: the Bayesian listener.
* `InformationBottleneck.complexity`, `InformationBottleneck.accuracy`,
  `InformationBottleneck.distortion`: the three quantities of a lexicon.
* `InformationBottleneck.objective`: complexity minus `β` times accuracy.
* `InformationBottleneck.ibUpdate`, `InformationBottleneck.IsIBOptimum`: the Boltzmann encoder built
  from a lexicon, and the lexicons that are their own Boltzmann encoder.

## Main results

* `InformationBottleneck.distortion_eq`: distortion is the information of the meanings about the
  environment less the accuracy.
* `InformationBottleneck.distortion_le`: no decoder has lower expected distortion than the Bayesian
  one.
* `InformationBottleneck.accuracy_le_complexity`, `InformationBottleneck.accuracy_le_sourceInfo`:
  accuracy is bounded by complexity and by the information of the meanings.
* `InformationBottleneck.complexity_comap`, `InformationBottleneck.accuracy_comap`: complexity and
  accuracy are invariant under relabelling the meanings.
* `InformationBottleneck.not_costPair_lt`: a minimizer of the objective at positive `β` is not
  beaten in both complexity and distortion.
* `InformationBottleneck.objective_const_le`: for `β ≤ 1` a lexicon that ignores the meaning
  minimizes the objective.
* `InformationBottleneck.objective_ibUpdate_le`: for a source of full support, the Boltzmann encoder
  built from a lexicon has at most its objective.
* `InformationBottleneck.isIBOptimum_of_forall_objective_le`: for a source of full support, every
  minimizer of the objective is its own Boltzmann encoder.
* `InformationBottleneck.isIBOptimum_id`: for point-mass meanings, naming each meaning by a word of
  its own is its own Boltzmann encoder at every positive `β`.

## Implementation notes

* The information quantities are the mutual informations `Im[·]` of `InformationTheory`, and the
  distortion the divergences `klDiv` of mathlib. On finite alphabets no positivity assumption is
  needed: a meaning and a word that co-occur make the meaning absolutely continuous with respect to
  the word's interpretation.
* The Boltzmann encoder weighs each word by its marginal probability times `exp (−β D[m ‖ m̂_w])` in
  `ℝ≥0∞`, through `EReal.exp`, so that an infinite divergence gives weight zero. For meanings of
  full support every divergence is finite and each row is the word marginal tilted by
  `−β D[m ‖ m̂_w]`. With the decoder held fixed, the objective plus `β` times the information of the
  meanings is the rate–distortion tradeoff for the score `−β D[m ‖ m̂_w]`, and the Boltzmann encoder
  is its Gibbs kernel over the word marginal.
* Equation numbers in the docstrings are those of [zaslavsky-kemp-regier-tishby-2018].

## References

* [N. Zaslavsky, C. Kemp, T. Regier and N. Tishby, *Efficient compression in color naming and its
  evolution* (2018)][zaslavsky-kemp-regier-tishby-2018]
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

/-- The joint law of a word and a state of the listener's interpretation of it is that of the word
and the state drawn separately from the speaker's meaning. -/
theorem compProd_decoder :
    (encoder ∘ₘ source) ⊗ₘ decoder meanings source encoder = (encoder ×ₖ meanings) ∘ₘ source := by
  rw [decoder, ← Measure.parallelComp_comp_compProd, compProd_posterior_eq_map_swap,
    Measure.compProd_eq_comp_prod, ← Measure.swap_comp, Measure.comp_assoc, Measure.comp_assoc,
    Kernel.comp_assoc, Kernel.swap_prod, Kernel.parallelComp_comp_prod, Kernel.id_comp,
    Kernel.comp_id]

/-! ### Complexity, accuracy, and distortion -/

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
/-- Complexity as a relative entropy (eq. 2): the source average of the divergence of each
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

/-- The Bayesian listener of eq. 1 is optimal: no decoder whose interpretation of a word allows
every state that the meanings it names allow has lower expected distortion. -/
theorem distortion_le (d : Kernel W U) [IsMarkovKernel d]
    (hd : ∀ m w, source {m} ≠ 0 → encoder m {w} ≠ 0 → meanings m ≪ d w) :
    distortion meanings source encoder
      ≤ ∫ p, (klDiv (meanings p.1) (d p.2)).toReal ∂(source ⊗ₘ encoder) := by
  rw [distortion, integral_compProd_eq_sum_posterior, integral_compProd_eq_sum_posterior]
  refine sum_le_sum fun w _ => ?_
  obtain hw | hw := eq_or_ne ((encoder ∘ₘ source) {w}) 0
  · simp [measureReal_def, hw]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  dsimp only
  rw [sum_posterior_toReal_klDiv meanings source encoder w (d w) fun m hm =>
    let ⟨h₁, h₂⟩ := (posterior_apply_singleton_ne_zero_iff encoder source hw m).1 hm
    hd m w h₁ h₂]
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

section Relabelling

/-! ### Relabelling

Complexity and accuracy depend on the joint laws of meanings, words, and states, and not on how
the three are labelled. -/

variable {M' W' U' : Type*} [MeasurableSpace M'] [MeasurableSingletonClass M']
  [MeasurableSpace W'] [MeasurableSingletonClass W'] [MeasurableSpace U']

omit [Fintype M] [MeasurableSingletonClass M] [Nonempty M] [Fintype W] in
theorem complexity_comap (encoder : Kernel M' W) [IsMarkovKernel encoder] {e : M → M'}
    (he : Measurable e) (hinj : e.Injective) :
    complexity source (encoder.comap e he) = complexity (source.map e) encoder := by
  rw [complexity, complexity, Measure.map_compProd_comap _ _ he,
    measureMutualInfo_map_prodMap he measurable_id hinj Function.injective_id]

omit [Fintype M] [Nonempty M] [Fintype W] [MeasurableSingletonClass W] in
theorem complexity_map {g : W → W'} (hg : Measurable g) (hinj : g.Injective) :
    complexity source (encoder.map g) = complexity source encoder := by
  rw [complexity, complexity, Measure.compProd_map hg,
    measureMutualInfo_map_prodMap measurable_id hg Function.injective_id hinj]

omit [Fintype U] [Fintype W] [MeasurableSingletonClass U] in
/-- Where a relabelling of the meanings amounts to one of the states, naming a meaning by the
word for its new label is as accurate as naming the new labels. -/
theorem accuracy_comap [Fintype M'] [Nonempty M'] [MeasurableSingletonClass U']
    (meanings' : Kernel M' U') [IsMarkovKernel meanings'] (encoder : Kernel M' W)
    [IsMarkovKernel encoder] {e : M → M'} (he : Measurable e)
    [IsProbabilityMeasure (source.map e)] {f : U → U'} (hf : Measurable f) (hinj : f.Injective)
    (h : meanings'.comap e he = meanings.map f) :
    accuracy meanings source (encoder.comap e he) = accuracy meanings' (source.map e) encoder := by
  rw [accuracy, accuracy, compProd_decoder, compProd_decoder, Measure.comp_map_eq_comap_comp _ _ he,
    Kernel.comap_prod, h, ← measureMutualInfo_map_prodMap measurable_id hf Function.injective_id
      hinj, Measure.map_comp _ _ (measurable_id.prodMap hf),
    ← Kernel.map_prod_map _ _ measurable_id hf, Kernel.map_id]

omit [Fintype U] [Fintype W] [MeasurableSingletonClass W] in
theorem accuracy_map {g : W → W'} (hg : Measurable g) (hinj : g.Injective)
    [IsMarkovKernel (encoder.map g)] :
    accuracy meanings source (encoder.map g) = accuracy meanings source encoder := by
  rw [accuracy, accuracy, compProd_decoder, compProd_decoder, Kernel.map_prod_eq _ _ hg,
    ← Measure.map_comp _ _ (hg.prodMap measurable_id),
    measureMutualInfo_map_prodMap hg measurable_id hinj Function.injective_id]

end Relabelling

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
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := Prod.lt_iff.1 h
  · exact this.not_gt (add_lt_add_of_lt_of_le h₁ (mul_le_mul_of_nonneg_left h₂ hβ.le))
  · exact this.not_gt (add_lt_add_of_le_of_lt h₁ (mul_lt_mul_of_pos_left h₂ hβ))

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

omit [Fintype W] in
-- a word that names a meaning has an interpretation at finite divergence from it
private theorem klDiv_decoder_ne_top {m : M} {w : W} (hm : source {m} ≠ 0)
    (hw : encoder m {w} ≠ 0) :
    klDiv (meanings m) (decoder meanings source encoder w) ≠ ∞ :=
  klDiv_ne_top (meanings.absolutelyContinuous_comp _ <|
    (posterior_apply_singleton_ne_zero_iff encoder source
      (Measure.comp_apply_singleton_ne_zero encoder source hm hw) m).2 ⟨hm, hw⟩) .of_finite

omit [IsMarkovKernel meanings] [Fintype U] [Fintype W] [MeasurableSingletonClass U]
  [MeasurableSingletonClass W] in
private theorem neg_mul_klDiv_ne_top {β : ℝ} (hβ : 0 ≤ β) (m : M) (w : W) :
    -(β * (klDiv (meanings m) (decoder meanings source encoder w) : EReal)) ≠ ⊤ := by
  rw [Ne, EReal.neg_eq_top_iff]
  exact (EReal.bot_lt_zero.trans_le
    (mul_nonneg (EReal.coe_nonneg.2 hβ) (EReal.coe_ennreal_nonneg _))).ne'

private theorem absolutelyContinuous_ibUpdate {β : ℝ} (hβ : 0 ≤ β) (hsource : ∀ m, source {m} ≠ 0)
    (m : M) : encoder m ≪ ibUpdate meanings source encoder β m :=
  Kernel.absolutelyContinuous_gibbs_comp (hsource m)
    (neg_mul_klDiv_ne_top meanings source encoder hβ m) fun w hw ↦ by
      rw [← EReal.coe_ennreal_toReal (klDiv_decoder_ne_top meanings source encoder (hsource m) hw),
        ← EReal.coe_mul, ← EReal.coe_neg]
      exact EReal.coe_ne_bot _

theorem isMarkovKernel_ibUpdate {β : ℝ} (hβ : 0 ≤ β) (hsource : ∀ m, source {m} ≠ 0) :
    IsMarkovKernel (ibUpdate meanings source encoder β) :=
  ⟨fun m ↦ Kernel.isProbabilityMeasure_gibbs_of_absolutelyContinuous
    (neg_mul_klDiv_ne_top meanings source encoder hβ m)
    (absolutelyContinuous_ibUpdate meanings source encoder hβ hsource m)⟩

-- the objective as a rate–distortion tradeoff against the encoder's own decoder
private theorem objective_add_eq (β : ℝ) :
    objective meanings source encoder β + β * sourceInfo meanings source =
      Im[source ⊗ₘ encoder] - ∫ p, (-(β * (klDiv (meanings p.1)
        (decoder meanings source encoder p.2) : EReal))).toReal ∂(source ⊗ₘ encoder) := by
  simp only [← EReal.neg_mul, ← EReal.coe_neg, EReal.toReal_mul, EReal.toReal_coe,
    EReal.toReal_coe_ennreal, integral_const_mul, objective_eq_complexity_add_mul_distortion,
    complexity, distortion]
  ring

private theorem objective_ibUpdate_add_le {β : ℝ} (hβ : 0 ≤ β)
    [IsMarkovKernel (ibUpdate meanings source encoder β)] :
    objective meanings source (ibUpdate meanings source encoder β) β +
        β * sourceInfo meanings source ≤
      Im[source ⊗ₘ ibUpdate meanings source encoder β] - ∫ p, (-(β * (klDiv (meanings p.1)
        (decoder meanings source encoder p.2) : EReal))).toReal
          ∂(source ⊗ₘ ibUpdate meanings source encoder β) := by
  simp only [← EReal.neg_mul, ← EReal.coe_neg, EReal.toReal_mul, EReal.toReal_coe,
    EReal.toReal_coe_ennreal, integral_const_mul, objective_eq_complexity_add_mul_distortion,
    complexity]
  obtain rfl | hβ' := hβ.eq_or_lt
  · simp
  have := mul_le_mul_of_nonneg_left (distortion_le meanings source
    (ibUpdate meanings source encoder β) (decoder meanings source encoder) fun m w _ hw ↦ by
      by_contra hac
      exact hw (Kernel.gibbs_apply_singleton_eq_zero (.inr (by
        simp [klDiv_of_not_ac hac, EReal.coe_mul_top_of_pos hβ'])))) hβ
  linarith

/-- For a source of full support, replacing a lexicon by its Boltzmann encoder does not raise the
objective at `β ≥ 0`. -/
theorem objective_ibUpdate_le {β : ℝ} (hβ : 0 ≤ β) (hsource : ∀ m, source {m} ≠ 0)
    [IsMarkovKernel (ibUpdate meanings source encoder β)] :
    objective meanings source (ibUpdate meanings source encoder β) β ≤
      objective meanings source encoder β := by
  have h := measureMutualInfo_sub_integral_gibbs_add_le (ν := source)
    (neg_mul_klDiv_ne_top meanings source encoder hβ)
    (absolutelyContinuous_ibUpdate meanings source encoder hβ hsource)
  have h0 := sum_nonneg fun m (_ : m ∈ univ) ↦ mul_nonneg (measureReal_nonneg (μ := source)
    (s := {m})) (klDiv (encoder m) (ibUpdate meanings source encoder β m)).toReal_nonneg
  have h1 := objective_ibUpdate_add_le meanings source encoder hβ
  rw [← objective_add_eq] at h
  unfold ibUpdate at h0 h1 ⊢
  linarith

/-- Eq. 7: for a source of full support, every minimizer of the objective at `β ≥ 0` has the
self-consistent Boltzmann form. -/
theorem isIBOptimum_of_forall_objective_le {β : ℝ} (hβ : 0 ≤ β) (hsource : ∀ m, source {m} ≠ 0)
    (hmin : ∀ (q : Kernel M W) [IsMarkovKernel q],
      objective meanings source encoder β ≤ objective meanings source q β) :
    IsIBOptimum meanings source encoder β := by
  have := isMarkovKernel_ibUpdate meanings source encoder hβ hsource
  refine Kernel.ext fun m ↦ eq_gibbs_of_measureMutualInfo_sub_integral_le (ν := source)
    (neg_mul_klDiv_ne_top meanings source encoder hβ)
    (absolutelyContinuous_ibUpdate meanings source encoder hβ hsource) ?_ (hsource m)
  rw [← objective_add_eq]
  exact (add_le_add_left (hmin (ibUpdate meanings source encoder β)) _).trans
    (objective_ibUpdate_add_le meanings source encoder hβ)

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
