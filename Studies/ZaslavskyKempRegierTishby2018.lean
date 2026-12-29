module

public import Linglib.Pragmatics.InformationBottleneck.Basic
public import Linglib.Core.InformationTheory.ChannelCapacity

/-!
# Zaslavsky, Kemp, Regier, and Tishby (2018): Efficient Compression in Color Naming

Zaslavsky and colleagues hypothesize that color naming systems trade off the complexity of the
lexicon against the accuracy of communication as the Information Bottleneck principle prescribes. A
language is scored by its *efficiency loss*, the deviation of its objective from the optimum at the
fitted trade-off, divided by that trade-off.

The cognitive source is the least informative source (SI §2). A *least informative prior* of a
naming distribution maximizes the entropy of the meaning less its conditional entropy given the word
(S10). That objective is the complexity of the lexicon (S11), so the least informative priors are
the capacity-achieving priors and, with positive mass everywhere, the fixed points of the
Blahut–Arimoto update. The complexity is also the word average of the divergence of the posterior
from the prior (S12). The universal source averages the least informative priors of the languages
(S13).

## Main results

* `ZaslavskyKempRegierTishby2018.measureEntropy_sub_condEntropy`: the objective is the complexity of
  the lexicon.
* `ZaslavskyKempRegierTishby2018.isLeastInformative_iff`: the least informative priors are the
  capacity-achieving ones.
* `ZaslavskyKempRegierTishby2018.IsLeastInformative.eq_blahutArimoto`: they are fixed points of the
  Blahut–Arimoto update.
* `ZaslavskyKempRegierTishby2018.complexity_eq_sum_klDiv_posterior`: complexity as an average
  divergence of posterior from prior.

## Implementation notes

* The efficiency loss `ε_l` divides the minimal deviation by the fitted `β_l`; the fit itself is a
  numerical optimization outside the formalization. The empirical encoders of the World Color Survey
  are not in the library.

## References

* [N. Zaslavsky, C. Kemp, T. Regier and N. Tishby, *Efficient compression in color naming and its
  evolution* (2018)][zaslavsky-kemp-regier-tishby-2018]
* [R. E. Blahut, *Computation of channel capacity and rate-distortion functions*
  (1972)][blahut-1972]
* [S. Arimoto, *An algorithm for computing the capacity of arbitrary discrete memoryless channels*
  (1972)][arimoto-1972]
-/

@[expose] public section

namespace ZaslavskyKempRegierTishby2018

open MeasureTheory ProbabilityTheory InformationTheory InformationBottleneck Finset Real
open scoped ENNReal

variable {U M W : Type*} [MeasurableSpace U] [MeasurableSpace M] [MeasurableSpace W]
  [Fintype M] [MeasurableSingletonClass M] [Nonempty M]
  (meanings : Kernel M U) [IsMarkovKernel meanings] (source : Measure M)
  [IsProbabilityMeasure source] (encoder : Kernel M W) [IsMarkovKernel encoder]
  [Fintype U] [Fintype W] [MeasurableSingletonClass U] [MeasurableSingletonClass W]

/-! ### The efficiency loss -/

variable (encoder' : Kernel M W) [IsMarkovKernel encoder']

/-- The deviation `ΔF_β` of the lexicon from a reference encoder at `β`. -/
noncomputable def deviation (β : ℝ) : ℝ :=
  objective meanings source encoder β - objective meanings source encoder' β

/-- The efficiency loss `ε_l = ΔF_{β_l} / β_l` at the fitted trade-off. -/
noncomputable def efficiencyLoss (β : ℝ) : ℝ :=
  deviation meanings source encoder encoder' β / β

omit [IsMarkovKernel meanings] [Fintype U] [Fintype W] [MeasurableSingletonClass U]
  [MeasurableSingletonClass W] in
theorem efficiencyLoss_nonneg {β : ℝ} (hβ : 0 < β)
    (hmin : ∀ (q : Kernel M W) [IsMarkovKernel q],
      objective meanings source encoder' β ≤ objective meanings source q β) :
    0 ≤ efficiencyLoss meanings source encoder encoder' β :=
  div_nonneg (sub_nonneg.2 (hmin encoder)) hβ.le

/-! ### The least informative source -/

section LeastInformative

omit [Nonempty M] [IsProbabilityMeasure source] [IsMarkovKernel encoder] [Fintype W] [Fintype M]
  [MeasurableSingletonClass M] [MeasurableSingletonClass W] in
/-- A least informative prior for a naming distribution (SI eq. S10): a prior over the meanings
maximizing the entropy of the meaning less its conditional entropy given the word. -/
def IsLeastInformative : Prop :=
  ∀ p : ProbabilityMeasure M,
    Hm[(p : Measure M)] - H[Prod.fst | Prod.snd ; (p : Measure M) ⊗ₘ encoder]
      ≤ Hm[source] - H[Prod.fst | Prod.snd ; source ⊗ₘ encoder]

omit [Nonempty M] in
theorem measureEntropy_sub_condEntropy :
    Hm[source] - H[Prod.fst | Prod.snd ; source ⊗ₘ encoder] = complexity source encoder := by
  rw [condEntropy_fst_snd, Measure.fst_compProd, complexity]
  ring

omit [Nonempty M] in
theorem isLeastInformative_iff :
    IsLeastInformative source encoder ↔ complexity source encoder = channelCapacity encoder := by
  rw [IsLeastInformative, measureEntropy_sub_condEntropy]
  simp only [measureEntropy_sub_condEntropy]
  refine ⟨fun h => le_antisymm (measureMutualInfo_compProd_le_channelCapacity encoder source)
    (Real.iSup_le h (measureMutualInfo_nonneg _)), fun h p => ?_⟩
  rw [h]
  exact measureMutualInfo_compProd_le_channelCapacity encoder p

theorem complexity_eq_sum_klDiv_posterior :
    complexity source encoder
      = ∑ w, (encoder ∘ₘ source).real {w} * (klDiv ((encoder†source) w) source).toReal := by
  rw [complexity, ← measureMutualInfo_map_swap, ← compProd_posterior_eq_map_swap,
    measureMutualInfo_compProd, posterior_comp_self]

/-- A least informative prior of positive mass everywhere is a fixed point of the Blahut–Arimoto
update (SI §2.1). -/
theorem IsLeastInformative.eq_blahutArimoto (h : IsLeastInformative source encoder)
    (hsource : ∀ m, source {m} ≠ 0) : source = blahutArimoto encoder source :=
  (eq_blahutArimoto_iff encoder source hsource).1 ((isLeastInformative_iff source encoder).1 h)

end LeastInformative

omit [Fintype M] [MeasurableSingletonClass M] [Nonempty M] in
/-- SI eq. S13: the universal least informative source averages the least informative priors of
`L` languages. -/
noncomputable def averagePrior {L : ℕ} (priors : Fin L → Measure M) : Measure M :=
  (L : ℝ≥0∞)⁻¹ • ∑ l, priors l

omit [Fintype M] [MeasurableSingletonClass M] [Nonempty M] in
instance {L : ℕ} [NeZero L] (priors : Fin L → Measure M)
    [∀ l, IsProbabilityMeasure (priors l)] : IsProbabilityMeasure (averagePrior priors) := by
  constructor
  rw [averagePrior, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [measure_univ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne L) (ENNReal.natCast_ne_top L)

end ZaslavskyKempRegierTishby2018
