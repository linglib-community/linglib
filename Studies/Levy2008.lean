/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.InformationTheory.KullbackLeibler.ConditionalProbability
public import Linglib.Core.InformationTheory.Surprisal
public import Linglib.Processing.Surprisal.PrefixProbability

/-!
# Levy (2008): Expectation-Based Syntactic Comprehension

On Levy's *resource-allocation theory* of processing difficulty, a comprehender maintains a
probability distribution over the complete structures consistent with the input so far, the prior
conditioned on consistency with the prefix, and the difficulty of a word is the relative entropy of
the updated distribution with respect to the old one. Incremental update equals direct conditioning.
The difficulty so defined is exactly the word's *surprisal*, Hale's measure, for any generative
process over structures. This is the surprisal of the word under the next-word law of the process's
language model. Surprisal is therefore a *causal bottleneck*, since processes agreeing on
conditional word probabilities incur identical difficulty whatever their structures.

## Main results

* `Levy2008.posterior_incremental`: incremental update equals direct conditioning.
* `Levy2008.klDiv_posterior_eq_surprisal`: the difficulty of a word is its surprisal.
* `Levy2008.bottleneck`: processes agreeing on conditional word probabilities incur identical
  difficulty.

## Implementation notes

Structures live in an arbitrary discrete measurable space, covering the paper's normally infinite
structure set; the generative process is a probability measure over them, its language model is the
pushforward along the yield, and the next-word law is that of the autoregressive model of the
language model, `(ofMeasure (P.map str)).next`. The prior is fixed throughout, matching the paper's
caveat that the equivalence holds only when extra-sentential context does not change while the word
is processed.

## References

* [levy-2008]
* [hale-2001]
-/

@[expose] public section

namespace Levy2008

open InformationTheory MeasureTheory ProbabilityTheory AutoregressiveSequenceModel
open scoped ENNReal ProbabilityTheory

variable {T W : Type*} [MeasurableSpace T]

/-- `Pᵢ` (eq. (3)) is the comprehender's distribution over complete structures given the prefix,
that is, the prior conditioned on consistency. -/
noncomputable def posterior (P : Measure T) (str : T → List W) (ws : List W) : Measure T :=
  P[|consistent str ws]

variable (P : Measure T) (str : T → List W) (ws : List W) (w : W) [DiscreteMeasurableSpace T]

/-- Conditioning the posterior on the extended prefix equals conditioning the prior on it directly
(eqs. (5)–(8)). -/
theorem posterior_incremental [IsFiniteMeasure P] :
    (posterior P str ws)[|consistent str (ws ++ [w])] = posterior P str (ws ++ [w]) := by
  rw [posterior, posterior, cond_cond_eq_cond_inter .of_discrete .of_discrete,
    Set.inter_eq_right.mpr (consistent_anti str (List.prefix_append ws [w]))]

variable [MeasurableSpace W] [MeasurableSingletonClass W] [Countable W]

theorem posterior_consistent_append :
    posterior P str ws (consistent str (ws ++ [w])) = (ofMeasure (P.map str)).next ws {some w} :=
  (next_ofMeasure_map_apply_some str P ws w).symm

variable [IsProbabilityMeasure P]

/-- The relative entropy of the updated distribution over structures relative to the previous one is
the surprisal of a word of positive probability (eq. (4)). -/
theorem klDiv_posterior_eq_surprisal (h : P (consistent str (ws ++ [w])) ≠ 0) :
    klDiv (posterior P str (ws ++ [w])) (posterior P str ws)
      = surprisal ((ofMeasure (P.map str)).next ws) (some w) := by
  have hsub := consistent_anti str (List.prefix_append ws [w])
  have hws : P (consistent str ws) ≠ 0 := fun h0 ↦ h (measure_mono_null hsub h0)
  have : IsProbabilityMeasure (posterior P str ws) := cond_isProbabilityMeasure hws
  have hne : posterior P str ws (consistent str (ws ++ [w])) ≠ 0 := by
    rw [posterior, cond_apply_of_subset .of_discrete hsub]
    exact ENNReal.div_ne_zero.mpr ⟨h, measure_ne_top _ _⟩
  rw [← posterior_incremental, klDiv_cond_self hne, measureReal_def,
    posterior_consistent_append, surprisal_of_ne_zero (by rwa [← posterior_consistent_append])
      (measure_ne_top _ _), measureReal_def]

/-- The causal bottleneck (§2.3, Fig. 1b): two generative processes assigning
    the same conditional word probability incur the same update difficulty,
    regardless of their structural representations. -/
theorem bottleneck {T' : Type*} [MeasurableSpace T'] [DiscreteMeasurableSpace T']
    (P' : Measure T') [IsProbabilityMeasure P'] (str' : T' → List W)
    (hagree : (ofMeasure (P.map str)).next ws {some w} = (ofMeasure (P'.map str')).next ws {some w})
    (h : P (consistent str (ws ++ [w])) ≠ 0) (h' : P' (consistent str' (ws ++ [w])) ≠ 0) :
    klDiv (posterior P str (ws ++ [w])) (posterior P str ws)
      = klDiv (posterior P' str' (ws ++ [w])) (posterior P' str' ws) := by
  rw [klDiv_posterior_eq_surprisal P str ws w h, klDiv_posterior_eq_surprisal P' str' ws w h',
    surprisal, surprisal, hagree]

end Levy2008
