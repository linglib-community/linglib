module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.ConditionalProbability
public import Linglib.Semantics.Causation.CausalModel.Observation

/-!
# Measurability of the solution of a causal model

With a probability measure on the contexts of a causal model, the solution is a random world, and
the solution of a submodel is a counterfactual one. Their laws are the pushforwards of the measure,
which requires the solutions to be measurable. Conditioning the measure on an observation requires
the contexts of the observation to be a measurable set, and once a fact has been observed, holding
it leaves the law of the solution as it was.

## Main results

* `CausalModel.measurable_solve`: an acyclic model whose equations are measurable has a measurable
  solution.
* `CausalModel.measurable_solve_intervene`: so does each of its submodels.
* `CausalModel.measurableSet_contexts`: the contexts of an observation are a measurable set.
* `CausalModel.map_solve_intervene_cond`: given an observation, holding part of it does not change
  the law of the solution.

## References

* [pearl-2000]
* [bongers-forre-peters-mooij-2021]
-/

public section

open Function MeasureTheory ProbabilityTheory

namespace CausalModel

variable {U V : Type*} {α : V → Type*} [MeasurableSpace U] [∀ v, MeasurableSpace (α v)]
  {M : CausalModel U V α}

theorem measurable_eqn_intervene (h : ∀ v, Measurable (uncurry (M.eqn v)))
    (s : ∀ v, Part (α v)) [∀ v, Decidable (s v).Dom] (v : V) :
    Measurable (uncurry ((M.intervene s).eqn v)) := by
  by_cases hv : (s v).Dom
  · simp [uncurry_def, intervene, hv]
  · simpa [uncurry_def, intervene, hv] using h v

variable [hM : M.IsAcyclic] [∀ v, Nonempty (α v)]

/-- An acyclic model whose equations are measurable has a measurable solution. -/
theorem measurable_solve (h : ∀ v, Measurable (uncurry (M.eqn v))) : Measurable M.solve := by
  classical
  refine .of_eval fun v ↦ ?_
  induction v using hM.induction with
  | _ v ih =>
    -- the solution at the parents of `v`, filled in by constants elsewhere
    let y (u : U) (w : V) : α w := if M.graph.Adj w v then M.solve u w else Classical.arbitrary _
    have hy : Measurable y := .of_eval fun w ↦ by
      by_cases hw : M.graph.Adj w v
      · simpa [y, hw] using ih w hw
      · simp [y, hw]
    convert (h v).comp (measurable_id.prodMk hy) using 1
    funext u
    rw [solve_apply]
    exact M.dependsOn_eqn v u fun w (hw : M.graph.Adj w v) ↦ by simp [y, hw]

theorem measurable_solve_intervene (h : ∀ v, Measurable (uncurry (M.eqn v)))
    (s : ∀ v, Part (α v)) [∀ v, Decidable (s v).Dom] : Measurable (M.intervene s).solve :=
  measurable_solve (measurable_eqn_intervene h s)

variable [Countable V] [∀ v, MeasurableSingletonClass (α v)]

theorem measurableSet_contexts (h : ∀ v, Measurable (uncurry (M.eqn v)))
    (s : ∀ v, Part (α v)) : MeasurableSet (M.contexts s) := by
  have hs : M.contexts s = ⋂ v, {u | ∀ x, s v = Part.some x → M.solve u v = x} := by
    ext u
    simp [mem_contexts_iff]
  rw [hs]
  refine .iInter fun v ↦ ?_
  rcases Part.eq_none_or_eq_some (s v) with hv | ⟨x, hx⟩
  · simp [hv, eq_comm]
  · convert ((measurable_pi_apply v).comp (measurable_solve h)) (measurableSet_singleton x) using 1
    ext u
    simp [hx, Part.some_inj]

/-- Given an observation, holding part of it does not change the law of the solution. -/
theorem map_solve_intervene_cond (h : ∀ v, Measurable (uncurry (M.eqn v))) (μ : Measure U)
    {s t : ∀ v, Part (α v)} [∀ v, Decidable (s v).Dom] (hst : s ≤ t) :
    (μ[|M.contexts t]).map (M.intervene s).solve = (μ[|M.contexts t]).map M.solve :=
  Measure.map_congr <| (ae_cond_mem (measurableSet_contexts h t)).mono fun _ hu ↦
    mem_contexts_iff_solve_intervene.1 (contexts_anti hst hu)

end CausalModel
