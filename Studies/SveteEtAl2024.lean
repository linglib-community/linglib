/-
Copyright (c) 2027 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Processing.LanguageModel.FiniteState
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Svete et al. (2024): Lower Bounds on the Expressivity of Recurrent Neural Language Models

An Elman recurrent neural network reads a string one symbol at a time, updating a vector of reals,
and becomes a language model when an output function and a projection onto the probability simplex
turn the vector after a prefix into the law of the next symbol. Every probabilistic finite-state
automaton is matched by such a network with the ReLU activation. The coordinates of its hidden state
are pairs of a state and a symbol, and after a prefix the coordinates of the last symbol hold the
joint probabilities of the prefix and each state. Normalizing them gives the law of the next symbol,
which sparsemax leaves unchanged, so that the network and the automaton generate every string with
the same probability.

The automaton may be nondeterministic. One of the paper's two examples generates `abⁿ` from two
states that repeat `b` with different probabilities, and no deterministic automaton generates its
strings with its probabilities. A network that reaches finitely many hidden states is such a
deterministic automaton and cannot match it either. The matching network reaches infinitely many
hidden states, and for rational weights their precision grows linearly with the length of the
prefix.

## Implementation notes

* An automaton is a `StochasticFiniteStateSequenceModel`, and a language model is identified with
  its measure on strings.
* The hidden state after a prefix holds the joint probabilities of the whole prefix read so far.
* The network starts with the initial law at the coordinates of an arbitrary symbol `a₀`. An entry
  of the recurrence matrix is the weight of the transition labeled with the symbol of its row.
* Linearly bounded precision is stated as a common denominator `N ^ (n + 1)` for the hidden states
  after `n` symbols, whose numerators are at most the denominator.
* The paper assumes for the corollary that the automaton has no useless states and that its strings
  are finite with probability one. Neither assumption is needed for the equality of the two measures
  on strings.
* The automata of Figure 2 are one family in the probabilities of the two loops, and the contrast
  between them is that the loops agree in the first and differ in the second.

## TODO

* The softmax projection onto the simplex, which needs output values in the extended reals.
* The approximation of a regular language model in total variation by networks with real weights.

## References

* [svete-etal-2024]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Convexity
open scoped ENNReal

namespace SveteEtAl2024

/-! ### Recurrent neural language models -/

/-- Definition 2.4: an Elman recurrent neural network with hidden states in `D → ℝ` and symbol
representations in `R → ℝ`. -/
structure ElmanRNN (α D R : Type*) where
  /-- The initial hidden state. -/
  init : D → ℝ
  /-- The recurrence matrix. -/
  recurrence : Matrix D D ℝ
  /-- The input matrix. -/
  input : Matrix D R ℝ
  /-- The bias vector. -/
  bias : D → ℝ
  /-- The symbol representation function. -/
  repr : α → R → ℝ
  /-- The activation function, applied to each coordinate. -/
  activation : ℝ → ℝ

namespace ElmanRNN

variable {α D R : Type*} [Fintype D] [Fintype R] (N : ElmanRNN α D R)

/-- The hidden state after reading a symbol. -/
def step (h : D → ℝ) (a : α) : D → ℝ :=
  N.activation ∘ (N.recurrence *ᵥ h + N.input *ᵥ N.repr a + N.bias)

/-- The hidden state after reading a prefix. -/
def hidden (x : List α) : D → ℝ := x.foldl N.step N.init

theorem hidden_concat (x : List α) (a : α) : N.hidden (x ++ [a]) = N.step (N.hidden x) a := by
  simp [hidden]

theorem hidden_append (x y : List α) : N.hidden (x ++ y) = y.foldl N.step (N.hidden x) := by
  simp [hidden]

variable [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]

/-- Definition 2.5: the language model of a network, an output function `F`, and a projection `π`
onto the probability simplex. The next symbol after a prefix has the law `π (F h)`, where `h` is the
hidden state after the prefix. -/
noncomputable def languageModel (F : (D → ℝ) → Option α → ℝ)
    (π : (Option α → ℝ) → StdSimplex ℝ (Option α)) : AutoregressiveSequenceModel α where
  next := .ofFunOfCountable fun x ↦
    ∑ o, ENNReal.ofReal ((π (F (N.hidden x))).weights o) • Measure.dirac o
  isMarkovKernel_next := ⟨fun x ↦ by
    rw [Kernel.ofFunOfCountable_apply]
    exact Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac (π _).weights_nonneg
      (π _).total_of_fintype⟩

theorem next_languageModel (F : (D → ℝ) → Option α → ℝ)
    (π : (Option α → ℝ) → StdSimplex ℝ (Option α)) (x : List α) :
    (N.languageModel F π).next x =
      ∑ o, ENNReal.ofReal ((π (F (N.hidden x))).weights o) • Measure.dirac o := rfl

theorem finite_range_after_languageModel (h : (Set.range N.hidden).Finite)
    (F : (D → ℝ) → Option α → ℝ) (π : (Option α → ℝ) → StdSimplex ℝ (Option α)) :
    (Set.range (N.languageModel F π).after).Finite := by
  have hN : (N.languageModel F π).after.FactorsThrough N.hidden := fun x y hxy ↦
    AutoregressiveSequenceModel.ext <| Kernel.ext fun u ↦ by
      simp only [AutoregressiveSequenceModel.next_after, next_languageModel, hidden_append, hxy]
  rw [← hN.extend_comp fun _ ↦ N.languageModel F π, Set.range_comp]
  exact h.image _

end ElmanRNN

/-! ### Sparsemax -/

section Sparsemax

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem exists_forall_sum_sq_le (v : ι → ℝ) : ∃ p : StdSimplex ℝ ι, ∀ q : StdSimplex ℝ ι,
    ∑ i, (p.weights i - v i) ^ 2 ≤ ∑ i, (q.weights i - v i) ^ 2 := by
  have : Nonempty (StdSimplex ℝ ι) := ⟨.single (Classical.arbitrary ι)⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (f := fun p : StdSimplex ℝ ι ↦ ∑ i, (p.weights i - v i) ^ 2)
    (continuous_finsetSum _ fun i _ ↦
      ((StdSimplex.continuous_weights_apply ℝ i).sub continuous_const).pow 2).continuousOn
  exact ⟨p, fun q ↦ hp (Set.mem_univ q)⟩

/-- The sparsemax of a vector: the point of the probability simplex nearest to it. -/
noncomputable def sparsemax (v : ι → ℝ) : StdSimplex ℝ ι := (exists_forall_sum_sq_le v).choose

theorem sparsemax_weights (p : StdSimplex ℝ ι) : sparsemax p.weights = p := by
  have h : ∑ i, ((sparsemax p.weights).weights i - p.weights i) ^ 2 ≤ 0 := by
    refine ((exists_forall_sum_sq_le p.weights).choose_spec p).trans_eq ?_
    simp
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1
    (h.antisymm (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  exact StdSimplex.ext (Finsupp.ext fun i ↦
    sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h1 i (Finset.mem_univ i))))

end Sparsemax

/-! ### Simulating a probabilistic finite-state automaton -/

section Simulation

variable {α S : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  (M : StochasticFiniteStateSequenceModel α S) (a₀ : α)

/-- The network of the proof of Theorem 3.1. A coordinate of the hidden state is a state of the
automaton paired with a symbol; `a₀` is the symbol of the nonzero coordinates at the start. -/
noncomputable def simulator : ElmanRNN α (S × α) α where
  init d := if d.2 = a₀ then M.start.real {d.1} else 0
  recurrence := .of fun d d' ↦ (M.next d'.1).real {some (d.2, d.1)}
  input := .of fun d a ↦ if d.2 = a then 1 else 0
  bias _ := -1
  repr a := Pi.single a 1
  activation r := max 0 r

/-- Theorem 3.1: after a prefix, the coordinate of a state and the last symbol is the joint
probability of the prefix and the state, and every other coordinate is zero. -/
theorem hidden_simulator (x : List α) (d : S × α) : (simulator M a₀).hidden x d =
    if d.2 = x.getLastD a₀ then (M.forward x).real {d.1} else 0 := by
  induction x using List.reverseRecOn generalizing d with
  | nil => simp [ElmanRNN.hidden, simulator]
  | append_singleton x a ih =>
    have hU : ((simulator M a₀).recurrence *ᵥ (simulator M a₀).hidden x) d =
        (M.forward (x ++ [d.2])).real {d.1} := by
      simp only [mulVec, dotProduct, ih, Fintype.sum_prod_type, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [M.forward_concat_real_singleton]
      simp [simulator, mul_comm]
    have hV : ((simulator M a₀).input *ᵥ (simulator M a₀).repr a) d =
        if d.2 = a then 1 else 0 := by
      simp [simulator]
    have h1 := M.forward_real_le_one (x ++ [d.2]) {d.1}
    rw [ElmanRNN.hidden_concat, ElmanRNN.step, Function.comp_apply, Pi.add_apply, Pi.add_apply,
      hU, hV]
    rcases eq_or_ne d.2 a with h | h
    · simp [simulator, h]
    · simpa [simulator, h] using h1

private theorem exists_eq_natCast_div {ι : Type*} [Finite ι] (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ i, ∃ q : ℚ, f i = q) : ∃ n : ℕ, 0 < n ∧ ∀ i, ∃ k : ℕ, f i = k / n := by
  have := Fintype.ofFinite ι
  choose q hq using h
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ ↦ (q i).den_pos, fun i ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun i ↦ (q i).den) (Finset.mem_univ i)
  have hq0 : 0 ≤ q i := by exact_mod_cast (hq i) ▸ h0 i
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (Finset.prod_pos fun i _ ↦ (q i).den_pos : 0 < ∏ i, (q i).den).ne' (by simpa using hm)
  refine ⟨(q i).num.toNat * m, ?_⟩
  have hn : (((q i).num.toNat : ℕ) : ℝ) = ((q i).num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  rw [hm, hq i, Rat.cast_def, Nat.cast_mul, Nat.cast_mul, hn, mul_div_mul_right _ _ hm']

/-- With rational weights linearly bounded precision suffices: after `n` symbols every coordinate
of the hidden state is a fraction with denominator `N ^ (n + 1)`, for a constant `N`. -/
theorem exists_hidden_simulator_eq_div (hstart : ∀ s, ∃ q : ℚ, M.start.real {s} = q)
    (hnext : ∀ s a t, ∃ q : ℚ, (M.next s).real {some (a, t)} = q) :
    ∃ N : ℕ, 0 < N ∧ ∀ x d, ∃ k ≤ N ^ (x.length + 1),
      (simulator M a₀).hidden x d = k / (N : ℝ) ^ (x.length + 1) := by
  obtain ⟨N, hN, h⟩ := exists_eq_natCast_div
    (Sum.elim (fun s ↦ M.start.real {s}) fun p : S × α × S ↦ (M.next p.1).real {some p.2})
    (by rintro (s | p) <;> exact measureReal_nonneg)
    (by rintro (s | ⟨s, a, t⟩); exacts [hstart s, hnext s a t])
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have key (x : List α) (s : S) :
      ∃ k : ℕ, (M.forward x).real {s} = k / (N : ℝ) ^ (x.length + 1) := by
    induction x using List.reverseRecOn generalizing s with
    | nil => simpa using h (.inl s)
    | append_singleton x a ih =>
      choose k hk using ih
      choose l hl using fun t ↦ h (.inr (t, a, s))
      refine ⟨∑ t, k t * l t, ?_⟩
      rw [M.forward_concat_real_singleton, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hk, show (M.next t).real {some (a, s)} = l t / N from hl t, div_mul_div_comm,
        List.length_append, List.length_singleton, pow_succ _ (x.length + 1), Nat.cast_mul]
  refine ⟨N, hN, fun x d ↦ ?_⟩
  rw [hidden_simulator]
  split_ifs with hd
  · obtain ⟨k, hk⟩ := key x d.1
    refine ⟨k, ?_, hk⟩
    have := hk ▸ M.forward_real_le_one x {d.1}
    rw [div_le_one (by positivity)] at this
    exact_mod_cast this
  · exact ⟨0, Nat.zero_le _, by simp⟩

/-- The output matrix of Corollary 3.1, whose column at a state is the law of the next symbol. -/
noncomputable def output (h : S × α → ℝ) : Option α → ℝ :=
  (.of fun o d ↦ (M.next d.1).real (Option.map Prod.fst ⁻¹' {o}) : Matrix (Option α) (S × α) ℝ) *ᵥ
    (∑ d, |h d|)⁻¹ • h

/-- Corollary 3.1: with sparsemax, the network and the automaton generate every string with the same
probability. -/
theorem stringMeasure_simulator :
    ((simulator M a₀).languageModel (output M) sparsemax).stringMeasure = M.stringMeasure := by
  rw [← M.stringMeasure_autoregressive]
  refine AutoregressiveSequenceModel.stringMeasure_congr fun x hx ↦ ?_
  rw [M.prefixProb_autoregressive] at hx
  have h1 : ∑ d, |(simulator M a₀).hidden x d| = (M.forward x).real Set.univ := by
    simp [hidden_simulator, Fintype.sum_prod_type, apply_ite abs, abs_of_nonneg measureReal_nonneg]
  have h2 : output M ((simulator M a₀).hidden x) =
      fun o ↦ (M.autoregressive.next x).real {o} := by
    ext o
    have h := congr(ENNReal.toReal $(M.forward_univ_mul_next_autoregressive x o))
    rw [ENNReal.toReal_mul, lintegral_fintype, ENNReal.toReal_sum fun s _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)] at h
    have h0 : (M.forward x).real Set.univ ≠ 0 :=
      ENNReal.toReal_ne_zero.2 ⟨hx, measure_ne_top _ _⟩
    rw [output, h1, mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ h0]
    simp [mulVec, dotProduct, hidden_simulator, Fintype.sum_prod_type]
    simpa [measureReal_def] using h.symm
  let p : StdSimplex ℝ (Option α) :=
    { weights := Finsupp.equivFunOnFinite.symm fun o ↦ (M.autoregressive.next x).real {o}
      nonneg := fun _ ↦ measureReal_nonneg
      total := by simp [Finsupp.sum_fintype] }
  have h3 : sparsemax (output M ((simulator M a₀).hidden x)) = p := h2 ▸ sparsemax_weights p
  refine Measure.ext_of_singleton fun o ↦ ?_
  rw [ElmanRNN.next_languageModel, Measure.finsetSum_smul_dirac_singleton, h3]
  simp [p]

end Simulation

/-! ### Determinization -/

/-- The symbols of the automata in Figure 2. -/
inductive Symbol
  | a
  | b
  deriving DecidableEq, Fintype

/-- The states of the automata in Figure 2. -/
inductive State
  | q₀
  | q₁
  | q₂
  deriving DecidableEq, Fintype

instance : MeasurableSpace Symbol := ⊤
instance : DiscreteMeasurableSpace Symbol := ⟨fun _ ↦ trivial⟩
instance : MeasurableSpace State := ⊤
instance : DiscreteMeasurableSpace State := ⟨fun _ ↦ trivial⟩

open Symbol State

/-- The transition weights of Figure 2, where `b` has probability `r` at `q₁` and `s` at `q₂`. -/
noncomputable def weight (r s : ℝ) : State → Option (Symbol × State) → ℝ
  | q₀, some (a, q₁) => 2 / 5
  | q₀, some (a, q₂) => 3 / 5
  | q₁, some (b, q₁) => r
  | q₁, none => 1 - r
  | q₂, some (b, q₂) => s
  | q₂, none => 1 - s
  | _, _ => 0

theorem weight_nonneg (r s : unitInterval) (q : State) (o : Option (Symbol × State)) :
    0 ≤ weight r s q o := by
  have := r.2.1; have := r.2.2; have := s.2.1; have := s.2.2
  unfold weight
  split <;> linarith

/-- Figure 2: `q₀` generates `a` and leads to `q₁` or `q₂`, each of which generates `b`s and
ends. -/
noncomputable def figure2 (r s : unitInterval) :
    StochasticFiniteStateSequenceModel Symbol State where
  start := .dirac q₀
  next := .ofFunOfCountable fun q ↦ ∑ o, ENNReal.ofReal (weight r s q o) • Measure.dirac o
  isMarkovKernel_next := ⟨fun q ↦ by
    rw [Kernel.ofFunOfCountable_apply]
    refine Measure.isProbabilityMeasure_finsetSum_ofReal_smul_dirac (weight_nonneg r s q) ?_
    have h1 : (Finset.univ : Finset Symbol) = {a, b} := rfl
    have h2 : (Finset.univ : Finset State) = {q₀, q₁, q₂} := rfl
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    cases q <;> simp [h1, h2, weight]
    norm_num⟩

theorem next_figure2 (r s : unitInterval) (q : State) (o : Option (Symbol × State)) :
    (figure2 r s).next q {o} = ENNReal.ofReal (weight r s q o) := by
  rw [figure2, Kernel.ofFunOfCountable_apply, Measure.finsetSum_smul_dirac_singleton]

theorem next_figure2_real (r s : unitInterval) (q : State) (o : Option (Symbol × State)) :
    ((figure2 r s).next q).real {o} = weight r s q o := by
  rw [measureReal_def, next_figure2, ENNReal.toReal_ofReal (weight_nonneg r s q o)]

theorem sum_state {β : Type*} [AddCommMonoid β] (f : State → β) :
    ∑ q, f q = f q₀ + f q₁ + f q₂ := by
  have h : (Finset.univ : Finset State) = {q₀, q₁, q₂} := rfl
  simp [h, add_assoc]

theorem forward_figure2 (r s : unitInterval) (n : ℕ) (q : State) :
    ((figure2 r s).forward (a :: List.replicate n b)).real {q} =
      match q with
      | q₀ => 0
      | q₁ => 2 / 5 * (r : ℝ) ^ n
      | q₂ => 3 / 5 * (s : ℝ) ^ n := by
  induction n generalizing q with
  | zero =>
    rw [List.replicate_zero, ← List.nil_append [a],
      StochasticFiniteStateSequenceModel.forward_concat_real_singleton, sum_state]
    simp only [next_figure2_real, StochasticFiniteStateSequenceModel.forward_nil]
    cases q <;> simp [figure2, weight, measureReal_def]
  | succ n ih =>
    rw [List.replicate_succ', ← List.cons_append,
      StochasticFiniteStateSequenceModel.forward_concat_real_singleton, sum_state]
    simp only [next_figure2_real, ih]
    cases q <;> simp [weight, pow_succ, mul_assoc]

theorem stringMeasure_figure2 (r s : unitInterval) (n : ℕ) :
    (figure2 r s).stringMeasure.real {a :: List.replicate n b} =
      2 / 5 * (r : ℝ) ^ n * (1 - r) + 3 / 5 * (s : ℝ) ^ n * (1 - s) := by
  rw [measureReal_def, StochasticFiniteStateSequenceModel.stringMeasure_singleton,
    lintegral_fintype, ENNReal.toReal_sum fun _ _ ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul, ← measureReal_def, next_figure2_real, forward_figure2, sum_state]
  simp [weight]
  ring

/-- Figure 2(b): the two states generate `b` with different probabilities. -/
noncomputable def figure2b : StochasticFiniteStateSequenceModel Symbol State :=
  figure2 ⟨9 / 10, by norm_num, by norm_num⟩ ⟨1 / 10, by norm_num, by norm_num⟩

theorem isProbabilityMeasure_stringMeasure_figure2 {r s : unitInterval} (hr : r < 1) (hs : s < 1) :
    IsProbabilityMeasure (figure2 r s).stringMeasure := by
  rw [StochasticFiniteStateSequenceModel.isProbabilityMeasure_stringMeasure_iff]
  have h1 : (figure2 r s).next q₁ {none} ≠ 0 := by simpa [next_figure2, weight] using hr
  have h2 : (figure2 r s).next q₂ {none} ≠ 0 := by simpa [next_figure2, weight] using hs
  rintro - - (_ | _ | _) -
  · refine ⟨q₁, .single ?_, h1⟩
    rw [StochasticFiniteStateSequenceModel.transition_singleton_ne_zero_iff]
    exact ⟨a, by simp [next_figure2, weight]⟩
  · exact ⟨q₁, .refl, h1⟩
  · exact ⟨q₂, .refl, h2⟩

theorem residual_figure2 {r s : unitInterval} (hr : r < 1) (hs : s < 1) (n : ℕ) :
    ((figure2 r s).stringMeasure.residual (a :: List.replicate n b)).real {[]} =
      (2 / 5 * (r : ℝ) ^ n * (1 - r) + 3 / 5 * (s : ℝ) ^ n * (1 - s)) /
        (2 / 5 * (r : ℝ) ^ n + 3 / 5 * (s : ℝ) ^ n) := by
  have := isProbabilityMeasure_stringMeasure_figure2 hr hs
  have ht : (figure2 r s).autoregressive.IsTight :=
    (figure2 r s).autoregressive.isTight_iff_isProbabilityMeasure.2 <| by
      rwa [StochasticFiniteStateSequenceModel.stringMeasure_autoregressive]
  have hc := ht.stringMeasure_cylinder (a :: List.replicate n b)
  rw [StochasticFiniteStateSequenceModel.stringMeasure_autoregressive,
    StochasticFiniteStateSequenceModel.prefixProb_autoregressive] at hc
  rw [Measure.residual_eq_smul, measureReal_ennreal_smul_apply, hc, ENNReal.toReal_inv,
    measureReal_def, (List.measurableEmbedding_append_left _).comap_apply, Set.image_singleton,
    List.append_nil, ← measureReal_def, ← measureReal_def, stringMeasure_figure2,
    ← Finset.coe_univ, ← sum_measureReal_singleton, sum_state]
  simp [forward_figure2, div_eq_inv_mul]

/-- The automaton of Figure 2(b) has no deterministic equivalent: no autoregressive model with
finitely many states generates its strings with its probabilities. -/
theorem not_exists_finite_range_after_figure2b :
    ¬ ∃ M : AutoregressiveSequenceModel Symbol,
      M.stringMeasure = figure2b.stringMeasure ∧ (Set.range M.after).Finite := by
  have hr : (⟨9 / 10, by norm_num, by norm_num⟩ : unitInterval) < 1 := by
    rw [← Subtype.coe_lt_coe]; norm_num
  have hs : (⟨1 / 10, by norm_num, by norm_num⟩ : unitInterval) < 1 := by
    rw [← Subtype.coe_lt_coe]; norm_num
  have := isProbabilityMeasure_stringMeasure_figure2 hr hs
  rw [figure2b, ← AutoregressiveSequenceModel.finite_range_residual_iff]
  refine fun h ↦ Set.infinite_range_of_injective (fun n m hnm ↦ ?_)
    (h.subset (Set.range_comp_subset_range (fun n ↦ a :: List.replicate n b) _))
  have h := congr(Measure.real $hnm {[]})
  simp only [Function.comp_apply, residual_figure2 hr hs] at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  simp only [div_pow, one_pow] at h
  field_simp at h
  have h9 : (9 : ℝ) ^ n = 9 ^ m := by linarith
  exact pow_right_injective₀ (by norm_num) (by norm_num) h9

theorem stringLaw_figure2_eq (r : unitInterval) :
    (figure2 r r).stringLaw q₂ = (figure2 r r).stringLaw q₁ := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  induction x with
  | nil => simp [StochasticFiniteStateSequenceModel.stringLaw_nil, next_figure2, weight]
  | cons c x ih =>
    rw [StochasticFiniteStateSequenceModel.stringLaw_cons,
      StochasticFiniteStateSequenceModel.stringLaw_cons, tsum_fintype, tsum_fintype, sum_state,
      sum_state]
    cases c <;> simp [next_figure2, weight, ih]

-- Figure 2(a): the two loops have the same probability
theorem exists_finite_range_after_figure2 {r : unitInterval} (hr : r < 1) :
    ∃ M : AutoregressiveSequenceModel Symbol,
      M.stringMeasure = (figure2 r r).stringMeasure ∧ (Set.range M.after).Finite := by
  have := isProbabilityMeasure_stringMeasure_figure2 hr hr
  rw [← AutoregressiveSequenceModel.finite_range_residual_iff]
  refine (Set.toFinite {(figure2 r r).stringMeasure.residual [],
    ((figure2 r r).stringLaw q₁)[|Set.univ], 0}).subset ?_
  rintro _ ⟨x, rfl⟩
  rcases List.eq_nil_or_concat' x with rfl | ⟨x, c, rfl⟩
  · simp
  have h0 : (figure2 r r).forward (x ++ [c]) {q₀} = 0 := by
    rw [StochasticFiniteStateSequenceModel.forward_concat_singleton, sum_state]
    cases c <;> simp [next_figure2, weight]
  have h : (figure2 r r).stringLaw ∘ₘ (figure2 r r).forward (x ++ [c]) =
      (figure2 r r).forward (x ++ [c]) Set.univ • (figure2 r r).stringLaw q₁ := by
    refine Measure.ext_of_singleton fun y ↦ ?_
    rw [Measure.comp_apply_singleton, smul_apply, smul_eq_mul, ← Finset.coe_univ,
      ← sum_measure_singleton, sum_state, sum_state, h0, stringLaw_figure2_eq]
    ring
  have h' : (figure2 r r).stringMeasure.residual (x ++ [c]) =
      ((figure2 r r).forward (x ++ [c]) Set.univ • (figure2 r r).stringLaw q₁)[|Set.univ] := by
    rw [Measure.residual, StochasticFiniteStateSequenceModel.comap_append_left_stringMeasure, h]
  rcases eq_or_ne ((figure2 r r).forward (x ++ [c]) Set.univ) 0 with h1 | h1
  · exact .inr (.inr (by rw [h', h1, zero_smul]; simp))
  · exact .inr (.inl (by rw [h', cond_smul h1 (measure_ne_top _ _)]))

theorem exists_hidden_simulator_figure2b_eq_div (c : Symbol) :
    ∃ N : ℕ, 0 < N ∧ ∀ x d, ∃ k ≤ N ^ (x.length + 1),
      (simulator figure2b c).hidden x d = k / (N : ℝ) ^ (x.length + 1) := by
  refine exists_hidden_simulator_eq_div _ _ (fun q ↦ ?_) fun q c t ↦ ?_
  · refine ⟨if q = q₀ then 1 else 0, ?_⟩
    cases q <;> simp [figure2b, figure2, measureReal_def]
  · rw [figure2b, next_figure2_real]
    unfold weight
    split
    exacts [⟨2 / 5, by norm_num⟩, ⟨3 / 5, by norm_num⟩, ⟨9 / 10, by norm_num⟩,
      ⟨1 - 9 / 10, by norm_num⟩, ⟨1 / 10, by norm_num⟩, ⟨1 - 1 / 10, by norm_num⟩,
      ⟨0, by norm_num⟩]

/-- A network that reaches finitely many hidden states does not generate the strings of
Figure 2(b) with their probabilities, whatever its output function and projection. -/
theorem stringMeasure_languageModel_ne_figure2b {D R : Type*} [Fintype D] [Fintype R]
    (N : ElmanRNN Symbol D R) (h : (Set.range N.hidden).Finite)
    (F : (D → ℝ) → Option Symbol → ℝ) (π : (Option Symbol → ℝ) → StdSimplex ℝ (Option Symbol)) :
    (N.languageModel F π).stringMeasure ≠ figure2b.stringMeasure :=
  fun hN ↦ not_exists_finite_range_after_figure2b
    ⟨_, hN, N.finite_range_after_languageModel h F π⟩

end SveteEtAl2024
