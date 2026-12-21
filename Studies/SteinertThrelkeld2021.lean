/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Semantics.Quantifier.DegreeOfMonotonicity

/-!
# Steinert-Threlkeld (2021): Quantifiers in Natural Language

[steinert-threlkeld-2021] grades two universals of determiner meanings over models, the pairs of
a restrictor and a scope. A submodel has the same restrictor and a smaller scope, and the upward
and downward degrees of monotonicity are those of [carcassi-steinert-threlkeld-szymanik-2021] for
that order. The degree of right conservativity is the uncertainty coefficient ([theil-1970]) of
the truth value given the truth value at the scope cut down to the restrictor. The left degrees
exchange the two arguments: they are the right degrees of the converse determiner under the
probability carried along the exchange of restrictor and scope. The degree of monotonicity of a
determiner is the average of its left and right degrees, each the larger of the upward and the
downward degree, and its degree of conservativity is the larger of the left and the right degree.

A determiner that is true at some model and false at another has upward degree `1` exactly when it
is scope monotone, and upward degree `0` exactly when it holds of every restrictor with the empty
scope. It has degree of right conservativity `1` exactly when it is conservative,
`d A B ↔ d A (A ∩ B)`. Its degree of monotonicity is `1` exactly when it is monotone or antitone
in each argument, and its degree of conservativity is `1` exactly when it is conservative or left
conservative, `d A B ↔ d (A ∩ B) B`. The relation of *only* is left conservative and not
conservative, so it falls short of right degree `1` and has degree of conservativity `1`.

## Implementation notes

* The universe is fixed. A submodel and a restriction share their universe with the model, so the
  conditions on the conditional entropies hold universe by universe; the paper's complexity
  measure ranges over models up to a fixed size.
* The paper obtains the left degrees by exchanging the roles of the restrictor and the scope in
  the submodel order and in the restriction. Here that exchange is applied to the determiner and
  to the probability, so that one order on models serves both arguments.
* The characterizations assume that the determiner is true at some model and false at another.
  For a determiner that is constant the entropy of the truth value is `0` and every degree is
  `0 / 0 = 0`.
* The paper's two experiments are not formalized. In the second it finds only very weak
  correlations between either degree and closeness to the estimated Pareto frontier of complexity
  and communicative cost in a random sample of languages, few of which come near the frontier.

## References

* [steinert-threlkeld-2021]
* [carcassi-steinert-threlkeld-szymanik-2021]
* [theil-1970]
-/

@[expose] public section

namespace SteinertThrelkeld2021

open MeasureTheory InformationTheory Quantifier Function

variable {α : Type*}

/-- A model is a restrictor with a scope. -/
structure Model (α : Type*) where
  /-- The restrictor of the model. -/
  restrictor : Set α
  /-- The scope of the model. -/
  scope : Set α

namespace Model

instance : MeasurableSpace (Model α) := ⊤

instance : DiscreteMeasurableSpace (Model α) := ⟨fun _ ↦ trivial⟩

/-- A submodel has the same restrictor and a smaller scope. -/
instance : Preorder (Model α) where
  le M N := M.restrictor = N.restrictor ∧ M.scope ⊆ N.scope
  le_refl _ := ⟨rfl, subset_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The restriction of a model cuts its scope down to its restrictor. -/
def restrict (M : Model α) : Model α := ⟨M.restrictor, M.restrictor ∩ M.scope⟩

@[simp] theorem restrict_restrict (M : Model α) : M.restrict.restrict = M.restrict := by
  simp [restrict]

/-- The exchange of the restrictor and the scope of a model. -/
@[simps] def swap : Model α ≃ Model α where
  toFun M := ⟨M.scope, M.restrictor⟩
  invFun M := ⟨M.scope, M.restrictor⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Model

/-- A model verifies a determiner when the determiner holds of its restrictor and scope. -/
abbrev verifies (d : Det α) (M : Model α) : Prop := d M.restrictor M.scope

variable {d : Det α}

theorem monotone_verifies_iff : Monotone (verifies d) ↔ d.ScopeMonotone :=
  ⟨fun h A B B' hB ↦ h (a := ⟨A, B⟩) (b := ⟨A, B'⟩) ⟨rfl, hB⟩,
    fun h M N hMN ↦ show d M.restrictor M.scope → d N.restrictor N.scope from
      hMN.1 ▸ h M.restrictor hMN.2⟩

theorem antitone_verifies_iff : Antitone (verifies d) ↔ d.ScopeAntitone :=
  ⟨fun h A B B' hB ↦ h (a := ⟨A, B⟩) (b := ⟨A, B'⟩) ⟨rfl, hB⟩,
    fun h M N hMN ↦ show d N.restrictor N.scope → d M.restrictor M.scope from
      hMN.1 ▸ h M.restrictor hMN.2⟩

variable {μ : Measure (Model α)} [IsProbabilityMeasure μ]

/-- The degree of right conservativity of a determiner: the share of the uncertainty about its
truth value at a model that is removed by knowing its truth value at the restriction of the
model. -/
noncomputable def cons (d : Det α) (μ : Measure (Model α)) : ℝ :=
  uncertaintyCoeff (verifies d) (verifies d ∘ Model.restrict) μ

theorem condEntropy_restrict_eq_zero_iff (hμ : ∀ M, μ {M} ≠ 0) :
    H[verifies d | verifies d ∘ Model.restrict ; μ] = 0 ↔ d.Conservative := by
  refine (condEntropy_self_comp_eq_zero_iff hμ .of_discrete .of_discrete
    Model.restrict_restrict).trans ⟨fun h A B ↦ ?_, fun h ↦ ?_⟩
  · exact (congrFun h ⟨A, B⟩).symm.to_iff
  · exact funext fun M ↦ propext (h M.restrictor M.scope).symm

private theorem exists_verifies_ne (h₁ : ∃ A B, d A B) (h₀ : ∃ A B, ¬ d A B) :
    ∃ M N, verifies d M ≠ verifies d N :=
  let ⟨A, B, h⟩ := h₁; let ⟨A', B', h'⟩ := h₀; ⟨⟨A, B⟩, ⟨A', B'⟩, fun e ↦ h' (e.mp h)⟩

/-- A determiner true at some model and false at another has upward degree of monotonicity `1`
exactly when it is upward monotone in its scope. -/
theorem mon_eq_one_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B) (h₀ : ∃ A B, ¬ d A B) :
    mon (verifies d) μ = 1 ↔ d.ScopeMonotone :=
  (Quantifier.mon_eq_one_iff hμ (exists_verifies_ne h₁ h₀)).trans monotone_verifies_iff

theorem monDown_eq_one_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B) (h₀ : ∃ A B, ¬ d A B) :
    monDown (verifies d) μ = 1 ↔ d.ScopeAntitone :=
  (Quantifier.monDown_eq_one_iff hμ (exists_verifies_ne h₁ h₀)).trans antitone_verifies_iff

/-- A determiner true at some model and false at another has degree of right conservativity `1`
exactly when it is conservative. -/
theorem cons_eq_one_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B) (h₀ : ∃ A B, ¬ d A B) :
    cons d μ = 1 ↔ d.Conservative := by
  obtain ⟨M, N, hMN⟩ := exists_verifies_ne h₁ h₀
  rw [cons, uncertaintyCoeff_eq_one_iff μ .of_discrete .of_discrete
    (entropy_ne_zero_of_ne hμ .of_discrete hMN), condEntropy_restrict_eq_zero_iff hμ]

private theorem exists_verifies (h₁ : ∃ A B, d A B) : ∃ M, verifies d M :=
  let ⟨A, B, h⟩ := h₁; ⟨⟨A, B⟩, h⟩

private theorem exists_not_verifies (h₀ : ∃ A B, ¬ d A B) : ∃ M, ¬ verifies d M :=
  let ⟨A, B, h⟩ := h₀; ⟨⟨A, B⟩, h⟩

/-- A determiner true at some model and false at another has upward degree of monotonicity `0`
exactly when it holds of every restrictor with the empty scope. -/
theorem mon_eq_zero_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B) (h₀ : ∃ A B, ¬ d A B) :
    mon (verifies d) μ = 0 ↔ ∀ A, d A ∅ := by
  refine (mon_eq_zero_iff_upperClosure hμ (exists_verifies h₁) (exists_not_verifies h₀)).trans
    ⟨fun h A ↦ ?_, fun h ↦ Set.eq_univ_of_forall fun M ↦
      ⟨⟨M.restrictor, ∅⟩, h _, rfl, Set.empty_subset _⟩⟩
  obtain ⟨⟨_, B⟩, hd, rfl, hB⟩ := h.ge (Set.mem_univ (⟨A, ∅⟩ : Model α))
  rwa [show B = ∅ from Set.subset_empty_iff.1 hB] at hd

theorem monDown_eq_zero_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B) (h₀ : ∃ A B, ¬ d A B) :
    monDown (verifies d) μ = 0 ↔ ∀ A, d A Set.univ := by
  refine (monDown_eq_zero_iff_lowerClosure hμ (exists_verifies h₁)
    (exists_not_verifies h₀)).trans
    ⟨fun h A ↦ ?_, fun h ↦ Set.eq_univ_of_forall fun M ↦
      ⟨⟨M.restrictor, Set.univ⟩, h _, rfl, Set.subset_univ _⟩⟩
  obtain ⟨⟨_, B⟩, hd, rfl, hB⟩ := h.ge (Set.mem_univ (⟨A, Set.univ⟩ : Model α))
  rwa [show B = Set.univ from Set.univ_subset_iff.1 hB] at hd

/-! ### The degrees of a determiner -/

omit [IsProbabilityMeasure μ] in
private theorem map_swap_singleton_ne_zero (hμ : ∀ M, μ {M} ≠ 0) (M : Model α) :
    μ.map Model.swap {M} ≠ 0 := by
  rw [Measure.map_apply .of_discrete .of_discrete, ← Equiv.image_symm_eq_preimage,
    Set.image_singleton]
  exact hμ _

/-- The degree of right monotonicity of a determiner: the larger of its upward and downward
degrees in the scope. -/
noncomputable def rightMon (d : Det α) (μ : Measure (Model α)) : ℝ :=
  mon (verifies d) μ ⊔ monDown (verifies d) μ

/-- The degree of left monotonicity of a determiner: the degree of right monotonicity of its
converse, under the probability carried along the exchange of restrictor and scope. -/
noncomputable def leftMon (d : Det α) (μ : Measure (Model α)) : ℝ :=
  rightMon (swap d) (μ.map Model.swap)

/-- The degree of monotonicity of a determiner: the average of its degrees of left and right
monotonicity. -/
noncomputable def monotonicity (d : Det α) (μ : Measure (Model α)) : ℝ :=
  (leftMon d μ + rightMon d μ) / 2

/-- The degree of left conservativity of a determiner: the degree of right conservativity of its
converse, under the probability carried along the exchange of restrictor and scope. -/
noncomputable def leftCons (d : Det α) (μ : Measure (Model α)) : ℝ :=
  cons (swap d) (μ.map Model.swap)

/-- The degree of conservativity of a determiner: the larger of its degrees of left and right
conservativity. -/
noncomputable def conservativity (d : Det α) (μ : Measure (Model α)) : ℝ :=
  leftCons d μ ⊔ cons d μ

theorem leftCons_eq (d : Det α) (μ : Measure (Model α)) :
    leftCons d μ =
      uncertaintyCoeff (verifies d) (fun M ↦ d (M.restrictor ∩ M.scope) M.scope) μ := by
  rw [leftCons, cons, uncertaintyCoeff_map μ .of_discrete .of_discrete .of_discrete]
  congr 1
  funext M
  simp [Model.restrict, Set.inter_comm]

theorem rightMon_le_one (d : Det α) : rightMon d μ ≤ 1 :=
  sup_le (mon_le_one _) (monDown_le_one _)

theorem cons_le_one (d : Det α) : cons d μ ≤ 1 :=
  uncertaintyCoeff_le_one μ .of_discrete .of_discrete

theorem rightMon_eq_one_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B) (h₀ : ∃ A B, ¬ d A B) :
    rightMon d μ = 1 ↔ d.ScopeMonotone ∨ d.ScopeAntitone := by
  rw [rightMon, mon_sup_monDown_eq_one_iff hμ (exists_verifies_ne h₁ h₀), monotone_verifies_iff,
    antitone_verifies_iff]

theorem leftMon_eq_one_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B) (h₀ : ∃ A B, ¬ d A B) :
    leftMon d μ = 1 ↔ d.RestrictorMonotone ∨ d.RestrictorAntitone :=
  rightMon_eq_one_iff (d := swap d) (map_swap_singleton_ne_zero hμ) (exists_comm.1 h₁)
    (exists_comm.1 h₀)

theorem leftCons_eq_one_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B) (h₀ : ∃ A B, ¬ d A B) :
    leftCons d μ = 1 ↔ ∀ A B, d A B ↔ d (A ∩ B) B :=
  (cons_eq_one_iff (d := swap d) (map_swap_singleton_ne_zero hμ) (exists_comm.1 h₁)
    (exists_comm.1 h₀)).trans
    ⟨fun h A B ↦ Set.inter_comm A B ▸ h B A, fun h B A ↦ Set.inter_comm A B ▸ h A B⟩

/-- A determiner true at some model and false at another has degree of monotonicity `1` exactly
when it is monotone or antitone in its restrictor and monotone or antitone in its scope. -/
theorem monotonicity_eq_one_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B)
    (h₀ : ∃ A B, ¬ d A B) :
    monotonicity d μ = 1 ↔ (d.RestrictorMonotone ∨ d.RestrictorAntitone) ∧
      (d.ScopeMonotone ∨ d.ScopeAntitone) := by
  rw [← leftMon_eq_one_iff hμ h₁ h₀, ← rightMon_eq_one_iff hμ h₁ h₀, monotonicity]
  grind [rightMon_le_one d (μ := μ), rightMon_le_one (swap d) (μ := μ.map Model.swap), leftMon]

/-- A determiner true at some model and false at another has degree of conservativity `1` exactly
when it is left conservative, `d A B ↔ d (A ∩ B) B`, or conservative. -/
theorem conservativity_eq_one_iff (hμ : ∀ M, μ {M} ≠ 0) (h₁ : ∃ A B, d A B)
    (h₀ : ∃ A B, ¬ d A B) :
    conservativity d μ = 1 ↔ (∀ A B, d A B ↔ d (A ∩ B) B) ∨ d.Conservative := by
  rw [← leftCons_eq_one_iff hμ h₁ h₀, ← cons_eq_one_iff hμ h₁ h₀, conservativity]
  grind [cons_le_one d (μ := μ), cons_le_one (swap d) (μ := μ.map Model.swap), leftCons]

/-! ### Three determiners -/

section examples

variable [Nonempty α]

private theorem not_univ_subset_empty : ¬ (Set.univ : Set α) ⊆ ∅ := fun h ↦
  h (Set.mem_univ (Classical.arbitrary α))

/-- *Every* has upward degree of monotonicity `1`, downward degree `0` and degree of right
conservativity `1`. -/
example (hμ : ∀ M, μ {M} ≠ 0) :
    mon (verifies (Det.every : Det α)) μ = 1 ∧ monDown (verifies (Det.every : Det α)) μ = 0 ∧
      cons (Det.every : Det α) μ = 1 :=
  have h₁ : ∃ A B : Set α, Det.every A B := ⟨∅, ∅, subset_rfl⟩
  have h₀ : ∃ A B : Set α, ¬ Det.every A B := ⟨Set.univ, ∅, not_univ_subset_empty⟩
  ⟨(mon_eq_one_iff hμ h₁ h₀).2 Det.scopeMonotone_every,
    (monDown_eq_zero_iff hμ h₁ h₀).2 Set.subset_univ,
    (cons_eq_one_iff hμ h₁ h₀).2 Det.conservative_every⟩

/-- The relation of *only*, that the scope lies inside the restrictor, falls short of degree of
right conservativity `1` and has degree of conservativity `1`. -/
example (hμ : ∀ M, μ {M} ≠ 0) :
    cons (fun A B : Set α ↦ B ⊆ A) μ ≠ 1 ∧ conservativity (fun A B : Set α ↦ B ⊆ A) μ = 1 :=
  have h₁ : ∃ A B : Set α, B ⊆ A := ⟨∅, ∅, subset_rfl⟩
  have h₀ : ∃ A B : Set α, ¬ B ⊆ A := ⟨∅, Set.univ, not_univ_subset_empty⟩
  ⟨fun h ↦ not_univ_subset_empty
      (((cons_eq_one_iff hμ h₁ h₀).1 h ∅ Set.univ).2 Set.inter_subset_left),
    (conservativity_eq_one_iff hμ h₁ h₀).2 <| .inl fun _ _ ↦
      ⟨fun h ↦ Set.subset_inter h subset_rfl, fun h ↦ h.trans Set.inter_subset_left⟩⟩

/-- The relation that everything outside the restrictor is in the scope falls short of degree of
conservativity `1`. -/
example (hμ : ∀ M, μ {M} ≠ 0) : conservativity (fun A B : Set α ↦ Aᶜ ⊆ B) μ ≠ 1 := fun h ↦
  have h₁ : ∃ A B : Set α, Aᶜ ⊆ B := ⟨Set.univ, ∅, by simp⟩
  have h₀ : ∃ A B : Set α, ¬ Aᶜ ⊆ B := ⟨∅, ∅, by simp⟩
  ((conservativity_eq_one_iff hμ h₁ h₀).1 h).elim
    (fun h ↦ by simpa using (h Set.univ ∅).1 (by simp))
    (fun h ↦ by simpa using (h ∅ Set.univ).1 (by simp))

end examples

end SteinertThrelkeld2021
