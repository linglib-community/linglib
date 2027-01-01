module

public import Linglib.Semantics.Dynamic.Plural.Basic
public import Linglib.Semantics.Quantifier.Defs

/-!
# Quantification over plural information states

On plural information states a quantifier is decomposed into three parts. *Maximization* `max^u(D)`
introduces `u`, updates with `D`, and keeps the outputs whose rows valuing `u` are maximal.
*Distributivity* `⟨u⟩(D)` updates the rows of each value of `u` separately, and is the identity
where `u` has none. The *generalized determiner* maximizes the restrictor and the nuclear scope,
each under distributivity, and tests a static determiner on the two sets of values.

The nuclear scope dref stores a *structured subset* of the restrictor. *Structured inclusion*
`u' ⋐ u` says that in every row `u'` has the value of `u` or ★, so the subset keeps only
dependencies of the superset, and full structured inclusion `u' ⊑ u` that it also keeps all the
dependencies of the values it has.

The values that maximization stores are described in terms of the update alone. An individual is in
the restrictor set when some rows of the input, with the restrictor dref set to it, have an output
together. It is in the nuclear scope set when all the rows where the restrictor dref holds it, with
the nuclear scope dref set to it, have an output together. The second set is included in the first,
so the determiner is conservative.

## Main definitions

* `DynamicSemantics.Plural.structSub`, `DynamicSemantics.Plural.structSubAll`: structured inclusion
  and full structured inclusion.
* `DynamicSemantics.Plural.distrib`: distributivity.
* `DynamicSemantics.Plural.max`, `DynamicSemantics.Plural.maxSub`: maximization, and maximization
  into a structured subset.
* `DynamicSemantics.Plural.determiner`: the generalized determiner.

## Main results

* `DynamicSemantics.Plural.mem_structSubAll_iff`: full structured inclusion is van den Berg's
  dependency-preserving subset.
* `DynamicSemantics.Plural.value_eq_of_mem_max_distrib`,
  `DynamicSemantics.Plural.value_eq_of_mem_maxSub_distrib`: the values that maximization stores for
  the restrictor and for the nuclear scope.
* `DynamicSemantics.Plural.mem_maxSub_distrib_of_forall_cell`: an output for the nuclear scope is
  glued from outputs of the cells.
* `DynamicSemantics.Plural.mem_determiner_iff_inter`: the generalized determiner of `q` is that of
  the conservative determiner `fun A B ↦ q A (A ∩ B)`.

## Implementation notes

The decomposition is van den Berg's, and the formulas are those of Brasoveanu's version.
Distributivity is Nouwen's operator, which adds to van den Berg's the requirement that `u` keep its
values.

Maximization keeps local maxima, so it may have several outputs.

## References

* [M. H. van den Berg, *Some aspects of the internal structure of discourse: the dynamics of nominal
  anaphora* (1996)][van-den-berg-1996]
* [R. W. F. Nouwen, *Plural pronominal anaphora in context: dynamic aspects of quantification*
  (2003)][nouwen-2003]
* [A. Brasoveanu, *Donkey pluralities: plural information states versus non-atomic individuals*
  (2008)][brasoveanu-2008]
* [A. Brasoveanu, *Decomposing modal quantification* (2010)][brasoveanu-2010]
-/

@[expose] public section

namespace DynamicSemantics.Plural

open DynamicSemantics Update SetRel RegisterStructure

section

variable {R S E ι : Type*} [RegisterStructure R S (Part E)] {u u' v : R} {w : ι → R}
  {I J K : Set S} {D D' : Update (Set S)} {C : Condition (Set S)} {x : E}

/-! ### Structured inclusion -/

/-- Structured inclusion `u' ⋐ u` ([brasoveanu-2010] (66)) holds when in every row `u'` has
`u`'s value or ★. -/
def structSub (u' u : R) : Condition (Set S) :=
  {I | ∀ i ∈ I, val u' i = val u i ∨ val u' i = ⊥}

/-- Full structured inclusion `u' ⊑ u` ([brasoveanu-2010] (68)) is structured inclusion that also
keeps every row in which `u` has one of `u'`'s values. -/
def structSubAll (u' u : R) : Condition (Set S) :=
  {I | I ∈ structSub u' u ∧ ∀ i ∈ I, ∀ x ∈ value u' I, val u i = .some x → val u' i = .some x}

/-- A structured subset keeps only the superset's dependencies, since whatever `u'` is paired with
in a row, `u` is paired with there too. -/
theorem dep_subset_of_structSub (h : I ∈ structSub u' u) : dep u' v I ⊆ dep u v I := by
  rintro ⟨x, y⟩ ⟨i, hi, hx, hy⟩
  refine ⟨i, hi, ?_, hy⟩
  rcases h i hi with h' | h'
  · exact h' ▸ hx
  · simp [h'] at hx

theorem value_subset_of_structSub (h : I ∈ structSub u' u) : value u' I ⊆ value u I := by
  rintro x ⟨i, hi, hx⟩
  rcases h i hi with h' | h'
  · exact ⟨i, hi, h' ▸ hx⟩
  · simp [h'] at hx

/-- Full structured inclusion is van den Berg's dependency-preserving subset
([van-den-berg-1996] Definition 2.4): for some set `A` of values of `u`, the dref `u'` copies `u` in
the rows where `u` has a value in `A` and is ★ in the others. -/
theorem mem_structSubAll_iff : I ∈ structSubAll u' u ↔ ∃ A ⊆ value u I, ∀ i ∈ I,
    ((∃ x ∈ A, val u i = .some x) → val u' i = val u i) ∧
      ((¬∃ x ∈ A, val u i = .some x) → val u' i = ⊥) := by
  constructor
  · intro h
    refine ⟨value u' I, value_subset_of_structSub h.1, fun i hi ↦ ⟨fun ⟨x, hx, hix⟩ ↦
      (h.2 i hi x hx hix).trans hix.symm, fun hn ↦ ?_⟩⟩
    by_contra hne
    obtain ⟨x, hx⟩ := Part.ne_bot_iff_exists.1 hne
    exact hn ⟨x, ⟨i, hi, hx⟩, ((h.1 i hi).resolve_right hne).symm.trans hx⟩
  · rintro ⟨A, -, h⟩
    refine ⟨fun i hi ↦ ?_, fun i hi x ⟨j, hj, hjx⟩ hix ↦ ?_⟩
    · by_cases hA : ∃ x ∈ A, val u i = .some x
      exacts [.inl ((h i hi).1 hA), .inr ((h i hi).2 hA)]
    · have hA : ∃ y ∈ A, val u j = .some y := by
        by_contra hA
        simp [(h j hj).2 hA] at hjx
      obtain ⟨y, hy, hjy⟩ := hA
      obtain rfl : y = x :=
        Part.some_inj.1 (hjy.symm.trans (((h j hj).1 ⟨y, hy, hjy⟩).symm.trans hjx))
      exact ((h i hi).1 ⟨y, hy, hix⟩).trans hix

/-- A fully structured subset keeps all of the superset's dependencies at its own values
([brasoveanu-2010]). -/
theorem dep_eq_of_structSubAll (h : I ∈ structSubAll u' u) :
    dep u' v I = {p ∈ dep u v I | p.1 ∈ value u' I} := by
  ext ⟨x, y⟩
  refine ⟨fun hp ↦ ⟨dep_subset_of_structSub h.1 hp, ?_⟩, ?_⟩
  · obtain ⟨i, hi, hx, -⟩ := hp
    exact ⟨i, hi, hx⟩
  · rintro ⟨⟨i, hi, hx, hy⟩, hxu'⟩
    exact ⟨i, hi, h.2 i hi x hxu' hx, hy⟩

theorem Preserves.mem_structSub (h : Preserves ![u', u] D) (hIJ : I ~[D] J)
    (hI : I ∈ structSub u' u) : J ∈ structSub u' u := by
  intro j hj
  obtain ⟨i, hi, hij⟩ := h.exists_of_mem hIJ hj
  have h₀ : val u' i = val u' j := hij 0
  have h₁ : val u i = val u j := hij 1
  rw [← h₀, ← h₁]
  exact hI i hi

/-! ### Distributivity -/

/-- Distributivity `⟨u⟩(D)` ([nouwen-2003] (4.17), [brasoveanu-2010] (75)): the rows where `u` is ★
pass unchanged, `u` keeps its values, and `D` relates the cell of each value in the input to its
cell in the output. -/
def distrib (u : R) (D : Update (Set S)) : Update (Set S) :=
  {(I, J) | cell u ⊥ I = cell u ⊥ J ∧ value u I = value u J ∧
    ∀ x ∈ value u I, cell u (.some x) I ~[D] cell u (.some x) J}

theorem mem_distrib : I ~[distrib u D] J ↔ cell u ⊥ I = cell u ⊥ J ∧
    value u I = value u J ∧ ∀ x ∈ value u I, cell u (.some x) I ~[D] cell u (.some x) J :=
  Iff.rfl

/-- Distributivity over a test tests every cell. -/
theorem distrib_test (u : R) (C : Condition (Set S)) :
    distrib u (test C) = test {I : Set S | ∀ x ∈ value u I, cell u (.some x) I ∈ C} := by
  ext ⟨I, J⟩
  simp only [mem_distrib, mem_test, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hbot, hv, hc⟩
    obtain rfl : I = J := eq_of_forall_cell_eq (u := u) fun e ↦ by
      rcases e.eq_none_or_eq_some with rfl | ⟨x, rfl⟩
      · exact hbot
      · by_cases hx : x ∈ value u I
        · exact (hc x hx).1
        · rw [cell_some_eq_empty hx, cell_some_eq_empty (hv ▸ hx)]
    exact ⟨rfl, fun x hx ↦ (hc x hx).2⟩
  · rintro ⟨rfl, hc⟩
    exact ⟨rfl, rfl, fun x hx ↦ ⟨rfl, hc x hx⟩⟩

/-- Distributivity is the identity on a state where `u` has no value. -/
theorem mem_distrib_of_value_eq_empty (h : value u I = ∅) : I ~[distrib u D] J ↔ I = J := by
  refine ⟨fun ⟨hbot, hv, _⟩ ↦ ?_, ?_⟩
  · rw [← cell_bot_eq_self h, hbot, cell_bot_eq_self (hv ▸ h)]
  · rintro rfl
    exact ⟨rfl, rfl, fun y hy ↦ absurd hy (h ▸ Set.notMem_empty y)⟩

/-- Rows without a value for `u` can be removed from both sides of `⟨u⟩(D)`. -/
theorem distrib_sdiff {T : Set S} (h : I ~[distrib u D] J)
    (hT : ∀ t ∈ T, val u t = ⊥) :
    (I \ T) ~[distrib u D] (J \ T) := by
  have hc (y : E) (N : Set S) : cell u (.some y) (N \ T) = cell u (.some y) N :=
    Set.ext fun i ↦ ⟨fun hi ↦ ⟨hi.1.1, hi.2⟩,
      fun hi ↦ ⟨⟨hi.1, fun hiT ↦ by simp [hT i hiT] at hi⟩, hi.2⟩⟩
  have hval (N : Set S) : value u (N \ T) = value u N :=
    Set.ext fun y ↦ ⟨fun ⟨i, hi, hy⟩ ↦ ⟨i, hi.1, hy⟩,
      fun ⟨i, hi, hy⟩ ↦ ⟨i, ⟨hi, fun hiT ↦ by simp [hT i hiT] at hy⟩, hy⟩⟩
  obtain ⟨hbot, hv, hcell⟩ := mem_distrib.1 h
  refine mem_distrib.2 ⟨?_, by rw [hval, hval, hv],
    fun y hy ↦ by rw [hc, hc]; exact hcell y (hval I ▸ hy)⟩
  ext i
  have := Set.ext_iff.1 hbot i
  simp only [mem_cell, Set.mem_sdiff] at this ⊢
  tauto

/-- A cell for a value that `u` does not yet have can be added to both sides of `⟨u⟩(D)`. -/
theorem distrib_union {C O : Set S} (h : I ~[distrib u D] J) (hx : x ∉ value u I)
    (hC : ∀ c ∈ C, val u c = .some x) (hO : ∀ o ∈ O, val u o = .some x)
    (hCne : C.Nonempty) (hOne : O.Nonempty) (hCO : C ~[D] O) :
    (I ∪ C) ~[distrib u D] (J ∪ O) := by
  obtain ⟨hbot, hv, hcell⟩ := mem_distrib.1 h
  have hxJ : x ∉ value u J := hv ▸ hx
  have hne (N : Set S) (hN : ∀ c ∈ N, val u c = .some x) {e : Part E} (he : e ≠ .some x) :
      cell u e N = ∅ := cell_eq_empty fun c hc h ↦ he (h ▸ hN c hc)
  refine mem_distrib.2 ⟨?_, ?_, fun y hy ↦ ?_⟩
  · rw [cell_union, cell_union, hbot, hne C hC (by simp), hne O hO (by simp)]
  · rw [value_union, value_union, hv, value_eq_singleton hCne hC, value_eq_singleton hOne hO]
  · rw [cell_union, cell_union]
    obtain rfl | hyx := eq_or_ne y x
    · rw [cell_some_eq_empty hx, cell_some_eq_empty hxJ, cell_eq_self hC, cell_eq_self hO]
      simpa using hCO
    · rw [hne C hC (by simpa using hyx), hne O hO (by simpa using hyx)]
      rw [value_union, value_eq_singleton hCne hC] at hy
      simpa using hcell y (hy.resolve_right hyx)

theorem Preserves.distrib (hD : Preserves w D) : Preserves w (distrib u D) := by
  intro I J hIJ
  obtain ⟨hbot, hv, hc⟩ := mem_distrib.1 hIJ
  change (fun i k ↦ val (w k) i) '' I = (fun i k ↦ val (w k) i) '' J
  rw [← cell_bot_union_biUnion_cell u I, ← cell_bot_union_biUnion_cell u J, ← hbot, ← hv]
  simp only [Set.image_union, Set.image_iUnion]
  exact congrArg _ (Set.iUnion₂_congr fun x hx ↦ hD.image_eq (hc x hx))

/-! ### Maximization -/

/-- Maximization `max^u(D)` ([brasoveanu-2010] (69)): introduce `u` and update with `D`, keeping the
outputs whose non-dummy substate for `u` no other output's strictly contains. -/
def max (u : R) (D : Update (Set S)) : Update (Set S) := maxBy (nonDummy u) (intro u ○ D)

/-- Maximization of a fully structured subset `max^{u'⊑u}(D)`
([brasoveanu-2010] (70)). -/
def maxSub (u' u : R) (D : Update (Set S)) : Update (Set S) :=
  max u' (test (structSubAll u' u) ○ D)

theorem mem_max : I ~[max u D] J ↔ MaximalFor (I ~[intro u ○ D] ·) (nonDummy u) J :=
  Iff.rfl

theorem max_subset (u : R) (D : Update (Set S)) : max u D ⊆ intro u ○ D :=
  maxBy_subset _ _

theorem mem_max_of_forall_subset (hJ : I ~[intro u ○ D] J)
    (h : ∀ K, I ~[intro u ○ D] K → nonDummy u K ⊆ nonDummy u J) : I ~[max u D] J :=
  mem_max.2 ⟨hJ, fun K hK _ ↦ h K hK⟩

/-- Adding outputs on which `u` has no value does not change maximization, where some output already
gives `u` a value. -/
theorem mem_max_iff_of_subset (hDD' : D ⊆ D')
    (h : ∀ K, I ~[intro u ○ D'] K → ¬I ~[intro u ○ D] K → nonDummy u K = ∅)
    (hne : ∃ K, I ~[intro u ○ D] K ∧ (nonDummy u K).Nonempty) :
    I ~[max u D'] J ↔ I ~[max u D] J := by
  have hsub : intro u ○ D ⊆ intro u ○ D' := comp_subset_comp_right hDD'
  obtain ⟨K₀, hK₀, hne₀⟩ := hne
  simp only [mem_max]
  constructor
  · intro hJ
    have hJD : I ~[intro u ○ D] J := by
      by_contra hJD
      have h₀ := h J hJ.prop hJD
      have := hJ.le_of_le (hsub hK₀) (by simp [h₀])
      rw [h₀, Set.subset_empty_iff] at this
      exact hne₀.ne_empty this
    exact ⟨hJD, fun K hK hle ↦ hJ.le_of_le (hsub hK) hle⟩
  · intro hJ
    refine ⟨hsub hJ.prop, fun K hK hle ↦ ?_⟩
    by_cases hKD : I ~[intro u ○ D] K
    · exact hJ.le_of_le hKD hle
    · simp [h K hK hKD]

theorem mem_max_of_subset (hDD' : D ⊆ D') (h : I ~[max u D'] J) (hJ : I ~[intro u ○ D] J) :
    I ~[max u D] J :=
  mem_max.2 ⟨hJ, fun _ ⟨L, hIL, hLK⟩ hle ↦ (mem_max.1 h).le_of_le ⟨L, hIL, hDD' hLK⟩ hle⟩

/-- Maximization of a union-closed condition stores every individual that satisfies it: the
non-dummy substate of a maximal output contains that of every output. -/
theorem nonDummy_subset_of_mem_max (hC : SupClosed C) (hJ : I ~[max u (test C)] J)
    (hK : I ~[intro u ○ test C] K) : nonDummy u K ⊆ nonDummy u J := by
  have hJ' := mem_max.1 hJ
  obtain ⟨hIJ, hJC⟩ := mem_comp_test.1 hJ'.prop
  obtain ⟨hIK, hKC⟩ := mem_comp_test.1 hK
  have hIJK : I ~[intro u ○ test C] (J ∪ K) := by
    refine mem_comp_test.2 ⟨?_, hC hJC hKC⟩
    have := union_mem_hausdorffEntourage _ hIJ hIK
    rwa [Set.union_self] at this
  exact fun k hk ↦ hJ'.le_of_le hIJK (nonDummy_mono Set.subset_union_left)
    (nonDummy_mono Set.subset_union_right hk)

/-- Maximization of a dref's own atomic condition pairs every input row with every individual
that satisfies it, which [brasoveanu-2008] calls distributive maximization: its outputs are the
introductions of `u` whose non-dummy rows are exactly those pairs. -/
theorem mem_max_test_atom_self_iff {P : (Fin 1 → E) → Prop} (hI : I.Nonempty) (hP : ∃ x, P ![x]) :
    I ~[max u (test (atom P ![u]))] J ↔
      I ~[intro u] J ∧
        nonDummy u J = Set.image2 (fun i x ↦ extend i u (.some x)) I {x | P ![x]} := by
  set W : Set S := Set.image2 (fun i x ↦ extend i u (.some x)) I {x | P ![x]}
  have hW : I ~[intro u ○ test (atom P ![u])] W := by
    obtain ⟨x₀, hx₀⟩ := hP
    refine mem_comp_test.2 ⟨image2_mem_intro ⟨x₀, hx₀⟩, mem_atom_vec1.2 ⟨?_, ?_⟩⟩
    · obtain ⟨i, hi⟩ := hI
      exact ⟨x₀, _, ⟨i, hi, x₀, hx₀, rfl⟩, val_extend_self ..⟩
    · rintro x ⟨_, ⟨i, -, y, hy, rfl⟩, hx⟩
      rwa [← Part.some_inj.1 ((val_extend_self ..).symm.trans hx)]
  have hsub : ∀ K, I ~[intro u ○ test (atom P ![u])] K → nonDummy u K ⊆ W := by
    rintro K hK k ⟨hk, hne⟩
    obtain ⟨hIK, hKP⟩ := mem_comp_test.1 hK
    obtain ⟨i, hi, e, rfl⟩ := hIK.2 hk
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hne
    rw [val_extend_self] at hx
    obtain rfl := Part.eq_some_iff.2 hx
    exact ⟨i, hi, x, (mem_atom_vec1.1 hKP).2 x ⟨_, hk, val_extend_self ..⟩, rfl⟩
  constructor
  · intro hJ
    have hJ' := mem_comp_test.1 (max_subset u _ hJ)
    refine ⟨hJ'.1, (hsub J (max_subset u _ hJ)).antisymm fun j hj ↦ ?_⟩
    have hne : (val u j).Dom := by
      obtain ⟨_, -, _, -, rfl⟩ := hj
      simp [val_extend_self]
    exact nonDummy_subset_of_mem_max (supClosed_atom _ _) hJ hW ⟨hj, hne⟩
  · rintro ⟨hIJ, hJW⟩
    refine mem_max_of_forall_subset (mem_comp_test.2 ⟨hIJ, ?_⟩) fun K hK ↦ hJW ▸ hsub K hK
    have hv : value u J = value u W := by rw [← value_nonDummy, hJW]
    rw [mem_atom_vec1, hv]
    exact mem_atom_vec1.1 (mem_comp_test.1 hW).2

theorem Preserves.max (h : ∀ k, w k ≠ u) (hD : Preserves w D) : Preserves w (max u D) :=
  ((preserves_intro h).comp hD).maxBy

theorem Preserves.maxSub (h : ∀ k, w k ≠ u') (hD : Preserves w D) :
    Preserves w (maxSub u' u D) :=
  ((preserves_test w _).comp hD).max h

/-- The values that maximization of a structured subset stores are among the superset's, when the
update leaves both drefs in place. -/
theorem value_subset_of_mem_maxSub (hD : Preserves ![u', u] D) (h : I ~[maxSub u' u D] J) :
    value u' J ⊆ value u J := by
  obtain ⟨K, -, hKJ⟩ := max_subset _ _ h
  obtain ⟨hK, hKJ⟩ := mem_test_comp.1 hKJ
  exact value_subset_of_structSub (hD.mem_structSub hKJ hK.1)

/-! ### Copies -/

/-- The state where `u'` holds `u`'s value, or ★, in every row of `I`: the fully structured subset
of `u` that keeps all of its values. -/
def copy (u' u : R) (I : Set S) : Set S := (fun i ↦ extend i u' (val u i)) '' I

theorem mem_intro_copy (I : Set S) : I ~[intro u'] copy u' u I :=
  ⟨fun i hi ↦ ⟨_, ⟨i, hi, rfl⟩, _, rfl⟩, fun _ ⟨i, hi, hj⟩ ↦ ⟨i, hi, _, hj.symm⟩⟩

theorem value_copy_of_ne (hv : v ≠ u') (I : Set S) : value v (copy u' u I) = value v I := by
  ext x
  simp [copy, val_extend_of_ne _ _ _ _ hv]

theorem value_copy_self (I : Set S) : value u' (copy u' u I) = value u I := by
  ext x
  simp [copy, val_extend_self]

theorem cell_copy_self (I : Set S) (e : Part E) :
    cell u' e (copy u' u I) = copy u' u (cell u e I) := by
  ext j
  simp only [copy, mem_cell, Set.mem_image]
  grind [val_extend_self]

section Copy

variable (hu : u ≠ u')
include hu

theorem copy_mem_structSubAll (I : Set S) : copy u' u I ∈ structSubAll u' u := by
  refine ⟨?_, ?_⟩ <;> rintro _ ⟨i, -, rfl⟩ <;> simp [val_extend_self, val_extend_of_ne _ _ _ _ hu]

/-- Maximization of a structured subset under a test is maximal at the copy, provided the copy
passes the test. -/
theorem mem_maxSub_test_copy (hC : copy u' u I ∈ C) :
    I ~[maxSub u' u (test C)] copy u' u I := by
  refine mem_max_of_forall_subset ⟨_, mem_intro_copy I,
    mem_test_comp.2 ⟨copy_mem_structSubAll hu I, rfl, hC⟩⟩ ?_
  rintro K ⟨K₀, hIK, hK⟩ k ⟨hk, hne⟩
  obtain ⟨⟨hK₀, -⟩, hK₀K⟩ := mem_test_comp.1 hK
  obtain ⟨rfl, -⟩ := hK₀K
  obtain ⟨i, hi, e, rfl⟩ := hIK.2 hk
  refine ⟨⟨i, hi, ?_⟩, hne⟩
  rcases hK₀ _ hk with h | h
  · rw [val_extend_self, val_extend_of_ne _ _ _ _ hu] at h
    rw [h]
  · exact absurd hne (Part.eq_bot_iff_not_dom.1 h)

end Copy

/-! ### The generalized determiner -/

/-- The determiner condition `DET{u, u'}` ([brasoveanu-2010] (76)): the static determiner `q`
relates the values of `u` and `u'`. -/
def det (q : Quantifier.Det E) (u u' : R) : Condition (Set S) :=
  {I | q (value u I) (value u' I)}

@[simp] theorem mem_det {q : Quantifier.Det E} :
    I ∈ det q u u' ↔ q (value u I) (value u' I) :=
  Iff.rfl

/-- The generalized determiner `det^{u, u'⊑u}` ([brasoveanu-2010] (77)): `u` stores the maximal
restrictor set and `u'` its maximal structured subset satisfying the nuclear scope, each updated
under `⟨·⟩`, and the static determiner `q` relates the two. -/
def determiner (q : Quantifier.Det E) (u u' : R) (P P' : R → Update (Set S)) : Update (Set S) :=
  max u (distrib u (P u)) ○ maxSub u' u (distrib u' (P' u')) ○ test (det q u u')

/-- After a generalized determiner whose static determiner relates only disjoint sets, as `NO`
does, the nuclear scope dref has no value. -/
theorem value_eq_empty_of_mem_determiner {q : Quantifier.Det E} {P P' : R → Update (Set S)}
    (hq : ∀ A B, q A B → Disjoint A B) (hP' : Preserves ![u', u] (P' u'))
    (h : I ~[determiner q u u' P P'] J) : value u' J = ∅ := by
  obtain ⟨⟨K, -, hKJ⟩, hdet⟩ := mem_comp_test.1 h
  exact Set.eq_empty_of_forall_notMem fun x hx ↦ Set.disjoint_left.1 (hq _ _ hdet)
    (value_subset_of_mem_maxSub hP'.distrib hKJ hx) hx

/-- The generalized determiner reads its static determiner only at a restrictor set and a subset
of it, so it is that of the conservative determiner `fun A B ↦ q A (A ∩ B)`. -/
theorem mem_determiner_iff_inter {q : Quantifier.Det E} {P P' : R → Update (Set S)}
    (hP' : Preserves ![u', u] (P' u')) :
    I ~[determiner q u u' P P'] J ↔ I ~[determiner (fun A B ↦ q A (A ∩ B)) u u' P P'] J := by
  simp only [determiner, mem_comp_test, mem_det]
  refine and_congr_right fun ⟨K, _, hKJ⟩ ↦ ?_
  rw [Set.inter_eq_right.2 (value_subset_of_mem_maxSub hP'.distrib hKJ)]

/-! ### The restrictor and nuclear scope sets

Maximization may have several outputs, but they store the same values. -/

/-- Where no structured subset of `u` satisfying `⟨u'⟩(D)` gives `u'` a value, maximization stores
★ for `u'` in every row. -/
theorem mem_maxSub_distrib_of_forall_value_eq_empty
    (h : ∀ L, I ~[intro u' ○ (test (structSubAll u' u) ○ distrib u' D)] L → value u' L = ∅) :
    I ~[maxSub u' u (distrib u' D)] (extend · u' ⊥) '' I := by
  have hv : value u' ((extend · u' ⊥) '' I : Set S) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨_, ⟨i, _, hj⟩, hx⟩ ↦ by
      rw [← hj, val_extend_self] at hx
      simp at hx
  have hI : I ~[intro u'] (extend · u' ⊥) '' I :=
    ⟨fun i hi ↦ ⟨_, ⟨i, hi, rfl⟩, ⊥, rfl⟩, fun _ ⟨i, hi, hj⟩ ↦ ⟨i, hi, ⊥, hj.symm⟩⟩
  refine mem_max_of_forall_subset ⟨_, hI,
    mem_test_comp.2 ⟨⟨?_, ?_⟩, (mem_distrib_of_value_eq_empty hv).2 rfl⟩⟩ fun L hL ↦ ?_
  · rintro _ ⟨i, -, rfl⟩
    exact .inr (val_extend_self ..)
  · intro _ _ x hx
    simp [hv] at hx
  · rw [Set.not_nonempty_iff_eq_empty.1 (mt nonDummy_nonempty_iff.1 (by simp [h L hL]))]
    exact Set.empty_subset _

/-- The restrictor set: the values of `u` after `max^u(⟨u⟩(D))` are the individuals `x` for which
some non-empty set of rows of the input, with `u` set to `x`, has an output under `D`. -/
theorem value_eq_of_mem_max_distrib (hD : Preserves ![u] D)
    (h : I ~[max u (distrib u D)] K) :
    value u K = {x | ∃ C ⊆ (extend · u (.some x)) '' I, C.Nonempty ∧ C ∈ D.dom} := by
  obtain ⟨L, hIL, hLK⟩ := max_subset _ _ h
  obtain ⟨-, hv, hcell⟩ := mem_distrib.1 hLK
  ext x
  constructor
  · intro hx
    have hxL : x ∈ value u L := hv ▸ hx
    refine ⟨cell u (.some x) L, ?_, let ⟨l, hl, hlx⟩ := hxL; ⟨l, hl, hlx⟩, _, hcell x hxL⟩
    rintro l ⟨hl, hlx⟩
    obtain ⟨i, hi, e, rfl⟩ := hIL.2 hl
    rw [val_extend_self] at hlx
    exact ⟨i, hi, by rw [hlx]⟩
  · rintro ⟨C, hCI, hCne, O, hCO⟩
    by_contra hx
    have hC : ∀ c ∈ C, val u c = .some x := fun c hc ↦ by
      obtain ⟨i, -, rfl⟩ := hCI hc
      exact val_extend_self ..
    have hO : ∀ o ∈ O, val u o = .some x := fun o ho ↦ by
      obtain ⟨c, hc, hco⟩ := hD.exists_of_mem hCO ho
      exact (hco 0).symm.trans (hC c hc)
    have hOne : O.Nonempty := Set.image_nonempty.1 (hD.image_eq hCO ▸ hCne.image _)
    have hIL' : I ~[intro u] (L ∪ C) :=
      ⟨fun i hi ↦ let ⟨l, hl, h⟩ := hIL.1 hi; ⟨l, .inl hl, h⟩,
        fun l hl ↦ hl.elim (hIL.2 ·) fun hc ↦ let ⟨i, hi, hil⟩ := hCI hc; ⟨i, hi, _, hil.symm⟩⟩
    have hK' : I ~[intro u ○ distrib u D] (K ∪ O) :=
      ⟨_, hIL', distrib_union hLK (hv ▸ hx) hC hO hCne hOne hCO⟩
    obtain ⟨o, ho⟩ := hOne
    have := (mem_max.1 h).le_of_le hK' (nonDummy_mono Set.subset_union_left)
      ⟨.inr ho, hO o ho ▸ Part.some_dom _⟩
    exact hx ⟨o, this.1, hO o ho⟩

/-- Under full structured inclusion the cell of a value of `u'` is the whole cell of that value
of `u`, with `u'` set to it. -/
theorem cell_eq_image_of_mem_structSubAll {M : Set S} (huu' : u ≠ u') (hKM : K ~[intro u'] M)
    (hss : M ∈ structSubAll u' u) (hx : x ∈ value u' M) :
    cell u' (.some x) M = (extend · u' (.some x)) '' cell u (.some x) K := by
  ext m
  constructor
  · rintro ⟨hm, hmx⟩
    obtain ⟨k, hk, e, rfl⟩ := hKM.2 hm
    have hu := hss.1 _ hm
    rw [hmx, val_extend_of_ne _ _ _ _ huu'] at hu
    rw [val_extend_self] at hmx
    exact ⟨k, ⟨hk, (hu.resolve_right (by simp)).symm⟩, by rw [hmx]⟩
  · rintro ⟨k, ⟨hk, hkx⟩, rfl⟩
    obtain ⟨m, hm, e, rfl⟩ := hKM.1 hk
    have := hss.2 _ hm x hx (by rw [val_extend_of_ne _ _ _ _ huu', hkx])
    rw [val_extend_self] at this
    exact ⟨this ▸ hm, val_extend_self ..⟩

/-- The nuclear scope set: the values of `u'` after `max^{u'⊑u}(⟨u'⟩(D))` are the values `x` of `u`
whose whole cell, with `u'` set to `x`, has an output under `D`. -/
theorem value_eq_of_mem_maxSub_distrib (huu' : u ≠ u') (hD : Preserves ![u', u] D)
    (h : K ~[maxSub u' u (distrib u' D)] J) :
    value u' J =
      {x ∈ value u K | (extend · u' (.some x)) '' cell u (.some x) K ∈ D.dom} := by
  obtain ⟨M, hKM, hMJ⟩ := max_subset _ _ h
  obtain ⟨hss, hMJ⟩ := mem_test_comp.1 hMJ
  obtain ⟨-, hv, hcell⟩ := mem_distrib.1 hMJ
  have hcopy {x : E} (hx : x ∈ value u' M) := cell_eq_image_of_mem_structSubAll huu' hKM hss hx
  ext x
  constructor
  · intro hx
    have hxM : x ∈ value u' M := hv ▸ hx
    refine ⟨?_, hcopy hxM ▸ ⟨_, hcell x hxM⟩⟩
    obtain ⟨m, hm, hmx⟩ := hxM
    have hm' : m ∈ cell u' (.some x) M := ⟨hm, hmx⟩
    rw [hcopy ⟨m, hm, hmx⟩] at hm'
    obtain ⟨k, ⟨hk, hkx⟩, -⟩ := hm'
    exact ⟨k, hk, hkx⟩
  · rintro ⟨hxK, O, hCO⟩
    by_contra hx
    have hxM : x ∉ value u' M := hv ▸ hx
    set C : Set S := (extend · u' (.some x)) '' cell u (.some x) K
    set T : Set S := {m ∈ M | val u m = .some x}
    have hT : ∀ t ∈ T, val u' t = ⊥ := fun t ht ↦
      (hss.1 t ht.1).resolve_left fun h ↦ hxM ⟨t, ht.1, h.trans ht.2⟩
    have hC : ∀ c ∈ C, val u' c = .some x := by
      rintro _ ⟨k, -, rfl⟩
      exact val_extend_self ..
    have hCu : ∀ c ∈ C, val u c = .some x := by
      rintro _ ⟨k, hk, rfl⟩
      rw [val_extend_of_ne _ _ _ _ huu']
      exact hk.2
    have hCne : C.Nonempty := let ⟨k, hk, hkx⟩ := hxK; ⟨_, k, ⟨hk, hkx⟩, rfl⟩
    have hO : ∀ o ∈ O, val u' o = .some x := fun o ho ↦ by
      obtain ⟨c, hc, hco⟩ := hD.exists_of_mem hCO ho
      exact (hco 0).symm.trans (hC c hc)
    have hOne : O.Nonempty := Set.image_nonempty.1 (hD.image_eq hCO ▸ hCne.image _)
    have hKM' : K ~[intro u'] (M \ T ∪ C) := by
      refine ⟨fun k hk ↦ ?_, fun m hm ↦ hm.elim (fun hm ↦ hKM.2 hm.1)
        fun hc ↦ let ⟨k, hk, hkm⟩ := hc; ⟨k, hk.1, _, hkm.symm⟩⟩
      by_cases hkx : val u k = .some x
      · exact ⟨_, .inr ⟨k, ⟨hk, hkx⟩, rfl⟩, _, rfl⟩
      · obtain ⟨m, hm, e, rfl⟩ := hKM.1 hk
        exact ⟨_, .inl ⟨hm, fun ht ↦ hkx (by simpa [val_extend_of_ne _ _ _ _ huu'] using ht.2)⟩,
          e, rfl⟩
    have hval : value u' (M \ T ∪ C) ⊆ insert x (value u' M) := by
      rw [value_union, value_eq_singleton hCne hC]
      rintro y (hy | rfl)
      · exact .inr (value_mono Set.sdiff_subset hy)
      · exact .inl rfl
    have hss' : M \ T ∪ C ∈ structSubAll u' u := by
      refine ⟨?_, ?_⟩
      · rintro m (hm | hm)
        · exact hss.1 m hm.1
        · exact .inl ((hC m hm).trans (hCu m hm).symm)
      · rintro m (hm | hm) y hy hmy
        · rcases hval hy with rfl | hy
          · exact absurd ⟨hm.1, hmy⟩ hm.2
          · exact hss.2 m hm.1 y hy hmy
        · rw [hC m hm, ← hCu m hm, hmy]
    have hJ' : K ~[intro u' ○ (test (structSubAll u' u) ○ distrib u' D)] (J \ T ∪ O) :=
      ⟨_, hKM', mem_test_comp.2 ⟨hss', distrib_union (distrib_sdiff hMJ hT)
        (fun h ↦ hxM (value_mono Set.sdiff_subset h)) hC hO hCne hOne hCO⟩⟩
    obtain ⟨o, ho⟩ := hOne
    have hle : nonDummy u' J ⊆ nonDummy u' (J \ T ∪ O) := fun j hj ↦
      ⟨.inl ⟨hj.1, fun ht ↦ by simp [hT j ht] at hj⟩, hj.2⟩
    have := (mem_max.1 h).le_of_le hJ' hle ⟨.inr ho, hO o ho ▸ Part.some_dom _⟩
    exact hx ⟨o, this.1, hO o ho⟩

/-- Outputs of `max^{u'⊑u}(⟨u'⟩(D))` are glued from cells: given a set `B` of values of `u`, and
for each `x ∈ B` an output `O x` of the cell of `x` that no other output of that cell properly
includes, the union of the `O x` with the remaining rows, where `u'` is ★, is an output, provided
the cell of no value outside `B` has an output. -/
theorem mem_maxSub_distrib_of_forall_cell (huu' : u ≠ u') (hD : Preserves ![u', u] D)
    {B : Set E} {O : E → Set S} (hB : B ⊆ value u K)
    (hO : ∀ x ∈ B, (extend · u' (.some x)) '' cell u (.some x) K ~[D] O x)
    (hmax : ∀ x ∈ B, ∀ O', (extend · u' (.some x)) '' cell u (.some x) K ~[D] O' →
      O x ⊆ O' → O' ⊆ O x)
    (hnot : ∀ x ∈ value u K, x ∉ B → (extend · u' (.some x)) '' cell u (.some x) K ∉ D.dom) :
    K ~[maxSub u' u (distrib u' D)]
      ((extend · u' ⊥) '' {k ∈ K | ∀ x ∈ B, val u k ≠ .some x} ∪ ⋃ x ∈ B, O x) := by
  set T : Set S := (extend · u' ⊥) '' {k ∈ K | ∀ x ∈ B, val u k ≠ .some x}
  set C : E → Set S := fun x ↦ (extend · u' (.some x)) '' cell u (.some x) K
  have hT : ∀ t ∈ T, val u' t = ⊥ := by
    rintro _ ⟨k, -, rfl⟩
    exact val_extend_self ..
  have hC : ∀ x, ∀ c ∈ C x, val u' c = .some x := by
    rintro x _ ⟨k, -, rfl⟩
    exact val_extend_self ..
  have hCne : ∀ x ∈ B, (C x).Nonempty := fun x hx ↦
    let ⟨k, hk, hkx⟩ := hB hx; ⟨_, k, ⟨hk, hkx⟩, rfl⟩
  have hOu : ∀ x ∈ B, ∀ o ∈ O x, val u' o = .some x := fun x hx o ho ↦ by
    obtain ⟨c, hc, hco⟩ := hD.exists_of_mem (hO x hx) ho
    exact (hco 0).symm.trans (hC x c hc)
  have hOne : ∀ x ∈ B, (O x).Nonempty := fun x hx ↦
    Set.image_nonempty.1 (hD.image_eq (hO x hx) ▸ (hCne x hx).image _)
  have key (F : E → Set S) (hF : ∀ x ∈ B, ∀ o ∈ F x, val u' o = .some x)
      (hne : ∀ x ∈ B, (F x).Nonempty) :
      value u' (T ∪ ⋃ x ∈ B, F x) = B ∧ cell u' ⊥ (T ∪ ⋃ x ∈ B, F x) = T ∧
        ∀ x ∈ B, cell u' (.some x) (T ∪ ⋃ x ∈ B, F x) = F x := by
    refine ⟨Set.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩, Set.ext fun i ↦ ⟨?_, fun hi ↦ ⟨.inl hi, hT i hi⟩⟩,
      fun x hx ↦ Set.ext fun i ↦ ⟨?_, fun hi ↦ ⟨.inr (Set.mem_biUnion hx hi), hF x hx i hi⟩⟩⟩
    · rintro ⟨i, hi | hi, hy⟩
      · simp [hT i hi] at hy
      · obtain ⟨x, hx, hix⟩ := Set.mem_iUnion₂.1 hi
        exact Part.some_inj.1 (hy.symm.trans (hF x hx i hix)) ▸ hx
    · obtain ⟨o, ho⟩ := hne y hy
      exact ⟨o, .inr (Set.mem_biUnion hy ho), hF y hy o ho⟩
    · rintro ⟨hi | hi, hbot⟩
      · exact hi
      · obtain ⟨x, hx, hix⟩ := Set.mem_iUnion₂.1 hi
        simp [hF x hx i hix] at hbot
    · rintro ⟨hi | hi, hix⟩
      · simp [hT i hi] at hix
      · obtain ⟨y, hy, hiy⟩ := Set.mem_iUnion₂.1 hi
        exact Part.some_inj.1 ((hF y hy i hiy).symm.trans hix) ▸ hiy
  obtain ⟨hvM, hbotM, hcellM⟩ := key C (fun x _ ↦ hC x) hCne
  obtain ⟨hvJ, hbotJ, hcellJ⟩ := key O hOu hOne
  have hKM : K ~[intro u'] (T ∪ ⋃ x ∈ B, C x) := by
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · by_cases h : ∃ x ∈ B, val u k = .some x
      · obtain ⟨x, hx, hkx⟩ := h
        exact ⟨_, .inr (Set.mem_biUnion hx ⟨k, ⟨hk, hkx⟩, rfl⟩), _, rfl⟩
      · exact ⟨_, .inl ⟨k, ⟨hk, fun x hx hkx ↦ h ⟨x, hx, hkx⟩⟩, rfl⟩, _, rfl⟩
    · rintro m (⟨k, hk, rfl⟩ | hm)
      · exact ⟨k, hk.1, _, rfl⟩
      · obtain ⟨x, -, k, hk, rfl⟩ := Set.mem_iUnion₂.1 hm
        exact ⟨k, hk.1, _, rfl⟩
  have hss : T ∪ ⋃ x ∈ B, C x ∈ structSubAll u' u := by
    refine ⟨?_, ?_⟩
    · rintro m (hm | hm)
      · exact .inr (hT m hm)
      · obtain ⟨x, -, k, hk, rfl⟩ := Set.mem_iUnion₂.1 hm
        exact .inl (by rw [val_extend_self, val_extend_of_ne _ _ _ _ huu', hk.2])
    · rintro m hm x hx hmx
      rw [hvM] at hx
      rcases hm with ⟨k, hk, rfl⟩ | hm
      · rw [val_extend_of_ne _ _ _ _ huu'] at hmx
        exact absurd hmx (hk.2 x hx)
      · obtain ⟨y, -, k, hk, rfl⟩ := Set.mem_iUnion₂.1 hm
        rw [val_extend_of_ne _ _ _ _ huu', hk.2] at hmx
        rw [val_extend_self, hmx]
  have hMJ : (T ∪ ⋃ x ∈ B, C x) ~[distrib u' D] (T ∪ ⋃ x ∈ B, O x) :=
    mem_distrib.2 ⟨by rw [hbotM, hbotJ], by rw [hvM, hvJ], fun x hx ↦ by
      rw [hvM] at hx
      rw [hcellM x hx, hcellJ x hx]
      exact hO x hx⟩
  refine mem_max.2 ⟨⟨_, hKM, mem_test_comp.2 ⟨hss, hMJ⟩⟩, ?_⟩
  rintro L ⟨M', hKM', hM'L⟩ hle l ⟨hl, hdom⟩
  obtain ⟨hss', hM'L⟩ := mem_test_comp.1 hM'L
  obtain ⟨-, hv', hcell'⟩ := mem_distrib.1 hM'L
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hdom
  have hlx := Part.eq_some_iff.2 hx
  have hxM' : x ∈ value u' M' := hv' ▸ ⟨l, hl, hlx⟩
  have hcp := cell_eq_image_of_mem_structSubAll huu' hKM' hss' hxM'
  have hCO' : C x ~[D] cell u' (.some x) L := by
    have := hcell' x hxM'
    rwa [hcp] at this
  by_cases hxB : x ∈ B
  · refine ⟨.inr (Set.mem_biUnion hxB (hmax x hxB _ hCO' (fun o ho ↦ ?_) ⟨hl, hlx⟩)), hdom⟩
    have ho' := hOu x hxB o ho
    exact ⟨(hle ⟨.inr (Set.mem_biUnion hxB ho), ho' ▸ Part.some_dom _⟩).1, ho'⟩
  · obtain ⟨m, hm, hmx⟩ := hxM'
    have hm' : m ∈ cell u' (.some x) M' := ⟨hm, hmx⟩
    rw [hcp] at hm'
    obtain ⟨k, hk, -⟩ := hm'
    exact absurd ⟨_, hCO'⟩ (hnot x ⟨k, hk.1, hk.2⟩ hxB)

end

end DynamicSemantics.Plural
