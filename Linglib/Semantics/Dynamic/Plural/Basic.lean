module

public import Linglib.Semantics.Dynamic.RegisterStructure.Basic
public import Linglib.Core.Data.Part
public import Mathlib.Order.SupClosed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.UniformSpace.Closeds

/-!
# Plural information states

In plural dynamic semantics an information state is a *set* of assignments, which can be pictured as
a matrix whose rows are assignments and whose columns are drefs. The *values* of a dref are the
individuals in its column, and the *dependency* between two drefs is the set of pairs of their
values in one row. After *every student wrote a paper* the state stores the students, the papers,
and which student wrote which paper. A register may also hold the dummy ★, which is `⊥` in `Part E`.

An update of assignments lifts to plural states *cumulatively*, so that each input row has a
successor among the output rows and each output row a predecessor among the input rows. Dref
introduction is such a lift. An atomic condition is a test on the whole state, which holds
distributively of the rows where its drefs have values.

An update *preserves* some drefs when its inputs and outputs have the same rows for them. The rows
where a dref has a given value form a *cell* of the state.

## Main definitions

* `DynamicSemantics.Plural.value`, `DynamicSemantics.Plural.dep`: the values of a dref and the
  dependency between two.
* `DynamicSemantics.Plural.cumul`: the cumulative lift of an update.
* `DynamicSemantics.Plural.intro`: the introduction of a dref.
* `DynamicSemantics.Plural.atom`: the atomic condition of a predicate of individuals.
* `DynamicSemantics.Plural.Preserves`: an update preserves the given drefs.
* `DynamicSemantics.Plural.cell`, `DynamicSemantics.Plural.nonDummy`: the rows where a dref has a
  given value, and those where it has one.

## Implementation notes

Plural states are van den Berg's, whose assignments are partial, and Brasoveanu's assignments are
total functions into the individuals and ★. Here a state is a register structure with contents in
`Part E`, and ★ is the undefined value.

Dref introduction and atomic conditions are Brasoveanu's. Van den Berg and Nouwen introduce a dref
by pairing every row with every new value, and their atomic conditions are collective.

## References

* [M. H. van den Berg, *Some aspects of the internal structure of discourse: the dynamics of nominal
  anaphora* (1996)][van-den-berg-1996]
* [R. W. F. Nouwen, *Plural pronominal anaphora in context: dynamic aspects of quantification*
  (2003)][nouwen-2003]
* [A. Brasoveanu, *Structured nominal and modal reference* (2007)][brasoveanu-2007]
* [A. Brasoveanu, *Decomposing modal quantification* (2010)][brasoveanu-2010]
* [S. Beck and U. Sauerland, *Cumulation is needed: A reply to Winter (2000)*
  (2000)][beck-sauerland-2000]
-/

@[expose] public section

namespace DynamicSemantics.Plural

open DynamicSemantics Update SetRel RegisterStructure

section

variable {R S E ι : Type*} [RegisterStructure R S (Part E)] {u u' v : R} {w : ι → R}
  {I J K : Set S} {D D' : Update (Set S)} {x : E}

/-! ### Values and dependencies -/

/-- The values of `u` in `I`, `uI` ([brasoveanu-2010] (16), (38)); ★ is no value. -/
def value (u : R) (I : Set S) : Set E := {x | ∃ i ∈ I, val u i = .some x}

/-- The dependency between `u` and `v` that `I` stores is the set of pairs of their values in a
row. -/
def dep (u v : R) (I : Set S) : SetRel E E :=
  {p | ∃ i ∈ I, val u i = .some p.1 ∧ val v i = .some p.2}

/-- The tuples of values that the drefs `w` take together in a row of `I`; a row where some `wₖ`
is no individual contributes none, so these are read off the substate `I_{u₁≠★,…,uₙ≠★}`
([brasoveanu-2010] (33)). -/
def tuples (w : ι → R) (I : Set S) : Set (ι → E) :=
  {y | ∃ i ∈ I, ∀ k, val (w k) i = .some (y k)}

@[simp] theorem mem_value : x ∈ value u I ↔ ∃ i ∈ I, val u i = .some x := Iff.rfl

@[simp] theorem mem_tuples {y : ι → E} :
    y ∈ tuples w I ↔ ∃ i ∈ I, ∀ k, val (w k) i = .some (y k) :=
  Iff.rfl

theorem value_singleton_of_eq {i : S} (h : val u i = .some x) : value u {i} = {x} := by
  ext y
  simp [h, eq_comm]

theorem dep_singleton_of_eq {i : S} {x y : E} (hu : val u i = .some x) (hv : val v i = .some y) :
    dep u v {i} = {(x, y)} := by
  ext ⟨a, b⟩
  simp [dep, hu, hv, eq_comm]

theorem fst_mem_value_of_mem_dep {p : E × E} (h : p ∈ dep u v I) : p.1 ∈ value u I :=
  let ⟨i, hi, hu, _⟩ := h; ⟨i, hi, hu⟩

theorem snd_mem_value_of_mem_dep {p : E × E} (h : p ∈ dep u v I) : p.2 ∈ value v I :=
  let ⟨i, hi, _, hv⟩ := h; ⟨i, hi, hv⟩

theorem value_mono (h : I ⊆ J) : value u I ⊆ value u J :=
  fun _ ⟨i, hi, hx⟩ ↦ ⟨i, h hi, hx⟩

theorem value_union : value u (I ∪ J) = value u I ∪ value u J := by
  ext; simp [or_and_right, exists_or]

theorem value_eq_singleton (hI : I.Nonempty) (h : ∀ i ∈ I, val u i = .some x) :
    value u I = {x} := by
  ext y
  refine ⟨fun ⟨i, hi, hy⟩ ↦ Part.some_inj.1 (hy.symm.trans (h i hi)), ?_⟩
  rintro rfl
  exact let ⟨i, hi⟩ := hI; ⟨i, hi, h i hi⟩

theorem dep_mono (h : I ⊆ J) : dep u v I ⊆ dep u v J :=
  fun _ ⟨i, hi, hu, hv⟩ ↦ ⟨i, h hi, hu, hv⟩

@[simp] theorem tuples_union (w : ι → R) (I J : Set S) :
    tuples w (I ∪ J) = tuples w I ∪ tuples w J := by
  ext
  simp [or_and_right, exists_or]

theorem tuples_singleton_of_eq {i : S} {y : ι → E} (h : ∀ k, val (w k) i = .some (y k)) :
    tuples w {i} = {y} := by
  ext z; simp [h, funext_iff, eq_comm]

theorem tuples_vec1 (u : R) (I : Set S) : tuples ![u] I = (fun x ↦ ![x]) '' value u I := by
  ext y; simp [funext_iff]

theorem tuples_vec2 (u v : R) (I : Set S) :
    tuples ![u, v] I = (fun p ↦ ![p.1, p.2]) '' dep u v I := by
  ext y; simp [funext_iff, Fin.forall_fin_two, dep]

/-! ### The cumulative lift -/

section Cumul

variable {S : Type*} {D : Update S}

/-- The **cumulative lift** of an update relates two plural states when every row of the input has a
successor under the update among the rows of the output, and every row of the output a predecessor
among the rows of the input. It is Brasoveanu's lift ([brasoveanu-2010] (18)), and cumulation in the
sense of [beck-sauerland-2000]. -/
abbrev cumul (D : Update S) : Update (Set S) := hausdorffEntourage D

/-- The cumulative lift of an update that fixes `f` fixes the image of a plural state under `f`. -/
theorem _root_.DynamicSemantics.Update.Fixes.cumul {α : Type*} {f : S → α} (h : Fixes f D) :
    Fixes (f '' ·) (cumul D) := by
  rintro I J ⟨hI, hJ⟩
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun i hi ↦ ?_)
    (Set.image_subset_iff.2 fun j hj ↦ ?_)
  · obtain ⟨j, hj, hij⟩ := hI hi
    exact ⟨j, hj, (h hij).symm⟩
  · obtain ⟨i, hi, hij⟩ := hJ hj
    exact ⟨i, hi, h hij⟩

end Cumul

/-! ### Dref introduction and conditions -/

/-- Dref introduction `[u]` ([brasoveanu-2010] (18)): the cumulative lift of CDRT's random
assignment. -/
def intro (u : R) : Update (Set S) := cumul (randomAssign u)

theorem singleton_mem_intro (i : S) (u : R) (e : Part E) :
    {i} ~[intro u] {extend i u e} :=
  ⟨fun _ hi ↦ ⟨_, rfl, e, by rw [hi]⟩, fun _ hj ↦ ⟨i, rfl, e, by rw [hj]⟩⟩

/-- Pairing every row with every member of a non-empty set of new values, as [van-den-berg-1996] and
[nouwen-2003] introduce a dref, is one case of dref introduction. -/
theorem image2_mem_intro {X : Set E} (hX : X.Nonempty) :
    I ~[intro u] Set.image2 (fun i x ↦ extend i u (.some x)) I X :=
  let ⟨x, hx⟩ := hX
  ⟨fun i hi ↦ ⟨_, ⟨i, hi, x, hx, rfl⟩, _, rfl⟩, fun _ ⟨i, hi, x, _, h⟩ ↦ ⟨i, hi, .some x, h.symm⟩⟩

/-- The atomic condition `P{u₁, …, uₙ}` ([brasoveanu-2010] (30), (32), (34)) holds when some
row values every `wₖ` and the values in every such row satisfy `P`. -/
def atom (P : (ι → E) → Prop) (w : ι → R) : Condition (Set S) :=
  {I | (tuples w I).Nonempty ∧ ∀ y ∈ tuples w I, P y}

@[simp] theorem mem_atom {P : (ι → E) → Prop} :
    I ∈ atom P w ↔ (tuples w I).Nonempty ∧ ∀ y ∈ tuples w I, P y :=
  Iff.rfl

theorem supClosed_atom (P : (ι → E) → Prop) (w : ι → R) : SupClosed (atom P w : Set (Set S)) :=
  fun _ ⟨hI, hP⟩ _ ⟨_, hQ⟩ ↦ ⟨by simpa using Or.inl hI,
    by simpa using fun y h ↦ h.elim (hP y) (hQ y)⟩

theorem singleton_mem_atom_iff {P : (ι → E) → Prop} {i : S} {y : ι → E}
    (h : ∀ k, val (w k) i = .some (y k)) : {i} ∈ atom P w ↔ P y := by
  simp [tuples_singleton_of_eq h]

theorem mem_atom_vec1 {P : (Fin 1 → E) → Prop} :
    I ∈ atom P ![u] ↔ (value u I).Nonempty ∧ ∀ x ∈ value u I, P ![x] := by
  simp only [mem_atom, tuples_vec1, Set.image_nonempty, Set.forall_mem_image]

theorem mem_atom_vec2 {P : (Fin 2 → E) → Prop} :
    I ∈ atom P ![u, v] ↔ (dep u v I).Nonempty ∧ ∀ p ∈ dep u v I, P ![p.1, p.2] := by
  simp only [mem_atom, tuples_vec2, Set.image_nonempty, Set.forall_mem_image]

/-- Singular number `sing(u)` ([brasoveanu-2010] (39)) holds when `u` has exactly one value. -/
def sing (u : R) : Condition (Set S) := {I | ∃ x, value u I = {x}}

/-! ### Preservation -/

/-- An update preserves the drefs `w` when its inputs and outputs have the same columns for
them: the rows of the two states, restricted to `w`, are the same set. -/
def Preserves (w : ι → R) (D : Update (Set S)) : Prop :=
  Fixes (fun I ↦ (fun i k ↦ val (w k) i) '' I) D

theorem Preserves.image_eq (h : Preserves w D) (hIJ : I ~[D] J) :
    (fun i k ↦ val (w k) i) '' I = (fun i k ↦ val (w k) i) '' J :=
  h hIJ

theorem Preserves.exists_of_mem (h : Preserves w D) (hIJ : I ~[D] J) {j : S} (hj : j ∈ J) :
    ∃ i ∈ I, ∀ k, val (w k) i = val (w k) j :=
  let ⟨i, hi, hij⟩ := (h.image_eq hIJ ▸ Set.mem_image_of_mem _ hj : _ ∈ _ '' I)
  ⟨i, hi, congrFun hij⟩

theorem Preserves.value_eq (h : Preserves ![v] D) (hIJ : I ~[D] J) : value v J = value v I := by
  ext x
  simpa [funext_iff] using (Set.ext_iff.1 (h.image_eq hIJ) ![.some x]).symm

theorem Preserves.comp (h₁ : Preserves w D) (h₂ : Preserves w D') : Preserves w (D ○ D') :=
  Fixes.comp h₁ h₂

theorem preserves_test (w : ι → R) (C : Condition (Set S)) : Preserves w (test C) :=
  fixes_test _ C

theorem preserves_cumul {D : Update S} (h : ∀ k, Fixes (val (w k)) D) :
    Preserves w (cumul D) :=
  (fixes_pi_iff.2 h).cumul

theorem preserves_intro (h : ∀ k, w k ≠ u) : Preserves w (intro u : Update (Set S)) :=
  preserves_cumul fun k ↦ fixes_randomAssign_of_ne (h k)

theorem value_intro_of_ne (h : v ≠ u) (hIJ : I ~[intro u] J) : value v J = value v I :=
  (preserves_intro (w := ![v]) (Fin.forall_fin_one.2 h)).value_eq hIJ

/-! ### Cells and the dummy ★ -/

/-- The rows of `I` where `u` holds `e`, `I_{u=e}` ([brasoveanu-2010] (71)); at `e = ★` the rows
where `u` has no value. -/
def cell (u : R) (e : Part E) (I : Set S) : Set S := {i ∈ I | val u i = e}

/-- The rows of `I` where `u` has a value, the non-dummy substate `I_{u≠★}`
([brasoveanu-2010] (29)). -/
def nonDummy (u : R) (I : Set S) : Set S := {i ∈ I | (val u i).Dom}

@[simp] theorem mem_cell {e : Part E} {i : S} : i ∈ cell u e I ↔ i ∈ I ∧ val u i = e := Iff.rfl

@[simp] theorem mem_nonDummy {i : S} : i ∈ nonDummy u I ↔ i ∈ I ∧ (val u i).Dom := Iff.rfl

theorem cell_some_eq_empty (h : x ∉ value u I) : cell u (.some x) I = ∅ :=
  Set.eq_empty_of_forall_notMem fun i hi ↦ h ⟨i, hi⟩

theorem eq_of_forall_cell_eq (h : ∀ e, cell u e I = cell u e J) : I = J :=
  Set.ext fun i ↦ by simpa using Set.ext_iff.1 (h (val u i)) i

theorem cell_bot_union_biUnion_cell (u : R) (I : Set S) :
    cell u ⊥ I ∪ ⋃ x ∈ value u I, cell u (.some x) I = I := by
  ext i
  simp only [Set.mem_union, mem_cell, Set.mem_iUnion, mem_value, exists_prop]
  refine ⟨by rintro (⟨hi, -⟩ | ⟨x, -, hi, -⟩) <;> exact hi, fun hi ↦ ?_⟩
  rcases eq_or_ne (val u i) ⊥ with h | h
  · exact .inl ⟨hi, h⟩
  · obtain ⟨x, hx⟩ := Part.ne_bot_iff_exists.1 h
    exact .inr ⟨x, ⟨i, hi, hx⟩, hi, hx⟩

theorem value_cell (h : x ∈ value u I) : value u (cell u (.some x) I) = {x} :=
  let ⟨i, hi, hx⟩ := h
  value_eq_singleton ⟨i, hi, hx⟩ fun _ hj ↦ hj.2

theorem cell_union {e : Part E} : cell u e (I ∪ J) = cell u e I ∪ cell u e J := by
  ext; simp [or_and_right]

theorem cell_eq_self {e : Part E} (h : ∀ i ∈ I, val u i = e) : cell u e I = I :=
  Set.ext fun i ↦ ⟨And.left, fun hi ↦ ⟨hi, h i hi⟩⟩

theorem cell_eq_empty {e : Part E} (h : ∀ i ∈ I, val u i ≠ e) : cell u e I = ∅ :=
  Set.eq_empty_of_forall_notMem fun i hi ↦ h i hi.1 hi.2

theorem cell_bot_eq_self (h : value u I = ∅) : cell u ⊥ I = I :=
  cell_eq_self fun i hi ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := Part.ne_bot_iff_exists.1 hne
    exact Set.notMem_empty x (h ▸ ⟨i, hi, hx⟩)

@[simp] theorem value_nonDummy : value u (nonDummy u I) = value u I :=
  Set.ext fun _ ↦ ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi.1, h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨i, ⟨hi, h ▸ Part.some_dom _⟩, h⟩⟩

@[simp] theorem cell_some_nonDummy : cell u (.some x) (nonDummy u I) = cell u (.some x) I :=
  Set.ext fun _ ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ Part.some_dom _⟩, h.2⟩⟩

theorem nonDummy_mono (h : I ⊆ J) : nonDummy u I ⊆ nonDummy u J :=
  fun _ hi ↦ ⟨h hi.1, hi.2⟩

theorem nonDummy_nonempty_iff : (nonDummy u I).Nonempty ↔ (value u I).Nonempty := by
  refine ⟨fun ⟨i, hi, hne⟩ ↦ ?_, fun ⟨x, i, hi, hx⟩ ↦ ⟨i, hi, hx ▸ Part.some_dom _⟩⟩
  obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hne
  exact ⟨x, i, hi, Part.eq_some_iff.2 hx⟩

theorem tuples_singleton_of_eq_bot {i : S} (k : ι) (h : val (w k) i = ⊥) :
    tuples w {i} = (∅ : Set (ι → E)) :=
  Set.eq_empty_of_forall_notMem fun _ hy ↦ by simp_all

end

end DynamicSemantics.Plural
