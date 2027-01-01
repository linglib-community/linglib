module

public import Linglib.Semantics.Quantifier.Continuation
public import Linglib.Semantics.Quantifier.Counting
public import Linglib.Semantics.Quantifier.Individual
public import Linglib.Semantics.Quantifier.Witness
public import Linglib.Semantics.Reference.ChoiceFunction
public import Linglib.Semantics.Composition.Basic
public import Linglib.Syntax.Tree.ConstituentStructure
public import Linglib.Semantics.Composition.Sorts
public import Linglib.Semantics.Coordination.Collective
public import Linglib.Semantics.Coordination.Conjoinable
public import Linglib.Semantics.Composition.PredicateAbstraction
public import Linglib.Syntax.Command.RoseTree
public import Linglib.Languages.English.Coordination
public import Linglib.Data.Examples.Champollion2016b
public import Mathlib.Data.Set.Card

/-!
# Champollion (2016): Ten Men and Women Got Married Today: Noun Coordination and the Intersective Theory of Conjunction

Noun coordination has collective readings, as in *ten men and women got married*, and Champollion
derives them from the intersective *and*. A raised noun is a quantifier over pluralities, and
*Minimization* keeps its minimal witness sets, which for the meet of two raised nouns are the
singletons of their common members and the pairs of a member of one alone with a member of the
other alone. For disjoint nouns these are the sets that the collective *and* of Heycock and
Zamparelli gives. With *Choice Closure* above Minimization, *a doctor and lawyer met* holds of any
doctor–lawyer pair and *ten men and women got married* of ten-person man–woman mixtures; above *no*
it gives a reading the constraint on its scope excludes. *Or* is never collective, *every* gives
*and* and *or* one reading, and the collective entry overgenerates on conjuncts that are not upward
entailing.

Two results are not in the paper. A distributive predicate does not see Minimization, so that
*a man and woman had a beer* has its truth conditions for any two nouns. *Every* with Minimization
quantifies over both nouns exactly when neither is properly contained in the other, and with Choice
Closure above Minimization it does so for any two nonempty nouns.

## Implementation notes

* A plurality is a `Set E` and a property of pluralities a `Quantifier E`. Existential Raising is
  *a* (`Quantifier.Det.some`) at the type of its argument, Minimization is `Minimal`, Choice Raising
  the Montague lift `Quantifier.individual` of the chosen member, Distributive Choice Raising
  *every* on the chosen plurality, and Predicate Distributivity `𝒫 S \ {∅}`.
* The logical forms are trees interpreted by Functional Application under a typing of the indices.
  *A*, *no*, *every*, *and*, and *or* each have one entry, typed by a parameter, and Choice Closure
  one for each of the two types at which the paper uses (48), over choice functions on the type it
  binds. Their totality turns the definedness condition `N ≠ ∅` of Choice Raising into a hypothesis.
* Heycock and Zamparelli's common nouns denote sets of singletons. Their counterexamples are stated
  for the individuals those singletons contain, which the singleton map carries over since it
  preserves unions.
* The reading of *every linguist and philosopher* about all linguists and all philosophers has
  Choice Raising for its Raising step, as *a doctor and lawyer* does, since the nouns overlap.

* The paper's judgments are tested in four ways: the readings of a sentence against the constraint
  on Choice Closure, its truth in a context against the logical forms and the two entries for
  *and*, its acceptability with *met* against the size of the pluralities its subject holds of, and
  inferences against entailment between logical forms.

## TODO

The split scope of indefinite numerals and Winter's pair semantics are not formalized. The examples
of *five men and women* about ten and about five people are not among the data, and the inference
from *John and every person in this room shook hands* has no logical form here.

## References

* [champollion-2016b]
* [partee-rooth-1983]
* [winter-2001b]
* [heycock-zamparelli-2005]
* [bergmann-1982]
* [barwise-cooper-1981]
-/

@[expose] public section

namespace Champollion2016b

open Quantifier Set SetFamily

variable {E : Type*}

/-- **Determiner Fitting** (92) applies a determiner of individuals to the union of a property
of pluralities and to the union of its meet with the scope. -/
def determinerFitting (D : Det E) (A B : Set (Set E)) : Prop := D (⋃₀ A) (⋃₀ (A ∩ B))

/-! ### Raised nouns and Minimization -/

-- (78), (79)
theorem every_iff_mem_powerset {M P : Set E} (h : M.Nonempty) :
    Det.every M P ↔ M ∈ 𝒫 P \ {∅} :=
  (and_iff_left h.ne_empty).symm

theorem image_singleton_sups (N N' : Set E) :
    (fun x ↦ ({x} : Set E)) '' N ⊻ (fun x ↦ ({x} : Set E)) '' N' =
      {P | ∃ x ∈ N, ∃ y ∈ N', P = {x, y}} := by
  ext P
  simp only [mem_sups, exists_mem_image, singleton_union, eq_comm]
  rfl

-- p. 580
theorem minimal_some_inf_some_iff {N N' P : Set E} :
    Minimal (Det.some N ⊓ Det.some N') P ↔
      (∃ x ∈ N ∩ N', P = {x}) ∨ ∃ x ∈ N \ N', ∃ y ∈ N' \ N, P = {x, y} := by
  show Minimal (· ∈ {Q | Det.some N Q} ∩ {Q | Det.some N' Q}) P ↔ _
  rw [Det.setOf_some_eq_upperClosure, Det.setOf_some_eq_upperClosure,
    Set.minimal_mem_upperClosure_inter_iff, image_singleton_sups]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hx, y, hy, rfl⟩, hmin⟩
    by_cases hxN' : x ∈ N'
    · exact Or.inl ⟨x, ⟨hx, hxN'⟩, (hmin (y := {x}) ⟨x, hx, x, hxN', (pair_eq_singleton x).symm⟩
        (singleton_subset_iff.2 (mem_insert x _))).antisymm
        (singleton_subset_iff.2 (mem_insert x _))⟩
    by_cases hyN : y ∈ N
    · exact Or.inl ⟨y, ⟨hyN, hy⟩, (hmin (y := {y}) ⟨y, hyN, y, hy, (pair_eq_singleton y).symm⟩
        (singleton_subset_iff.2 (mem_insert_of_mem x rfl))).antisymm
        (singleton_subset_iff.2 (mem_insert_of_mem x rfl))⟩
    exact Or.inr ⟨x, ⟨hx, hxN'⟩, y, ⟨hy, hyN⟩, rfl⟩
  · rintro (⟨x, ⟨hx, hx'⟩, rfl⟩ | ⟨x, ⟨hx, hxN'⟩, y, ⟨hy, hyN⟩, rfl⟩)
    · refine ⟨⟨x, hx, x, hx', (pair_eq_singleton x).symm⟩, ?_⟩
      rintro _ ⟨a, -, b, -, rfl⟩ hle
      obtain rfl : a = x := hle (mem_insert a {b})
      exact singleton_subset_iff.2 (mem_insert a {b})
    · refine ⟨⟨x, hx, y, hy, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩ hle
      obtain rfl : a = x := (hle (mem_insert a {b})).resolve_right fun h ↦ hyN (h ▸ ha)
      obtain rfl : b = y := (hle (mem_insert_of_mem a rfl)).resolve_left fun h ↦ hxN' (h ▸ hb)
      exact le_rfl

-- (10), (20)
theorem minimal_some_inf_some_iff_of_disjoint {N N' P : Set E} (h : Disjoint N N') :
    Minimal (Det.some N ⊓ Det.some N') P ↔ ∃ x ∈ N, ∃ y ∈ N', P = {x, y} := by
  rw [minimal_some_inf_some_iff, disjoint_iff_inter_eq_empty.mp h, sdiff_eq_left.mpr h,
    sdiff_eq_left.mpr h.symm]
  simp

-- (43)
theorem minimal_individual_inf_some_iff {N P : Set E} {j : E} (hj : j ∈ N) :
    Minimal (individual j ⊓ Det.some N) P ↔ P = {j} := by
  rw [← some_singleton, minimal_some_inf_some_iff]
  simp [hj]

-- (40)
theorem minimal_individual_inf_individual_iff {x y : E} {P : Set E} :
    Minimal (individual x ⊓ individual y) P ↔ P = {x, y} := by
  rw [individual_eq_every, individual_eq_every, ← Det.every_union, Det.minimal_every_iff,
    singleton_union]

-- (53)
theorem exists_minimal_individual_inf_individual_iff {N P : Set E} {j : E} (hN : N.Nonempty) :
    (∃ f : ChoiceFunction E, Minimal (individual j ⊓ individual (f N)) P) ↔
      ∃ x ∈ N, P = {j, x} := by
  simp only [minimal_individual_inf_individual_iff]
  exact ChoiceFunction.exists_apply_iff_of_nonempty hN fun x ↦ P = {j, x}

-- (57)
theorem exists₂_minimal_individual_inf_individual_iff {N N' P : Set E} (hN : N.Nonempty)
    (hN' : N'.Nonempty) :
    (∃ f₁ f₂ : ChoiceFunction E, Minimal (individual (f₁ N) ⊓ individual (f₂ N')) P) ↔
      ∃ x ∈ N, ∃ y ∈ N', P = {x, y} := by
  simp only [minimal_individual_inf_individual_iff]
  exact ChoiceFunction.exists₂_apply_iff hN hN' fun x y ↦ P = {x, y}

-- Not in the paper: a distributive predicate does not see Minimization.
theorem some_minimal_powerset_iff {N N' V : Set E} :
    Det.some {P | Minimal (Det.some N ⊓ Det.some N') P} (𝒫 V \ {∅}) ↔
      Det.some N V ∧ Det.some N' V := by
  refine ⟨fun ⟨P, hP, hV, _⟩ ↦ ⟨hP.prop.1.mono (inter_subset_inter_right _ hV),
    hP.prop.2.mono (inter_subset_inter_right _ hV)⟩, ?_⟩
  rintro ⟨⟨x, hx, hxV⟩, y, hy, hyV⟩
  by_cases hx' : x ∈ N'
  · exact ⟨{x}, minimal_some_inf_some_iff.2 (.inl ⟨x, ⟨hx, hx'⟩, rfl⟩),
      singleton_subset_iff.2 hxV, (singleton_nonempty x).ne_empty⟩
  by_cases hy' : y ∈ N
  · exact ⟨{y}, minimal_some_inf_some_iff.2 (.inl ⟨y, ⟨hy', hy⟩, rfl⟩),
      singleton_subset_iff.2 hyV, (singleton_nonempty y).ne_empty⟩
  exact ⟨{x, y}, minimal_some_inf_some_iff.2 (.inr ⟨x, ⟨hx, hx'⟩, y, ⟨hy, hy'⟩, rfl⟩),
    pair_subset hxV hyV, (insert_nonempty x _).ne_empty⟩

theorem sUnion_singletons (N : Set E) : ⋃₀ {P | ∃ x ∈ N, P = {x}} = N := by
  ext z
  simp

theorem sUnion_pairs {N N' : Set E} (hN : N.Nonempty) (hN' : N'.Nonempty) :
    ⋃₀ {P | ∃ x ∈ N, ∃ y ∈ N', P = {x, y}} = N ∪ N' := by
  obtain ⟨x₀, hx₀⟩ := hN
  obtain ⟨y₀, hy₀⟩ := hN'
  refine Subset.antisymm ?_ (union_subset (fun z hz ↦ ⟨_, ⟨z, hz, y₀, hy₀, rfl⟩, mem_insert z _⟩)
    fun z hz ↦ ⟨_, ⟨x₀, hx₀, z, hz, rfl⟩, mem_insert_of_mem x₀ rfl⟩)
  rintro z ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl | rfl⟩
  exacts [.inl hx, .inr hy]

theorem inter_subset_sUnion_minimal {N N' : Set E} :
    N ∩ N' ⊆ ⋃₀ {P | Minimal (Det.some N ⊓ Det.some N') P} :=
  fun x hx ↦ ⟨{x}, minimal_some_inf_some_iff.2 (.inl ⟨x, hx, rfl⟩), rfl⟩

theorem sUnion_minimal_eq_union_iff {N N' : Set E} :
    ⋃₀ {P | Minimal (Det.some N ⊓ Det.some N') P} = N ∪ N' ↔ (N ⊆ N' ↔ N' ⊆ N) := by
  simp only [minimal_some_inf_some_iff]
  refine ⟨fun h ↦ ⟨fun hs y hy ↦ ?_, fun hs y hy ↦ ?_⟩, fun h ↦ Subset.antisymm ?_ fun z hz ↦ ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩ | ⟨x, hx, -⟩, hyP⟩ := h.symm.subset (.inr hy)
    exacts [hyP ▸ hx.1, (hx.2 (hs hx.1)).elim]
  · obtain ⟨_, ⟨x, hx, rfl⟩ | ⟨_, _, z, hz, -⟩, hyP⟩ := h.symm.subset (.inl hy)
    exacts [hyP ▸ hx.2, (hz.2 (hs hz.1)).elim]
  · rintro z ⟨_, ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, rfl⟩, hz⟩
    · exact .inl (hz ▸ hx.1)
    · rcases hz with rfl | rfl
      exacts [.inl hx.1, .inr hy.1]
  · by_cases hb : z ∈ N ∩ N'
    · exact ⟨{z}, .inl ⟨z, hb, rfl⟩, rfl⟩
    rcases hz with hz | hz
    · have hzN' : z ∉ N' := fun h ↦ hb ⟨hz, h⟩
      obtain ⟨y, hy⟩ := not_subset.1 fun hs ↦ hzN' (h.2 hs hz)
      exact ⟨_, .inr ⟨z, ⟨hz, hzN'⟩, y, hy, rfl⟩, mem_insert z _⟩
    · have hzN : z ∉ N := fun h ↦ hb ⟨h, hz⟩
      obtain ⟨x, hx⟩ := not_subset.1 fun hs ↦ hzN (h.1 hs hz)
      exact ⟨_, .inr ⟨x, hx, z, ⟨hz, hzN⟩, rfl⟩, mem_insert_of_mem x rfl⟩

/-! ### Plurals -/

-- p. 592
theorem mem_sups_powerset_iff {N N' P : Set E} :
    P ∈ (𝒫 N \ {∅}) ⊻ (𝒫 N' \ {∅}) ↔
      P ⊆ N ∪ N' ∧ (P ∩ N).Nonempty ∧ (P ∩ N').Nonempty := by
  simp only [mem_sups, mem_sdiff, mem_powerset_iff, mem_singleton_iff,
    ← not_nonempty_iff_eq_empty, not_not]
  constructor
  · rintro ⟨M, ⟨hMN, x, hx⟩, W, ⟨hWN', y, hy⟩, rfl⟩
    exact ⟨union_subset_union hMN hWN', ⟨x, Or.inl hx, hMN hx⟩, ⟨y, Or.inr hy, hWN' hy⟩⟩
  · rintro ⟨hP, hPN, hPN'⟩
    refine ⟨P ∩ N, ⟨inter_subset_right, hPN⟩, P ∩ N', ⟨inter_subset_right, hPN'⟩, ?_⟩
    exact (inter_union_distrib_left P N N').symm.trans (inter_eq_left.2 hP)

-- (68): nouns raised to take the determiner and intersected; *five men and women* is ten people
theorem ncard_inter_union_of_exactly {N N' P : Set E} (h : Disjoint N N') {n : ℕ} (hn : n ≠ 0)
    (hP : (Function.eval N ⊓ Function.eval N' : Det E → Quantifier E) (Det.exactly n) P) :
    (P ∩ (N ∪ N')).ncard = n + n := by
  have h₁ : (P ∩ N).ncard = n := by rw [inter_comm]; exact hP.1
  have h₂ : (P ∩ N').ncard = n := by rw [inter_comm]; exact hP.2
  rw [inter_union_distrib_left, ncard_union_eq (h.mono inter_subset_right inter_subset_right)
    (finite_of_ncard_ne_zero (h₁ ▸ hn)) (finite_of_ncard_ne_zero (h₂ ▸ hn)), h₁, h₂]

-- (75), (76)
theorem ncard_le_two_of_minimal_some_inf_some {N N' P : Set E}
    (hP : Minimal (Det.some N ⊓ Det.some N') P) : P.ncard ≤ 2 := by
  rcases minimal_some_inf_some_iff.1 hP with ⟨x, -, rfl⟩ | ⟨x, -, y, -, rfl⟩
  · simp
  · exact (ncard_insert_le x {y}).trans (by simp)

-- (80)
theorem exists₂_minimal_every_inf_every_iff {N N' : Set (Set E)} {P : Set E}
    (hN : N.Nonempty) (hN' : N'.Nonempty) :
    (∃ f₁ f₂ : ChoiceFunction (Set E), Minimal (Det.every (f₁ N) ⊓ Det.every (f₂ N')) P) ↔
      P ∈ N ⊻ N' := by
  simp only [← Det.every_union, Det.minimal_every_iff, mem_sups]
  exact (ChoiceFunction.exists₂_apply_iff hN hN' fun M W ↦ P = M ∪ W).trans <|
    exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ eq_comm

/-! ### *Or* and Determiner Fitting -/

/-- Minimization after Existential Raising of a disjunction keeps only singletons, so *or* is
never collective (§6.2). -/
theorem minimal_some_sup_some_iff {N N' P : Set E} :
    Minimal (Det.some N ⊔ Det.some N') P ↔ ∃ x ∈ N ∪ N', P = {x} := by
  rw [← Det.some_union, Det.minimal_some_iff]

-- p. 604
theorem determinerFitting_some_iff {A B : Set (Set E)} (hB : ∅ ∉ B) :
    determinerFitting Det.some A B ↔ Det.some A B := by
  refine ⟨fun ⟨_, _, P, hP, _⟩ ↦ ⟨P, hP⟩, fun ⟨P, hA, hB'⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 fun h ↦ hB (h ▸ hB')
  exact ⟨x, ⟨P, hA, hx⟩, P, ⟨hA, hB'⟩, hx⟩

-- (94)
theorem determinerFitting_no_powerset_iff (N : Set E) (S : Set (Set E)) :
    determinerFitting Det.no (𝒫 N \ {∅}) S ↔ ¬ ∃ x ∈ N, ∃ P ∈ S, x ∈ P ∧ P ⊆ N := by
  refine ⟨fun h ⟨x, hx, P, hPS, hxP, hPN⟩ ↦ h ⟨{x}, ⟨singleton_subset_iff.2 hx,
    (singleton_nonempty x).ne_empty⟩, mem_singleton x⟩ ⟨P, ⟨⟨hPN, Set.Nonempty.ne_empty ⟨x, hxP⟩⟩,
    hPS⟩, hxP⟩, fun h x _ ⟨P, ⟨⟨hPN, _⟩, hPS⟩, hxP⟩ ↦ h ⟨x, hPN hxP, P, hPS, hxP, hPN⟩⟩

theorem determinerFitting_every_powerset_iff (A : Set (Set E)) (V : Set E) :
    determinerFitting Det.every A (𝒫 V \ {∅}) ↔ Det.every (⋃₀ A) V :=
  ⟨fun h _ hz ↦ let ⟨_, ⟨_, hP, _⟩, hzP⟩ := h hz; hP hzP, fun h z ⟨P, hP, hz⟩ ↦
    ⟨P, ⟨hP, fun _ hw ↦ h ⟨P, hP, hw⟩, Set.Nonempty.ne_empty ⟨z, hz⟩⟩, hz⟩⟩

-- p. 562: for an upward entailing determiner, the intersective reading entails the collective one
theorem determinerFitting_of_inter {D : Det E} (hC : D.Conservative) (hR : D.RestrictorMonotone)
    (hS : D.ScopeMonotone) {N N' V : Set E} (h : D (N ∩ N') V) :
    determinerFitting D {P | Minimal (Det.some N ⊓ Det.some N') P} (𝒫 V \ {∅}) :=
  have hsub : N ∩ N' ∩ V ⊆
      ⋃₀ ({P | Minimal (Det.some N ⊓ Det.some N') P} ∩ (𝒫 V \ {∅})) := fun x hx ↦
    ⟨{x}, ⟨minimal_some_inf_some_iff.2 (.inl ⟨x, hx.1, rfl⟩), singleton_subset_iff.2 hx.2,
      (singleton_nonempty x).ne_empty⟩, rfl⟩
  hR _ inter_subset_sUnion_minimal (hS _ hsub ((hC _ _).1 h))

-- p. 562: for a determiner downward entailing in its restrictor, as *every*, it is the opposite
theorem inter_of_determinerFitting {D : Det E} (hR : D.RestrictorAntitone) (hS : D.ScopeMonotone)
    {N N' V : Set E}
    (h : determinerFitting D {P | Minimal (Det.some N ⊓ Det.some N') P} (𝒫 V \ {∅})) :
    D (N ∩ N') V :=
  have hsub : ⋃₀ ({P | Minimal (Det.some N ⊓ Det.some N') P} ∩ (𝒫 V \ {∅})) ⊆ V :=
    fun _ ⟨_, ⟨_, hP, _⟩, hx⟩ ↦ hP hx
  hS _ hsub (hR _ inter_subset_sUnion_minimal h)

/-! ### Logical forms

Functional Application and abstraction interpret the paper's logical forms, written in labelled
brackets, and the theorems below give the truth conditions of each. -/

section LogicalForms

open Interpreter PhraseStructure Tree English.Coordination

variable {E : Type} {N N' V : Set E} {R S : Set (Set E)}

open Interpreter.Ty (e et ett)

/-- The domains of the model: the entities `E`. -/
abbrev domains (E : Type) : Domains := { entity := E }

/-- The words of the logical forms: two nouns, a predicate of individuals, a relative clause and
a verb phrase that are predicates of pluralities, the numerals, and the overt and silent
operators, those the paper uses at several types typed by a parameter. -/
inductive Word where
  | noun₁ | noun₂ | atom | relative | vp
  | numeral (n : ℕ)
  | a (σ : Ty Base) | no (σ : Ty Base) | every (σ : Ty Base) | and (τ : Ty Base) | or (τ : Ty Base)
  | dfit | min | cr | dcr | pdist
  | choiceClosure (σ : Ty Base) | choiceClosureSentence (σ : Ty Base)
  deriving DecidableEq

/-- The type of an index: `1` and `2` range over choice functions on individuals, the others over
choice functions on pluralities. -/
def indexTy (n : ℕ) : Ty Base := if n ≤ 2 then et ⇒ e else ett ⇒ et

/-- The denotations, over two nouns `N`, `N'`, a predicate `V` of individuals and predicates `R`
and `S` of pluralities: the numerals (70), *a* (23), *no*, and *every* at the type `σ` of what
they quantify over, the coordinators at a conjoinable type, Determiner Fitting (92), Minimization
(19), Choice Raising (46), Distributive Choice Raising (78), Predicate Distributivity (27), and
Choice Closure over choice functions on `σ`, at a property of pluralities (49) and at a sentence
(50). -/
noncomputable def lex (N N' V : Set E) (R S : Set (Set E)) : Word →
    Option (Σ a : Ty Base, a.Dom (domains E).Dom)
  | .noun₁ => some ⟨et, (· ∈ N)⟩
  | .noun₂ => some ⟨et, (· ∈ N')⟩
  | .atom => some ⟨et, (· ∈ V)⟩
  | .relative => some ⟨ett, toCont (· ∈ R)⟩
  | .vp => some ⟨ett, toCont (· ∈ S)⟩
  | .numeral n => some ⟨ett, toCont fun P : Set E ↦ P.ncard = n⟩
  | .a σ => some ⟨(σ ⇒ .t) ⇒ (σ ⇒ .t) ⇒ .t,
      fun A ↦ toCont (Det.some {x : σ.Dom (domains E).Dom | A x})⟩
  | .no σ => some ⟨(σ ⇒ .t) ⇒ (σ ⇒ .t) ⇒ .t,
      fun A ↦ toCont (Det.no {x : σ.Dom (domains E).Dom | A x})⟩
  | .every σ => some ⟨(σ ⇒ .t) ⇒ (σ ⇒ .t) ⇒ .t,
      fun A ↦ toCont (Det.every {x : σ.Dom (domains E).Dom | A x})⟩
  | .and τ => if h : τ.Conjoinable then some (and_.role.reading τ h) else none
  | .or τ => if h : τ.Conjoinable then some (or_.role.reading τ h) else none
  | .dfit => some ⟨(et ⇒ ett) ⇒ ett ⇒ ett ⇒ .t, fun D A B ↦
      determinerFitting (fun X ↦ toCont.symm (D (· ∈ X))) {P | A (· ∈ P)} {P | B (· ∈ P)}⟩
  | .min => some ⟨ett ⇒ ett, fun Q ↦ toCont (Minimal (toCont.symm Q))⟩
  | .cr => some ⟨(et ⇒ e) ⇒ et ⇒ ett, fun f N ↦ toCont (individual (f N))⟩
  | .dcr => some ⟨(ett ⇒ et) ⇒ ett ⇒ ett, fun f N ↦ toCont (Det.every {x | f N x})⟩
  | .pdist => some ⟨et ⇒ ett, fun P ↦ toCont (· ∈ 𝒫 {x | P x} \ {∅})⟩
  | .choiceClosure σ => some ⟨(((σ ⇒ .t) ⇒ σ) ⇒ ett) ⇒ ett,
      fun (A : ((σ.Dom (domains E).Dom → Prop) → σ.Dom (domains E).Dom) → (E → Prop) → Prop) P ↦
        ∃ f : ChoiceFunction (σ.Dom (domains E).Dom), A (fun X ↦ f {x | X x}) P⟩
  | .choiceClosureSentence σ => some ⟨(((σ ⇒ .t) ⇒ σ) ⇒ .t) ⇒ .t,
      fun (A : ((σ.Dom (domains E).Dom → Prop) → σ.Dom (domains E).Dom) → Prop) ↦
        ∃ f : ChoiceFunction (σ.Dom (domains E).Dom), A fun X ↦ f {x | X x}⟩

/-- The rules: Functional Application, Predicate Modification, which intersects two properties
of pluralities, and abstraction over an index. -/
abbrev rules : Interpreter ((application.sum predicateModification).withAbstraction
    indexTy) Node :=
  (typeDriven (application.sum predicateModification)).withAbstraction indexTy

/-- A logical form holds, under an assignment of choice functions to the indices, when it
denotes a truth value that is true. -/
def Holds (N N' V : Set E) (R S : Set (Set E)) (g : ∀ n, (indexTy n).Dom (domains E).Dom)
    (t : Tree Unit Word) : Prop :=
  ∃ s ∈ t.toConstituentStructure?, ∃ p, rules.values
    (ManySorted.Language.withAbstraction.structure (Assignments.total (domains E).Dom indexTy))
    (W := fun a ↦ (∀ n, (indexTy n).Dom (domains E).Dom) → a.Dom (domains E).Dom) id (fun
      | .inl w => (lex N N' V R S w).toList.map fun d ↦ ⟨d.1, fun _ ↦ d.2⟩
      | .inr n => [⟨indexTy n, fun g ↦ g n⟩]) s = [⟨.t, p⟩] ∧ p g

attribute [local simp] Holds Tree.toConstituentStructure? lex indexTy Ty.Conjoinable
  Coordinator.Role.reading_conjunctive Coordinator.Role.reading_disjunctive and_ or_
  Interpreter.withAbstraction typeDriven ManySorted.Language.LocallyFinite.unaryRules
  ManySorted.Language.LocallyFinite.binaryRules Assignments.total

/-- `[[a noun₁] [c [a noun₂]]]`: Existential Raising of each noun, coordinated by `c`. -/
def raised (c : Word) : Tree Unit Word := tree% [[⟨.a e⟩ noun₁] [⟨c⟩ [⟨.a e⟩ noun₂]]]

/-- `[[CR t₁] noun₁] [and [[CR t₂] noun₂]]`. -/
def crAnd : Tree Unit Word := tree% [[[cr (.tr 1)] noun₁] [⟨.and ett⟩ [[cr (.tr 2)] noun₂]]]

/-- `[[DCR t₃] X] [and [[DCR t₄] Y]]`. -/
def dcrAnd (X Y : Tree Unit Word) : Tree Unit Word :=
  tree% [[[dcr (.tr 3)] (X)] [⟨.and ett⟩ [[dcr (.tr 4)] (Y)]]]

/-- `[PDIST w]`, the plural of `w` (72). -/
def plural (w : Word) : Tree Unit Word := tree% [pdist ⟨w⟩]

/-- `[∃₁ [λ₁ [∃₂ [λ₂ [MIN [[CR t₁] noun₁] [and [[CR t₂] noun₂]]]]]]]`. -/
def closedAbove : Tree Unit Word :=
  tree% [⟨.choiceClosure e⟩ [λ 1 [⟨.choiceClosure e⟩ [λ 2 [min (crAnd)]]]]]

/-- `[[[DFIT D] X] [PDIST atom]]`. -/
def fitted (D : Word) (X : Tree Unit Word) : Tree Unit Word :=
  tree% [[[dfit ⟨D⟩] (X)] (plural .atom)]

/-- The LF (24) of the hydra *a man and woman who dated met*. -/
def lf24 : Tree Unit Word := tree% [[⟨.a et⟩ [[min (raised (.and ett))] relative]] vp]

/-- The LF (29) of *a man and woman had a beer*. -/
def lf29 : Tree Unit Word := tree% [[⟨.a et⟩ [min (raised (.and ett))]] (plural .atom)]

/-- The LF of (26) *a man had a beer and a woman had a beer*. -/
def lf26 : Tree Unit Word :=
  tree% [[[⟨.a e⟩ noun₁] atom] [⟨.and .t⟩ [[⟨.a e⟩ noun₂] atom]]]

/-- The LF (56) of *a doctor and lawyer met*. -/
def lf56 : Tree Unit Word := tree% [[⟨.a et⟩ (closedAbove)] vp]

/-- *A doctor and lawyer met* with each Choice Closure directly above its Choice Raising. -/
def lfLocal : Tree Unit Word :=
  tree% [[⟨.a et⟩ [min [[⟨.choiceClosure e⟩ [λ 1 [[cr (.tr 1)] noun₁]]]
    [⟨.and ett⟩ [⟨.choiceClosure e⟩ [λ 2 [[cr (.tr 2)] noun₂]]]]]]] vp]

/-- The LF of (60a) *no man and woman have a right …*, with Choice Closure below *no*. -/
def lf60 : Tree Unit Word := tree% [[⟨.no et⟩ (closedAbove)] vp]

/-- The LF (61), with Choice Closure above *no*. -/
def lf61 : Tree Unit Word :=
  tree% [⟨.choiceClosureSentence e⟩ [λ 1 [⟨.choiceClosureSentence e⟩ [λ 2
    [[⟨.no et⟩ [min (crAnd)]] vp]]]]]

/-- The LF (81) of *ten men and women got married today*. -/
def lf81 : Tree Unit Word :=
  tree% [[⟨.a et⟩ [⟨.numeral 10⟩ [⟨.choiceClosure et⟩ [λ 3 [⟨.choiceClosure et⟩
    [λ 4 [min (dcrAnd (plural .noun₁) (plural .noun₂))]]]]]]] vp]

/-- The LF (83a) of *two Americans and three Russians made an excellent basketball team*. -/
def lf83 : Tree Unit Word :=
  tree% [⟨.choiceClosureSentence et⟩ [λ 3 [⟨.choiceClosureSentence et⟩ [λ 4 [[⟨.a et⟩
    [min (dcrAnd (tree% [⟨.numeral 2⟩ (plural .noun₁)]) (tree% [⟨.numeral 3⟩ (plural .noun₂)]))]]
    vp]]]]]

/-- The LF (95a) of *every cat and dog is licensed*. -/
def lf95 : Tree Unit Word := fitted (.every e) (tree% [min (raised (.and ett))])

/-- The LF (96a) of *every cat or dog is licensed*. -/
def lf96 : Tree Unit Word := tree% [[⟨.every e⟩ [noun₁ [⟨.or et⟩ noun₂]]] atom]

/-- The LF of *every linguist and philosopher knows the Gödel Theorem* for its reading (107a). -/
def lf107a : Tree Unit Word := tree% [[⟨.every e⟩ [noun₁ [⟨.and et⟩ noun₂]]] atom]

/-- The LF of *every linguist and philosopher knows the Gödel Theorem* for its reading (107b). -/
def lf107b : Tree Unit Word := fitted (.every e) closedAbove

/-- The LF (97a) of *a cat and dog came running in*. -/
def lf97 : Tree Unit Word := fitted (.a e) (tree% [min (raised (.and ett))])

/-- The LF (98a) of *a cat or dog came running in*. -/
def lf98 : Tree Unit Word := tree% [[⟨.a e⟩ [noun₁ [⟨.or et⟩ noun₂]]] atom]

/-- The LF of *every cat or dog is licensed* described in the prose and in (99b). -/
def lf99 : Tree Unit Word := fitted (.every e) (tree% [min (raised (.or ett))])

/-- The LF as (99a) prints it, with Minimization under *or*. -/
def lf99Printed : Tree Unit Word :=
  fitted (.every e) (tree% [[min [⟨.a e⟩ noun₁]] [⟨.or ett⟩ [min [⟨.a e⟩ noun₂]]]])

/-- No Choice Closure in `t` takes scope over *no*, the constraint the paper draws from (59) and
(60). -/
def ClosureBelowNo (t : Tree Unit Word) : Prop :=
  ∀ p ∈ t.positionedTerminals, ∀ q ∈ t.positionedTerminals,
    (p.2.2 matches .choiceClosure _ | .choiceClosureSentence _) → (q.2.2 matches .no _) →
      ¬ t.CCommands p.1 q.1

instance : DecidablePred ClosureBelowNo := fun t ↦
  inferInstanceAs (Decidable (∀ p ∈ t.positionedTerminals, ∀ q ∈ t.positionedTerminals,
    (p.2.2 matches .choiceClosure _ | .choiceClosureSentence _) → (q.2.2 matches .no _) →
      ¬ t.CCommands p.1 q.1))

variable (g : ∀ n, (indexTy n).Dom (domains E).Dom)

set_option hygiene false in
/-- `⟦t⟧`: the logical form `t` holds in the model the variables `N N' V R S` give. -/
local notation "⟦" t "⟧" => Holds N N' V R S g t

private theorem some_setOf_iff {φ : Set E → Prop} (h : ∀ P, φ P ↔ ∃ x ∈ N, ∃ y ∈ N', P = {x, y})
    (B : Set (Set E)) : Det.some {P | φ P} B ↔ ∃ x ∈ N, ∃ y ∈ N', {x, y} ∈ B := by
  simp only [Det.some, Set.Nonempty, mem_inter_iff, mem_ofPred_eq, h]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, hB⟩
    exact ⟨x, hx, y, hy, hB⟩
  · rintro ⟨x, hx, y, hy, hB⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, hB⟩

private theorem toCont_some_toCont (A B : Quantifier E) :
    toCont (Det.some {P | toCont A P}) (toCont B) ↔ Det.some {P | A P} {P | B P} :=
  ⟨fun ⟨_, hA, hB⟩ ↦ ⟨_, hA, hB⟩, fun ⟨P, hA, hB⟩ ↦ ⟨(· ∈ P), hA, hB⟩⟩

private theorem toCont_no_toCont (A B : Quantifier E) :
    toCont (Det.no {P | toCont A P}) (toCont B) ↔ Det.no {P | A P} {P | B P} :=
  Det.no_iff_not_some.trans <| (toCont_some_toCont A B).not.trans Det.no_iff_not_some.symm

private theorem exists₂_apply_ofPred_iff {A B : Set (Set E)} (hA : A.Nonempty) (hB : B.Nonempty)
    (p : Set E → Set E → Prop) :
    (∃ f₁ f₂ : ChoiceFunction (E → Prop),
      p {x | f₁ {q | {x | q x} ∈ A} x} {x | f₂ {q | {x | q x} ∈ B} x}) ↔ ∃ M ∈ A, ∃ W ∈ B, p M W :=
  (ChoiceFunction.exists₂_apply_iff (A := {q | {x | q x} ∈ A}) (A' := {q | {x | q x} ∈ B})
    ⟨(· ∈ hA.some), hA.some_mem⟩ ⟨(· ∈ hB.some), hB.some_mem⟩ fun m w ↦ p {x | m x} {x | w x}).trans
    ⟨fun ⟨_, hm, _, hw, h⟩ ↦ ⟨_, hm, _, hw, h⟩,
      fun ⟨M, hM, W, hW, h⟩ ↦ ⟨(· ∈ M), hM, (· ∈ W), hW, h⟩⟩

private theorem determinerFitting_congr {D : Det E} {A A' : Set (Set E)} (h : ∀ P, P ∈ A ↔ P ∈ A')
    (B : Set (Set E)) : determinerFitting D A B ↔ determinerFitting D A' B := by
  rw [Set.ext h]

-- (21)–(24)
theorem holds_lf24 (h : Disjoint N N') : ⟦lf24⟧ ↔ ∃ x ∈ N, ∃ y ∈ N', {x, y} ∈ R ∧ {x, y} ∈ S := by
  simp [lf24, raised]
  refine (Set.ofPred_bijective.surjective.exists
    (p := fun P ↦ (Minimal (Det.some N ⊓ Det.some N') P ∧ P ∈ R) ∧ P ∈ S)).symm.trans ?_
  constructor
  · rintro ⟨P, ⟨hP, hR⟩, hS⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := (minimal_some_inf_some_iff_of_disjoint h).1 hP
    exact ⟨x, hx, y, hy, hR, hS⟩
  · rintro ⟨x, hx, y, hy, hR, hS⟩
    exact ⟨_, ⟨(minimal_some_inf_some_iff_of_disjoint h).2 ⟨x, hx, y, hy, rfl⟩, hR⟩, hS⟩

-- (26), (29)
theorem holds_lf29 : ⟦lf29⟧ ↔ Det.some N V ∧ Det.some N' V := by
  simp [lf29, raised, plural, -ne_empty_iff_nonempty]
  exact (toCont_some_toCont _ _).trans some_minimal_powerset_iff

-- (26)
theorem holds_lf26 : ⟦lf26⟧ ↔ Det.some N V ∧ Det.some N' V := by
  simp [lf26]
  rfl

/-- With Choice Closure above Minimization, *a doctor and lawyer met* (56) holds when a doctor and
a lawyer met, whatever professions they share (58). -/
theorem holds_lf56 (hN : N.Nonempty) (hN' : N'.Nonempty) :
    ⟦lf56⟧ ↔ ∃ x ∈ N, ∃ y ∈ N', {x, y} ∈ S := by
  simp [lf56, closedAbove, crAnd, -toCont_individual]
  exact (toCont_some_toCont _ _).trans
    (some_setOf_iff (fun _ ↦ exists₂_minimal_individual_inf_individual_iff hN hN') S)

-- p. 587
theorem holds_lfLocal (hN : N.Nonempty) (hN' : N'.Nonempty) :
    ⟦lfLocal⟧ ↔ Det.some {P | Minimal (Det.some N ⊓ Det.some N') P} S := by
  have h {N : Set E} (hN : N.Nonempty) :
      (fun Q ↦ ∃ f : ChoiceFunction E, individual (f N) Q) = Det.some N :=
    funext fun Q ↦ propext (ChoiceFunction.exists_apply_mem_iff hN)
  simp [lfLocal, -toCont_individual]
  refine (toCont_some_toCont _ _).trans ?_
  show Det.some {P | Minimal ((fun Q ↦ ∃ f : ChoiceFunction E, individual (f N) Q) ⊓
    fun Q ↦ ∃ f : ChoiceFunction E, individual (f N') Q) P} S ↔ _
  rw [h hN, h hN']

-- a doctor who is also a lawyer meets another lawyer
theorem holds_lf56_and_not_holds_lfLocal {x y : E} (hx : x ∈ N ∩ N') (hy : y ∈ N') (hxy : x ≠ y) :
    Holds N N' V R {{x, y}} g lf56 ∧
      ¬ Holds N N' V R {{x, y}} g lfLocal := by
  refine ⟨(holds_lf56 g ⟨x, hx.1⟩ ⟨y, hy⟩).2 ⟨x, hx.1, y, hy, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨P, hP, rfl⟩ := (holds_lfLocal g ⟨x, hx.1⟩ ⟨y, hy⟩).1 h
  rcases minimal_some_inf_some_iff.1 hP with ⟨z, -, hz⟩ | ⟨z, ⟨-, hzN'⟩, w, -, hzw⟩
  · have hx' : x ∈ ({z} : Set E) := hz ▸ mem_insert x {y}
    have hy' : y ∈ ({z} : Set E) := hz ▸ mem_insert_of_mem x rfl
    exact hxy (hx'.trans hy'.symm)
  · have hz : z ∈ ({x, y} : Set E) := hzw ▸ mem_insert z {w}
    rcases hz with rfl | rfl
    exacts [hzN' hx.2, hzN' hy]

-- (60a)
theorem holds_lf60 (hN : N.Nonempty) (hN' : N'.Nonempty) :
    ⟦lf60⟧ ↔ ∀ x ∈ N, ∀ y ∈ N', {x, y} ∉ S := by
  simp [lf60, closedAbove, crAnd, -toCont_individual]
  exact (toCont_no_toCont _ _).trans <| Det.no_iff_not_some.trans <| (not_congr (some_setOf_iff
    (fun _ ↦ exists₂_minimal_individual_inf_individual_iff hN hN') S)).trans (by simp)

-- (60b), (61)
theorem holds_lf61 (hN : N.Nonempty) (hN' : N'.Nonempty) :
    ⟦lf61⟧ ↔ ∃ x ∈ N, ∃ y ∈ N', {x, y} ∉ S := by
  have h (a b : E) : Det.no {P | Minimal (individual a ⊓ individual b) P} S ↔ {a, b} ∉ S := by
    rw [show {P | Minimal (individual a ⊓ individual b) P} = {{a, b}} from
      Set.ext fun _ ↦ minimal_individual_inf_individual_iff]
    exact ⟨fun h ↦ h rfl, fun h P (hP : P = {a, b}) ↦ hP ▸ h⟩
  simp [lf61, crAnd, -toCont_individual]
  exact (exists₂_congr fun (f₁ f₂ : ChoiceFunction E) ↦
    (toCont_no_toCont _ _).trans (h (f₁ N) (f₂ N'))).trans
    (ChoiceFunction.exists₂_apply_iff hN hN' fun a b ↦ {a, b} ∉ S)

-- p. 588
theorem closureBelowNo_lf60 : ClosureBelowNo lf60 := by decide

-- p. 588
theorem not_closureBelowNo_lf61 : ¬ ClosureBelowNo lf61 := by decide

/-- *Ten men and women got married today* (81) holds when ten people, at least one man and one
woman and nobody else, got married together. -/
theorem holds_lf81 (hN : N.Nonempty) (hN' : N'.Nonempty) :
    ⟦lf81⟧ ↔ ∃ P ∈ S, P.ncard = 10 ∧ P ⊆ N ∪ N' ∧ (P ∩ N).Nonempty ∧ (P ∩ N').Nonempty := by
  have hp (N : Set E) (hN : N.Nonempty) : (𝒫 N \ {∅} : Set (Set E)).Nonempty :=
    ⟨N, Subset.rfl, hN.ne_empty⟩
  have hmix (P : Set E) :=
    (exists₂_apply_ofPred_iff (hp N hN) (hp N' hN') fun M W ↦
      Minimal (Det.every M ⊓ Det.every W) P).trans <|
      (ChoiceFunction.exists₂_apply_iff (hp N hN) (hp N' hN') _).symm.trans
        (exists₂_minimal_every_inf_every_iff (hp N hN) (hp N' hN'))
  simp [lf81, dcrAnd, plural, -ne_empty_iff_nonempty]
  constructor
  · rintro ⟨P, ⟨h10, hP⟩, hS⟩
    exact ⟨_, hS, h10, mem_sups_powerset_iff.1 ((hmix _).1 hP)⟩
  · rintro ⟨P, hS, h10, hP⟩
    exact ⟨(· ∈ P), ⟨h10, (hmix P).2 (mem_sups_powerset_iff.2 hP)⟩, hS⟩

-- (83)
theorem holds_lf83 (hN : ∃ A ⊆ N, A.ncard = 2) (hN' : ∃ B ⊆ N', B.ncard = 3) :
    ⟦lf83⟧ ↔ ∃ A ⊆ N, ∃ B ⊆ N', A.ncard = 2 ∧ B.ncard = 3 ∧ A ∪ B ∈ S := by
  have h (a b : Set E) : Det.some {P | Minimal (Det.every a ⊓ Det.every b) P} S ↔ a ∪ b ∈ S := by
    rw [← Det.every_union, show {P | Minimal (Det.every (a ∪ b)) P} = {a ∪ b} from
      Set.ext fun _ ↦ Det.minimal_every_iff]
    exact ⟨fun ⟨_, (hP : _ = a ∪ b), hS⟩ ↦ hP ▸ hS, fun h ↦ ⟨_, rfl, h⟩⟩
  have hX {N : Set E} {n : ℕ} (hN : ∃ A ⊆ N, A.ncard = n) (hn : n ≠ 0) :
      ({P : Set E | P.ncard = n} ∩ (𝒫 N \ {∅}) : Set (Set E)).Nonempty := by
    obtain ⟨A, hA, hAn⟩ := hN
    refine ⟨A, hAn, hA, fun h ↦ hn ?_⟩
    rw [← hAn, show A = ∅ from h, ncard_empty]
  simp [lf83, dcrAnd, plural, -ne_empty_iff_nonempty]
  refine (exists₂_congr fun (f₁ f₂ : ChoiceFunction (E → Prop)) ↦
    (toCont_some_toCont _ _).trans (h _ _)).trans <|
    (exists₂_apply_ofPred_iff (hX hN two_ne_zero) (hX hN' three_ne_zero)
      fun M W ↦ M ∪ W ∈ S).trans ?_
  constructor
  · rintro ⟨A, ⟨hA2, hAN, -⟩, B, ⟨hB3, hBN', -⟩, hS⟩
    exact ⟨A, hAN, B, hBN', hA2, hB3, hS⟩
  · rintro ⟨A, hAN, B, hBN', hA2, hB3, hS⟩
    refine ⟨A, ⟨hA2, hAN, fun h ↦ ?_⟩, B, ⟨hB3, hBN', fun h ↦ ?_⟩, hS⟩
    · rw [show A = ∅ from h, ncard_empty] at hA2
      exact two_ne_zero hA2.symm
    · rw [show B = ∅ from h, ncard_empty] at hB3
      exact three_ne_zero hB3.symm

theorem holds_lf95_iff_every_sUnion :
    ⟦lf95⟧ ↔ Det.every (⋃₀ {P | Minimal (Det.some N ⊓ Det.some N') P}) V := by
  simp [lf95, fitted, raised, plural, -ne_empty_iff_nonempty]
  exact determinerFitting_every_powerset_iff _ V

-- (95)
theorem holds_lf95 (h : Disjoint N N') (hN : N.Nonempty) (hN' : N'.Nonempty) :
    ⟦lf95⟧ ↔ Det.every (N ∪ N') V := by
  rw [holds_lf95_iff_every_sUnion]
  simp only [minimal_some_inf_some_iff_of_disjoint h, sUnion_pairs hN hN']

-- (96)
theorem holds_lf96 : ⟦lf96⟧ ↔ Det.every (N ∪ N') V := by
  simp [lf96]
  rfl

/-- *Every cat and dog is licensed* (95) and *every cat or dog is licensed* (96) agree, the
universal half of Bergmann's puzzle. -/
theorem holds_lf95_iff_holds_lf96 (h : Disjoint N N') (hN : N.Nonempty) (hN' : N'.Nonempty) :
    ⟦lf95⟧ ↔ ⟦lf96⟧ :=
  (holds_lf95 g h hN hN').trans (holds_lf96 g).symm

/-- Not in the paper: for any two nouns, (95) and (96) agree on every predicate exactly when
neither noun is properly contained in the other. -/
theorem forall_holds_lf95_iff_holds_lf96 :
    (∀ V, Holds N N' V R S g lf95 ↔ Holds N N' V R S g lf96) ↔ (N ⊆ N' ↔ N' ⊆ N) := by
  simp only [holds_lf95_iff_every_sUnion, holds_lf96, ← sUnion_minimal_eq_union_iff]
  exact ⟨fun h ↦ Det.every_injective (funext fun V ↦ propext (h V)), fun h V ↦ by rw [h]⟩

-- (107a)
theorem holds_lf107a : ⟦lf107a⟧ ↔ Det.every (N ∩ N') V := by
  simp [lf107a]
  rfl

-- (107b)
theorem holds_lf107b (hN : N.Nonempty) (hN' : N'.Nonempty) :
    ⟦lf107b⟧ ↔ Det.every (N ∪ N') V := by
  simp [lf107b, fitted, closedAbove, crAnd, plural, -toCont_individual, -ne_empty_iff_nonempty]
  refine (determinerFitting_congr (A' := {P | ∃ x ∈ N, ∃ y ∈ N', P = {x, y}})
    (fun _ ↦ exists₂_minimal_individual_inf_individual_iff hN hN') _).trans ?_
  exact (determinerFitting_every_powerset_iff _ V).trans (by rw [sUnion_pairs hN hN'])

-- (97)
theorem holds_lf97 : ⟦lf97⟧ ↔ Det.some N V ∧ Det.some N' V := by
  simp [lf97, fitted, raised, plural, -ne_empty_iff_nonempty]
  exact (determinerFitting_some_iff (B := 𝒫 V \ {∅}) fun h ↦ h.2 rfl).trans
    some_minimal_powerset_iff

-- (98)
theorem holds_lf98 : ⟦lf98⟧ ↔ Det.some (N ∪ N') V := by
  simp [lf98]
  rfl

/- A cat that came running in, and no dog that did: (98) holds and (97) does not. -/
example {x : E} (hx : x ∈ N) (hxV : x ∈ V) (hN'V : Disjoint N' V) :
    ⟦lf98⟧ ∧ ¬ ⟦lf97⟧ := by
  rw [holds_lf98, holds_lf97]
  exact ⟨⟨x, Or.inl hx, hxV⟩, fun ⟨_, y, hy, hyV⟩ ↦ disjoint_left.mp hN'V hy hyV⟩

-- (99)
theorem holds_lf99 : ⟦lf99⟧ ↔ Det.every (N ∪ N') V := by
  simp [lf99, fitted, raised, plural, -ne_empty_iff_nonempty]
  exact (determinerFitting_congr (fun _ ↦ minimal_some_sup_some_iff (N := N) (N' := N')) _).trans
    ((determinerFitting_every_powerset_iff _ V).trans (by rw [sUnion_singletons]))

-- (99a)
theorem holds_lf99Printed_iff : ⟦lf99Printed⟧ ↔ ⟦lf99⟧ := by
  rw [holds_lf99]
  simp [lf99Printed, fitted, plural, -ne_empty_iff_nonempty]
  refine (determinerFitting_congr (A' := {P | ∃ x ∈ N ∪ N', P = {x}}) (fun P ↦ ?_) _).trans
    ((determinerFitting_every_powerset_iff _ V).trans (by rw [sUnion_singletons]))
  show Minimal (Det.some N) P ∨ Minimal (Det.some N') P ↔ _
  rw [Det.minimal_some_iff, Det.minimal_some_iff]
  simp only [mem_ofPred_eq, mem_union, or_and_right, exists_or]

end LogicalForms

/-! ### The collective theory -/

-- (102), (20)
theorem sups_setOf_ncard_eq_one {N N' : Set E} (h : Disjoint N N') :
    {A | A.ncard = 1 ∧ A ⊆ N} ⊻ {B | B.ncard = 1 ∧ B ⊆ N'} =
      {P | Minimal (Det.some N ⊓ Det.some N') P} := by
  have hsing (N : Set E) : {A | A.ncard = 1 ∧ A ⊆ N} = {A | Minimal (Det.some N) A} := by
    ext A
    simp only [mem_ofPred_eq, ncard_eq_one, Det.minimal_some_iff]
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, singleton_subset_iff.mp hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, singleton_subset_iff.2 hx⟩
  rw [hsing, hsing, setOf_minimal_inf_of_disjoint (Det.conservative_some.dependsOn N)
    (Det.conservative_some.dependsOn N') h]

-- (103a): a man and a woman alone smiled, and only the collective entry makes the sentence true
theorem sups_noMan_noWoman {N N' : Set E} (h : Disjoint N N') {x y : E} (hx : x ∈ N)
    (hy : y ∈ N') :
    {x, y} ∈ {P : Set E | Det.no N P} ⊻ {P | Det.no N' P} ∧
      {x, y} ∉ {P : Set E | Det.no N P} ∩ {P | Det.no N' P} := by
  refine ⟨⟨{y}, fun z hz hzy ↦ ?_, {x}, fun z hz hzx ↦ ?_, ?_⟩, fun ⟨hno, _⟩ ↦
    hno hx (mem_insert x _)⟩
  · exact disjoint_left.mp h hz (eq_of_mem_singleton hzy ▸ hy)
  · exact disjoint_left.mp h (eq_of_mem_singleton hzx ▸ hx) hz
  · exact (union_comm _ _).trans (singleton_union)

-- (103b)
theorem sups_individual_nobodyElse {x y : E} (hxy : x ≠ y) :
    {x, y} ∈ {P : Set E | individual y P} ⊻ {P | Det.no {y}ᶜ P} ∧
      {x, y} ∉ {P : Set E | individual y P} ∩ {P | Det.no {y}ᶜ P} :=
  ⟨⟨{x, y}, mem_insert_of_mem x rfl, ∅, fun _ _ h ↦ h, union_empty _⟩,
    fun ⟨_, hno⟩ ↦ hno hxy (mem_insert x _)⟩

-- (105)
theorem sups_individual_card {N W : Set E} {j : E} (hj : j ∉ N) (hW : W ⊆ N)
    (hW4 : W.ncard = 4) {p : ℕ → Prop} (h3 : p 3) (h4 : ¬ p 4) :
    insert j W ∈ {P : Set E | individual j P} ⊻ {P | p (N ∩ P).ncard} ∧
      insert j W ∉ {P : Set E | individual j P} ∩ {P | p (N ∩ P).ncard} := by
  have hNW (P : Set E) (hP : P ⊆ W) : N ∩ P = P := inter_eq_right.mpr (hP.trans hW)
  obtain ⟨w, hw⟩ := nonempty_of_ncard_ne_zero (s := W) (by omega)
  refine ⟨⟨{j, w}, mem_insert j _, W \ {w}, ?_, ?_⟩, fun ⟨_, hp⟩ ↦ h4 ?_⟩
  · rw [mem_ofPred_eq, hNW _ sdiff_subset, ncard_sdiff_singleton_of_mem hw, hW4]
    exact h3
  · change {j, w} ∪ W \ {w} = insert j W
    rw [insert_union, singleton_union, insert_sdiff_singleton, insert_eq_of_mem hw]
  · have : N ∩ insert j W = W := by
      rw [inter_insert_of_notMem hj, hNW W subset_rfl]
    rwa [mem_ofPred_eq, this, hW4] at hp

/- *John and between one and three women smiled* (105a). -/
example {N W : Set E} {j : E} (hj : j ∉ N) (hW : W ⊆ N) (hW4 : W.ncard = 4) :
    insert j W ∈ {P : Set E | individual j P} ⊻ {P | Det.between 1 3 N P} ∧
      insert j W ∉ {P : Set E | individual j P} ∩ {P | Det.between 1 3 N P} :=
  sups_individual_card (p := fun n ↦ 1 ≤ n ∧ n ≤ 3) hj hW hW4 (by decide) (by decide)

/- *John and an odd number of women smiled* (105b). -/
example {N W : Set E} {j : E} (hj : j ∉ N) (hW : W ⊆ N) (hW4 : W.ncard = 4) :
    insert j W ∈ {P : Set E | individual j P} ⊻ {P | Odd (N ∩ P).ncard} ∧
      insert j W ∉ {P : Set E | individual j P} ∩ {P | Odd (N ∩ P).ncard} :=
  sups_individual_card (p := Odd) hj hW hW4 (by decide) (by decide)

/-! ### The judgments -/

section Judgments

open PhraseStructure

/-- The logical form of a reading of an example, for the readings that the logical forms above
give. In (59a) the relative clause is the scope of *no*. -/
def lf? : Examples.Example → Examples.Reading → Option (Tree Unit Word)
  | .ex4, .collective => some lf81
  | .ex5, .intersective => some lf107a
  | .ex5, .collective => some lf107b
  | .ex59a, .noPair | .ex60a, .noPair => some lf60
  | .ex59a, .somePairNot | .ex60a, .somePairNot => some lf61
  | _, _ => none

/-- A reading is judged available exactly when its logical form has no Choice Closure above
*no*. -/
theorem reading_iff_closureBelowNo (x : Examples.Example) (r : Examples.Reading) :
    ∀ t ∈ lf? x r, (x.reading r = some .acceptable ↔ ClosureBelowNo t) := by
  cases x <;> cases r <;> rintro t ⟨⟩ <;> decide

/-- One logical form entails another if the second holds in every model with two disjoint and
nonempty nouns in which the first does. -/
def Entails (t t' : Tree Unit Word) : Prop :=
  ∀ (E : Type) (N N' V : Set E) (R S : Set (Set E)) (g : ∀ n, (indexTy n).Dom (domains E).Dom),
    Disjoint N N' → N.Nonempty → N'.Nonempty → Holds N N' V R S g t → Holds N N' V R S g t'

/-- The entailment between the logical forms of the sentences of an inference judgment. -/
def entailment? : Examples.Inference → Option Prop
  | .inf25 => some (Entails lf29 lf26)
  | .inf88ab => some (Entails lf95 lf96)
  | .inf88ba => some (Entails lf96 lf95)
  | .inf89ba => some (Entails lf98 lf97)
  | .inf44 => none

/-- An inference is judged valid exactly when the logical form of its premise entails that of its
hypothesis. -/
theorem inferences_entailment (i : Examples.Inference) :
    ∀ p ∈ entailment? i, (i.row.label = .entailment ↔ p) := by
  cases i <;> rintro p ⟨⟩
  · exact iff_of_true rfl fun _ _ _ _ _ _ g _ _ _ h ↦ (holds_lf26 g).2 ((holds_lf29 g).1 h)
  · exact iff_of_true rfl fun _ _ _ _ _ _ g h hN hN' ↦ (holds_lf95_iff_holds_lf96 g h hN hN').1
  · exact iff_of_true rfl fun _ _ _ _ _ _ g h hN hN' ↦ (holds_lf95_iff_holds_lf96 g h hN hN').2
  · refine iff_of_false (by decide) fun h ↦ ?_
    have g : ∀ n, (indexTy n).Dom (domains Bool).Dom := fun n ↦ by
      unfold indexTy
      split
      exacts [fun _ ↦ true, fun _ _ ↦ True]
    have h' := h Bool {true} {false} {true} ∅ ∅ g (by simp) (by simp) (by simp)
      ((holds_lf98 g).2 ⟨true, by simp⟩)
    obtain ⟨y, hy, hyV⟩ := ((holds_lf97 g).1 h').2
    exact absurd (hy.symm.trans hyV) (by decide)

/-- *A doctor and lawyer met* is judged true of a doctor who is also a lawyer and another lawyer,
as it is with Choice Closure above Minimization and not with Choice Closure below it. -/
theorem verdict_ex41 (g : ∀ n, (indexTy n).Dom (domains Bool).Dom) :
    (Examples.Example.ex41.datum.verdict = some true ↔
      Holds {true} univ ∅ ∅ {{true, false}} g lf56) ∧
    ¬ (Examples.Example.ex41.datum.verdict = some true ↔
      Holds {true} univ ∅ ∅ {{true, false}} g lfLocal) :=
  have h := holds_lf56_and_not_holds_lfLocal (N := {true}) (N' := univ) (V := ∅) (R := ∅) g
    (x := true) (y := false) (by simp) (by simp) (by decide)
  ⟨iff_of_true rfl h.1, fun h' ↦ h.2 (h'.1 rfl)⟩

/-- The pluralities that the subjects of (42) and (43) hold of, where John is a man and there is
another: Minimization of the individual, and for *John and some man* the meaning (53). -/
def subject? : Examples.Example → Option (Set (Set Bool))
  | .ex42 => some {P | Minimal (individual true) P}
  | .ex43 => some {P | ∃ f : ChoiceFunction Bool, Minimal (individual true ⊓ individual (f univ)) P}
  | _ => none

/-- A sentence with *met* is acceptable exactly when its subject holds of a plurality of two or
more. -/
theorem acceptable_iff_exists_nontrivial (x : Examples.Example) :
    ∀ D ∈ subject? x, (x.datum.judgment = .acceptable ↔ ∃ P ∈ D, P.Nontrivial) := by
  cases x <;> rintro D ⟨⟩
  · refine iff_of_false (by decide) fun ⟨P, hP, hn⟩ ↦ ?_
    rw [mem_ofPred_eq, individual_eq_every, Det.minimal_every_iff] at hP
    exact not_nontrivial_singleton (hP ▸ hn)
  · exact iff_of_true rfl ⟨{true, false},
      (exists_minimal_individual_inf_individual_iff univ_nonempty).2 ⟨false, trivial, rfl⟩,
      nontrivial_pair (by decide)⟩

-- with Existential Raising *John and some man met* would be as bad as *John met*
theorem not_exists_nontrivial_minimal_individual_inf_some :
    ¬ ∃ P : Set Bool, Minimal (individual true ⊓ Det.some univ) P ∧ P.Nontrivial :=
  fun ⟨_, hP, hn⟩ ↦ not_nontrivial_singleton ((minimal_individual_inf_some_iff trivial).1 hP ▸ hn)

/-- The two conjuncts of the subject of an example and the set of those who smiled in its context.
John is `0`, Mary is `1`, and the four women of (105) are the others than John. -/
def conjuncts? : Examples.Example → Option (Quantifier (Fin 5) × Quantifier (Fin 5) × Set (Fin 5))
  | .ex103a => some (Det.no {0}, Det.no {1}, {0, 1})
  | .ex103b => some (individual 1, Det.no {1}ᶜ, {0, 1})
  | .ex105a => some (individual 0, Det.between 1 3 {0}ᶜ, insert 0 {0}ᶜ)
  | .ex105b => some (individual 0, fun P ↦ Odd ({0}ᶜ ∩ P).ncard, insert 0 {0}ᶜ)
  | _ => none

/-- On the contexts of (103) and (105), where a conjunct is not upward entailing, the sentence is
judged false, as the intersective conjunction has it, and the collective conjunction makes it
true. -/
theorem verdict_iff_inf_and_mem_sups (x : Examples.Example) : ∀ c ∈ conjuncts? x,
    (x.datum.verdict = some true ↔ (c.1 ⊓ c.2.1) c.2.2) ∧
      ¬ (x.datum.verdict = some true ↔ c.2.2 ∈ {P | c.1 P} ⊻ {P | c.2.1 P}) := by
  have hc : ({0}ᶜ : Set (Fin 5)).ncard = 4 := by
    rw [ncard_compl, ncard_singleton]; simp
  have key {Q Q' : Quantifier (Fin 5)} {S : Set (Fin 5)} {v : Option Bool} (hv : v = some false)
      (h : S ∈ {P | Q P} ⊻ {P | Q' P} ∧ S ∉ {P | Q P} ∩ {P | Q' P}) :
      (v = some true ↔ (Q ⊓ Q') S) ∧ ¬ (v = some true ↔ S ∈ {P | Q P} ⊻ {P | Q' P}) :=
    have hv' : v ≠ some true := by simp [hv]
    ⟨iff_of_false hv' h.2, fun h' ↦ hv' (h'.2 h.1)⟩
  cases x <;> rintro c ⟨⟩
  · exact key rfl (sups_noMan_noWoman (by simp) rfl rfl)
  · exact key rfl (sups_individual_nobodyElse (by decide))
  · exact key rfl (sups_individual_card (p := fun n ↦ 1 ≤ n ∧ n ≤ 3) (by simp) subset_rfl hc
      (by decide) (by decide))
  · exact key rfl (sups_individual_card (p := Odd) (by simp) subset_rfl hc (by decide) (by decide))

end Judgments

end Champollion2016b
