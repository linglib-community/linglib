module

public import Linglib.Core.Order.ParentMap
public import Linglib.Syntax.WordOrder.Projectivity
public import Linglib.Syntax.WordOrder.ArcLength
public import Linglib.Core.Combinatorics.SimpleGraph.Crossings
public import Linglib.Core.Combinatorics.SimpleGraph.Induce
public import Mathlib.Data.Fin.VecNotation

/-!
# Ferrer-i-Cancho (2017): Random crossings in dependency trees

Ferrer-i-Cancho asks how many crossings a sentence would show if its word order were lost and
replaced by a uniformly random one. Two links cross in a third of the linearizations when they share
no word and in none otherwise, so a random linearization expects a third of the *potential
crossings* $C_{pairs}$, the number of pairs of links sharing no word, which bounds the crossings of
every linearization. Potential crossings are all pairs of links but those meeting at a word, so in a
tree the sentence length $n$ and the second moment $⟨k^2⟩$ of the degrees fix them, and the expected
number of crossings is $n (n - 1 - ⟨k^2⟩) / 6$. It vanishes for a star tree, where no linearization
has a crossing, and is greatest for a linear tree, at $(n - 2) (n - 3) / 6$.

## Main results

* `FerrerICancho2017.three_mul_sum_crossings`: a random linearization expects a third of the
  potential crossings.
* `FerrerICancho2017.crossings_le_disjointEdgePairs`: potential crossings bound the crossings of
  every linearization.
* `FerrerICancho2017.six_mul_sum_crossings_add`: the expected number of crossings of a tree.
* `FerrerICancho2017.crossings_eq_zero_of_forall_adj`: no linearization of a star tree has a
  crossing.
* `FerrerICancho2017.six_mul_sum_crossings_of_degree_le_two`: a linear tree attains the greatest
  expectation.

## Implementation notes

* The paper neglects the direction of a dependency. Its links are the edges of the Hasse diagram of
  the tree, `SimpleGraph.hasse α`, and its results are those of
  `Linglib/Core/Combinatorics/SimpleGraph/Crossings.lean` on that graph. A linearization is an
  arrangement `σ : Arrangement α n` of the words, and $C_{pairs}$ is `SimpleGraph.disjointEdgePairs`
  of the graph.
* Expectations are stated as counts over all $n!$ linearizations, with the divisions cleared, and
  the second moment as the sum $∑ k^2 = n ⟨k^2⟩$.
* The greatest expected number of crossings is stated as $(n - 2) (n - 3) / 6$, which equals the
  paper's $n (n - 5) / 6 + 1$.

## TODO

* The uniqueness of the star and the linear tree as the extremes of $⟨k^2⟩$.
* The expected dependency length $(n + 1) / 3$ of a random linearization.

## References

* [ferrer-i-cancho-2017]
* [ferrer-i-cancho-2013]
* [melcuk-1988]
-/

@[expose] public section

namespace FerrerICancho2017

open Finset Equiv Nat SimpleGraph WordOrder

variable {n : ℕ} {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
  [DecidableRel (hasse α).Adj]

/-! ### Expected crossings and potential crossings -/

-- the linearizations are the relabellings of any one of them
private theorem sum_crossings (σ₀ : Arrangement α n) : ∑ σ : Arrangement α n, σ.crossings =
    ∑ π : Perm (Fin n), (((hasse α).comap σ₀.symm).comap π).crossings := by
  refine Fintype.sum_equiv ((Equiv.symmEquiv _ _).trans ((Equiv.refl _).equivCongr σ₀)) _ _
    fun σ ↦ ?_
  rw [Arrangement.crossings]
  congr!
  ext a b
  simp

/-- Summed over all `n !` linearizations, three times the crossing count is `n !` times the number
of pairs of links sharing no word ([ferrer-i-cancho-2017], eq. 13). -/
theorem three_mul_sum_crossings (hn : Fintype.card α = n) :
    3 * ∑ σ : Arrangement α n, σ.crossings = n ! * (hasse α).disjointEdgePairs := by
  let σ₀ := Fintype.equivFinOfCardEq hn
  rw [sum_crossings σ₀, three_mul_sum_crossings_comap, Fintype.card_fin,
    (Iso.comap σ₀.symm (hasse α)).disjointEdgePairs_eq]

omit [Fintype α] [DecidableEq α] in
-- no linearization has more crossings than there are pairs of links sharing no word
theorem crossings_le_disjointEdgePairs (σ : Arrangement α n) :
    σ.crossings ≤ (hasse α).disjointEdgePairs :=
  SimpleGraph.crossings_le_disjointEdgePairs.trans_eq
    (Iso.comap σ.symm (hasse α)).disjointEdgePairs_eq

omit [Fintype α] [DecidableEq α] in
/-- When every link meets one word, as in a star tree, no linearization has a crossing
([ferrer-i-cancho-2017], after eq. 14). -/
theorem crossings_eq_zero_of_forall_adj {h : α}
    (hh : ∀ ⦃a b⦄, (hasse α).Adj a b → a = h ∨ b = h) (σ : Arrangement α n) : σ.crossings = 0 :=
  Nat.eq_zero_of_le_zero <| (crossings_le_disjointEdgePairs σ).trans_eq <|
    disjointEdgePairs_eq_zero_of_forall_adj hh

/-! ### Trees -/

section Tree

variable [PredOrder α] [OrderBot α] (hn : Fintype.card α = n)
include hn

/-- A tree has `n (n - 1 - ⟨k²⟩) / 2` pairs of links sharing no word ([ferrer-i-cancho-2017],
eq. 3, from [ferrer-i-cancho-2013]). -/
theorem two_mul_disjointEdgePairs_add_sum_degree_sq :
    2 * (hasse α).disjointEdgePairs + ∑ v, (hasse α).degree v ^ 2 = n * (n - 1) :=
  hn ▸ (isTree_hasse α).two_mul_disjointEdgePairs_add_sum_degree_sq

/-- A uniformly random linearization of a tree expects `n (n - 1 - ⟨k²⟩) / 6` crossings
([ferrer-i-cancho-2017], eq. 14). -/
theorem six_mul_sum_crossings_add :
    6 * ∑ σ : Arrangement α n, σ.crossings + n ! * ∑ v, (hasse α).degree v ^ 2 =
      n ! * (n * (n - 1)) := by
  have h := three_mul_sum_crossings hn
  rw [← two_mul_disjointEdgePairs_add_sum_degree_sq hn, mul_add, mul_left_comm]
  omega

-- eq. 16, upper bound
theorem sum_degree_sq_le : ∑ v, (hasse α).degree v ^ 2 ≤ n * (n - 1) :=
  hn ▸ (isTree_hasse α).sum_degree_sq_le

omit [DecidableEq α] in
-- eq. 16, lower bound
theorem le_sum_degree_sq : 4 * n - 6 ≤ ∑ v, (hasse α).degree v ^ 2 :=
  hn ▸ (isTree_hasse α).le_sum_degree_sq

/-- A uniformly random linearization of a tree expects at most `(n - 2) (n - 3) / 6` crossings
([ferrer-i-cancho-2017], eq. 17). -/
theorem six_mul_sum_crossings_le :
    6 * ∑ σ : Arrangement α n, σ.crossings ≤ n ! * ((n - 2) * (n - 3)) := by
  let σ₀ := Fintype.equivFinOfCardEq hn
  have h := IsTree.six_mul_sum_crossings_comap_le
    ((Iso.comap σ₀.symm (hasse α)).isTree_iff.2 (isTree_hasse α))
  rwa [← sum_crossings σ₀, Fintype.card_fin] at h

-- eq. 15
theorem six_mul_sum_crossings_of_degree_le_two (h2 : ∀ v, (hasse α).degree v ≤ 2) :
    6 * ∑ σ : Arrangement α n, σ.crossings = n ! * ((n - 2) * (n - 3)) := by
  let σ₀ := Fintype.equivFinOfCardEq hn
  have h := IsTree.six_mul_sum_crossings_comap_of_degree_le_two
    ((Iso.comap σ₀.symm (hasse α)).isTree_iff.2 (isTree_hasse α))
    fun v ↦ ((Iso.comap σ₀.symm (hasse α)).degree_eq v).symm.trans_le (h2 _)
  rwa [← sum_crossings σ₀, Fintype.card_fin] at h

end Tree

-- the linear tree on four words: one potential crossing, a third of a crossing expected
example [PredOrder α] [OrderBot α] (hn : Fintype.card α = 4) (h2 : ∀ v, (hasse α).degree v ≤ 2) :
    3 * ∑ σ : Arrangement α 4, σ.crossings = 4 ! := by
  have h := six_mul_sum_crossings_of_degree_le_two hn h2
  have h4 : (4 : ℕ)! = 24 := rfl
  omega

/-! ### The paper's examples -/

/-- Fig. 1: *She loved me for the dangers I had passed* in [melcuk-1988]'s analysis, where the
preposition heads its object and the auxiliary heads the relative clause. -/
abbrev fig1 : ParentMap (Fin 9) := ⟨![1, 1, 1, 1, 5, 3, 7, 5, 7], 1, by decide⟩

-- Fig. 1: the sentence in its own order has no crossing
theorem fig1_crossings : Arrangement.crossings fig1.equiv = 0 := by decide +kernel

-- Fig. 1: mean dependency length 11 / 8
theorem fig1_totalLength : Arrangement.totalLength fig1.equiv = 11 := by decide +kernel

/-- Fig. 2: the order *loved had me for dangers I she the passed* of the words of Fig. 1. -/
def fig2 : Arrangement fig1 9 :=
  fig1.equiv.trans
    ⟨![6, 0, 2, 3, 7, 4, 5, 1, 8], ![1, 7, 2, 3, 5, 6, 0, 4, 8], by decide, by decide⟩

-- Fig. 2
theorem fig2_crossings : fig2.crossings = 9 := by decide +kernel

-- Fig. 1
theorem fig1_sum_degree_sq : ∑ v, (hasse fig1).degree v ^ 2 = 36 := by decide +kernel

-- Fig. 1
theorem fig1_disjointEdgePairs : (hasse fig1).disjointEdgePairs = 18 := by
  have h := two_mul_disjointEdgePairs_add_sum_degree_sq (α := fig1) (n := 9) rfl
  rw [fig1_sum_degree_sq] at h
  omega

-- Fig. 1 expects six crossings under a random linearization, the value after eq. 14
theorem fig1_sum_crossings : ∑ σ : Arrangement fig1 9, σ.crossings = 6 * 9 ! := by
  have h := six_mul_sum_crossings_add (α := fig1) (n := 9) rfl
  rw [fig1_sum_degree_sq] at h
  omega

end FerrerICancho2017
