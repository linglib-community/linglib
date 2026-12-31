/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Correspondence.Ident
public import Linglib.Phonology.OptimalityTheory.Correspondence.Order
public import Linglib.Phonology.OptimalityTheory.Evaluation
public import Linglib.Phonology.Segmental.PHOIBLE
public import Mathlib.Data.DFinsupp.WellFounded

/-!
# Magri (2018): Idempotency in Optimality Theory

A grammar is idempotent if it maps every form that surfaces to itself. A grammar that raises /a/ to
[e] is idempotent only if it leaves /e/ alone. If it raises /e/ to [i] instead, it has a chain
shift. In the Lena dialect of Spanish a vowel is one step higher before the high vowel of the
masculine ending, so that /gátu/ surfaces as [gétu] and /nénu/ as [nínu].

A candidate is an underlying string, a surface string, and a correspondence between their
positions. The candidates are closed under composition: from a candidate with the strings
$\mathbf a$ and $\mathbf b$ and another with $\mathbf b$ and $\mathbf c$, the composite
correspondence gives one with $\mathbf a$ and $\mathbf c$. Every ranking of faithfulness and
markedness constraints is idempotent if each faithfulness constraint $F$ meets a condition on
composites,

$$F(\mathbf b, \mathbf c, ρ) = 0 → F(\mathbf a, \mathbf c, ρ' ρ) ≤ F(\mathbf a, \mathbf b, ρ').$$

MAX meets the condition whatever the candidates are. DEP, IDENT, UNIFORMITY, LINEARITY, and
ADJACENCY meet it if no candidate breaks a segment in two. A chain shift therefore needs a
constraint of another kind. The conjunction of IDENT[high] and IDENT[low], which is violated by
raising a vowel two steps and not by raising it one, derives the Lena shift, while the two
constraints ranked separately never do. In general any faithfulness constraint that fails the
condition gives a chain shift with some candidates and some markedness constraint.

## Implementation notes

* A ranking can have several winners here, where the paper assumes that the constraints tell any two
  candidates of an input apart. A grammar is idempotent if the identity candidate of a form that
  surfaces is among the winners.
* The strings of a candidate are lists and its correspondence relates their positions, so that two
  tokens of one segment are kept apart.
* LINEARITY counts pairs of corresponding pairs, and the paper pairs of underlying segments. The two
  agree on which candidates violate LINEARITY, and on the count if no segment is broken. The paper
  also derives the condition for its own count from the absence of coalescence, which does not
  suffice for the count used here.
* ADJACENCY counts each two corresponding pairs in both orders, which doubles the count of the paper
  and leaves every comparison of candidates unchanged.
* RAISE is described in the paper as favoring higher vowels before a high vowel. It is formalized as
  the number of steps by which the vowels before a high vowel fall short of a high vowel.

## TODO

* The gradient versions of UNIFORMITY and INTEGRITY, the version of LINEARITY that asks for a pair
  of correspondents in the underlying order, and the restricted versions of IDENT.

## References

* [G. Magri, *Idempotency in Optimality Theory* (2018)][magri-2018]
* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
-/

@[expose] public section

namespace Magri2018

open OptimalityTheory OptimalityTheory.Correspondence Phonology

/-! ### Candidates and grammars -/

/-- (4): A candidate is an underlying string, a surface string, and a correspondence between their
positions. -/
structure Candidate (α : Type*) where
  /-- The underlying string. -/
  input : List α
  /-- The surface string. -/
  output : List α
  /-- The correspondence between the positions of the two strings. -/
  corr : Correspondence (Fin input.length) (Fin output.length)

variable {α ι : Type*} {n : ℕ}

/-- The identity candidate of a string puts each of its positions in correspondence with itself. -/
def Candidate.id (b : List α) : Candidate α := ⟨b, b, Finset.univ.diag⟩

/-- (6), (20): A candidate set contains the identity candidate of every surface string and is closed
under composition. -/
structure IsCandidateSet (G : Set (Candidate α)) : Prop where
  id_mem ⦃a b R⦄ : ⟨a, b, R⟩ ∈ G → Candidate.id b ∈ G
  comp_mem ⦃a b c R S⦄ : ⟨a, b, R⟩ ∈ G → ⟨b, c, S⟩ ∈ G → ⟨a, c, R.comp S⟩ ∈ G

/-- (11a): A faithfulness constraint assigns no violation to an identity candidate. -/
def IsFaithfulness (F : Constraint (Candidate α)) : Prop := ∀ b, F (.id b) = 0

/-- (11b): A markedness constraint depends on the surface string alone. -/
def IsMarkedness (M : Constraint (Candidate α)) : Prop := M.FactorsThrough Candidate.output

/-- A candidate wins under a ranking if no candidate with the same underlying string has a smaller
profile. -/
def Wins (con : ι → Constraint (Candidate α)) (σ : Ranking.Enumeration ι n)
    (G : Set (Candidate α)) (c : Candidate α) : Prop :=
  c ∈ G ∧ ∀ d ∈ G, d.input = c.input →
    σ.profile (fun c k ↦ con k c) c ≤ σ.profile (fun c k ↦ con k c) d

/-- (7): A grammar is idempotent if the identity candidate of every string that surfaces wins. -/
def IsIdempotent (con : ι → Constraint (Candidate α)) (σ : Ranking.Enumeration ι n)
    (G : Set (Candidate α)) : Prop :=
  ∀ ⦃a b R⦄, Wins con σ G ⟨a, b, R⟩ → Wins con σ G (.id b)

/-- (21): The faithfulness idempotency condition on composites. If `F` does not penalize a
candidate from `b` to `c`, it penalizes going from `a` to `c` through `b` no more than going from
`a` to `b`. -/
def FICComp (G : Set (Candidate α)) (F : Constraint (Candidate α)) : Prop :=
  ∀ ⦃a b c R S⦄, ⟨a, b, R⟩ ∈ G → ⟨b, c, S⟩ ∈ G → F ⟨b, c, S⟩ = 0 →
    F ⟨a, c, R.comp S⟩ ≤ F ⟨a, b, R⟩

variable {G : Set (Candidate α)} {con : ι → Constraint (Candidate α)}
  {σ : Ranking.Enumeration ι n}

-- Lemma 1
theorem isIdempotent_of_exists (hG : IsCandidateSet G)
    (hcon : ∀ k, IsFaithfulness (con k) ∨ IsMarkedness (con k))
    (h : ∀ ⦃a b c R S⦄, ⟨a, b, R⟩ ∈ G → ⟨b, c, S⟩ ∈ G → ∃ T, ⟨a, c, T⟩ ∈ G ∧
      ∀ k, IsFaithfulness (con k) → con k ⟨b, c, S⟩ = 0 → con k ⟨a, c, T⟩ ≤ con k ⟨a, b, R⟩) :
    IsIdempotent con σ G := by
  refine fun a b R hR ↦ ⟨hG.id_mem hR.1, ?_⟩
  rintro ⟨b', c, S⟩ hS rfl
  obtain ⟨T, hT, hF⟩ := h hR.1 hS
  refine not_lt.1 fun hlt ↦ (hR.2 _ hT rfl).not_gt ?_
  rw [Ranking.Enumeration.profile_lt_iff_exists_dominates] at hlt ⊢
  obtain ⟨i, hi, hj⟩ := hlt
  refine ⟨i, ?_, fun j hlt ↦ hj j (not_le.1 fun hle ↦ hlt.not_ge ?_)⟩
  · rcases hcon i with hk | hk
    · exact absurd (hk b') (by dsimp only at hi; omega)
    · exact (hk (a := ⟨a, c, T⟩) (b := ⟨b', c, S⟩) rfl).trans_lt
        (hi.trans_eq (hk (a := .id b') (b := ⟨a, b', R⟩) rfl))
  · rcases hcon j with hk | hk
    · exact hF j hk (Nat.le_zero.1 (hle.trans_eq (hk b')))
    · exact (hk (a := ⟨a, c, T⟩) (b := ⟨b', c, S⟩) rfl).trans_le
        (hle.trans_eq (hk (a := .id b') (b := ⟨a, b', R⟩) rfl))

-- Lemma 1 for the composite candidate
theorem isIdempotent_of_ficComp (hG : IsCandidateSet G)
    (hcon : ∀ k, IsFaithfulness (con k) ∧ FICComp G (con k) ∨ IsMarkedness (con k)) :
    IsIdempotent con σ G := by
  refine isIdempotent_of_exists hG (fun k ↦ (hcon k).imp_left And.left) fun a b c R S hR hS ↦
    ⟨_, hG.comp_mem hR hS, fun k hF h0 ↦ ?_⟩
  rcases hcon k with ⟨-, h⟩ | h
  · exact h hR hS h0
  · exact ((h (a := ⟨a, c, R.comp S⟩) (b := ⟨b, c, S⟩) rfl).trans h0).trans_le (Nat.zero_le _)

/-- (10): A ranking of faithfulness and markedness constraints fails to be idempotent exactly when
it has a chain shift, mapping some `a` to `b`, `b` to another string `c`, and `b` never to
itself. -/
theorem not_isIdempotent_iff (hG : IsCandidateSet G)
    (hcon : ∀ k, IsFaithfulness (con k) ∨ IsMarkedness (con k)) :
    ¬ IsIdempotent con σ G ↔ ∃ a b c R S, Wins con σ G ⟨a, b, R⟩ ∧ Wins con σ G ⟨b, c, S⟩ ∧
      ∀ T, ¬ Wins con σ G ⟨b, b, T⟩ := by
  constructor
  · simp only [IsIdempotent, not_forall]
    rintro ⟨a, b, R, hR, hb⟩
    obtain ⟨⟨b', c, S⟩, ⟨hS, rfl⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
      (fun d ↦ d ∈ G ∧ d.input = b) (σ.profile fun c k ↦ con k c) ⟨_, hG.id_mem hR.1, rfl⟩
    refine ⟨a, b', c, R, S, hR, ⟨hS, fun d hd hdb ↦ ?_⟩, fun T hT ↦ hb ⟨hG.id_mem hR.1, ?_⟩⟩
    · exact (le_total _ _).elim id (hmin ⟨hd, hdb⟩)
    · refine fun d hd hdb ↦ le_trans ?_ (hT.2 d hd hdb)
      change σ.profileAddEquiv (fun k ↦ con k (.id b')) ≤
        σ.profileAddEquiv fun k ↦ con k ⟨b', b', T⟩
      refine σ.profileAddEquiv_monotone fun k ↦ ?_
      rcases hcon k with hk | hk
      · exact (hk b').trans_le (Nat.zero_le _)
      · exact (hk (a := .id b') (b := ⟨b', b', T⟩) rfl).le
  · rintro ⟨a, b, c, R, S, hR, -, hb⟩ h
    exact hb _ (h hR)

/-! ### Constraints that satisfy the condition -/

section Constraints

/-- Two positions of a string are adjacent if one immediately follows the other. -/
def Adjacent {m : ℕ} (i j : Fin m) : Prop := (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i

instance {m : ℕ} (i j : Fin m) : Decidable (Adjacent i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- O-ADJACENCY counts the corresponding pairs that are adjacent in the surface string and not in
the underlying string. -/
def outputAdjacency : Constraint (Candidate α) := fun c ↦
  ((c.corr ×ˢ c.corr).filter fun x ↦ ¬ Adjacent x.1.1 x.2.1 ∧ Adjacent x.1.2 x.2.2).card

/-- I-ADJACENCY counts the corresponding pairs that are adjacent in the underlying string and not in
the surface string. -/
def inputAdjacency : Constraint (Candidate α) := fun c ↦
  ((c.corr ×ˢ c.corr).filter fun x ↦ Adjacent x.1.1 x.2.1 ∧ ¬ Adjacent x.1.2 x.2.2).card

/-- IDENT of a total feature `f`. -/
def ident {F : Type*} [DecidableEq F] (f : α → F) : Constraint (Candidate α) := fun c ↦
  c.corr.identViol (fun i ↦ f c.input[i]) fun j ↦ f c.output[j]

variable (P Q : ∀ a : List α, Fin a.length → Prop) [∀ a, DecidablePred (P a)]
  [∀ a, DecidablePred (Q a)]

/-- MAX restricted to `P` and `Q` counts the underlying segments in `P` that have no correspondent
in `Q`. -/
def maxOn : Constraint (Candidate α) := fun c ↦
  maxViolOn (P c.input) (c.corr.filter fun x ↦ Q c.output x.2)

/-- DEP restricted to `P` and `Q` counts the surface segments in `Q` that have no correspondent
in `P`. -/
def depOn : Constraint (Candidate α) := fun c ↦
  depViolOn (Q c.output) (c.corr.filter fun x ↦ P c.input x.1)

variable {P Q}

-- Lemma 2
theorem ficComp_maxOn
    (h : ∀ c ∈ G, ∀ i j, (i, j) ∈ c.corr → P _ i → Q _ j → P _ j) : FICComp G (maxOn P Q) := by
  intro a b c R S hR _ h0
  simp only [maxOn, maxViolOn, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0 ⊢
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.exists, exists_and_right, exists_eq_right, not_exists, not_and, mem_comp] at hi ⊢
  refine ⟨hi.1, fun j hj hQ ↦ ?_⟩
  have := h0 (Finset.mem_filter.2 ⟨Finset.mem_univ j, h _ hR i j hj hi.1 hQ⟩)
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists, exists_and_right,
    exists_eq_right] at this
  obtain ⟨k, hk, hQk⟩ := this
  exact hi.2 k ⟨j, hj, hk⟩ hQk

-- Lemma 3
theorem ficComp_depOn
    (hb : ∀ c ∈ G, ∀ i j j', (i, j) ∈ c.corr → (i, j') ∈ c.corr → Q _ i → Q _ j → Q _ j' → j = j')
    (h : ∀ c ∈ G, ∀ i j, (i, j) ∈ c.corr → Q _ j → P _ i → Q _ i) : FICComp G (depOn P Q) := by
  intro a b c R S _ hS h0
  simp only [depOn, depViolOn_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0 ⊢
  have h0' : ∀ k, Q c k → ∃ j, (j, k) ∈ S ∧ P b j := fun k hk ↦ by
    simpa using h0 (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
  refine Finset.card_le_card_of_forall_subsingleton (fun k j ↦ (j, k) ∈ S) (fun k hk ↦ ?_) ?_
  · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, exists_eq_right, not_exists, not_and, mem_comp] at hk ⊢
    obtain ⟨j, hj, hP⟩ := h0' k hk.1
    exact ⟨j, ⟨h _ hS j k hj hk.1 hP, fun i hi hPi ↦ hk.2 i ⟨j, hi, hj⟩ hPi⟩, hj⟩
  · intro j hj k hk k' hk'
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk hk'
    exact hb _ hS j k k' hk.2 hk'.2 hj.1 hk.1.1 hk'.1.1

/-- (57): The basic faithfulness constraints. MAX and DEP of a feature value restrict both strings
to the segments with that value. -/
inductive IsBasic : Constraint (Candidate α) → Prop
  | ident {F : Type} [DecidableEq F] (f : α → F) : IsBasic (ident f)
  | max : IsBasic fun c ↦ c.corr.maxViol
  | dep : IsBasic fun c ↦ c.corr.depViol
  | maxFeature (p : α → Prop) [DecidablePred p] :
      IsBasic (maxOn (fun a i ↦ p a[i]) fun a i ↦ p a[i])
  | depFeature (p : α → Prop) [DecidablePred p] :
      IsBasic (depOn (fun a i ↦ p a[i]) fun a i ↦ p a[i])
  | uniformity : IsBasic fun c ↦ c.corr.uniformityViol
  | linearity : IsBasic fun c ↦ c.corr.linearityViol
  | outputAdjacency : IsBasic outputAdjacency
  | inputAdjacency : IsBasic inputAdjacency

theorem isFaithful_id (b : List α) : (Candidate.id b).corr.IsFaithful :=
  isFaithful_iff_exists_orderIso.2 ⟨.refl _, by ext ⟨i, j⟩; simp [Candidate.id]⟩

theorem IsBasic.isFaithfulness {F : Constraint (Candidate α)} (hF : IsBasic F) :
    IsFaithfulness F := fun b ↦ by
  cases hF with
  | ident f =>
    simp +contextual [Magri2018.ident, identViol, Candidate.id, Finset.filter_eq_empty_iff]
  | max => exact (isFaithful_id b).max
  | dep => exact (isFaithful_id b).dep
  | maxFeature p =>
    simp only [maxOn, maxViolOn, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro i hi
    simpa [Candidate.id] using hi
  | depFeature p =>
    simp only [depOn, depViolOn_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro i hi
    simpa [Candidate.id] using hi
  | uniformity => exact (isFaithful_id b).uniformity
  | linearity => exact (isFaithful_id b).linearity
  | outputAdjacency =>
    simp +contextual [Magri2018.outputAdjacency, Candidate.id, Finset.filter_eq_empty_iff]
  | inputAdjacency =>
    simp +contextual [Magri2018.inputAdjacency, Candidate.id, Finset.filter_eq_empty_iff]

theorem IsBasic.ficComp {F : Constraint (Candidate α)} (hF : IsBasic F)
    (hb : ∀ c ∈ G, c.corr.integrityViol = 0) : FICComp G F := by
  have hb' : ∀ c ∈ G, ∀ i j j', (i, j) ∈ c.corr → (i, j') ∈ c.corr → j = j' := fun c hc i j j' ↦
    fun h h' ↦ (integrityViol_eq_zero_iff _).1 (hb c hc) h h'
  cases hF with
  | ident f => exact fun a b c R S _ hS h0 ↦ identViol_comp_le _ h0 (hb _ hS)
  | max => exact fun a b c R S _ _ h0 ↦ (maxViol_comp_eq h0).le
  | dep => exact fun a b c R S _ hS h0 ↦ depViol_comp_le h0 (hb _ hS)
  | maxFeature p => exact ficComp_maxOn fun _ _ _ _ _ _ h ↦ h
  | depFeature p =>
    exact ficComp_depOn (fun c hc i j j' h h' _ _ _ ↦ hb' c hc i j j' h h') fun _ _ _ _ _ _ h ↦ h
  | uniformity => exact fun a b c R S _ hS h0 ↦ uniformityViol_comp_le h0 (hb _ hS)
  | linearity => exact fun a b c R S _ hS h0 ↦ linearityViol_comp_le h0 (hb _ hS)
  | outputAdjacency =>
    refine fun a b c R S _ hS h0 ↦ card_filter_product_comp_le (hb _ hS)
      fun i j k i' j' k' hk hk' ⟨h₁, h₂⟩ ↦ ⟨h₁, by_contra fun h ↦ ?_⟩
    exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0)
      (Finset.mk_mem_product hk hk') ⟨h, h₂⟩
  | inputAdjacency =>
    refine fun a b c R S _ hS h0 ↦ card_filter_product_comp_le (hb _ hS)
      fun i j k i' j' k' hk hk' ⟨h₁, h₂⟩ ↦ ⟨h₁, fun h ↦ ?_⟩
    exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0)
      (Finset.mk_mem_product hk hk') ⟨h, h₂⟩

/-- Theorem 1: If no candidate breaks an underlying segment, every ranking of basic faithfulness
constraints and markedness constraints is idempotent. -/
theorem isIdempotent_of_isBasic (hG : IsCandidateSet G) (hb : ∀ c ∈ G, c.corr.integrityViol = 0)
    (hcon : ∀ k, IsBasic (con k) ∨ IsMarkedness (con k)) : IsIdempotent con σ G :=
  isIdempotent_of_ficComp hG fun k ↦ (hcon k).imp_left fun h ↦ ⟨h.isFaithfulness, h.ficComp hb⟩

-- Lemma 8
theorem ficComp_integrity : FICComp G fun c ↦ c.corr.integrityViol :=
  fun _ _ _ _ _ _ _ h0 ↦ integrityViol_comp_le h0

end Constraints

/-! ### Chain shifts from any other constraint -/

/-- The candidates of a chain from `a` through `b` to `c`. -/
inductive Chain {a b c : List α} (R : Correspondence (Fin a.length) (Fin b.length))
    (S : Correspondence (Fin b.length) (Fin c.length)) : Candidate α → Prop
  | fst : Chain R S ⟨a, b, R⟩
  | snd : Chain R S ⟨b, c, S⟩
  | comp : Chain R S ⟨a, c, R.comp S⟩
  | id_mid : Chain R S (.id b)
  | id_last : Chain R S (.id c)

/-- (45): The condition is necessary. If `F` does not penalize a candidate from `b` to `c`, and
penalizes the composite from `a` to `c` more than the candidate from `a` to `b`, then ranking `F`
above some markedness constraint gives a chain shift on some candidate set. -/
theorem exists_not_isIdempotent {F : Constraint (Candidate α)} {a b c : List α} {R S}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hS : F ⟨b, c, S⟩ = 0)
    (hF : F ⟨a, b, R⟩ < F ⟨a, c, R.comp S⟩) {σ : Ranking.Enumeration (Fin 2) n}
    (hσ : σ.Dominates 0 1) :
    ∃ (G : Set (Candidate α)) (M : Constraint (Candidate α)),
      IsCandidateSet G ∧ IsMarkedness M ∧ ¬ IsIdempotent ![F, M] σ G := by
  classical
  refine ⟨{d | Chain R S d}, fun d ↦ if d.output = b then 1 else 0,
    ⟨fun x y T h ↦ ?_, fun x y z T U h h' ↦ ?_⟩, fun d e h ↦ by simp only [h], fun h ↦ ?_⟩
  · cases h
    exacts [.id_mid, .id_last, .id_last, .id_mid, .id_last]
  · cases h <;> cases h' <;> first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | exact .comp
      | (rw [diag_comp]; exact .snd)
      | (rw [comp_diag]; constructor)
  · refine ((h ⟨.fst, fun d hd hda ↦ ?_⟩).2 _ .snd rfl).not_gt
      (Ranking.Enumeration.profile_lt_iff_exists_dominates.2
        ⟨1, by simp [Candidate.id, hbc.symm], fun j hj ↦ ?_⟩)
    · cases hd with
      | fst => exact le_rfl
      | snd => exact absurd hda.symm hab
      | comp =>
        refine (Ranking.Enumeration.profile_lt_iff_exists_dominates.2 ⟨0, hF, fun j hj ↦ ?_⟩).le
        match j with
        | 0 => exact absurd hj hF.not_gt
        | 1 => exact hσ
      | id_mid => exact absurd hda.symm hab
      | id_last => exact absurd hda.symm hac
    · match j with
      | 0 => exact absurd hj (by simp [hS])
      | 1 => simp [Candidate.id, hbc.symm] at hj

/-! ### Constraints that fail the condition -/

section Failures

/-- The segment /a/. -/
def a : Segment := .ofChart .«a»
/-- The segment /e/. -/
def e : Segment := .ofChart .«e»
/-- The segment /i/. -/
def i : Segment := .ofChart .«i»
/-- The segment /u/. -/
def u : Segment := .ofChart .«u»
/-- The segment /ə/. -/
def schwa : Segment := .ofChart .«ə»
/-- The segment /g/. -/
def g : Segment := .ofChart .«ɡ»
/-- The segment /k/. -/
def k : Segment := .ofChart .«k»
/-- The segment /l/. -/
def l : Segment := .ofChart .«l»
/-- The segment /n/. -/
def nasal : Segment := .ofChart .«n»
/-- The segment /s/. -/
def s : Segment := .ofChart .«s»
/-- The segment /t/. -/
def t : Segment := .ofChart .«t»
/-- The segment /ɔ/. -/
def openO : Segment := .ofChart .«ɔ»

-- (27): [ə] is inserted in /slɔg/ and then broken into [e] and [i]
theorem not_ficComp_dep :
    ¬ FICComp (Set.univ : Set (Candidate Segment)) fun c ↦ c.corr.depViol := fun h ↦
  absurd (h (a := [s, l, openO, g]) (b := [s, schwa, l, openO, g]) (c := [s, e, i, l, openO, g])
    (R := ({(0, 0), (1, 2), (2, 3), (3, 4)} : Finset (Fin 4 × Fin 5)))
    (S := ({(0, 0), (1, 1), (1, 2), (2, 3), (3, 4), (4, 5)} : Finset (Fin 5 × Fin 6)))
    trivial trivial (by decide)) (by decide)

-- (32): a consonant corresponds to a vowel, which is then deleted
theorem not_ficComp_maxOn_consonant :
    ¬ FICComp (Set.univ : Set (Candidate Segment))
      (maxOn (fun a i ↦ a[i] .syllabic = some false) fun _ _ ↦ True) := fun h ↦
  absurd (h (a := [e, s]) (b := [e, e]) (c := [e])
    (R := ({(0, 0), (1, 1)} : Finset (Fin 2 × Fin 2))) (S := ({(0, 0)} : Finset (Fin 2 × Fin 1)))
    trivial trivial (by decide)) (by decide)

-- (42): metathesis brings the medial [k] to the edge, where it is deleted
theorem not_ficComp_contigI :
    ¬ FICComp (Set.univ : Set (Candidate Segment)) fun c ↦ c.corr.contigIViol := fun h ↦
  absurd (h (a := [t, k, a]) (b := [t, a, k]) (c := [t, a])
    (R := ({(0, 0), (1, 2), (2, 1)} : Finset (Fin 3 × Fin 3)))
    (S := ({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 2)))
    trivial trivial (by decide)) (by decide)

-- (43): /a/ and /i/ coalesce in [e], which then breaks
theorem not_ficComp_linearity :
    ¬ FICComp (Set.univ : Set (Candidate Segment)) fun c ↦ c.corr.linearityViol := fun h ↦
  absurd (h (a := [a, i]) (b := [e]) (c := [i, e])
    (R := ({(0, 0), (1, 0)} : Finset (Fin 2 × Fin 1)))
    (S := ({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)))
    trivial trivial (by decide)) (by decide)

end Failures

/-! ### The Lena chain shift -/

section Lena

/-- The conjunction of IDENT of two features counts the corresponding pairs that differ in both. -/
def identAnd {α F F' : Type*} [DecidableEq F] [DecidableEq F'] (f : α → F) (f' : α → F') :
    Constraint (Candidate α) := fun c ↦
  (c.corr.filter fun x ↦ f c.input[x.1] ≠ f c.output[x.2] ∧
    f' c.input[x.1] ≠ f' c.output[x.2]).card

theorem isFaithfulness_identAnd {α F F' : Type*} [DecidableEq F] [DecidableEq F'] (f : α → F)
    (f' : α → F') : IsFaithfulness (identAnd f f') := fun b ↦ by
  simp +contextual [identAnd, Candidate.id, Finset.filter_eq_empty_iff]

/-- RAISE counts the steps by which the vowels before a high vowel fall short of a high vowel, two
for a low vowel and one for a mid vowel. -/
def raise : Constraint (Candidate Segment) := fun c ↦ go c.output
where
  /-- The steps of the vowels of a string. -/
  go : List Segment → ℕ
    | [] => 0
    | x :: xs => go xs +
      if x .syllabic = some true ∧ ∃ y ∈ xs, y .syllabic = some true ∧ y .high = some true then
        if x .low = some true then 2 else if x .high = some true then 0 else 1
      else 0

theorem isMarkedness_raise : IsMarkedness raise := fun _ _ h ↦ congrArg raise.go h

/-- The stem vowels of (46), from low to high. -/
def vowel : Fin 3 → Segment := ![a, e, i]

/-- (46): The masculine forms of 'cat', 'saint', 'child', and 'dry' around the stem vowel, /g_tu/,
/s_ntu/, /n_nu/, and /s_ku/. -/
def frames : List (List Segment × List Segment) :=
  [([g], [t, u]), ([s], [nasal, t, u]), ([nasal], [nasal, u]), ([s], [k, u])]

/-- The masculine form with the stem vowel of height `v`. -/
def word (f : List Segment × List Segment) (v : Fin 3) : List Segment := f.1 ++ vowel v :: f.2

/-- The candidate that changes the stem vowel from height `v` to height `w` and no other segment. -/
def shift (f : List Segment × List Segment) (v w : Fin 3) : Candidate Segment :=
  ⟨word f v, word f w, Finset.univ.filter fun x ↦ (x.1 : ℕ) = x.2⟩

/-- The candidates that differ in the stem vowel alone. -/
def shifts (f : List Segment × List Segment) : Set (Candidate Segment) :=
  {c | ∃ v w, c = shift f v w}

variable {f : List Segment × List Segment}

theorem length_word (v w : Fin 3) : (word f v).length = (word f w).length := by simp [word]

theorem shift_self (v : Fin 3) : shift f v v = .id (word f v) := by
  simp only [shift, Candidate.id]
  congr
  ext ⟨i, j⟩
  simp [Fin.ext_iff]

theorem word_injective : ∀ f ∈ frames, Function.Injective (word f) := by
  unfold Function.Injective
  decide

theorem isCandidateSet_shifts (hf : f ∈ frames) : IsCandidateSet (shifts f) where
  id_mem := by
    rintro a b R ⟨v, w, h⟩
    obtain ⟨-, rfl, -⟩ := Candidate.mk.injEq .. ▸ h
    exact ⟨w, w, (shift_self w).symm⟩
  comp_mem := by
    rintro a b c R S ⟨v, w, h⟩ ⟨w', x, h'⟩
    obtain ⟨rfl, rfl, hR⟩ := Candidate.mk.injEq .. ▸ h
    obtain ⟨hw, rfl, hS⟩ := Candidate.mk.injEq .. ▸ h'
    obtain rfl := word_injective f hf hw
    obtain rfl := eq_of_heq hR
    obtain rfl := eq_of_heq hS
    refine ⟨v, x, ?_⟩
    simp only [shift]
    congr
    ext ⟨i, j⟩
    simp only [mem_comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h, h'⟩ ↦ h.trans h', fun h ↦ ⟨⟨i, length_word v w ▸ i.2⟩, rfl, h⟩⟩

theorem integrityViol_shifts : ∀ c ∈ shifts f, c.corr.integrityViol = 0 := by
  rintro _ ⟨v, w, rfl⟩
  refine (integrityViol_eq_zero_iff _).2 fun i j j' h h' ↦ Fin.ext ?_
  exact (Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2

theorem identAnd_shift : ∀ f ∈ frames, ∀ v w, identAnd (· .high) (· .low) (shift f v w) =
    if (v : ℕ) + 2 = w ∨ (w : ℕ) + 2 = v then 1 else 0 := by decide

theorem raise_shift : ∀ f ∈ frames, ∀ v w, raise (shift f v w) = 2 - w := by decide

/-- (47): With the conjunction of IDENT[high] and IDENT[low] above RAISE, each stem vowel surfaces
one step higher, /a/ as [e] and /e/ as [i], and /i/ surfaces unchanged. -/
theorem wins_shift_iff (hf : f ∈ frames) {σ : Ranking.Enumeration (Fin 2) n}
    (hσ : σ.Dominates 0 1) (v w : Fin 3) :
    Wins ![identAnd (· .high) (· .low), raise] σ (shifts f) (shift f v w) ↔
      (w : ℕ) = min ((v : ℕ) + 1) 2 := by
  have h10 : ¬ σ.Dominates 1 0 := lt_asymm hσ
  have hw : Wins ![identAnd (· .high) (· .low), raise] σ (shifts f) (shift f v w) ↔
      ∀ w', σ.profile (fun c k ↦ ![identAnd (· .high) (· .low), raise] k c) (shift f v w) ≤
        σ.profile (fun c k ↦ ![identAnd (· .high) (· .low), raise] k c) (shift f v w') := by
    refine ⟨fun h w' ↦ h.2 _ ⟨v, w', rfl⟩ rfl, fun h ↦ ⟨⟨v, w, rfl⟩, ?_⟩⟩
    rintro _ ⟨v', w', rfl⟩ hv
    obtain rfl := word_injective f hf hv
    exact h w'
  simp only [hw, ← not_lt, Ranking.Enumeration.profile_lt_iff_exists_dominates,
    Fin.exists_fin_two, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    identAnd_shift f hf, raise_shift f hf, hσ, h10, imp_true_iff, imp_false, and_true]
  have h00 : ¬ σ.Dominates 0 0 := lt_irrefl _
  have h11 : ¬ σ.Dominates 1 1 := lt_irrefl _
  simp only [h00, h11, imp_false]
  clear hw
  revert v w
  decide

theorem not_isIdempotent_identAnd (hf : f ∈ frames) {σ : Ranking.Enumeration (Fin 2) n}
    (hσ : σ.Dominates 0 1) :
    ¬ IsIdempotent ![identAnd (· .high) (· .low), raise] σ (shifts f) := fun h ↦ by
  have h' := h ((wins_shift_iff hf hσ 0 1).2 rfl)
  change Wins _ _ _ (.id (word f 1)) at h'
  rw [← shift_self, wins_shift_iff hf hσ] at h'
  exact absurd h' (by decide)

/-- No ranking of IDENT[high], IDENT[low], and RAISE derives the chain shift. -/
theorem isIdempotent_ident (hf : f ∈ frames) (σ : Ranking.Enumeration (Fin 3) n) :
    IsIdempotent ![ident (· .high), ident (· .low), raise] σ (shifts f) :=
  isIdempotent_of_isBasic (isCandidateSet_shifts hf) integrityViol_shifts fun
    | 0 => .inl (.ident fun x : Segment ↦ x .high)
    | 1 => .inl (.ident fun x : Segment ↦ x .low)
    | 2 => .inr isMarkedness_raise

end Lena

end Magri2018
