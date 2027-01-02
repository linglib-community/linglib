module

public import Linglib.Syntax.Minimalist.Merge
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Linarith

/-!
# Marcolli, Larson, and Huijbregts (2025): Sideward Merge and optimality

In head movement a verb joins a functional head that is not at the root of the structure, as *look*
joins *v\** in *look the answer up*. Inserting the verb there would violate the Extension
Condition, by which Merge only acts at the root. The paper derives the movement without a violation,
in two applications of Merge. The verb is first taken out of its phrase and merged with the head,
which is still a separate member of the workspace. This is Sideward Merge. The result then merges
with what is left of the phrase by External Merge. Movement to a phrase, and movement of a phrase,
are derived in the same way.

Sideward Merge is not optimal, and the paper measures by how much. The object that loses a term
becomes smaller, by the number of leaves of the term, where External and Internal Merge make no
object smaller. The object derived has more leaves than the one the term was taken from, by the
number of leaves of the other object, where Internal Merge keeps their number. Both are least when a
head moves to a head. A head that moves to a phrase has the least loss and a phrase that moves to a
head has the least gap, and the two are not comparable unless one measure is given priority. A
phrase that moves to a phrase is never as good as any of these.

The cost of search orders the same operations the other way. It is zero for External and Internal
Merge and positive for Sideward Merge, and within one object it is lower the larger the term is. For
*look the answer up*, loss favors moving *look* alone, and search favors moving *look up*.

Of the conditions on the size of a workspace, one application of Merge satisfies them all exactly
when it removes at most one accessible term, which leaves External Merge and the form of Sideward
Merge used here.

We add an observation about lower copies. The loss of an object is the size of the term taken from
it only if the term is deleted, or leaves a trace that is not counted. If it leaves a copy, no
object becomes smaller, and loss does not distinguish the kinds of movement. The gap is then the sum
of the two sizes, and a head that moves to a head still has the least.

## Implementation notes

* The paper states its results for deletion. Movements are defined here for any residue, and the
  results that need deletion say so.
* The paper measures the loss of complexity in the one object that a term is taken from. The loss of
  an application of Merge is defined here as the sum over the terms it removes, which is ours. The
  two agree for the form of Sideward Merge that the paper ranks.
* Internal Merge has no loss only if the removal of a term and its Merge with the remnant count as
  one operation. The removal alone has the loss of Sideward Merge. The paper counts the two as one,
  and this is an assumption of the ranking and not a result.
* The two measures are compared componentwise, which is how the paper first presents the hierarchy,
  and then with loss before gap, which it goes on to argue for. Neither order puts every movement of
  a phrase to a phrase above every other movement, since the sizes of the objects also matter.
* In the cost of search, the number of members that the two objects come from is an argument.
* The number of accessible terms leaves out the members themselves, as in the paper.

## TODO

* The sizes of workspaces when a term leaves a trace, which the paper does not count.
* The comparison of one application of Sideward Merge to large terms with several to single leaves.
* The restrictions from theta roles and phases, and the dynamics of Merge as a Markov chain.

## References

* [marcolli-larson-huijbregts-2025]
* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace MarcolliLarsonHuijbregts2025

open Minimalist SyntacticObject Workspace

variable {α : Type*} {ρ : Residue α} {x y T R T' R' : SyntacticObject α} {E V W : Workspace α}

/-- The degree of an object is the number of its leaves. -/
abbrev deg (x : SyntacticObject α) : ℕ := x.leaves.card

/-- A head is a single leaf. -/
def IsHead (x : SyntacticObject α) : Prop := ∃ a, x = .leaf a

theorem isHead_iff : IsHead x ↔ deg x = 1 := card_leaves_eq_one_iff.symm

theorem not_isHead_iff : ¬ IsHead x ↔ 1 < deg x := by
  have := x.card_leaves_pos
  rw [isHead_iff, deg]
  omega

theorem deg_eq_of_isCut (h : SyntacticObject.IsCut .deletion {x} T R) : deg T = deg x + deg R := by
  simpa using congrArg Multiset.card h.leaves_eq

/-! ### Movement by Sideward Merge -/

/-- (3.4), (8.1): a movement takes `term` out of `source` and merges it with `host`, and the result
merges with what is left, `rest`. -/
structure Movement (ρ : Residue α) where
  /-- The term that moves. -/
  term : SyntacticObject α
  /-- The object it is taken from. -/
  source : SyntacticObject α
  /-- What is left of the source. -/
  rest : SyntacticObject α
  /-- The object it merges with. -/
  host : SyntacticObject α
  isCut : SyntacticObject.IsCut ρ {term} source rest

namespace Movement

/-- The object that a movement derives. -/
def result (m : Movement ρ) : SyntacticObject α := m.term * m.host * m.rest

/-- A movement is Sideward Merge followed by External Merge, both at a root. -/
theorem exists_mergeStep_externalMerge (m : Movement ρ) (W : Workspace α) :
    ∃ U, MergeStep ρ {m.term} (m.host ::ₘ m.source ::ₘ W) U ∧ ExternalMerge U (m.result ::ₘ W) :=
  ⟨_, mergeStep_singleton_iff.2 ⟨m.host, m.source, m.rest, W, m.isCut, rfl, rfl⟩, .merge W _ _⟩

/-- §8.1: the loss of complexity is the number of leaves by which the source becomes smaller. -/
def loss (m : Movement ρ) : ℕ := deg m.source - deg m.rest

/-- §8.2.2: the degree gap is the number of leaves that the result has beyond those of the source,
which is zero for Internal Merge. -/
def gap (m : Movement ρ) : ℕ := deg m.result - deg m.source

section Deletion

variable (m n : Movement (.deletion : Residue α))

theorem loss_eq : m.loss = deg m.term := by
  have := deg_eq_of_isCut m.isCut
  unfold loss
  omega

theorem gap_eq : m.gap = deg m.host := by
  have := deg_eq_of_isCut m.isCut
  simp only [gap, result, deg, leaves_mul, Multiset.card_add] at *
  omega

/-- The two violations of a movement, the loss and the gap. -/
def violation : ℕ × ℕ := (m.loss, m.gap)

theorem violation_eq : m.violation = (deg m.term, deg m.host) := by
  rw [violation, loss_eq, gap_eq]

theorem one_le_violation : (1, 1) ≤ m.violation := by
  rw [violation_eq]
  exact ⟨m.term.card_leaves_pos, m.host.card_leaves_pos⟩

/-- §8.3: the violations are least exactly when a head moves to a head. -/
theorem violation_eq_one_iff : m.violation = (1, 1) ↔ IsHead m.term ∧ IsHead m.host := by
  rw [violation_eq, Prod.mk.injEq, isHead_iff, isHead_iff]

variable {m n}

-- §8.3: movement of a head to a phrase and movement of a phrase to a head are not comparable.
theorem not_le_and_not_ge (hm : IsHead m.term) (hm' : ¬ IsHead m.host) (hn : ¬ IsHead n.term)
    (hn' : IsHead n.host) : ¬ m.violation ≤ n.violation ∧ ¬ n.violation ≤ m.violation := by
  rw [isHead_iff] at hm hn'
  rw [not_isHead_iff] at hm' hn
  simp only [violation_eq, Prod.mk_le_mk]
  omega

-- §8.3: movement of a phrase to a phrase is never as good as a movement with a head.
theorem not_violation_le (hm : ¬ IsHead m.term) (hm' : ¬ IsHead m.host)
    (hn : IsHead n.term ∨ IsHead n.host) : ¬ m.violation ≤ n.violation := by
  rw [not_isHead_iff] at hm hm'
  rw [isHead_iff, isHead_iff] at hn
  simp only [violation_eq, Prod.mk_le_mk]
  omega

-- §8.3: with loss before gap, movement of a head is better than movement of a phrase, whatever
-- they move to.
theorem toLex_violation_lt (hm : IsHead m.term) (hn : ¬ IsHead n.term) :
    toLex m.violation < toLex n.violation := by
  rw [isHead_iff] at hm
  rw [not_isHead_iff] at hn
  rw [violation_eq, violation_eq, Prod.Lex.toLex_lt_toLex]
  exact .inl (by simpa only [hm] using hn)

end Deletion

/-! ### Lower copies -/

/-- With copies, no source becomes smaller, so loss does not distinguish movements. -/
@[simp] theorem loss_copy (m : Movement (.copy : Residue α)) : m.loss = 0 := by
  rw [loss, m.isCut.eq_of_copy, Nat.sub_self]

-- With copies, the gap is the size of the term and of the host together.
theorem gap_copy (m : Movement (.copy : Residue α)) : m.gap = deg m.term + deg m.host := by
  simp only [gap, result, m.isCut.eq_of_copy, deg, leaves_mul, Multiset.card_add]
  omega

-- With traces that are not counted, the source becomes smaller by the size of the term, as under
-- deletion.
theorem card_filter_trace [DecidableEq α] {t : α} (m : Movement (.trace t)) :
    (m.source.leaves.filter (· ≠ t)).card =
      (m.term.leaves.filter (· ≠ t)).card + (m.rest.leaves.filter (· ≠ t)).card := by
  have := congrArg (fun s ↦ (s.filter (· ≠ t)).card) m.isCut.leaves_add
  simpa [Multiset.filter_add, Multiset.filter_singleton] using this

end Movement

/-! ### The loss of an application of Merge -/

/-- The loss of an application of Merge that removes the accessible terms `E` under deletion, summed
over `E`. -/
abbrev stepLoss (E : Workspace α) : ℕ := E.leaves.card

theorem stepLoss_term (m : Movement (.deletion : Residue α)) : stepLoss {m.term} = m.loss := by
  rw [m.loss_eq, stepLoss, leaves_singleton]

-- An application of Merge has no loss exactly when it is External Merge.
theorem stepLoss_eq_zero_iff (h : MergeStep ρ E V W) : stepLoss E = 0 ↔ ExternalMerge V W := by
  rw [stepLoss, Multiset.card_eq_zero, leaves_eq_zero]
  refine ⟨fun hE ↦ mergeStep_zero_iff.1 (hE ▸ h), fun h' ↦ ?_⟩
  have h₁ := h.card_add_one
  have h₂ := (mergeStep_zero_iff (ρ := ρ).2 h').card_add_one
  rw [Multiset.card_zero] at h₂
  exact Multiset.card_eq_zero.1 (by omega)

-- An application of Merge with a loss of one moves a head to another member.
theorem exists_of_stepLoss_eq_one (h : MergeStep ρ E V W) (hE : stepLoss E = 1) :
    ∃ (x y T R : SyntacticObject α) (U : Workspace α), IsHead x ∧
      SyntacticObject.IsCut ρ {x} T R ∧ V = y ::ₘ T ::ₘ U ∧ W = (x * y) ::ₘ R ::ₘ U := by
  have h₁ := card_terms_add_card E
  have h₂ := card_le_card_terms E
  have h₃ : E ≠ 0 := by rintro rfl; simp [stepLoss] at hE
  have h₄ := Multiset.card_pos.2 h₃
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 (show E.card = 1 by rw [stepLoss] at hE; omega)
  obtain ⟨y, T, R, U, hc, hV, hW⟩ := mergeStep_singleton_iff.1 h
  exact ⟨x, y, T, R, U, isHead_iff.2 (by simpa [stepLoss] using hE), hc, hV, hW⟩

/-! ### The cost of search -/

/-- (7.1), (7.2): the cost of finding `x` in `T`, or of what is left of `T`, is its share of the
leaves. -/
def extractionCost (x T : SyntacticObject α) : ℚ := deg x / deg T

/-- (7.3): the cost of the Merge of `x`, found in `T`, with `y`, found in `T'`, where `b` is the
number of members they come from. -/
def searchCost (b : ℚ) (x T y T' : SyntacticObject α) : ℚ :=
  b - extractionCost x T - extractionCost y T'

theorem deg_pos (x : SyntacticObject α) : (0 : ℚ) < deg x := by exact_mod_cast x.card_leaves_pos

@[simp] theorem extractionCost_self (T : SyntacticObject α) : extractionCost T T = 1 :=
  div_self (deg_pos T).ne'

theorem extractionCost_lt_one (h : SyntacticObject.IsCut .deletion {x} T R) :
    extractionCost x T < 1 := by
  rw [extractionCost, div_lt_one (deg_pos T)]
  have := deg_eq_of_isCut h
  have := R.card_leaves_pos
  exact_mod_cast (by unfold deg at *; omega : deg x < deg T)

-- Proposition 7.2: External Merge has no cost.
theorem searchCost_external (x y : SyntacticObject α) : searchCost 2 x x y y = 0 := by
  rw [searchCost, extractionCost_self, extractionCost_self]
  norm_num

-- Proposition 7.2: Internal Merge has no cost.
theorem searchCost_internal (h : SyntacticObject.IsCut .deletion {x} T R) :
    searchCost 1 x T R T = 0 := by
  have hT := (deg_pos T).ne'
  have h' : (deg T : ℚ) = deg x + deg R := by exact_mod_cast deg_eq_of_isCut h
  rw [searchCost, extractionCost, extractionCost, sub_sub, ← add_div, ← h', div_self hT, sub_self]

-- Proposition 7.2: the Merge of a term with another member has a cost.
theorem searchCost_termMember_pos (h : SyntacticObject.IsCut .deletion {x} T R) :
    0 < searchCost 2 x T y y := by
  have := extractionCost_lt_one h
  rw [searchCost, extractionCost_self]
  linarith

-- Proposition 7.2: the Merge of terms of two members has a cost.
theorem searchCost_termTerm_pos (h : SyntacticObject.IsCut .deletion {x} T R)
    (h' : SyntacticObject.IsCut .deletion {y} T' R') : 0 < searchCost 2 x T y T' := by
  have := extractionCost_lt_one h
  have := extractionCost_lt_one h'
  rw [searchCost]
  linarith

-- Proposition 7.2: the Merge of two terms of one member has a cost.
theorem searchCost_sameMember_pos (h : SyntacticObject.IsCut .deletion {x, y} T R) :
    0 < searchCost 1 x T y T := by
  have h₁ := congrArg Multiset.card h.leaves_eq
  have := R.card_leaves_pos
  simp only [Multiset.insert_eq_cons, leaves_cons, leaves_singleton, Multiset.card_add] at h₁
  rw [searchCost, extractionCost, extractionCost, sub_sub, ← add_div, sub_pos,
    div_lt_one (deg_pos T)]
  exact_mod_cast (by unfold deg; omega : deg x + deg y < deg T)

/-- §7.5: among movements from one source, search costs less exactly when more is lost. -/
theorem searchCost_lt_iff {m n : Movement (.deletion : Residue α)} (h : m.source = n.source) :
    searchCost 2 m.term m.source m.host m.host < searchCost 2 n.term n.source n.host n.host ↔
      n.loss < m.loss := by
  rw [m.loss_eq, n.loss_eq, searchCost, searchCost, extractionCost_self, extractionCost_self,
    sub_lt_sub_iff_right, sub_lt_sub_iff_left, extractionCost, extractionCost, h,
    div_lt_div_iff_of_pos_right (deg_pos _), Nat.cast_lt]

/-! ### The size of a workspace -/

/-- The accessible terms of a workspace, without its members. -/
def accessible (W : Workspace α) : ℕ := W.terms.card - W.card

theorem accessible_add (W : Workspace α) : accessible W + 2 * W.card = 2 * W.leaves.card := by
  have := card_le_card_terms W
  have := card_terms_add_card W
  unfold accessible
  omega

/-- Definition 7.3: the conditions on a change of a workspace. -/
structure IsOptimal (V W : Workspace α) : Prop where
  /-- No divergence: the number of members does not grow. -/
  card_le : W.card ≤ V.card
  /-- No information loss: the number of accessible terms does not fall. -/
  accessible_le : accessible V ≤ accessible W
  /-- Minimal Yield: the number of terms stays the same or grows by one. -/
  card_terms : W.terms.card = V.terms.card ∨ W.terms.card = V.terms.card + 1

-- Under deletion there is no information loss exactly when there is no divergence.
theorem accessible_le_iff (h : V.leaves = W.leaves) :
    accessible V ≤ accessible W ↔ W.card ≤ V.card := by
  have := accessible_add V
  have := accessible_add W
  rw [h] at *
  omega

/-- §7.3: an application of Merge satisfies the conditions exactly when it removes at most one
accessible term. -/
theorem isOptimal_iff (h : MergeStep .deletion E V W) : IsOptimal V W ↔ E.card ≤ 1 := by
  have h₁ := h.card_add_one
  have h₂ := card_terms_add_card V
  have h₃ := card_terms_add_card W
  rw [h.leaves_eq] at h₃
  refine ⟨fun h' ↦ by have := h'.card_le; omega, fun hE ↦ ⟨by omega, ?_, by omega⟩⟩
  exact (accessible_le_iff h.leaves_eq.symm).2 (by omega)

-- §7.3: Internal Merge satisfies the conditions.
theorem isOptimal_internalMerge (h : InternalMerge .deletion V W) : IsOptimal V W := by
  have h₁ := h.card_eq
  have h₂ := card_terms_add_card V
  have h₃ := card_terms_add_card W
  rw [h.leaves_eq] at h₃
  exact ⟨h₁.le, (accessible_le_iff h.leaves_eq.symm).2 h₁.le, by omega⟩

/-! ### *Look the answer up* -/

/-- The leaves of the example, with `v` for the light verb. -/
inductive Word
  | v | look | up | the | answer
  deriving DecidableEq

namespace Word

/-- The phrase *look up the answer*, before the verb moves. -/
def phrase : SyntacticObject Word := leaf look * leaf up * (leaf the * leaf answer)

/-- (3.5): *look* moves to the light verb. -/
def moveLook : Movement (.deletion : Residue Word) where
  term := leaf look
  source := phrase
  rest := leaf up * (leaf the * leaf answer)
  host := leaf v
  isCut := isCut_deletion_singleton_iff.2 (.mul _ (.sister _))

/-- (3.6): *look up* moves to the light verb. -/
def moveLookUp : Movement (.deletion : Residue Word) where
  term := leaf look * leaf up
  source := phrase
  rest := leaf the * leaf answer
  host := leaf v
  isCut := isCut_deletion_singleton_iff.2 (.sister _)

-- The result of (3.5).
theorem result_moveLook :
    moveLook.result = leaf v * leaf look * (leaf the * leaf answer * leaf up) := by
  change leaf look * leaf v * (leaf up * (leaf the * leaf answer)) = _
  rw [mul_comm (leaf look), mul_comm (leaf up)]

-- Moving *look* alone has the smaller violation, and moving *look up* the smaller cost of
-- search.
theorem violation_lt_and_searchCost_lt :
    moveLook.violation < moveLookUp.violation ∧
      searchCost 2 moveLookUp.term phrase moveLookUp.host moveLookUp.host <
        searchCost 2 moveLook.term phrase moveLook.host moveLook.host := by
  have h : moveLook.loss < moveLookUp.loss := by
    rw [Movement.loss_eq, Movement.loss_eq]
    simp [moveLook, moveLookUp, deg]
  refine ⟨?_, (searchCost_lt_iff (m := moveLookUp) (n := moveLook) rfl).2 h⟩
  exact Prod.mk_lt_mk_of_lt_of_le h (by rw [Movement.gap_eq, Movement.gap_eq]; rfl)

end Word

end MarcolliLarsonHuijbregts2025
