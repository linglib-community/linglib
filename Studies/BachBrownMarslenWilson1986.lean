module

public import Linglib.Data.Examples.BachBrownMarslenWilson1986
public import Linglib.Data.Statistics.BachBrownMarslenWilson1986
public import Linglib.Core.Order.ParentMap
public import Linglib.Syntax.WordOrder.Projectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.NormNum

/-!
# Bach, Brown, and Marslen-Wilson (1986): Crossed and nested dependencies

In Dutch and German a clause can end in a cluster of verbs that follows all their noun phrases.
Dutch orders the cluster from the matrix verb down and German from the most deeply embedded verb up,
so the dependencies between noun phrases and verbs cross in Dutch and nest in German, and the German
order is the only one whose dependency tree is planar, the only one a push-down store can match
(Evers). For Dutch, no context-free grammar assigns the clusters their trees. Yet Bach, Brown, and
Marslen-Wilson found the Dutch sentences the easier to understand from two embedded clauses on.

The paper's explanation is what a listener can do with a clause when its verb arrives. A clause can
be connected up to the matrix once every verb above it has been heard, and that is the case on
arrival exactly when its dependency crosses every dependency above it, so the Dutch order is the
only one that connects every clause on arrival. The German order holds each clause below the matrix
in store until the verbs above it arrive. From three verbs on, the innermost clause is held past the
next verb, and that is where the Dutch advantage in comprehension appears. The Dutch advantage by
noun phrase peaks at the innermost clause, the clause German holds longest, although both orders
connect it at the last verb.

## Main results

* `BachBrownMarslenWilson1986.isPlanar_cluster_iff`: the German order is the only one whose
  dependency tree is planar.
* `BachBrownMarslenWilson1986.held_eq_zero_iff_alternate`: a clause is connected on arrival exactly
  when its dependency crosses every dependency above it.
* `BachBrownMarslenWilson1986.forall_held_eq_zero_iff`: the Dutch order is the only one that
  connects every clause on arrival.
* `BachBrownMarslenWilson1986.forall_gap_lt_iff`: the innermost German clause is held past the next
  verb where the Dutch advantage appears.
* `BachBrownMarslenWilson1986.errorDifference_lt_np3_iff`: the Dutch advantage peaks at the
  innermost clause.

## Implementation notes

* A cluster of `n` verbs is a permutation `σ` of `Fin n`: the verbs are indexed from the matrix verb
  `0` down, and `σ i` is the position of verb `i` in the cluster. The Dutch order is `1`, the German
  `Fin.revPerm` (Figure 1).
* The noun phrases are the subjects of the verbs, in the order of their verbs, which is what the
  question task asks about; the object of the last verb is left out. In the string of subjects and
  cluster, subject `i` is at `i` and verb `i` at `n + σ i`, so two dependencies cross when they
  `Alternate`.
* The dependency tree `clauses` adds to Figure 1's arcs between verbs and their subjects the arcs
  from each verb to the verb it embeds, so that the matrix verb roots a tree; those arcs join
  neighbours in either order and cross nothing. The tree is the same for every cluster order, and
  `cluster σ` arranges its words.
* A Level-`n` Test sentence has an `n`-verb cluster.
* The model ranks cluster orders. Why both languages break down from Level 3 on, the paper's second
  open question (p. 261), is not modelled.

## References

* [bach-brown-marslen-wilson-1986]
* [evers-1975]
* [bresnan-etal-1982]
-/

@[expose] public section

namespace BachBrownMarslenWilson1986

open Finset Data.Statistics WordOrder

variable {n : ℕ} (σ : Equiv.Perm (Fin n))

/-! ### Clauses held in store -/

/-- The cluster position at which the clause of verb `i` is connected up to the matrix is the last
position among the verbs `0, …, i` from the matrix down to it. -/
def connection (i : Fin n) : Fin n := (Iic i).sup' nonempty_Iic σ

/-- The number of verbs for which the clause of verb `i` is held in store: those after its own
verb, up to the one that connects it. -/
def held (i : Fin n) : ℕ := connection σ i - σ i

variable {σ}

theorem connection_le_iff {i k : Fin n} : connection σ i ≤ k ↔ ∀ j ≤ i, σ j ≤ k := by
  simp [connection]

theorem apply_le_connection {i j : Fin n} (h : j ≤ i) : σ j ≤ connection σ i :=
  le_sup' σ (mem_Iic.2 h)

theorem le_connection (i : Fin n) : σ i ≤ connection σ i := apply_le_connection le_rfl

theorem held_add (i : Fin n) : held σ i + σ i = connection σ i :=
  Nat.sub_add_cancel (le_connection i)

-- A clause is held for no verb exactly when its verb's position is a left-to-right maximum of `σ`.
theorem held_eq_zero_iff {i : Fin n} : held σ i = 0 ↔ ∀ j < i, σ j < σ i := by
  rw [held, Nat.sub_eq_zero_iff_le, ← Fin.le_def, connection_le_iff]
  refine ⟨fun h j hj ↦ (h j hj.le).lt_of_ne (σ.injective.ne hj.ne), fun h j hj ↦ ?_⟩
  rcases hj.lt_or_eq with hj | rfl
  exacts [(h j hj).le, le_rfl]

@[simp] theorem connection_one (i : Fin n) : connection 1 i = i :=
  le_antisymm (connection_le_iff.2 fun _ ↦ id) (le_connection (σ := 1) i)

@[simp] theorem held_one (i : Fin n) : held 1 i = 0 := by simp [held]

theorem val_connection_revPerm (i : Fin n) : (connection Fin.revPerm i : ℕ) = n - 1 := by
  have h : connection Fin.revPerm i = Fin.revPerm ⟨0, i.pos⟩ :=
    le_antisymm (connection_le_iff.2 fun j _ ↦ Fin.rev_le_rev.2 (Nat.zero_le _))
      (apply_le_connection (Nat.zero_le _))
  simp [h]

@[simp] theorem held_revPerm (i : Fin n) : held Fin.revPerm i = i := by
  have := i.isLt
  rw [held, val_connection_revPerm, Fin.revPerm_apply, Fin.val_rev]
  omega

-- Summed over a cluster, the time the clauses are connected up to the matrix exceeds the time
-- they are held by the sum of the positions, which is the same for every order.
theorem sum_connection :
    ∑ i, (connection σ i : ℕ) = ∑ i, held σ i + ∑ i : Fin n, (i : ℕ) := by
  rw [← Equiv.sum_comp σ (fun i : Fin n ↦ (i : ℕ)), ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ (held_add i).symm

/-! ### Crossed and nested dependencies -/

/-- The position of the subject of verb `i`, among the subjects before the cluster. -/
def subject (i : Fin n) : Fin (n + n) := Fin.castAdd n i

variable (σ) in
/-- The position of verb `i`, in the cluster after the subjects. -/
def verb (i : Fin n) : Fin (n + n) := Fin.natAdd n (σ i)

theorem alternate_iff {i j : Fin n} :
    Alternate (subject i) (verb σ i) (subject j) (verb σ j) ↔ i < j ∧ σ i < σ j := by
  have := j.isLt
  simp only [Alternate, subject, verb, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega

/-- A clause is connected up to the matrix as soon as its verb is heard exactly when its
dependency crosses the dependency of every clause above it. -/
theorem held_eq_zero_iff_alternate {i : Fin n} :
    held σ i = 0 ↔ ∀ j < i, Alternate (subject j) (verb σ j) (subject i) (verb σ i) := by
  simp only [held_eq_zero_iff, alternate_iff]
  exact forall₂_congr fun j hj ↦ (and_iff_right hj).symm

private theorem eq_one_of_strictMono {τ : Equiv.Perm (Fin n)} (h : StrictMono τ) : τ = 1 :=
  Equiv.ext fun i ↦ Fin.ext (Fin.coe_orderIso_apply (h.orderIsoOfSurjective τ τ.surjective) i)

/-- The crossed, Dutch order is the only cluster order in which every clause is connected up to
the matrix as soon as its verb is heard. -/
theorem forall_held_eq_zero_iff : (∀ i, held σ i = 0) ↔ σ = 1 := by
  refine ⟨fun h ↦ eq_one_of_strictMono fun j i hji ↦ held_eq_zero_iff.1 (h i) j hji, ?_⟩
  rintro rfl i
  exact held_one i

theorem forall_not_alternate_iff :
    (∀ i j, ¬ Alternate (subject i) (verb σ i) (subject j) (verb σ j)) ↔ σ = Fin.revPerm := by
  simp only [alternate_iff, not_and, not_lt]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : Fin.revPerm * σ = 1 := eq_one_of_strictMono fun i j hij ↦
      Fin.rev_lt_rev.2 ((h i j hij).lt_of_ne (σ.injective.ne hij.ne'))
    exact Equiv.ext fun i ↦ Fin.rev_eq_iff.1 (Equiv.congr_fun this i)
  · rintro rfl i j hij
    exact Fin.rev_le_rev.2 hij.le

theorem exists_one_lt_held_revPerm_iff :
    (∃ i, 1 < held (Fin.revPerm : Equiv.Perm (Fin n)) i) ↔ 2 < n := by
  simp only [held_revPerm]
  exact ⟨fun ⟨i, hi⟩ ↦ by have := i.isLt; omega, fun h ↦ ⟨⟨2, h⟩, by simp⟩⟩

@[simp] theorem subject_inj {i j : Fin n} : subject i = subject j ↔ i = j := by
  simp [subject, Fin.ext_iff]

@[simp] theorem verb_inj {i j : Fin n} : verb σ i = verb σ j ↔ i = j := by
  simp [verb]

@[simp] theorem subject_ne_verb (i j : Fin n) : subject i ≠ verb σ j := by
  simp [subject, verb, Fin.ext_iff]; omega

@[simp] theorem verb_ne_subject (i j : Fin n) : verb σ j ≠ subject i := (subject_ne_verb i j).symm

/-! ### The dependency tree of a cluster -/

section Tree

variable [NeZero n]

omit [NeZero n] in
private theorem iterate_inr (m i : ℕ) (hi : i < n) :
    (Sum.elim .inr fun i : Fin n ↦ .inr ⟨i - 1, by omega⟩ : Fin n ⊕ Fin n → Fin n ⊕ Fin n)^[m]
      (.inr ⟨i, hi⟩) = .inr ⟨i - m, by omega⟩ := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Sum.elim_inr, ih]
    simp only [Sum.inr.injEq, Fin.mk.injEq]
    omega

variable (n) in
/-- The dependency tree of the subjects, on the left, and the verbs, on the right: each verb heads
its subject and the verb it embeds, the matrix verb being the root. Figure 1 draws only the arcs
between verbs and their arguments. -/
abbrev clauses : ParentMap (Fin n ⊕ Fin n) where
  parent := Sum.elim .inr fun i ↦ .inr ⟨i - 1, by omega⟩
  root := .inr 0
  iterate_eq_root v := by
    have hn := NeZero.pos n
    rw [Fintype.card_sum, Fintype.card_fin]
    obtain ⟨m, hm⟩ : ∃ m, n + n = m + 1 := ⟨n + n - 1, by omega⟩
    rcases v with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [hm, Function.iterate_succ_apply, Sum.elim_inl, iterate_inr]
      exact congrArg _ (Fin.ext (by simp; omega))
    · rw [iterate_inr]
      exact congrArg _ (Fin.ext (by simp; omega))

variable (σ) in
/-- The arrangement of a clause-final cluster consists of the subjects in the order of their verbs,
then the verbs in the order `σ`. -/
def cluster : Arrangement (clauses n) (n + n) :=
  (clauses n).equiv.trans (((Equiv.refl _).sumCongr σ).trans finSumFinEquiv)

theorem cluster_inl (i : Fin n) : cluster σ (.inl i : Fin n ⊕ Fin n) = subject i := rfl

theorem cluster_inr (i : Fin n) : cluster σ (.inr i : Fin n ⊕ Fin n) = verb σ i := rfl

/-- The two kinds of arc, by the positions of their ends. -/
private theorem exists_of_covBy {a b : clauses n} (h : a ⋖ b) :
    (∃ i, cluster σ a = verb σ i ∧ cluster σ b = subject i) ∨
      ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ cluster σ a = verb σ i ∧ cluster σ b = verb σ j := by
  obtain ⟨hb, rfl⟩ := (clauses n).covBy_iff.1 h
  rcases b with j | j
  · exact .inl ⟨j, rfl, rfl⟩
  · have hj : (j : ℕ) ≠ 0 := fun e ↦ hb (congrArg Sum.inr (Fin.ext (by simpa using e)))
    exact .inr ⟨⟨j - 1, by omega⟩, j, by simp; omega, rfl, rfl⟩

/-- The nested, German order is the only cluster order in which the dependency tree is planar, no
two of its arcs crossing. -/
theorem isPlanar_cluster_iff : (cluster σ).IsPlanar ↔ σ = Fin.revPerm := by
  have hs (i : Fin n) : (SimpleGraph.hasse (clauses n)).Adj (.inl i : Fin n ⊕ Fin n)
      (.inr i : Fin n ⊕ Fin n) :=
    .inr ((clauses n).covBy_iff.2 ⟨Sum.inl_ne_inr, rfl⟩)
  refine ⟨fun h ↦ forall_not_alternate_iff.1 fun i j ↦ h (hs i) (hs j), ?_⟩
  rintro rfl a b c d hab hcd
  have hab := hab.imp (exists_of_covBy (σ := Fin.revPerm)) (exists_of_covBy (σ := Fin.revPerm))
  have hcd := hcd.imp (exists_of_covBy (σ := Fin.revPerm)) (exists_of_covBy (σ := Fin.revPerm))
  rcases hab with (⟨⟨i, hi⟩, h₁, h₂⟩ | ⟨⟨i, hi⟩, ⟨i', hi'⟩, hii, h₁, h₂⟩) |
      (⟨⟨i, hi⟩, h₁, h₂⟩ | ⟨⟨i, hi⟩, ⟨i', hi'⟩, hii, h₁, h₂⟩) <;>
    rcases hcd with (⟨⟨j, hj⟩, h₃, h₄⟩ | ⟨⟨j, hj⟩, ⟨j', hj'⟩, hjj, h₃, h₄⟩) |
      (⟨⟨j, hj⟩, h₃, h₄⟩ | ⟨⟨j, hj⟩, ⟨j', hj'⟩, hjj, h₃, h₄⟩) <;>
    rw [h₁, h₂, h₃, h₄] <;>
    simp only [Alternate, subject, verb, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd,
      Fin.revPerm_apply, Fin.val_rev] at * <;>
    omega

end Tree

/-! ### The comprehension task -/

/-- The Paraphrase score less the Test score of a row of comprehension scores, the difference in
error rate that Figure 3 plots. -/
def Comprehension.gap (r : Comprehension) : ℚ := r.para.toRat - r.test.toRat

/-- Table 3 and Figure 3: on the comprehension task, the Dutch group's Test–Paraphrase
difference is below both German groups' exactly at the level at which the German order first
holds a clause past the next verb, Level 3 rather than Level 2, where "the higher structure can be
immediately completed when the next verb is heard" (Discussion, p. 261). The rating means of
Table 1 put the Dutch difference lowest from Level 2 on, by 0.04 against German/Participle at
Level 2. -/
theorem forall_gap_lt_iff {r : Comprehension} (hr : r ∈ comprehension) (hd : r.group = .dutch) :
    (∀ s ∈ comprehension, s.level = r.level → s.group ≠ .dutch → r.gap < s.gap) ↔
      ∃ i, 1 < held (Fin.revPerm : Equiv.Perm (Fin r.level)) i := by
  rw [exists_one_lt_held_revPerm_iff]
  simp only [comprehension, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> cases hd <;>
    simp [comprehension, Comprehension.gap, Decimal.toRat] <;> norm_num

/-- The verb whose subject a questioned noun phrase of a Level 3 sentence is. -/
def NounPhrase.verb : NounPhrase → Fin 3
  | .np1 => 0
  | .np2 => 1
  | .np3 => 2

/-- How far the Dutch Test–Paraphrase difference of error rate lies below a German group's. -/
def advantage (g : Group) (k : NounPhrase) : ℚ :=
  (errorDifference g k).difference.toRat - (errorDifference .dutch k).difference.toRat

/-- Tables 4 and 5 and the Discussion, pp. 260–261: against either German group, the Dutch
advantage in the Test–Paraphrase difference of error rate is greatest for NP3, as the time the
German order holds a clause is greatest for the innermost clause. The time at which a clause is
connected up to the matrix predicts no advantage there, since both orders connect the innermost
clause at the last verb (`connection_one`, `val_connection_revPerm`). With German/Participle, the
advantage for NP1 exceeds that for NP2, against the time held. -/
theorem errorDifference_lt_np3_iff (g : Group) (hg : g ≠ .dutch) (k : NounPhrase) :
    advantage g k < advantage g .np3 ↔
      held Fin.revPerm k.verb - held 1 k.verb <
        held Fin.revPerm NounPhrase.np3.verb - held 1 NounPhrase.np3.verb := by
  cases g <;> cases k <;> simp_all [advantage, errorDifference, NounPhrase.verb, Decimal.toRat] <;>
    norm_num

-- Table 5 is Table 4's Paraphrase minus Test score in every cell but one
theorem errorDifference_eq_sub_iff (g : Group) (k : NounPhrase) :
    (errorDifference g k).difference.toRat =
        (comprehensionByNP g k).para.toRat - (comprehensionByNP g k).test.toRat ↔
      (g, k) ≠ (.germanPart, .np2) := by
  cases g <;> cases k <;> simp [errorDifference, comprehensionByNP, Decimal.toRat] <;> norm_num

end BachBrownMarslenWilson1986
