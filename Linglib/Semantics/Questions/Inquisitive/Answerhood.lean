module

public import Linglib.Semantics.Questions.Inquisitive.Polar
public import Linglib.Semantics.Questions.Inquisitive.Constituent
public import Linglib.Semantics.Questions.Inquisitive.OfPartition
public import Linglib.Semantics.Questions.Partition.Answer
public import Mathlib.Order.Filter.Ker

/-!
# Answerhood predicates on questions

An information state `σ`, a set of worlds, can answer a question in several senses. It *resolves*
the question if it is one of the states in it, which for a normal question means that it is included
in some alternative. It *completely answers* the question if it decides every alternative, by
entailing or excluding it, and it *partially answers* the question if it decides at least one.

For *where can I get coffee?*, the information that there is coffee at the corner shop resolves the
question, and a list of all the places that have coffee and all those that do not completely answers
it. The first is the mention-some reading of the question and the second is the mention-all reading.

A common ground *decides* a set of answers if one of them follows from it. A common ground that
decides the alternatives of a question resolves the question, and need not answer it completely.

A narrower partial answer *excludes* an alternative, that is, some alternative is false throughout
`σ`. On a question with at least two alternatives that are pairwise disjoint, the two notions of
partial answer coincide.

## Main definitions

* `Inquisitive.Proposition.CompletelyAnsweredBy`: a state decides every alternative.
* `Inquisitive.Proposition.PartiallyAnsweredBy`: a state decides some alternative.
* `Inquisitive.Proposition.Excludes`: a state excludes some alternative.
* `Inquisitive.DecidedBy`: some member of a set of answers follows from a common ground.

## Implementation notes

`CompletelyAnsweredBy` decides each alternative. To entail every alternative would be `σ ⊆ ⋂ alt Q`,
which only the empty state satisfies for a partition question with two or more cells. The decided
form is Groenendijk and Stokhof's strong exhaustivity on partition questions.

Mention-some answerhood is resolution itself. A further conjunct "and not all alternatives" would
rule out a state with a single world as a mention-some answer. The empty state answers every
question vacuously, as in Roberts.

On a partition question, information `K ∩ m` that is closer to an answer than `K` in the sense of
Groenendijk and Stokhof excludes an alternative, and the converse holds if every cell is compatible
with `K`. Exclusion counts an alternative that `K` has already ruled out, and closeness to an answer
does not.

## References

* [ciardelli-groenendijk-roelofsen-2018]
* [farkas-bruce-2010]
* [groenendijk-stokhof-1984]
* [roberts-2012]
* [theiler-etal-2018]
-/

@[expose] public section

namespace Inquisitive.Proposition

variable {W : Type*}

/-- `σ` partially answers `Q` if it settles some alternative positively
(`σ ⊆ p`) or negatively (`σ ⊆ pᶜ`). -/
def PartiallyAnsweredBy (Q : Proposition (Set W)) (σ : Set W) : Prop :=
  ∃ p ∈ alt Q, σ ⊆ p ∨ σ ⊆ pᶜ

/-- `σ` mention-all answers `Q` if it decides every alternative, either
entailing it or ruling it out. -/
def CompletelyAnsweredBy (Q : Proposition (Set W)) (σ : Set W) : Prop :=
  ∀ p ∈ alt Q, σ ⊆ p ∨ σ ⊆ pᶜ

/-- `σ` excludes an alternative of `Q`: some alternative is false throughout `σ`. -/
def Excludes (σ : Set W) (Q : Proposition (Set W)) : Prop :=
  ∃ p ∈ alt Q, σ ⊆ pᶜ

variable {σ : Set W} {Q : Proposition (Set W)}

/-! ### Basic relationships -/

theorem mem_of_exists_alt_subset (h : ∃ p ∈ alt Q, σ ⊆ p) : σ ∈ Q :=
  let ⟨_, hp, hsub⟩ := h
  Q.isLowerSet hsub (alt_subset _ hp)

theorem mem_iff_exists_alt_subset (hQ : Q.IsNormal) : σ ∈ Q ↔ ∃ p ∈ alt Q, σ ⊆ p :=
  ⟨fun h ↦ hQ h, mem_of_exists_alt_subset⟩

theorem partiallyAnsweredBy_of_mem (hQ : Q.IsNormal) (h : σ ∈ Q) :
    PartiallyAnsweredBy Q σ :=
  let ⟨p, hp, hsub⟩ := hQ h
  ⟨p, hp, Or.inl hsub⟩

theorem partiallyAnsweredBy_of_mem_alt {p : Set W} (h : p ∈ alt Q) :
    PartiallyAnsweredBy Q p :=
  ⟨p, h, Or.inl subset_rfl⟩

theorem partiallyAnsweredBy_compl_of_mem_alt {p : Set W} (h : p ∈ alt Q) :
    PartiallyAnsweredBy Q pᶜ :=
  ⟨p, h, Or.inr subset_rfl⟩

theorem Excludes.partiallyAnsweredBy (h : Excludes σ Q) : PartiallyAnsweredBy Q σ :=
  let ⟨p, hp, hσ⟩ := h; ⟨p, hp, .inr hσ⟩

/-- On a question with at least two alternatives, pairwise disjoint, a partial answer excludes an
alternative. -/
theorem partiallyAnsweredBy_iff_excludes (hQ : (alt Q).PairwiseDisjoint id)
    (h2 : (alt Q).Nontrivial) : PartiallyAnsweredBy Q σ ↔ Excludes σ Q := by
  refine ⟨?_, Excludes.partiallyAnsweredBy⟩
  rintro ⟨a, ha, h | h⟩
  · obtain ⟨b, hb, hne⟩ := h2.exists_ne a
    exact ⟨b, hb, fun x hx hxb ↦ Set.disjoint_left.1 (hQ hb ha hne) hxb (h hx)⟩
  · exact ⟨a, ha, h⟩

/-! ### Answerhood transmission -/

theorem CompletelyAnsweredBy.anti {τ : Set W} (h : σ ⊆ τ) (hτ : CompletelyAnsweredBy Q τ) :
    CompletelyAnsweredBy Q σ :=
  fun p hp ↦ (hτ p hp).imp h.trans h.trans

theorem CompletelyAnsweredBy.mono {P : Proposition (Set W)} (h : CompletelyAnsweredBy Q σ)
    (hsub : alt P ⊆ alt Q) : CompletelyAnsweredBy P σ :=
  fun p hp => h p (hsub hp)

/-- The **complete answers** to `Q` are the states that decide every alternative ([roberts-2012]'s
`Ans(q)`). Roberts's question entailment (8), after [groenendijk-stokhof-1984], is
`completeAnswers P ⊆ completeAnswers Q`, which differs from the lattice order on questions that are
not partitions. -/
def completeAnswers (Q : Proposition (Set W)) : Set (Set W) := {σ | CompletelyAnsweredBy Q σ}

@[simp] theorem mem_completeAnswers {Q : Proposition (Set W)} :
    σ ∈ completeAnswers Q ↔ CompletelyAnsweredBy Q σ := Iff.rfl

theorem completeAnswers_anti {P Q : Proposition (Set W)} (h : alt Q ⊆ alt P) :
    completeAnswers P ⊆ completeAnswers Q :=
  fun _ hσ => CompletelyAnsweredBy.mono hσ h

theorem completelyAnsweredBy_iff_of_alt_eq_range {ι : Type*} {P : ι → Set W}
    (h : alt Q = Set.range P) :
    CompletelyAnsweredBy Q σ ↔ ∀ i, σ ⊆ P i ∨ σ ⊆ (P i)ᶜ := by
  unfold CompletelyAnsweredBy
  rw [h]
  exact Set.forall_mem_range

@[simp] theorem completeAnswers_top :
    completeAnswers (⊤ : Proposition (Set W)) = Set.univ := by
  ext σ; simp [completeAnswers, CompletelyAnsweredBy, alt_top]

@[simp] theorem completeAnswers_bot :
    completeAnswers (⊥ : Proposition (Set W)) = Set.univ := by
  ext σ
  simp only [completeAnswers, CompletelyAnsweredBy, alt_bot, Set.mem_ofPred_eq,
    Set.mem_univ, iff_true, Set.mem_singleton_iff]
  rintro p rfl
  exact Or.inr (by simp)

theorem completelyAnsweredBy_ofSet_iff {p : Set W} :
    CompletelyAnsweredBy (ofSet p) σ ↔ σ ⊆ p ∨ σ ⊆ pᶜ := by
  unfold CompletelyAnsweredBy
  rw [alt_ofSet]
  simp

theorem completeAnswers_ofSet (p : Set W) :
    completeAnswers (ofSet p) = {σ | σ ⊆ p ∨ σ ⊆ pᶜ} := by
  ext σ; simp [completeAnswers, completelyAnsweredBy_ofSet_iff]

/-- The complete answers to a join of point-questions are the joint
complete answers to each ([roberts-2012]'s (11) in general form). -/
theorem completeAnswers_iSup_ofSet {ι : Type*} [Nonempty ι] {P : ι → Set W}
    (hP : ∀ i j, P i ⊆ P j → P i = P j) :
    completeAnswers (⨆ i, ofSet (P i)) =
      ⋂ i, completeAnswers (ofSet (P i)) := by
  ext σ
  simp [completelyAnsweredBy_iff_of_alt_eq_range (alt_iSup_ofSet hP),
    completelyAnsweredBy_ofSet_iff]

/-! ### Contextual subquestions -/

/-- `P` is a subquestion of `Q` relative to the context `C` ([roberts-2012]): every complete
answer to `P` contextually partially answers `Q`. The entailment is contextual, not question
entailment, so the relation is not transitive in general. -/
def IsSubquestionOf (C : Set W) (P Q : Proposition (Set W)) : Prop :=
  ∀ σ ∈ completeAnswers P, PartiallyAnsweredBy Q (C ∩ σ)

/-- A question with an alternative is a subquestion of any question whose alternatives include
its own, since each of its complete answers decides one of them. -/
theorem isSubquestionOf_of_alt_subset (C : Set W) {P Q : Proposition (Set W)}
    (hP : (alt P).Nonempty)
    (h : alt P ⊆ alt Q) : IsSubquestionOf C P Q := fun _ hσ ↦
  let ⟨a, ha⟩ := hP
  ⟨a, h ha, (hσ a ha).imp (Set.inter_subset_right.trans ·) (Set.inter_subset_right.trans ·)⟩

theorem IsSubquestionOf.refl (C : Set W) {P : Proposition (Set W)} (hP : (alt P).Nonempty) :
    IsSubquestionOf C P P :=
  isSubquestionOf_of_alt_subset C hP subset_rfl

theorem partiallyAnsweredBy_inter_iff {Q : Proposition (Set W)} {C σ : Set W} :
    PartiallyAnsweredBy Q (C ∩ σ) ↔
      ∃ p ∈ alt Q, σ ∈ (ofSet p).relativeTo C ∨ σ ∈ (ofSet pᶜ).relativeTo C := by
  simp only [PartiallyAnsweredBy, mem_relativeTo, mem_ofSet]

theorem isSubquestionOf_iff {C : Set W} {P Q : Proposition (Set W)} :
    IsSubquestionOf C P Q ↔ ∀ σ ∈ completeAnswers P,
      ∃ p ∈ alt Q, σ ∈ (ofSet p).relativeTo C ∨ σ ∈ (ofSet pᶜ).relativeTo C := by
  simp only [IsSubquestionOf, partiallyAnsweredBy_inter_iff]

/-! ### Polar questions

On the polar question of a proposition that is neither empty nor everything, the answerhood
predicates are inclusions of sets. -/

theorem partiallyAnsweredBy_polar_iff {p : Set W}
    (hne : p ≠ ∅) (hnu : p ≠ Set.univ) :
    PartiallyAnsweredBy (polar p) σ ↔ σ ⊆ p ∨ σ ⊆ pᶜ := by
  simp only [PartiallyAnsweredBy, alt_polar_of_nontrivial hne hnu,
    Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, compl_compl]
  tauto

theorem completelyAnsweredBy_polar_iff {p : Set W}
    (hne : p ≠ ∅) (hnu : p ≠ Set.univ) :
    CompletelyAnsweredBy (polar p) σ ↔ σ ⊆ p ∨ σ ⊆ pᶜ := by
  unfold CompletelyAnsweredBy
  constructor
  · intro h
    have hp_mem : p ∈ alt (polar p) :=
      (mem_alt_polar_of_nontrivial hne hnu p).mpr (Or.inl rfl)
    exact h p hp_mem
  · rintro hor q hq
    rcases (mem_alt_polar_of_nontrivial hne hnu q).mp hq with rfl | rfl
    · exact hor
    · rcases hor with h | h
      · right; rw [compl_compl]; exact h
      · left; exact h

/-! ### Decidability for polar questions -/

/-- `CompletelyAnsweredBy (polar p) σ` is decidable when the two inclusions are: on polar
questions it coincides with resolution, `mem_polar`. -/
def decidableCompletelyAnsweredByPolar {p σ : Set W}
    (hne : p ≠ ∅) (hnu : p ≠ Set.univ)
    [Decidable (σ ⊆ p)] [Decidable (σ ⊆ pᶜ)] :
    Decidable (CompletelyAnsweredBy (polar p) σ) :=
  decidable_of_iff _ (completelyAnsweredBy_polar_iff hne hnu).symm

end Inquisitive.Proposition

/-! ### Decision by a common ground -/

namespace Inquisitive

open Filter Proposition

variable {W : Type*} {f g : Filter W} {p : Set W} {H : Set (Set W)} {P : Proposition (Set W)}

/-- The common ground `f` decides the set of answers `H` when it entails one of them. -/
def DecidedBy (H : Set (Set W)) (f : Filter W) : Prop := ∃ q ∈ H, q ∈ f

theorem DecidedBy.anti (h : f ≤ g) : DecidedBy H g → DecidedBy H f :=
  Exists.imp fun _ ⟨hq, hg⟩ ↦ ⟨hq, h hg⟩

@[simp] theorem decidedBy_singleton : DecidedBy {p} f ↔ p ∈ f := by simp [DecidedBy]

@[simp] theorem decidedBy_pair {q : Set W} : DecidedBy {p, q} f ↔ p ∈ f ∨ q ∈ f := by
  simp [DecidedBy]

theorem DecidedBy.ker_mem (h : DecidedBy (alt P) f) : f.ker ∈ P :=
  let ⟨_, hq, hf⟩ := h
  P.isLowerSet (Set.sInter_subset_of_mem hf) (mem_of_mem_alt hq)

/-- On a normal question, a state decides the alternatives exactly when it resolves the
question. -/
theorem decidedBy_alt_principal {σ : Set W} (hP : P.IsNormal) :
    DecidedBy (alt P) (𝓟 σ) ↔ σ ∈ P :=
  (mem_iff_exists_alt_subset hP).symm

@[simp] theorem decidedBy_alt_polar : DecidedBy (alt (polar p)) f ↔ p ∈ f ∨ pᶜ ∈ f := by
  by_cases h : p = ∅ ∨ p = Set.univ
  · rcases h with rfl | rfl <;> simp [polar_empty, polar_univ]
  · simp [DecidedBy, mem_alt_polar_of_nontrivial (not_or.1 h).1 (not_or.1 h).2]

end Inquisitive

/-! ### Partition questions -/

namespace Setoid

open Inquisitive.Proposition

variable {W : Type*} {r : Setoid W} {J K m : Set W}

theorem CloserToAnswer.excludes (h : r.CloserToAnswer J K) : Excludes J (fromSetoid r) :=
  let ⟨_, w, _, hw⟩ := closerToAnswer_iff.1 h
  ⟨_, mem_alt_fromSetoid_of_mem_classes r (r.mem_classes w), fun v hvJ hvw ↦ hw ⟨v, hvw, hvJ⟩⟩

/-- When every cell of a partition is compatible with `K`, information `K ∩ m` is closer to an
answer than `K` exactly when it excludes an alternative of the partition's question. -/
theorem closerToAnswer_inter_iff_excludes [Nonempty W] (hK : ∀ q ∈ r.classes, (q ∩ K).Nonempty) :
    r.CloserToAnswer (K ∩ m) K ↔ Excludes (K ∩ m) (fromSetoid r) := by
  refine ⟨CloserToAnswer.excludes, fun ⟨q, hq, h⟩ ↦ closerToAnswer_iff.2
    ⟨Set.inter_subset_left, ?_⟩⟩
  rw [alt_fromSetoid] at hq
  obtain ⟨w, rfl⟩ := hq
  exact ⟨w, hK _ (r.mem_classes w), fun ⟨v, hvw, hv⟩ ↦ h hv hvw⟩

end Setoid
