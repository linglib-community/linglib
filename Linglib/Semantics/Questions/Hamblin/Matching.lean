module

public import Linglib.Semantics.Exhaustification.InnocentInclusion
public import Linglib.Semantics.Questions.Hamblin.Exhaustification
public import Linglib.Semantics.Questions.Hamblin.Modal

/-!
# Matching a question with its partition

A question denotes a set of propositions, its Hamblin set, and a partition of the context set into
the worlds where the same members are true. An exhaustifier sends each member to a proposition,
and the question matches its partition when these propositions, restricted to the context set, are
exactly the cells. Fox's condition has two halves: every cell is the exhaustification of a member,
and every member exhaustifies to a cell. Where the values of the exhaustifier are cells, the two
together say that the exhaustified members partition the context set.

With the exhaustifier that denies every member not entailed, the first half is Dayal's
presupposition that there is a strongest true answer at each world. The second fails on any
question that has the disjunction of two independent members as a member, in every context. With
innocent exclusion the partition condition fails on such a question too, when each of the two
disjuncts can be innocently excluded given the other: the exhaustified disjunction overlaps the
exhaustifications of both disjuncts, which exclude each other.

## Definitions

* `Question.PartitionMatching`: Fox's condition, with halves `Question.CellIdentification` and
  `Question.NonVacuity`.
* `Question.PartitionsBy`: the exhaustified members partition the context set.

## Main results

* `Question.partitionMatching_iff_partitionsBy`: the two conditions agree for an exhaustifier
  whose values are cells.
* `Question.cellIdentification_exh_iff`: cell identification is Dayal's presupposition.
* `Question.not_nonVacuity_exh_of_union`, `Question.not_partitionsBy_exhIE_of_union`: a question
  with the disjunction of two independent members fails the condition.

## References

* [D. Fox, *Partition by exhaustification: Comments on Dayal 1996* (2018)][fox-2018]
* [V. Dayal, *Locality in WH quantification* (1996)][dayal-1996]
* [M. E. Bar-Lev and D. Fox, *Universal free choice and innocent inclusion*
  (2017)][bar-lev-fox-2017]
-/

@[expose] public section

namespace Question

open Exhaustification Set
open scoped SetRel

variable {W : Type*}

/-! ### The matching condition -/

section Matching

variable (Exh : Set W → Set W) (H : Set (Set W)) (A : Set W)

/-- The contextual partition restricts the strong answers to the context set. -/
def contextualPartition : Set (Set W) := (strongAnswer H · ∩ A) '' A

/-- Cell Identification holds when every cell of the contextual partition is the
exhaustification of some member. -/
def CellIdentification : Prop := SurjOn (Exh · ∩ A) H (contextualPartition H A)

/-- Non-Vacuity holds when every member exhaustifies to a cell of the contextual partition. -/
def NonVacuity : Prop := MapsTo (Exh · ∩ A) H (contextualPartition H A)

/-- Question Partition Matching holds when the exhaustified members are exactly the cells of the
contextual partition. -/
def PartitionMatching : Prop := (Exh · ∩ A) '' H = contextualPartition H A

/-- The exhaustified members partition the context set. -/
def PartitionsBy : Prop :=
  (∀ p ∈ H, (Exh p ∩ A).Nonempty) ∧
    (∀ p ∈ H, ∀ q ∈ H, Exh p ∩ A = Exh q ∩ A ∨ Disjoint (Exh p ∩ A) (Exh q ∩ A)) ∧
    ∀ w ∈ A, ∃ p ∈ H, w ∈ Exh p

/-- An exhaustifier is cell-valued when each of its nonempty values is a strong answer. -/
def IsCellValued : Prop := ∀ p ∈ H, ∀ w ∈ Exh p, Exh p = strongAnswer H w

variable {Exh H A}

theorem partitionMatching_iff :
    PartitionMatching Exh H A ↔ CellIdentification Exh H A ∧ NonVacuity Exh H A :=
  subset_antisymm_iff.trans (and_comm.trans (and_congr_right' mapsTo_iff_image_subset.symm))

/-- For an exhaustifier whose values are cells, the question matches its partition just in case the
exhaustified members partition the context set. -/
theorem partitionMatching_iff_partitionsBy (h : IsCellValued Exh H) :
    PartitionMatching Exh H A ↔ PartitionsBy Exh H A := by
  rw [partitionMatching_iff]
  constructor
  · rintro ⟨hCI, hNV⟩
    refine ⟨fun p hp ↦ ?_, fun p hp q hq ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨w, hw, hpw⟩ := hNV hp
      exact ⟨w, hpw.subset ⟨self_mem_strongAnswer H w, hw⟩⟩
    · obtain ⟨w, -, hpw⟩ := hNV hp
      obtain ⟨v, -, hqv⟩ := hNV hq
      beta_reduce at hpw hqv
      rw [← hpw, ← hqv]
      exact (strongAnswer_eq_or_disjoint H w v).imp (congrArg (· ∩ A))
        (Disjoint.mono inter_subset_left inter_subset_left)
    · obtain ⟨p, hp, hpw⟩ := hCI ⟨w, hw, rfl⟩
      exact ⟨p, hp, (hpw.superset ⟨self_mem_strongAnswer H w, hw⟩).1⟩
  · rintro ⟨hne, -, hcov⟩
    refine ⟨?_, fun p hp ↦ ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨p, hp, hwp⟩ := hcov w hw
      exact ⟨p, hp, congrArg (· ∩ A) (h p hp w hwp)⟩
    · obtain ⟨w, hwp, hwA⟩ := hne p hp
      exact ⟨w, hwA, congrArg (· ∩ A) (h p hp w hwp).symm⟩

end Matching

variable {H : Set (Set W)} {A : Set W}

/-! ### Exhaustification as the denial of every member not entailed -/

theorem isCellValued_exh : IsCellValued (exh H) H :=
  fun _ hp w hw ↦ exh_eq_strongAnswer H w ((mem_exh_iff_isStrongestTrueAnswer hp).1 hw)

/-- Cell Identification is Dayal's presupposition at every world of the context set. -/
theorem cellIdentification_exh_iff :
    CellIdentification (exh H) H A ↔ ∀ w ∈ A, HasStrongestTrueAnswer H w := by
  rw [forall_hasStrongestTrueAnswer_iff_exh_inter]
  exact forall_mem_image

theorem nonVacuity_exh_iff :
    NonVacuity (exh H) H A ↔ ∀ p ∈ H, ∃ w ∈ A, IsStrongestTrueAnswer H w p := by
  refine forall₂_congr fun p hp ↦ exists_congr fun w ↦ and_congr_right fun hw ↦
    ⟨fun h ↦ ?_, fun h ↦ congrArg (· ∩ A) (exh_eq_strongAnswer H w h).symm⟩
  exact (mem_exh_iff_isStrongestTrueAnswer hp).1
    (h.subset ⟨self_mem_strongAnswer H w, hw⟩).1

/-- A question with the disjunction of two members neither of which entails the other fails
Non-Vacuity. -/
theorem not_nonVacuity_exh_of_union {q₁ q₂ : Set W} (h₁ : q₁ ∈ H) (h₂ : q₂ ∈ H)
    (hu : q₁ ∪ q₂ ∈ H) (h₁₂ : ¬ q₁ ⊆ q₂) (h₂₁ : ¬ q₂ ⊆ q₁) : ¬ NonVacuity (exh H) H A := by
  rw [nonVacuity_exh_iff]
  intro h
  obtain ⟨w, -, hw⟩ := h _ hu
  exact not_dominated_of_isStrongestTrueAnswer hw (dominated_union h₁ h₂ h₁₂ h₂₁)

theorem isStrongestTrueAnswer_box {W' : Type*} {R : SetRel W' W} {p : Set W} (hp : p ∈ H)
    {x : W'} (hx : ∀ v, x ~[R] v ↔ v ∈ p) : IsStrongestTrueAnswer (box H R) x (R.core p) := by
  refine ⟨⟨⟨p, hp, rfl⟩, fun v hv ↦ (hx v).1 hv⟩, ?_⟩
  rintro _ ⟨⟨q, -, rfl⟩, hxq⟩ y hy v hyv
  exact hxq ((hx v).2 (hy hyv))

theorem nonVacuity_box {W' : Type*} {R : SetRel W' W} {A : Set W'}
    (h : ∀ p ∈ H, ∃ x ∈ A, ∀ v, x ~[R] v ↔ v ∈ p) :
    NonVacuity (exh (box H R)) (box H R) A := by
  rw [nonVacuity_exh_iff]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨x, hx, hxp⟩ := h p hp
  exact ⟨x, hx, isStrongestTrueAnswer_box hp hxp⟩

/-! ### Innocent exclusion -/

/-- A question with the disjunction of two members, each innocently excludable given the other, is
not partitioned by innocent exclusion in any context. -/
theorem not_partitionsBy_exhIE_of_union {q₁ q₂ : Set W} (hu : q₁ ∪ q₂ ∈ H)
    (h₂ : q₂ ∈ IE H q₁) (h₁ : q₁ ∈ IE H q₂) : ¬ PartitionsBy (exhIE H) H A := by
  rintro ⟨hne, hdisj, -⟩
  have key {p : Set W} (hp : p ∈ H) (hsub : exhIE H p ⊆ exhIE H (q₁ ∪ q₂)) :
      exhIE H p ∩ A = exhIE H (q₁ ∪ q₂) ∩ A :=
    (hdisj p hp _ hu).resolve_right fun h ↦
      let ⟨_, hw⟩ := hne p hp; disjoint_left.1 h hw ⟨hsub hw.1, hw.2⟩
  have heq : exhIE H q₂ ∩ A = exhIE H q₁ ∩ A :=
    (key h₂.1 (union_comm q₂ q₁ ▸ exhIE_subset_exhIE_union h₁)).trans
      (key h₁.1 (exhIE_subset_exhIE_union h₂)).symm
  obtain ⟨w, hw⟩ := hne q₂ h₂.1
  exact (heq.subset hw).1.2 q₂ h₂ hw.1.1

/-- A question with the disjunction of two answers, each the strongest at some world and neither
entailing the other, is not partitioned by innocent exclusion in any context. -/
theorem not_partitionsBy_exhIE_of_isStrongestTrueAnswer {q₁ q₂ : Set W} {w₁ w₂ : W}
    (hu : q₁ ∪ q₂ ∈ H) (h₁ : IsStrongestTrueAnswer H w₁ q₁) (h₂ : IsStrongestTrueAnswer H w₂ q₂)
    (h₁₂ : ¬ q₁ ⊆ q₂) (h₂₁ : ¬ q₂ ⊆ q₁) : ¬ PartitionsBy (exhIE H) H A :=
  not_partitionsBy_exhIE_of_union hu
    ((mem_IE_iff_not_subset ⟨w₁, (mem_exh_iff_isStrongestTrueAnswer h₁.1.1).2 h₁⟩ h₂.1.1).2 h₁₂)
    ((mem_IE_iff_not_subset ⟨w₂, (mem_exh_iff_isStrongestTrueAnswer h₂.1.1).2 h₂⟩ h₁.1.1).2 h₂₁)

/-! ### Exhaustification as cell identification -/

theorem cell_eq_strongAnswer {p : Set W} (hp : p ∈ H) {w : W} (hw : w ∈ cell H p) :
    cell H p = strongAnswer H w := by
  ext v
  rw [mem_strongAnswer]
  constructor
  · intro hv q hq
    by_cases hIE : q ∈ IE H p
    · exact ⟨fun hwq ↦ (hw.2.1 q hIE hwq).elim, fun hvq ↦ (hv.2.1 q hIE hvq).elim⟩
    · exact ⟨fun _ ↦ hv.2.2 q hq hIE, fun _ ↦ hw.2.2 q hq hIE⟩
  · intro hv
    exact ⟨(hv p hp).1 hw.1, fun q hIE hvq ↦ hw.2.1 q hIE ((hv q hIE.1).2 hvq),
      fun r hr hnr ↦ (hv r hr).1 (hw.2.2 r hr hnr)⟩

theorem isCellValued_cell : IsCellValued (cell H) H := fun _ hp _ hw ↦ cell_eq_strongAnswer hp hw

end Question
