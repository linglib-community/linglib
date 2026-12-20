module

public import Linglib.Data.Examples.Knick2026
public import Linglib.Data.Examples.Readers
public import Linglib.Semantics.Aspect.Perfect
public import Linglib.Semantics.Conditionals.SelectionFunction

/-!
# Knick (2026): Future shifting with present marking in Khalkha Mongolian

Knick argues that Khalkha *-nA*, described as a non-past, is a present tense. A tense denotes an
element of the interval algebra, the relations in which the reference time may stand to the
utterance time: the present denotes identity, and a non-past the relations of a reference time
that starts no earlier than the utterance time, which include identity and following. The
non-past admits a reference time that spans the present and the future: with one conjoined
subject's eventuality at the utterance time and the other's after it, a non-past sentence is
true and the present one is not, and a non-past perfect is true of an event at any time.

A simple present sentence holds throughout the utterance time, and the bare verb is perfective.
The present perfective therefore holds only where every moment of the utterance time is the run
time of an eventuality, as with a state. The future is a silent modal over a silent prospective.
The modal evaluates its argument at a world selected from the modal base, so it commutes with
negation, and over a realistic base it is the identity; the future then holds where an
eventuality lies ahead within the salient interval. The Aktionsart of a bare verb thus predicts
its readings.

## Implementation notes

* The paper's rule that a simple present sentence hold at every part of the utterance time is
  the durative reading of the sentence's interval property. It is idle on a property closed
  under subintervals, the future structure and the negated present perfective among them, and
  at an instantaneous utterance time. Under it the negated future excludes an eventuality that
  starts within the utterance time, which the future does not include, so over an utterance time
  that lasts a sentence and its negation can both fail.
* The parts of a reference time, none of which may precede the utterance time, include the
  reference time itself.
* The perfect is the library's, whose span ends with the reference interval, where the paper's
  may end before it; over the perfective the two agree.
* A subject's eventualities are those of its predicate, and a distributive reading of conjoined
  subjects places an eventuality of each within the reference time.
* The paper's first modal is necessity over the best worlds of the modal base. Necessity along
  a relation commutes with negation only when each world has exactly one successor, which is
  when it is selection along the relation.
* The modal base at a reference time is a relation between worlds, the base of a world its
  successors. A circumstantial base is realistic, the relation reflexive, as historical
  alternatives are.
* Negation is interpreted where the paper's structure for the negated future has it, above the
  modal and the prospective. Beneath the prospective it would negate the perfective at some
  future time within the salient interval, which the affirmative leaves open.
* A stative predicate is one with the subinterval property and an eventive predicate one whose
  events take time; achievements, which are instantaneous, fail the present perfective by not
  recurring at every moment.

## TODO

* The restriction of the prospective to the perfective is the paper's stipulation; the
  present-only readings of the perfect and the imperfective are not derived.
* The morphosyntax of the negator *-güi*, the diagnostics for the modality of *-kh* and modal
  subordination are left in prose.
* The Aktionsart of a row is the row's feature; the Mongolian language files have no verbs from
  which to read it.

## References

* [knick-2026]
* [ogihara-2007]
* [bennett-partee-1972]
* [matthewson-2006]
* [cariani-santorio-2018]
-/

@[expose] public section

namespace Knick2026

open Aspect Temporal Conditional ModalLogic IntervalAlgebra
open NonemptyInterval (relation)
open scoped SetRel

variable {W T E : Type*} [LinearOrder T] {τ : E → NonemptyInterval T} {P Q : E → Prop}
  {p : NonemptyInterval T → Prop} {u g t : NonemptyInterval T}

/-! ### The non-past -/

/-- (20): the non-past denotes the relations of a reference time that starts no earlier than the
utterance time. -/
def nonPast : IntervalAlgebra := ofPred (·.fstFst ≠ .lt)

@[simp] theorem relation_mem_nonPast : relation t u ∈ nonPast ↔ u.fst ≤ t.fst := by
  rw [nonPast, mem_ofPred]
  simp [relation, NonemptyInterval.Comparisons.ofEndpoints, compare_ge_iff_ge]

-- (20a) in the paper's words: no part of the reference time precedes the utterance time
theorem relation_mem_nonPast_iff : relation t u ∈ nonPast ↔ ∀ j ≤ t, ¬ j.Precedes u := by
  rw [relation_mem_nonPast, NonemptyInterval.forall_le_not_precedes_left_iff]

-- the non-past is the nonfuture tense of [matthewson-2006] on reversed time
theorem relation_mem_nonPast_iff_dual :
    relation t u ∈ nonPast ↔ relation t.dual u.dual ∈ endsNoLater := by
  simp

/-- The non-past includes the present and the future, and more: a reference time that starts
with the utterance time and outlasts it is neither. -/
theorem one_sup_inv_precedes_lt_nonPast : 1 ⊔ precedes⁻¹ < nonPast := by
  refine lt_of_le_of_ne (fun r hr ↦ ?_) fun h ↦ ?_
  · obtain ⟨i, j, rfl⟩ := NonemptyInterval.exists_relation_eq r
    rcases mem_sup.1 hr with h | h
    · exact relation_mem_nonPast.2 (relation_mem_one.1 h ▸ le_rfl)
    · rw [mem_inv, NonemptyInterval.inv_relation, relation_mem_precedes] at h
      exact relation_mem_nonPast.2 (j.fst_le_snd.trans h.le)
  · have hm : relation (⟨(0, 1), by decide⟩ : NonemptyInterval ℤ) (.pure 0) ∈ nonPast :=
      relation_mem_nonPast.2 le_rfl
    rw [← h, mem_sup, relation_mem_one, mem_inv, NonemptyInterval.inv_relation,
      relation_mem_precedes] at hm
    revert hm
    decide

theorem diamond_nonPast_iff : ◇[toSetRel nonPast] p u ↔ ∃ t, u.fst ≤ t.fst ∧ p t := by
  simp [diamond_iff]

theorem diamond_nonPast_perfective :
    ◇[toSetRel nonPast] (perfective τ P) u ↔ ∃ e, u.fst ≤ (τ e).fst ∧ P e := by
  rw [diamond_nonPast_iff]
  exact ⟨fun ⟨_, h, hp⟩ ↦ let ⟨e, hle, hP⟩ := perfective_iff.1 hp
      ⟨e, h.trans (NonemptyInterval.le_def.1 hle).1, hP⟩,
    fun ⟨e, h, hP⟩ ↦ ⟨τ e, h, perfective_iff.2 ⟨e, le_rfl, hP⟩⟩⟩

-- a non-past reference time spans the eventualities of both subjects
theorem diamond_nonPast_perfective_inf :
    ◇[toSetRel nonPast] (perfective τ P ⊓ perfective τ Q) u ↔
      ◇[toSetRel nonPast] (perfective τ P) u ∧ ◇[toSetRel nonPast] (perfective τ Q) u := by
  rw [diamond_nonPast_perfective, diamond_nonPast_perfective, diamond_nonPast_iff]
  constructor
  · rintro ⟨t, h, hp, hq⟩
    obtain ⟨e₁, h₁, hP⟩ := perfective_iff.1 hp
    obtain ⟨e₂, h₂, hQ⟩ := perfective_iff.1 hq
    exact ⟨⟨e₁, h.trans (NonemptyInterval.le_def.1 h₁).1, hP⟩,
      e₂, h.trans (NonemptyInterval.le_def.1 h₂).1, hQ⟩
  · rintro ⟨⟨e₁, h₁, hP⟩, e₂, h₂, hQ⟩
    exact ⟨τ e₁ ⊔ τ e₂, le_inf h₁ h₂, perfective_iff.2 ⟨e₁, le_sup_left, hP⟩,
      perfective_iff.2 ⟨e₂, le_sup_right, hQ⟩⟩

theorem not_perfective_of_forall_precedes (h : ∀ e, Q e → u.Precedes (τ e)) :
    ¬ perfective τ Q u :=
  fun hp ↦ let ⟨e, hle, hQ⟩ := perfective_iff.1 hp
    (((τ e).fst_le_snd.trans (NonemptyInterval.le_def.1 hle).2).not_gt (h e hQ))

/-- (24): the non-past perfect of a perfective is true of an event at any time, one wholly in the
future included. -/
theorem diamond_nonPast_perfect_perfective :
    ◇[toSetRel nonPast] (perfect (perfective τ P)) u ↔ ∃ e, P e := by
  rw [diamond_nonPast_iff]
  exact ⟨fun ⟨_, _, hp⟩ ↦ let ⟨e, _, hP⟩ := perfect_perfective_iff.1 hp; ⟨e, hP⟩, fun ⟨e, hP⟩ ↦
    ⟨.pure ((τ e).snd ⊔ u.fst), le_sup_right, perfect_perfective_iff.2 ⟨e, le_sup_left, hP⟩⟩⟩

-- (13): the present perfect is false when the events all lie ahead
theorem not_perfect_perfective_of_forall_precedes (h : ∀ e, P e → u.Precedes (τ e)) :
    ¬ perfect (perfective τ P) u := fun hu ↦
  let ⟨e, hle, hP⟩ := perfect_perfective_iff.1 hu
  (((τ e).fst_le_snd.trans hle).not_gt (h e hP))

/-! ### The present perfective -/

-- (41b)
theorem not_durative_perfective_of_forall_lt (h : ∀ e, P e → (τ e).fst < (τ e).snd) :
    ¬ durative (perfective τ P) u := fun hu ↦
  let ⟨e, he, hP⟩ := durative_perfective_iff.1 hu u.fst ⟨le_rfl, u.fst_le_snd⟩
  lt_irrefl u.fst (by simpa [he] using h e hP)

-- (46a)
theorem not_durative_perfective_of_subsingleton (hu : u.fst < u.snd)
    (h : ∀ e e', P e → P e' → τ e = τ e') : ¬ durative (perfective τ P) u := fun hw ↦ by
  obtain ⟨e, he, hP⟩ := durative_perfective_iff.1 hw u.fst ⟨le_rfl, u.fst_le_snd⟩
  obtain ⟨e', he', hP'⟩ := durative_perfective_iff.1 hw u.snd ⟨u.fst_le_snd, le_rfl⟩
  exact hu.ne (by simpa [he, he'] using congrArg (·.fst) (h e e' hP hP'))

/-! ### The future -/

theorem prospective_inf_perfective_iff :
    prospective ((· ≤ g) ⊓ perfective τ P) u ↔ ∃ e, τ e ≤ g ∧ u.Precedes (τ e) ∧ P e := by
  rw [prospective_iff]
  exact ⟨fun ⟨_, hj, hg, hp⟩ ↦ let ⟨e, hle, hP⟩ := perfective_iff.1 hp
      ⟨e, hle.trans hg, hj.trans_le (NonemptyInterval.le_def.1 hle).1, hP⟩,
    fun ⟨e, hg, hlt, hP⟩ ↦ ⟨τ e, hlt, hg, perfective_iff.2 ⟨e, le_rfl, hP⟩⟩⟩

-- throughout the utterance time no eventuality lies ahead: none starts after its start
theorem durative_compl_prospective_iff :
    durative (prospective ((· ≤ g) ⊓ perfective τ P))ᶜ u ↔
      ∀ e, τ e ≤ g → P e → (τ e).fst ≤ u.fst := by
  refine ⟨fun h e hg hP ↦ not_lt.1 fun hlt ↦ ?_, fun h ↦ durative_iff.2 fun t ht hmem ↦ ?_⟩
  · exact durative_iff.1 h (.pure u.fst) (NonemptyInterval.le_def.2 ⟨le_rfl, u.fst_le_snd⟩)
      (prospective_inf_perfective_iff.2 ⟨e, hg, hlt, hP⟩)
  · obtain ⟨e, hg, hlt, hP⟩ := prospective_inf_perfective_iff.1 hmem
    exact ((h e hg hP).trans ((NonemptyInterval.le_def.1 ht).1.trans t.fst_le_snd)).not_gt hlt

/-- Over an utterance time that lasts, the future and its negation can both fail, of an
eventuality that starts within the utterance time; at an instant one of them holds. -/
theorem exists_not_prospective_and_not_durative_compl :
    ∃ (P : NonemptyInterval ℤ → Prop) (u g : NonemptyInterval ℤ),
      ¬ prospective ((· ≤ g) ⊓ perfective id P) u ∧
        ¬ durative (prospective ((· ≤ g) ⊓ perfective id P))ᶜ u := by
  refine ⟨(· = .pure 1), ⟨(0, 1), by decide⟩, ⟨(0, 1), by decide⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, -, hlt, rfl⟩ := prospective_inf_perfective_iff.1 h
    exact absurd hlt (by decide)
  · exact absurd (durative_compl_prospective_iff.1 h (.pure 1) (by decide) rfl) (by decide)

-- negation beneath the prospective is consistent with the affirmative future
theorem exists_prospective_compl_perfective :
    ∃ (P : NonemptyInterval ℤ → Prop) (u g : NonemptyInterval ℤ),
      prospective ((· ≤ g) ⊓ perfective id P) u ∧
        prospective ((· ≤ g) ⊓ (perfective id P)ᶜ) u := by
  refine ⟨(· = .pure 1), .pure 0, ⟨(1, 2), by decide⟩,
    prospective_inf_perfective_iff.2 ⟨.pure 1, by decide, by decide, rfl⟩,
    prospective_iff.2 ⟨.pure 2, by decide, by decide, fun hp ↦ ?_⟩⟩
  obtain ⟨e, hle, rfl⟩ := perfective_iff.1 hp
  exact absurd hle (by decide)

/-! ### The modal -/

variable (s : SelectionFunction W) (R : NonemptyInterval T → SetRel W W)
  {A B : W → E → Prop} {w : W}

/-- (71): the modal holds at a reference time where the property holds at the world selected
from the modal base `R` at that time. -/
def MOD (p : W → NonemptyInterval T → Prop) : W → NonemptyInterval T → Prop :=
  fun w t ↦ p (s.along (R t) w) t

/-- Negation above the modal is negation beneath it (69), (72). -/
theorem MOD_compl (p : W → NonemptyInterval T → Prop) : MOD s R pᶜ = (MOD s R p)ᶜ :=
  rfl

/-- (35a): the future structure beneath the present, the modal over the prospective (38), which
introduces a time after the reference time and within the salient interval `g`. -/
def future (g : NonemptyInterval T) (p : W → NonemptyInterval T → Prop) :
    W → NonemptyInterval T → Prop :=
  MOD s R fun v ↦ prospective ((· ≤ g) ⊓ p v)

variable {s R} [∀ t, (R t).IsRefl]

theorem MOD_eq (p : W → NonemptyInterval T → Prop) : MOD s R p = p :=
  funext₂ fun w t ↦ by rw [MOD, SelectionFunction.along_eq_self (R t).rfl]

/-- (42): over a realistic base the future holds where an eventuality of the predicate lies
within the salient interval after the utterance time; holding throughout the utterance time adds
nothing. -/
theorem durative_future_iff : durative (future s R g (fun v ↦ perfective τ (A v)) w) u ↔
    ∃ e, τ e ≤ g ∧ u.Precedes (τ e) ∧ A w e := by
  rw [future, MOD_eq, durative_eq_of_antitone (antitone_prospective _)]
  exact prospective_inf_perfective_iff

-- (68) holding throughout the utterance time
theorem durative_compl_future_iff :
    durative (future s R g (fun v ↦ perfective τ (A v)) w)ᶜ u ↔
      ∀ e, τ e ≤ g → A w e → (τ e).fst ≤ u.fst := by
  rw [future, MOD_eq]
  exact durative_compl_prospective_iff

-- (77): without the prospective the modal leaves the negated stative its present reading
theorem durative_compl_MOD_perfective :
    durative (MOD s R (fun v ↦ perfective τ (A v)) w)ᶜ u ↔ ¬ perfective τ (A w) u := by
  rw [MOD_eq, durative_eq_of_antitone (p := (perfective τ (A w))ᶜ) (antitone_not_perfective _)]
  rfl

/-- With one subject's eventualities within the utterance time and the other's after it (26a),
the non-past sentence is true, and the sentence is false on the present structure and on the
future structure alike. -/
theorem nonPast_and_not_present_of_split (hA : ∃ e, A w e) (hB : ∃ e, B w e)
    (hA' : ∀ e, A w e → τ e ≤ u) (hB' : ∀ e, B w e → u.Precedes (τ e)) :
    ◇[toSetRel nonPast] (perfective τ (A w) ⊓ perfective τ (B w)) u ∧
      ¬ durative (perfective τ (A w) ⊓ perfective τ (B w)) u ∧
      ¬ durative (future s R g (fun v ↦ perfective τ (A v) ⊓ perfective τ (B v)) w) u := by
  obtain ⟨e₁, h₁⟩ := hA
  obtain ⟨e₂, h₂⟩ := hB
  refine ⟨?_, fun h ↦ not_perfective_of_forall_precedes hB' (durative_le _ _ h).2, fun h ↦ ?_⟩
  · rw [diamond_nonPast_perfective_inf, diamond_nonPast_perfective, diamond_nonPast_perfective]
    exact ⟨⟨e₁, (NonemptyInterval.le_def.1 (hA' e₁ h₁)).1, h₁⟩,
      e₂, u.fst_le_snd.trans (hB' e₂ h₂).le, h₂⟩
  · rw [future, MOD_eq] at h
    obtain ⟨j, hj, -, hp, -⟩ := prospective_iff.1 (durative_le _ _ h)
    obtain ⟨e, hle, he⟩ := perfective_iff.1 hp
    exact (((NonemptyInterval.le_def.1 hle).1.trans
      ((τ e).fst_le_snd.trans (NonemptyInterval.le_def.1 (hA' e he)).2)).not_gt hj)

/-! ### The readings of a bare verb -/

open Examples (Aktionsart Adverbial)

/-- A set of run times is of an Aktionsart when it is stative and has the subinterval property,
or eventive and its events take time. -/
def Describes : Aktionsart → (NonemptyInterval ℤ → Prop) → Prop
  | .stative, P => Antitone P
  | .eventive, P => ∀ e, P e → e.fst < e.snd

/-- A bare verb of an Aktionsart has a reading with *odoo* 'now' when some predicate of the
Aktionsart verifies the present-oriented structure (35b), the present perfective, and a reading
with *margaash* 'tomorrow' when one verifies the future-oriented structure (35a), where the modal
is the identity over a realistic base. -/
def Available (c : Aktionsart) : Adverbial → Prop
  | .now => ∃ P u, Describes c P ∧ durative (perfective id P) u
  | .tomorrow => ∃ P u g, Describes c P ∧ prospective ((· ≤ g) ⊓ perfective id P) u

theorem available_iff {c : Aktionsart} {a : Adverbial} :
    Available c a ↔ (a = .now → c = .stative) := by
  cases a
  · cases c
    · simp only [Available, Describes, reduceCtorEq, imp_false, not_true_eq_false, iff_false,
        not_exists, not_and]
      exact fun P u h ↦ not_durative_perfective_of_forall_lt h
    · exact iff_of_true ⟨fun _ ↦ True, .pure 0, fun _ _ _ _ ↦ trivial,
        durative_perfective_iff.2 fun a _ ↦ ⟨.pure a, rfl, trivial⟩⟩ fun _ ↦ rfl
  · refine iff_of_true ?_ nofun
    cases c
    · exact ⟨(· = ⟨(1, 2), by decide⟩), .pure 0, ⟨(1, 2), by decide⟩,
        fun e he ↦ by subst he; decide,
        prospective_inf_perfective_iff.2 ⟨_, le_rfl, by decide, rfl⟩⟩
    · exact ⟨fun _ ↦ True, .pure 0, .pure 1, fun _ _ _ _ ↦ trivial,
        prospective_inf_perfective_iff.2 ⟨.pure 1, le_rfl, by decide, trivial⟩⟩

instance (c : Aktionsart) (a : Adverbial) : Decidable (Available c a) :=
  decidable_of_iff _ available_iff.symm

/-- A row's Aktionsart and its temporal adverbial. -/
def reading (e : Datum) : Option (Aktionsart × Adverbial) :=
  (Examples.aktionsart e).bind fun c ↦ (Examples.adverbial e).map (c, ·)

/-- The Aktionsart of a bare verb in *-nA* predicts its readings: the eventives of (7) are out
with *odoo* 'now' and fine with *margaash* 'tomorrow', and the statives of (8) are fine with
both. -/
theorem available_rows :
    Datum.Checks reading (fun r ↦ .ofProp (Available r.1 r.2)) Examples.all 8 := by
  decide

end Knick2026
