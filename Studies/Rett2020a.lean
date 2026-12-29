module

public import Linglib.Semantics.Degree.MaxComparative
public import Linglib.Semantics.Tense.Before

/-!
# Rett (2020): Eliminating EARLIEST: a general semantics for before and after

*Before* and *after* are treated as antonyms, on the model of a pair of adjectives such as *tall*
and *short*. Each relates some time of the main clause to the most informative time of the embedded
clause on its own scale. The scale of *after* is the order of time, on which the most informative
time is the last, and the scale of *before* is the reverse order, on which it is the first. We
define both as the max-quantified comparative, *before* on the order dual of the times.

A sentence can have a further reading if the embedded clause is coerced. A process may denote its
onset, by inchoative coercion, and a culmination may denote its telos, by completive coercion. We
compute the readings that result. *John met Mary before she climbed the mountain* can place the
meeting before the start or before the end of the climb, and *John met Mary after she was president*
can place it after the end or after the start of the term. *Before* with a process and *after* with
a culmination have one reading each.

*Before* holds iff the embedded clause has a first time and Anscombe's *before ever* holds, so the
two come apart on a clause that is never true. Without coercion both connectives are downward
entailing in an embedded clause that has a first or a last time. *Before* with completive coercion
and *after* with inchoative coercion are not. If *ever* is licensed where a connective is downward
entailing, it should then be possible in *before* clauses read against the start and in *after*
clauses read against the end. The first is borne out and the second is not.

## Implementation notes

* The paper draws on the comparative for the order of the scales and for maximality, and does not
  reduce *before* and *after* to the comparatives *earlier* and *later*. The definitions here share
  a relation between sets with the comparative and assume nothing about degrees.
* A process that lasts through `i` holds at the subintervals of `i`, and a culmination over `i`
  holds at `i` alone. The two cover the same times, and differ in the coercion they allow.
* The paper derives the difference in veridicality between *before* and *after* from branching time,
  following Condoravdi. This is not formalized, and both connectives as defined here hold only if
  the embedded clause is true at some time.

## References

* [rett-2020a]
* [anscombe-1964]
* [condoravdi-2010]
* [rullmann-1995]
* [dolling-2014]
-/

@[expose] public section

namespace Rett2020a

open Set Temporal Tense

variable {T : Type*}

/-! ### The connectives -/

section Preorder
variable [Preorder T] {A B B' : NonemptyInterval T → Prop} {m : T}

/-- (22b): *A* **after** *B* holds if some time of `A` follows the greatest time of `B`. -/
def after (A B : NonemptyInterval T → Prop) : Prop :=
  MaxComparative .gt (timeTrace B) (timeTrace A)

/-- (22a): *A* **before** *B* holds if, on the reversed order of time, some time of `A` follows the
greatest time of `B`. -/
def before (A B : NonemptyInterval T → Prop) : Prop :=
  MaxComparative .gt (OrderDual.ofDual ⁻¹' timeTrace B) (OrderDual.ofDual ⁻¹' timeTrace A)

theorem after_iff : after A B ↔ ∃ m, IsGreatest (timeTrace B) m ∧ ∃ t ∈ timeTrace A, m < t :=
  Iff.rfl

theorem before_iff : before A B ↔ ∃ m, IsLeast (timeTrace B) m ∧ ∃ t ∈ timeTrace A, t < m :=
  maxComparative_gt_preimage_ofDual

/-- *Before* holds iff the embedded clause has a first time and *before ever* holds. -/
theorem before_iff_beforeEver :
    before A B ↔ (∃ m, IsLeast (timeTrace B) m) ∧ beforeEver A B :=
  maxComparative_gt_iff

theorem not_before_bot : ¬ before A ⊥ := fun h ↦ by
  obtain ⟨⟨m, hm⟩, -⟩ := before_iff_beforeEver.1 h
  simpa using hm.1

theorem beforeEver_bot (hA : (timeTrace A).Nonempty) : beforeEver A ⊥ :=
  let ⟨t, ht⟩ := hA
  ⟨t, ht, by simp⟩

theorem after.anti_right (h : after A B) (hB : timeTrace B' ⊆ timeTrace B)
    (hm : ∃ m, IsGreatest (timeTrace B') m) : after A B' :=
  MaxComparative.anti_left h hB hm

theorem before.anti_right (h : before A B) (hB : timeTrace B' ⊆ timeTrace B)
    (hm : ∃ m, IsLeast (timeTrace B') m) : before A B' :=
  MaxComparative.anti_left h (preimage_mono hB) hm

/-! ### Coercion -/

/-- (19): under **inchoative** coercion a process denotes its onset, the first of its times. -/
def inchoative (p : NonemptyInterval T → Prop) : NonemptyInterval T → Prop :=
  fun i ↦ ∃ m, IsLeast (timeTrace p) m ∧ i = .pure m

/-- (21): under **completive** coercion a culmination denotes its telos, the last of its times. -/
def completive (p : NonemptyInterval T → Prop) : NonemptyInterval T → Prop :=
  fun i ↦ ∃ m, IsGreatest (timeTrace p) m ∧ i = .pure m

/-- The aspectual classes of the embedded clause. -/
inductive Class where
  /-- The states and activities. -/
  | process
  /-- The accomplishments and achievements. -/
  | culmination

/-- The interval properties that an embedded clause of a class can denote. -/
def readings : Class → (NonemptyInterval T → Prop) → Set (NonemptyInterval T → Prop)
  | .process, p => {p, inchoative p}
  | .culmination, p => {p, completive p}

end Preorder

section PartialOrder
variable [PartialOrder T] {A B : NonemptyInterval T → Prop} {m : T} (i : NonemptyInterval T)

theorem before_iff_of_isLeast (h : IsLeast (timeTrace B) m) :
    before A B ↔ ∃ t ∈ timeTrace A, t < m :=
  before_iff.trans ⟨fun ⟨_, hm, ht⟩ ↦ hm.unique h ▸ ht, fun ht ↦ ⟨m, h, ht⟩⟩

theorem after_iff_of_isGreatest (h : IsGreatest (timeTrace B) m) :
    after A B ↔ ∃ t ∈ timeTrace A, m < t :=
  after_iff.trans ⟨fun ⟨_, hm, ht⟩ ↦ hm.unique h ▸ ht, fun ht ↦ ⟨m, h, ht⟩⟩

theorem inchoative_eq (h : IsLeast (timeTrace B) m) : inchoative B = (· = .pure m) :=
  funext fun _ ↦ propext ⟨fun ⟨_, hm, hi⟩ ↦ hm.unique h ▸ hi, fun hi ↦ ⟨m, h, hi⟩⟩

theorem completive_eq (h : IsGreatest (timeTrace B) m) : completive B = (· = .pure m) :=
  funext fun _ ↦ propext ⟨fun ⟨_, hm, hi⟩ ↦ hm.unique h ▸ hi, fun hi ↦ ⟨m, h, hi⟩⟩

theorem before_eq : before A (· = i) ↔ ∃ t ∈ timeTrace A, t < i.fst :=
  before_iff_of_isLeast (isLeast_timeTrace_eq i)

theorem after_eq : after A (· = i) ↔ ∃ t ∈ timeTrace A, i.snd < t :=
  after_iff_of_isGreatest (isGreatest_timeTrace_eq i)

theorem before_le : before A (· ≤ i) ↔ ∃ t ∈ timeTrace A, t < i.fst :=
  before_iff_of_isLeast (isLeast_timeTrace_subintervals i)

theorem after_le : after A (· ≤ i) ↔ ∃ t ∈ timeTrace A, i.snd < t :=
  after_iff_of_isGreatest (isGreatest_timeTrace_subintervals i)

theorem before_completive_eq :
    before A (completive (· = i)) ↔ ∃ t ∈ timeTrace A, t < i.snd := by
  rw [completive_eq (isGreatest_timeTrace_eq i), before_eq, NonemptyInterval.pure]

theorem after_inchoative_le :
    after A (inchoative (· ≤ i)) ↔ ∃ t ∈ timeTrace A, i.fst < t := by
  rw [inchoative_eq (isLeast_timeTrace_subintervals i), after_eq, NonemptyInterval.pure]

/-! ### The readings -/

/-- Table 1: *before* with a process has one reading, precedence of its start. -/
theorem before_process :
    (fun B A ↦ before A B) '' readings .process (· ≤ i) =
      {fun A ↦ ∃ t ∈ timeTrace A, t < i.fst} := by
  simp only [readings, image_pair, inchoative_eq (isLeast_timeTrace_subintervals i), before_eq,
    before_le, NonemptyInterval.pure, pair_eq_singleton]

/-- Table 1: *before* with a culmination has two readings, precedence of its start and precedence of
its end. -/
theorem before_culmination :
    (fun B A ↦ before A B) '' readings .culmination (· = i) =
      {fun A ↦ ∃ t ∈ timeTrace A, t < i.fst, fun A ↦ ∃ t ∈ timeTrace A, t < i.snd} := by
  simp only [readings, image_pair, before_completive_eq, before_eq]

/-- Table 1: *after* with a process has two readings, succession to its end and succession to its
start. -/
theorem after_process :
    (fun B A ↦ after A B) '' readings .process (· ≤ i) =
      {fun A ↦ ∃ t ∈ timeTrace A, i.snd < t, fun A ↦ ∃ t ∈ timeTrace A, i.fst < t} := by
  simp only [readings, image_pair, after_inchoative_le, after_le]

/-- Table 1: *after* with a culmination has one reading, succession to its end. -/
theorem after_culmination :
    (fun B A ↦ after A B) '' readings .culmination (· = i) =
      {fun A ↦ ∃ t ∈ timeTrace A, i.snd < t} := by
  simp only [readings, image_pair, completive_eq (isGreatest_timeTrace_eq i), after_eq,
    NonemptyInterval.pure, pair_eq_singleton]

-- A meeting at `b` precedes the end of a climb from `a` to `c`, and not that of a climb at `a`.
theorem not_before_completive_anti_right {a b c : T} (hab : a < b) (hbc : b < c) :
    ∃ A B B' : NonemptyInterval T → Prop, timeTrace B' ⊆ timeTrace B ∧
      (∃ m, IsGreatest (timeTrace B') m) ∧
      before A (completive B) ∧ ¬ before A (completive B') := by
  refine ⟨(· = .pure b), (· = ⟨⟨a, c⟩, (hab.trans hbc).le⟩), (· = .pure a), ?_,
    ⟨a, isGreatest_timeTrace_eq _⟩, ?_, ?_⟩
  · intro t ht
    rw [mem_timeTrace_eq_pure.1 ht]
    exact (isLeast_timeTrace_eq _).1
  · exact (before_completive_eq _).2 ⟨b, mem_timeTrace_eq_pure.2 rfl, hbc⟩
  · rw [before_completive_eq]
    rintro ⟨t, ht, hlt⟩
    rw [mem_timeTrace_eq_pure.1 ht] at hlt
    exact hab.not_gt hlt

-- A meeting at `b` follows the start of a term from `a` to `c`, and not that of a term at `c`.
theorem not_after_inchoative_anti_right {a b c : T} (hab : a < b) (hbc : b < c) :
    ∃ A B B' : NonemptyInterval T → Prop, timeTrace B' ⊆ timeTrace B ∧
      (∃ m, IsLeast (timeTrace B') m) ∧
      after A (inchoative B) ∧ ¬ after A (inchoative B') := by
  refine ⟨(· = .pure b), (· ≤ ⟨⟨a, c⟩, (hab.trans hbc).le⟩), (· ≤ .pure c), ?_,
    ⟨c, isLeast_timeTrace_subintervals _⟩, ?_, ?_⟩
  · rw [timeTrace_subintervals, NonemptyInterval.coe_pure, singleton_subset_iff]
    exact timeTrace_subintervals (T := T) _ ▸ (isGreatest_timeTrace_subintervals _).1
  · exact (after_inchoative_le _).2 ⟨b, mem_timeTrace_eq_pure.2 rfl, hab⟩
  · rw [after_inchoative_le]
    rintro ⟨t, ht, hlt⟩
    rw [mem_timeTrace_eq_pure.1 ht] at hlt
    exact hbc.not_gt hlt

end PartialOrder

/-! ### Examples -/

-- (23): a meeting at three and a climb from one to four
example :
    ¬ before (· = .pure 3) (· = ⟨⟨1, 4⟩, by decide⟩) ∧
      before (· = .pure 3) (completive (· = ⟨⟨1, 4⟩, by decide⟩)) := by
  simp [before_eq, before_completive_eq]

-- (24): a meeting in 2022 and a presidency from 2021 to 2028
example :
    ¬ after (· = .pure 2022) (· ≤ ⟨⟨2021, 2028⟩, by decide⟩) ∧
      after (· = .pure 2022) (inchoative (· ≤ ⟨⟨2021, 2028⟩, by decide⟩)) := by
  simp [after_le, after_inchoative_le]

end Rett2020a
