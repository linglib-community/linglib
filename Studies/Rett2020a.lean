module

public import Linglib.Data.Examples.Rett2020a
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
onset, by inchoative coercion, and a culmination may denote its telos, by completive coercion. Each
reading then orders the main clause against one bound of the embedded eventuality. Without coercion
the connective determines the bound, the start for *before* and the end for *after*. With coercion
the class determines it, the start for a process and the end for a culmination. A sentence is
ambiguous iff the two bounds differ, so that *John met Mary before she climbed the mountain* and
*John met Mary after she was president* have two readings, and the same sentences with the
connectives exchanged have one.

Overt aspect can settle whether the clause is coerced. The Serbo-Croatian perfective and the Tagalog
perfective of ability and involuntary action mark a culmination as coerced, and the forms they
contrast with leave it uncoerced. The predicted readings are those reported for the English
sentences and for the pairs that contrast in aspect.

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
* The class of an embedded clause enters only through the coercion it allows. The clause itself is
  any interval property with a first and a last time.
* Tagalog and German speakers report one reading for two sentences of the kinds that are ambiguous
  in English. It is the uncoerced one. The paper leaves this variation open, and the two examples
  are stated apart from the rest.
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
open Examples (Aspect Class Connective Example Reading)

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

/-- The coercion that a class allows. -/
def coerce : Class → (NonemptyInterval T → Prop) → NonemptyInterval T → Prop
  | .process => inchoative
  | .culmination => completive

/-- The truth conditions of a connective. -/
def Holds : Connective → (NonemptyInterval T → Prop) → (NonemptyInterval T → Prop) → Prop
  | .before => before
  | .after => after

end Preorder

section PartialOrder
variable [PartialOrder T] {A B : NonemptyInterval T → Prop} {m : T}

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

theorem before_completive_iff (h : IsGreatest (timeTrace B) m) :
    before A (completive B) ↔ ∃ t ∈ timeTrace A, t < m := by
  rw [completive_eq h]
  exact before_iff_of_isLeast (isLeast_timeTrace_eq _)

theorem after_completive_iff (h : IsGreatest (timeTrace B) m) :
    after A (completive B) ↔ ∃ t ∈ timeTrace A, m < t := by
  rw [completive_eq h]
  exact after_iff_of_isGreatest (isGreatest_timeTrace_eq _)

theorem before_inchoative_iff (h : IsLeast (timeTrace B) m) :
    before A (inchoative B) ↔ ∃ t ∈ timeTrace A, t < m := by
  rw [inchoative_eq h]
  exact before_iff_of_isLeast (isLeast_timeTrace_eq _)

theorem after_inchoative_iff (h : IsLeast (timeTrace B) m) :
    after A (inchoative B) ↔ ∃ t ∈ timeTrace A, m < t := by
  rw [inchoative_eq h]
  exact after_iff_of_isGreatest (isGreatest_timeTrace_eq _)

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
  · exact (before_completive_iff (isGreatest_timeTrace_eq _)).2
      ⟨b, mem_timeTrace_eq_pure.2 rfl, hbc⟩
  · rw [before_completive_iff (isGreatest_timeTrace_eq _)]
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
  · exact (after_inchoative_iff (isLeast_timeTrace_subintervals _)).2
      ⟨b, mem_timeTrace_eq_pure.2 rfl, hab⟩
  · rw [after_inchoative_iff (isLeast_timeTrace_subintervals _)]
    rintro ⟨t, ht, hlt⟩
    rw [mem_timeTrace_eq_pure.1 ht] at hlt
    exact hbc.not_gt hlt

/-! ### The readings -/

/-- The bound of the embedded eventuality that the main clause is ordered against. The connective
determines it if the clause is not coerced, and the class if it is. -/
def bound : Connective → Class → Bool → Reading
  | .before, _, false => .initial
  | .after, _, false => .final
  | _, .process, true => .initial
  | _, .culmination, true => .final

/-- The order in which a connective places the main clause and the bound. -/
def Precedes : Connective → T → T → Prop
  | .before, t, m => t < m
  | .after, t, m => m < t

/-- A sentence whose embedded clause lasts from `time .initial` to `time .final` holds, coerced or
not, iff some time of the main clause is ordered against the bound. -/
theorem holds_iff {time : Reading → T} (hi : IsLeast (timeTrace B) (time .initial))
    (hf : IsGreatest (timeTrace B) (time .final)) (c : Connective) (k : Class) (coerced : Bool) :
    Holds c A (if coerced then coerce k B else B) ↔
      ∃ t ∈ timeTrace A, Precedes c t (time (bound c k coerced)) := by
  cases c <;> cases k <;> cases coerced
  exacts [before_iff_of_isLeast hi, before_inchoative_iff hi, before_iff_of_isLeast hi,
    before_completive_iff hf, after_iff_of_isGreatest hf, after_inchoative_iff hi,
    after_iff_of_isGreatest hf, after_completive_iff hf]

end PartialOrder

/-- Whether an overt aspect marks a culmination as coerced. -/
def Aspect.coerced : Aspect → Bool
  | .perfective | .aia => true
  | .imperfective | .neutral => false

/-- The readings of a sentence. Coercion is optional unless overt aspect settles it. -/
def readings (c : Connective) (k : Class) : Option Aspect → Finset Reading
  | none => {bound c k false, bound c k true}
  | some a => {bound c k (Aspect.coerced a)}

/-- Table 1: without overt aspect, *before* is ambiguous with a culmination and *after* with a
process. -/
theorem card_readings_eq_two_iff (c : Connective) (k : Class) :
    (readings c k none).card = 2 ↔
      c = .before ∧ k = .culmination ∨ c = .after ∧ k = .process := by
  cases c <;> cases k <;> decide

/-- An example has the readings predicted from its connective, class, and overt aspect. -/
theorem acceptable_iff_mem_readings :
    ∀ e : Example, e ∉ [.ex_9, .ex_10] → ∀ c ∈ e.construction, ∀ k ∈ e.embedded, ∀ r,
      ∀ j ∈ e.reading r, (j = .acceptable ↔ r ∈ readings c k e.aspect) := by
  decide

/-- The Tagalog and German sentences reported to be unambiguous have the uncoerced reading. -/
theorem acceptable_iff_eq_bound :
    ∀ e ∈ [Example.ex_9, .ex_10], ∀ c ∈ e.construction, ∀ k ∈ e.embedded, ∀ r,
      ∀ j ∈ e.reading r, (j = .acceptable ↔ r = bound c k false) := by
  decide

/-! ### Scenarios -/

-- (23): a meeting at three and a climb from one to four
example :
    ¬ before (· = .pure 3) (· = ⟨⟨1, 4⟩, by decide⟩) ∧
      before (· = .pure 3) (completive (· = ⟨⟨1, 4⟩, by decide⟩)) := by
  simp [before_iff_of_isLeast (isLeast_timeTrace_eq _),
    before_completive_iff (isGreatest_timeTrace_eq _)]

-- (24): a meeting in 2022 and a presidency from 2021 to 2028
example :
    ¬ after (· = .pure 2022) (· ≤ ⟨⟨2021, 2028⟩, by decide⟩) ∧
      after (· = .pure 2022) (inchoative (· ≤ ⟨⟨2021, 2028⟩, by decide⟩)) := by
  simp [after_iff_of_isGreatest (isGreatest_timeTrace_subintervals _),
    after_inchoative_iff (isLeast_timeTrace_subintervals _)]

end Rett2020a
