module

public import Linglib.Core.Probability.ConditionalProbability
public import Linglib.Core.Probability.Independence.Basic
public import Linglib.Core.Probability.UniformOn
public import Linglib.Data.Examples.Fragment
public import Linglib.Data.Examples.SableMeyerMascarenhas2022
public import Linglib.Languages.English.Adpositions
public import Linglib.Languages.English.Auxiliaries
public import Linglib.Languages.English.Coordination
public import Linglib.Languages.English.Determiners
public import Linglib.Languages.English.Indefinites
public import Linglib.Languages.English.Nouns
public import Linglib.Languages.English.NumeralModifiers
public import Linglib.Languages.English.Pronouns
public import Linglib.Languages.English.TemporalConnectives
public import Linglib.Languages.English.Verbs.Attitude
public import Linglib.Languages.English.Verbs.ChangeOfState
public import Linglib.Languages.English.Verbs.Communication
public import Linglib.Languages.English.Verbs.Levin
public import Linglib.Languages.English.Verbs.Psych

/-!
# Sablé-Meyer and Mascarenhas (2022): Indirect illusory inferences from disjunction

From *John speaks English and Mary speaks French, or otherwise Bill speaks German* and *John
speaks English*, most people conclude that Mary speaks French. This does not follow, since John
and Bill may be the only ones to speak their languages. The second premise need not repeat a part
of the first: people also conclude from *The car slowed down and the guitar was out of tune, or
someone was in the attic* and *The brake was depressed* that the guitar was out of tune.

A fragment of English pairs the sentences of these inferences with truth conditions, and none of
the inferences is an entailment, whether *or* is inclusive or exclusive. If *or* is read
exhaustively, so that the clauses of one disjunct are true and those of the other false, the
inferences in which the second premise repeats a clause are entailments and the others are not.

On the erotetic theory a disjunction raises the question which of its disjuncts holds. The second
premise selects the disjunct it bears on, and any clause of that disjunct may be concluded. If a
clause bears only on itself, the theory derives the inferences in which the second premise repeats
a clause and no others. If it also bears on what participants in the norming study were asked to
rate as its effect, the theory derives all and only the inferences that people draw, including
those in which the effect is the conclusion.

Confirmation is a reason to select the same disjunct. For a probability measure $P$ let
$D(h, e) = P(h \mid e) - P(h)$. If $d$ raises the probability of $a$ and is independent of $c$, and
$b$ is independent of $a$ and of $a \wedge d$, then $D(c, d) = 0 < D(a \wedge b, d)$.

## Implementation notes

* A situation settles each clause independently, so the causal link between two clauses is not an
  entailment. It also has the number of students that were late, for the instructions' example.
* A conditional is material. The one in the instructions is true if the principal was worried or
  fewer than two students were late.
* The exhaustive reading is stated on the clauses of the disjuncts: all and only the clauses of one
  of them are true.
* One clause is linked to another if a conditional from the first to the second is in the block of
  the norming study for the links from the second premise to the first. The mean ratings are
  plotted and not printed, so the link is not graded. The fragment has the clauses of two of the
  eight conditionals in that block.
* The paper states that $b$ and $d$ are independent. The proof uses the independence of $b$ from
  $a$ and from $a \wedge d$.
* Words without an entry in the English language files, such as *kneeling* and *depressed*, are
  spelled here.

## TODO

* The paper states the result on confirmation for the other measures it cites as well.
* The probabilities of the two conclusions given the premises, which are equal if the clauses are
  independent and equally likely.

## References

* [sable-meyer-mascarenhas-2022]
* [walsh-johnson-laird-2004]
* [koralus-mascarenhas-2013]
* [khemlani-byrne-johnson-laird-2018]
* [spector-2007]
* [mascarenhas-2014]
* [crupi-fitelson-tentori-2008]
* [tversky-kahneman-1983]
* [cummins-1995]
-/

@[expose] public section

namespace SableMeyerMascarenhas2022

open English Examples MeasureTheory ProbabilityTheory

/-! ### A grammar of the stimuli -/

/-- The clauses of the problem with four propositions, *she* resolved to Jane and *he* to Mark. -/
inductive Room where
  | kneeling | watching | standing | peering
  deriving DecidableEq, Fintype

/-- The clauses of the problems with three propositions. -/
inductive Clause where
  /-- *John speaks English* -/
  | john
  /-- *Mary speaks French* -/
  | mary
  /-- *Bill speaks German* -/
  | bill
  /-- *The car slowed down* -/
  | car
  /-- *The brake was depressed* -/
  | brake
  /-- *The gun fired* -/
  | gun
  /-- *The trigger was pulled* -/
  | trigger
  /-- *The guitar was out of tune* -/
  | guitar
  /-- *Someone was in the attic* -/
  | attic
  deriving DecidableEq, Fintype

/-- The clauses of the problems. -/
abbrev Atom := Clause ⊕ Room

/-- A definite singular noun phrase. -/
def the (n : Nouns.Noun) : List String := [Determiners.the.form, n.form]

/-- The words of a clause. -/
def Clause.words : Clause → List String
  | john => [Nouns.john.form, Verbs.speak.realize .thirdSg, "English"]
  | mary => [Nouns.mary.form, Verbs.speak.realize .thirdSg, "French"]
  | bill => [Nouns.bill.form, Verbs.speak.realize .thirdSg, "German"]
  | car => the Nouns.car ++ [Verbs.slow.realize .past, "down"]
  | brake => the Nouns.brake ++ [Auxiliaries.was.form, "depressed"]
  | gun => the Nouns.gun ++ ["fired"]
  | trigger => the Nouns.trigger ++ [Auxiliaries.was.form, Verbs.pull.realize .pastParticiple]
  | guitar => the Nouns.guitar ++ [Auxiliaries.was.form, "out of tune"]
  | attic => [Indefinites.someone.form, Auxiliaries.was.form, Adpositions.in_.form] ++
      the Nouns.attic

/-- The words of a clause about Jane or Mark. -/
def Room.words : Room → List String
  | kneeling => ["Jane", Auxiliaries.is_.form, "kneeling", Adpositions.by_.form, "the fire"]
  | watching => [Pronouns.she.form, Auxiliaries.is_.form, "looking", Adpositions.at_.form, "the TV"]
  | standing => ["Mark", Auxiliaries.is_.form, Verbs.stand.realize .presentParticiple,
      Adpositions.at_.form] ++ the Nouns.window
  | peering => [Pronouns.he.form, Auxiliaries.is_.form, "peering", Adpositions.into.form] ++
      the Nouns.garden

/-- The derivations of the stimuli. -/
inductive Derivation where
  /-- A simple clause. -/
  | clause (c : Atom)
  /-- *a and b, or (otherwise) c* -/
  | or (otherwise : Bool) (a b c : Clause)
  /-- *Either a and b, or otherwise c and d* -/
  | either (a b c d : Room)
  /-- *If d, then a* -/
  | ifThen (d a : Clause)
  /-- *At least one student was late to class today* -/
  | someLate
  /-- *When two or more students are late to class, the principal gets worried* -/
  | whenLate
  /-- *The principal was worried* -/
  | worried
  deriving DecidableEq, Fintype

namespace Derivation

/-- The words of a derivation. -/
def words : Derivation → List String
  | clause c => c.elim Clause.words Room.words
  | or o a b c => a.words ++ [Coordination.and_.morph.form] ++ b.words ++
      [Coordination.or_.morph.form] ++ (if o then ["otherwise"] else []) ++ c.words
  | either a b c d => ["either"] ++ a.words ++ [Coordination.and_.morph.form] ++
      b.words ++ [Coordination.or_.morph.form, "otherwise"] ++ c.words ++
      [Coordination.and_.morph.form] ++ d.words
  | ifThen d a => ["if"] ++ d.words ++ ["then"] ++ a.words
  | someLate => [NumeralModifiers.atLeast.form, "one", Nouns.student.form, Auxiliaries.was.form,
      "late to class today"]
  | whenLate => [TemporalConnectives.when_.form, "two or more"] ++
      (Nouns.student.realize .plural).toList ++ [Auxiliaries.are.form, "late to class"] ++
      the Nouns.principal ++ ["gets", Verbs.worry.realize .pastParticiple]
  | worried => the Nouns.principal ++ [Auxiliaries.was.form, Verbs.worry.realize .pastParticiple]

/-- The alternatives a derivation raises, each the set of clauses it consists of: one for each
disjunct of a disjunction, and one for a simple clause. -/
def alternatives : Derivation → List (Finset Atom)
  | clause c => [{c}]
  | or _ a b c => [{.inl a, .inl b}, {.inl c}]
  | either a b c d => [{.inr a, .inr b}, {.inr c, .inr d}]
  | ifThen _ _ | someLate | whenLate | worried => []

end Derivation

/-! ### Truth conditions -/

/-- A situation settles which clauses are true, how many students were late and whether the
principal was worried. -/
structure Situation where
  /-- The true clauses. -/
  facts : Finset Atom
  /-- The number of students that were late. -/
  late : ℕ := 0
  /-- The principal was worried. -/
  Worried : Prop := False

/-- The readings of a disjunction. -/
inductive Reading where
  /-- At least one disjunct is true. -/
  | inclusive
  /-- Exactly one disjunct is true. -/
  | exclusive
  /-- The clauses of one disjunct are true and all others of the sentence false. -/
  | exhaustive
  deriving DecidableEq, Fintype

/-- The truth of some alternatives on a reading, given the true clauses. The readings agree on a
single clause. -/
def Reading.Holds (alts : List (Finset Atom)) (facts : Finset Atom) : Reading → Prop
  | inclusive => ∃ m ∈ alts, m ⊆ facts
  | exclusive => alts.countP (· ⊆ facts) = 1
  | exhaustive => ∃ m ∈ alts, ∀ m' ∈ alts, ∀ c ∈ m', c ∈ facts ↔ c ∈ m

/-- The truth of a derivation in a situation, on a reading of *or*. -/
def Derivation.Holds (r : Reading) (s : Situation) : Derivation → Prop
  | ifThen d a => .inl d ∈ s.facts → .inl a ∈ s.facts
  | someLate => 1 ≤ s.late
  | whenLate => 2 ≤ s.late → s.Worried
  | worried => s.Worried
  | d@(clause _) | d@(or ..) | d@(either ..) => r.Holds d.alternatives s.facts

/-- The fragment of English of the stimuli on a reading of *or*, with truth in a situation. -/
def fragment (r : Reading) : Fragment Derivation Situation where
  derivations := Finset.univ
  words := Derivation.words
  interpret d := {s | d.Holds r s}

/-- The parses of the premises of an inference and of its conclusion. -/
def Examples.Inference.derivations : Inference → List Derivation × Derivation
  | .inf1 | .inf13_1 => ([.or true .john .mary .bill, .clause (.inl .john)], .clause (.inl .mary))
  | .inf2 => ([.or false .car .guitar .attic, .clause (.inl .brake)], .clause (.inl .guitar))
  | .inf3 => ([.either .kneeling .watching .standing .peering, .clause (.inr .kneeling)],
      .clause (.inr .watching))
  | .inf11 => ([.or false .guitar .brake .attic, .clause (.inl .guitar)], .clause (.inl .car))
  | .inf13_2 => ([.or true .john .mary .bill, .clause (.inl .john)], .clause (.inl .bill))
  | .inf7 => ([.someLate, .whenLate], .worried)

theorem parses_inferences : ∀ i : Inference,
    (i.row.premises.map (fragment .inclusive).parses,
      (fragment .inclusive).parses i.row.hypothesis) =
      (i.derivations.1.map ({·}), {i.derivations.2}) := by
  decide +kernel

theorem parses_hypothesis (r : Reading) (i : Inference) :
    (fragment r).parses i.row.hypothesis = {i.derivations.2} :=
  congrArg Prod.snd (parses_inferences i)

theorem forall₂_parses_premises (r : Reading) (i : Inference) :
    List.Forall₂ (fun d s ↦ (fragment r).parses s = {d}) i.derivations.1 i.row.premises := by
  have h := congrArg Prod.fst (parses_inferences i)
  simp only [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at h
  exact h.flip

/-! ### Entailment -/

/-- A situation in which the premises of an inference are true and its conclusion false. -/
def Examples.Inference.countermodel : Inference → Situation
  | .inf1 | .inf13_1 => { facts := {.inl .john, .inl .bill} }
  | .inf2 => { facts := {.inl .brake, .inl .attic} }
  | .inf3 => { facts := {.inr .kneeling, .inr .standing, .inr .peering} }
  | .inf11 => { facts := {.inl .guitar, .inl .brake} }
  | .inf13_2 => { facts := {.inl .john, .inl .mary} }
  | .inf7 => { facts := ∅, late := 1 }

theorem holds_countermodel : ∀ (r : Reading) (i : Inference),
    r ≠ .exhaustive ∨ i.illusion ≠ some .classical →
      (∀ d ∈ i.derivations.1, d.Holds r i.countermodel) ∧
        ¬ i.derivations.2.Holds r i.countermodel := by
  intro r i h
  cases r <;> cases i <;> simp [Inference.illusion] at h <;>
    simp [Inference.derivations, Inference.countermodel, Derivation.Holds, Reading.Holds,
      Derivation.alternatives, Finset.insert_subset_iff]

theorem not_predictsEntailment {r : Reading} {i : Inference}
    (h : r ≠ .exhaustive ∨ i.illusion ≠ some .classical) :
    ¬ (fragment r).PredictsEntailment i.row := by
  rw [Fragment.predictsEntailment_iff_of_parses (forall₂_parses_premises r i)
    (parses_hypothesis r i)]
  have := holds_countermodel r i h
  exact fun hs ↦ this.2 (hs this.1)

/-- The label of each inference of the paper is the one the fragment predicts, whether *or* is
inclusive or exclusive. -/
theorem label_eq_entailment_iff {r : Reading} (hr : r ≠ .exhaustive) (i : Inference) :
    i.row.label = .entailment ↔ (fragment r).PredictsEntailment i.row :=
  iff_of_false (by revert i; decide) (not_predictsEntailment (.inl hr))

/-- If *or* is read exhaustively, the inferences that are entailments are those in which the second
premise is a conjunct of the first and the conclusion the other conjunct. -/
theorem predictsEntailment_exhaustive_iff (i : Inference) :
    (fragment .exhaustive).PredictsEntailment i.row ↔ i.illusion = some .classical := by
  refine ⟨fun h ↦ by_contra fun hi ↦ not_predictsEntailment (.inr hi) h, fun hi ↦ ?_⟩
  rw [Fragment.predictsEntailment_iff_of_parses (forall₂_parses_premises _ i)
    (parses_hypothesis _ i)]
  rintro s hs
  cases i <;> simp [Inference.illusion] at hi <;>
    simp [Inference.derivations, fragment, Derivation.Holds, Reading.Holds,
      Derivation.alternatives] at hs ⊢ <;> tauto

/-- Both conclusions of (13) are weakly necessary, true in some but not all of the situations in
which the premises are, although people draw only the first. -/
theorem weaklyNecessary_inf13 : ∀ i ∈ [Inference.inf13_1, .inf13_2],
    (∃ s, (∀ d ∈ i.derivations.1, d.Holds .inclusive s) ∧ i.derivations.2.Holds .inclusive s) ∧
      ∃ s, (∀ d ∈ i.derivations.1, d.Holds .inclusive s) ∧
        ¬ i.derivations.2.Holds .inclusive s := by
  refine fun i hi ↦ ⟨⟨{ facts := {.inl .john, .inl .mary, .inl .bill} }, ?_⟩, i.countermodel,
    holds_countermodel _ i (.inl (by decide))⟩
  fin_cases hi <;> simp [Inference.derivations, Derivation.Holds, Reading.Holds,
    Derivation.alternatives, Finset.insert_subset_iff]

/-! ### Selecting an alternative -/

/-- `Concludes R ds e` holds if a reasoner concludes `e` from the premises `ds` when a clause
bears on those it is related to by `R`. The second premise bears on a clause of exactly one
alternative that the first raises, and a clause of that alternative bears on `e`. -/
def Concludes (R : Atom → Atom → Prop) : List Derivation → Derivation → Prop
  | [p, .clause d], .clause q => ∃ m ∈ p.alternatives, (∃ a ∈ m, R d a) ∧
      (∀ m' ∈ p.alternatives, (∃ a ∈ m', R d a) → m' = m) ∧ ∃ a ∈ m, R a q
  | _, _ => False

/-- The conclusion of an inference is drawn from some parses of its sentences. -/
def Draws (R : Atom → Atom → Prop) (i : InferenceJudgment) : Prop :=
  ∃ ds, List.Forall₂ (fun d s ↦ d ∈ (fragment .inclusive).parses s) ds i.premises ∧
    ∃ e ∈ (fragment .inclusive).parses i.hypothesis, Concludes R ds e

theorem draws_iff {R : Atom → Atom → Prop} {i : Inference} :
    Draws R i.row ↔ Concludes R i.derivations.1 i.derivations.2 := by
  simp only [Draws, Fragment.forall₂_mem_parses_iff (forall₂_parses_premises _ i),
    parses_hypothesis, Finset.mem_singleton, exists_eq_left]

/-- One clause is linked to another if the conditional from the first to the second is in the block
of the norming study for links from the second premise to a conjunct of the first. -/
def Linked : Atom → Atom → Prop
  | .inl d, .inl a => ∃ x : Example, x.block = some .hintToConjunct ∧
      .ifThen d a ∈ (fragment .inclusive).parses x.datum.primaryText
  | _, _ => False

-- (8), (9)
theorem parses_norming : ∀ x : Example, x.block.isSome →
    (fragment .inclusive).parses x.datum.primaryText = match x with
      | .ex_9_1_brake => {.ifThen .brake .car}
      | .ex_9_3_trigger | .ex_8i_trigger_gun => {.ifThen .trigger .gun}
      | .ex_8ii_gun_guitar => {.ifThen .gun .guitar}
      | .ex_8iii_trigger_guitar => {.ifThen .trigger .guitar}
      | _ => ∅ := by
  decide +kernel

theorem linked_iff {x y : Atom} : Linked x y ↔
    (x, y) = (.inl .brake, .inl .car) ∨ (x, y) = (.inl .trigger, .inl .gun) := by
  rcases x with d | _ <;> rcases y with a | _ <;> simp only [Linked, reduceCtorEq, Prod.mk.injEq,
    and_false, false_and, or_false, Sum.inl.injEq]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [parses_norming x (by simp [hx])] at h
    cases x <;> simp_all [Example.block]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [⟨.ex_9_1_brake, rfl, by rw [parses_norming _ rfl]; simp⟩,
      ⟨.ex_9_3_trigger, rfl, by rw [parses_norming _ rfl]; simp⟩]

/-- If a clause bears only on itself, the conclusions drawn are those of the inferences in which the
second premise is a conjunct of the first and the conclusion the other conjunct. -/
theorem draws_eq_iff (i : Inference) : Draws (· = ·) i.row ↔ i.illusion = some .classical := by
  rw [draws_iff]
  cases i <;> simp [Concludes, Inference.derivations, Inference.illusion, Derivation.alternatives]

/-- If a clause bears on itself and on what it is linked to, the conclusions drawn are those that
the paper reports participants to draw. -/
theorem draws_linked_iff (i : Inference) :
    Draws (fun x y ↦ x = y ∨ Linked x y) i.row ↔ i.illusion.isSome := by
  rw [draws_iff]
  cases i <;> simp [Concludes, Inference.derivations, Inference.illusion, Derivation.alternatives,
    linked_iff]

/-! ### Confirmation -/

section Confirmation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c d : Set Ω}

/-- The difference measure of confirmation, $D(h, e) = P(h \mid e) - P(h)$. -/
noncomputable def confirmation (μ : Measure Ω) (h e : Set Ω) : ℝ := μ[|e].real h - μ.real h

theorem confirmation_eq_zero (hd : MeasurableSet d) (h : IndepSet c d μ) (h₀ : μ d ≠ 0)
    [IsFiniteMeasure μ] : confirmation μ c d = 0 := by
  rw [confirmation, h.symm.cond_real_apply hd h₀, sub_self]

theorem confirmation_inter (hd : MeasurableSet d) (hab : IndepSet a b μ)
    (hadb : IndepSet (a ∩ d) b μ) :
    confirmation μ (a ∩ b) d = confirmation μ a d * μ.real b := by
  rw [confirmation, confirmation, cond_real_apply μ hd, cond_real_apply μ hd, ← Set.inter_assoc,
    Set.inter_comm d a, hadb.measureReal_inter_eq_mul, hab.measureReal_inter_eq_mul]
  ring

/-- If `d` confirms `a` and is independent of `c`, and `b` is independent of `a` and of `a ∩ d`,
then `d` confirms `a ∩ b` more than `c`. With `b` for `c`, this is the conjunction fallacy. -/
theorem confirmation_lt_confirmation_inter [IsFiniteMeasure μ] (hd : MeasurableSet d)
    (hab : IndepSet a b μ) (hadb : IndepSet (a ∩ d) b μ) (hcd : IndepSet c d μ) (h₀ : μ d ≠ 0)
    (hb : μ b ≠ 0) (had : 0 < confirmation μ a d) :
    confirmation μ c d < confirmation μ (a ∩ b) d := by
  rw [confirmation_eq_zero hd hcd h₀, confirmation_inter hd hab hadb]
  exact mul_pos had (ENNReal.toReal_pos hb (measure_ne_top _ _))

end Confirmation

/-- A situation for the problem about the brake: the car slowed down because the brake was
depressed, for another reason or not at all, the guitar was out of tune or not, and someone was in
the attic or not. -/
def brakeSituation (ω : Fin 3 × Bool × Bool) : Situation where
  facts := (if ω.1 = 0 then {.inl .brake} else ∅) ∪ (if ω.1 ≤ 1 then {.inl .car} else ∅) ∪
    (if ω.2.1 then {.inl .guitar} else ∅) ∪ if ω.2.2 then {.inl .attic} else ∅

/-- The event that a clause is true in the problem about the brake. -/
abbrev brakeEvent (c : Clause) : Set (Fin 3 × Bool × Bool) :=
  {ω | .inl c ∈ (brakeSituation ω).facts}

/-- If these situations are equally likely, that the brake was depressed confirms the first
disjunct of (2), that the car slowed down and the guitar was out of tune, more than the second. -/
theorem confirmation_brake :
    confirmation (uniformOn .univ) (brakeEvent .attic) (brakeEvent .brake) <
      confirmation (uniformOn .univ) (brakeEvent .car ∩ brakeEvent .guitar)
        (brakeEvent .brake) := by
  have hne {s : Set (Fin 3 × Bool × Bool)} (hs : s.Nonempty) : uniformOn .univ s ≠ 0 :=
    (uniformOn_ne_zero_iff Set.finite_univ).2 (by rwa [Set.univ_inter])
  refine confirmation_lt_confirmation_inter .of_discrete ?_ ?_ ?_ (hne ⟨(0, true, true), by decide⟩)
    (hne ⟨(0, true, true), by decide⟩) ?_
  · simp only [indepSet_uniformOn_iff, Set.univ_inter, Set.ncard_eq_toFinset_card']; decide +kernel
  · simp only [indepSet_uniformOn_iff, Set.univ_inter, Set.ncard_eq_toFinset_card']; decide +kernel
  · simp only [indepSet_uniformOn_iff, Set.univ_inter, Set.ncard_eq_toFinset_card']; decide +kernel
  · rw [confirmation, cond_real_apply _ .of_discrete, uniformOn_real_apply, uniformOn_real_apply,
      uniformOn_real_apply]
    simp only [Set.univ_inter, Set.ncard_eq_toFinset_card',
      show (brakeEvent .brake ∩ brakeEvent .car).toFinset.card = 4 by decide +kernel,
      show (brakeEvent .brake).toFinset.card = 4 by decide +kernel,
      show (brakeEvent .car).toFinset.card = 8 by decide +kernel,
      show (Set.univ : Set (Fin 3 × Bool × Bool)).toFinset.card = 12 by decide +kernel]
    norm_num

end SableMeyerMascarenhas2022
