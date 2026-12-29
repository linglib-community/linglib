module

public import Linglib.Core.Computability.PartialMoore.PathEquations
public import Linglib.Data.Examples.DalrympleKaplan2000
public import Linglib.Syntax.Person.Participants
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Dalrymple & Kaplan (2000): the person of a coordinate phrase

The Spanish *José y yo* 'José and I' takes a first person plural verb, although *José* is third
person and *yo* singular. In Lexical-Functional Grammar its functional structure is a set, whose
members are the structures of the conjuncts, that also has features of its own. A person value is a
set of speech-act roles, `{speaker, addressee}` for the Spanish first person and `∅` for the third,
and the coordination rule says of each conjunct that it is a member of the phrase and that its
person is contained in the person of the phrase.

The functional structure of a phrase is the least one that its description allows, so the person of
the phrase is the union of those of its conjuncts. The union gives the agreement of the Spanish,
Slovak, and Fula examples. In Fula, whose first person distinguishes inclusive from exclusive, *you
and I* is inclusive and *Bill and I* exclusive.

## Implementation notes

* Membership is a relation beside the partial Moore machine of features. The description has one
  root, with a letter for the phrase and one for each conjunct, as every node of a tree is described
  at once.
* The statement that a conjunct's person is contained in the phrase's is given with the value of the
  conjunct filled in, as a lower bound on the value of the phrase.
* The number of the phrase, which the source takes to be determined by its meaning, is left out.
* The first person singular of Fula has the marker set of the exclusive.

## TODO

* Feature indeterminacy, with the examples of case in free relatives and of verb form and noun class
  in coordination, and the resolution of gender.

## References

* [dalrymple-kaplan-2000]
* [kaplan-bresnan-1982]
-/

@[expose] public section

namespace DalrympleKaplan2000

open PartialMoore SpeechAct

/-! ### The functional structure of a coordination -/

section Coordination

variable {ι : Type*}

/-- The letters of the description of a coordinate phrase with conjuncts indexed by `ι` are the
nodes of the phrase and of each conjunct, and the feature `PERSON`. -/
inductive Letter (ι : Type*) where
  | phrase
  | conjunct (i : ι)
  | person

/-- The person equations of a coordination whose conjuncts have the persons `m`: each conjunct has
its person, and the person of the phrase contains it. -/
def coordination (m : ι → Set Role) : Set (PathAtom (Letter ι) (Set Role)) :=
  {d | ∃ i, d = .type [.conjunct i, .person] (m i) ∨ d = .type [.phrase, .person] (m i)}

/-- The membership statements of a coordination: each conjunct is a member of the phrase. -/
inductive IsConjunct : List (Letter ι) → List (Letter ι) → Prop
  | intro (i : ι) : IsConjunct [.conjunct i] [.phrase]

/-- The least functional structure of a coordination. -/
noncomputable abbrev fStructure (m : ι → Set Role) := leastSolution (coordination m) sSup

variable {m : ι → Set Role} {i : ι}

private theorem forcedTypes_coordination (p : List (Letter ι)) :
    PathAtom.forcedTypes (coordination m) p = {a | .type p a ∈ coordination m} := by
  ext a
  refine ⟨fun ⟨p', h, ha⟩ ↦ ?_, fun ha ↦ ⟨p, .type ha, ha⟩⟩
  rwa [Set.mem_ofPred_eq, h.eq_of_forall (by simp [coordination])]

private theorem output?_fStructure {p : List (Letter ι)} {a : Set Role}
    (h : .type p a ∈ coordination m) :
    (fStructure m).output? (solutionRoot _) p = some (sSup {a | .type p a ∈ coordination m}) := by
  rw [output?, evalFrom_leastSolution (.type h), Option.map_some, ← forcedTypes_coordination]
  rfl

/-- The person of a coordinate phrase is the union of the persons of its conjuncts. -/
theorem output?_phrase [Nonempty ι] :
    (fStructure m).output? (solutionRoot _) [.phrase, .person] = some (⋃ i, m i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [output?_fStructure ⟨i, .inr rfl⟩]
  congr 1
  ext r
  simp [coordination, eq_comm]

theorem output?_conjunct :
    (fStructure m).output? (solutionRoot _) [.conjunct i, .person] = some (m i) := by
  rw [output?_fStructure ⟨i, .inl rfl⟩]
  congr 1
  ext r
  simp [coordination]

/-- Each conjunct is a member of the coordinate phrase. -/
theorem related_conjunct :
    (fStructure m).Related (leastRelation (coordination m) IsConjunct) (solutionRoot _)
      [.conjunct i] [.phrase] := by
  have h : PathAtom.Forced (coordination m) [.conjunct i] [.conjunct i] :=
    .of_append (f := .person) (.type ⟨i, .inl rfl⟩)
  have h' : PathAtom.Forced (coordination m) [.phrase] [.phrase] :=
    .of_append (f := .person) (.type ⟨i, .inr rfl⟩)
  exact related_leastRelation_iff.2 ⟨_, _, .intro i, h, h'⟩

end Coordination

/-! ### Person values -/

/-- The marker set of a person, the largest participant set it covers: `{speaker, addressee}` for a
first person without clusivity, `{speaker}` for an exclusive one. -/
def markers (p : Person) (c : Option Clusivity := none) : Finset Role :=
  (Clusivity.restrict c p.participantSets).sup id

namespace Examples

/-- The marker set of a conjunct, in a language with or without clusivity. -/
def ConjunctPerson.markers (c : Clusive) : ConjunctPerson → Finset Role
  | .first => match c with
    | .yes => DalrympleKaplan2000.markers .first (some .exclusive)
    | .no => DalrympleKaplan2000.markers .first
  | .firstExclusive => DalrympleKaplan2000.markers .first (some .exclusive)
  | .second => DalrympleKaplan2000.markers .second
  | .third => DalrympleKaplan2000.markers .third

/-- The marker set that an agreeing verb form requires of its subject. -/
def AgreementPerson.markers : AgreementPerson → Finset Role
  | .first => DalrympleKaplan2000.markers .first
  | .firstInclusive => DalrympleKaplan2000.markers .first (some .inclusive)
  | .firstExclusive => DalrympleKaplan2000.markers .first (some .exclusive)
  | .second => DalrympleKaplan2000.markers .second
  | .third => DalrympleKaplan2000.markers .third

end Examples

/-- The verb form `a` agrees with a subject whose conjuncts have the marker sets `cs`: the person of
the least functional structure of the subject is the one the form requires. -/
def Agrees (cs : List (Finset Role)) (a : Finset Role) : Prop :=
  (fStructure fun i : Fin cs.length ↦ (cs[i] : Set Role)).output? (solutionRoot _)
    [.phrase, .person] = some ↑a

theorem agrees_iff {cs : List (Finset Role)} (hcs : cs ≠ []) {a : Finset Role} :
    Agrees cs a ↔ cs.toFinset.sup id = a := by
  have : Nonempty (Fin cs.length) := ⟨⟨0, List.length_pos_iff.2 hcs⟩⟩
  rw [Agrees, output?_phrase, Option.some_inj, ← Finset.coe_inj]
  refine Eq.congr_left (Set.ext fun r ↦ ?_)
  simp [Finset.mem_sup, List.mem_iff_getElem, Fin.exists_iff]

/-! ### The examples -/

/-- *José y yo* has two members, a third and a first person, and is itself first person. -/
theorem joseYYo :
    let A := fStructure ![(markers .third : Set Role), markers .first]
    A.output? (solutionRoot _) [.phrase, .person] = some ↑(markers .first) ∧
      A.output? (solutionRoot _) [.conjunct 0, .person] = some ↑(markers .third) ∧
      ∀ i, A.Related (leastRelation _ IsConjunct) (solutionRoot _) [.conjunct i] [.phrase] := by
  refine ⟨?_, output?_conjunct, fun _ ↦ related_conjunct⟩
  rw [output?_phrase, Option.some_inj]
  ext r
  simp [Fin.exists_fin_two, show markers .third = ∅ by decide]

/-- A verb form is acceptable with a coordinate subject exactly when it agrees with the person of
the subject's least functional structure. -/
theorem acceptable_iff_agrees : ∀ x : Examples.Example, ∀ c ∈ x.clusivity, ∀ a ∈ x.agreement,
    (x.datum.judgment = .acceptable ↔ Agrees (x.conjuncts.map (·.markers c)) a.markers) := by
  have hne : ∀ x : Examples.Example, ∀ c ∈ x.clusivity,
      x.conjuncts.map (·.markers c) ≠ [] := by
    decide +kernel
  have h : ∀ x : Examples.Example, ∀ c ∈ x.clusivity, ∀ a ∈ x.agreement,
      (x.datum.judgment = .acceptable ↔
        (x.conjuncts.map (·.markers c)).toFinset.sup id = a.markers) := by
    decide +kernel
  exact fun x c hc a ha ↦ (h x c hc a ha).trans (agrees_iff (hne x c hc)).symm

end DalrympleKaplan2000
