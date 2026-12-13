module

public import Linglib.Data.Examples.ChatainSchlenker2026
public import Linglib.Logic.Trivalent.Knowledge
public import Linglib.Logic.Trivalent.Part
public import Linglib.Semantics.Composition.Rules
public import Linglib.Semantics.Composition.Sorts
public import Linglib.Semantics.Composition.PredicateAbstraction
public import Linglib.Semantics.Composition.Mode
public import Linglib.Semantics.Composition.Constituency
public import Mathlib.Data.PFun
public import Linglib.Semantics.Alternatives.WithAlternatives
public import Linglib.Semantics.Modification.Basic

/-!
# Chatain and Schlenker (2026): Local accommodation without covert operators

This file formalizes the argument that local accommodation is not the work of a covert node `A`,
Bochvar's assertion operator, but of Free Enrichment, which conjoins a contextual restriction `R`
in Strong Kleene with an elementary predicate. An operator whose meaning ignores context
accommodates at every argument of a λ-abstract or at none, so an elided clause would copy its
antecedent's choice. One enrichment can project at one argument and accommodate at another, and
can accommodate one of a trigger's two presuppositions while the other projects.

The source reports, for each sentence of (34), (38) and (39), which of the trigger's two
presuppositions follow, and [what a clause accommodates](##ChatainSchlenker2026.accommodated) is
read off those judgments.
[The gaps Free Enrichment can leave](##ChatainSchlenker2026.range_gapExt_enrichment) are the
subsets of the trigger's gap, and
[an operator applied pointwise](##ChatainSchlenker2026.gapExt_pointwise) leaves the whole gap or
none. [The restriction](##ChatainSchlenker2026.restriction) on which the accommodated
presuppositions hold wherever the others do
[leaves the others presupposed outright](##ChatainSchlenker2026.gapExt_enriched), so
[Free Enrichment derives each reported judgment](##ChatainSchlenker2026.enrichment_derives) and
[no operator applied pointwise does](##ChatainSchlenker2026.pointwise_not_derives).
[Enriching by the accommodated presupposition itself](##ChatainSchlenker2026.partial_accommodation)
leaves only a conditional presupposition, which
[says nothing where neither presupposition holds](##ChatainSchlenker2026.not_projects_diff).

## Implementation notes

`restriction` is one enrichment that derives the judgments of (34), (38) and (39), and its
theorems follow from the model in this file. It has not been checked against the source's own
derivation of (34a).

A trivalent predicate `P : E → W → Trivalent` is undefined where its presupposition fails. Free
Enrichment (62) is `Modifier.intersective` at `fun x w ↦ ofProp (R x w)`, written out below as
`ofProp (R x w) ⊓ P x w`. In the derivation of (26) *take out* is a function into a partial truth
value, a gap being an effect that the other words are applied through, and Free Enrichment is a
map on the lexicon, `if R d w then P w d else false`, which agrees with the Strong Kleene
conjunction because `R` is two-valued (`enrichment_eq_meetMiddle`); the composition rules (63)
are then functional application and abstraction. With partial truth values a type of their own,
`A` is a possible word meaning, a function from them to truth values: the case against it is the
parallelism of ellipsis, not its meaning.

The paper's truth values are three, 1, 0 and #. In the derivation a partial truth value stands
for them, undefined for #, and `Trivalent.ofPart` reads it back.

## TODO

* Intermediate accommodation (55), Homer's diagnostic (§4.2.1), and the constraint on Free
  Enrichment that (77) calls for (§5.2.2).

## References

* [chatain-schlenker-2026]
* [beaver-krahmer-2001]
* [bochvar-1938]
* [romoli-2011]
-/

@[expose] public section

namespace ChatainSchlenker2026

open Bilattice Trivalent

universe u

section StrongKleene

variable {E W : Type*}

/-! ### Operators and parallelism -/

/-- An operator applied pointwise that keeps defined values defined, such as `A`, negation or
their composite, either keeps the gap of every argument or fills the gap of every argument, so an
elided clause accommodates exactly when its antecedent does (Table 1). -/
theorem pointwise_projects_or_accommodates (f : Trivalent → Trivalent)
    (hf : ∀ a, a ≠ .undefined → f a ≠ .undefined) (P : E → W → Trivalent) :
    (∀ x, gapExt (f ∘ P x) = gapExt (P x)) ∨ ∀ x, gapExt (f ∘ P x) = ∅ := by
  rcases eq_or_ne (f .undefined) .undefined with h | h
  · exact .inl fun x ↦ gapExt_comp (fun a ↦ ⟨fun hfa ↦ by_contra fun ha ↦ hf a ha hfa,
      fun ha ↦ ha ▸ h⟩) (P x)
  · refine .inr fun x ↦ (isBivalent_iff_gapExt_eq_empty _).1 (isBivalent_comp (fun a ↦ ?_) (P x))
    rcases eq_or_ne a .undefined with rfl | ha
    · exact h
    · exact hf a ha

/-- Bochvar's `A` keeps defined values defined, so Table 1 applies to it: inserted in an elided
clause, it would have to be in the antecedent too ([beaver-krahmer-2001]'s floating `A`). -/
example (P : E → W → Trivalent) :
    (∀ x, gapExt ((fun a ↦ ofProp (a = .true)) ∘ P x) = gapExt (P x)) ∨
      ∀ x, gapExt ((fun a ↦ ofProp (a = .true)) ∘ P x) = ∅ :=
  pointwise_projects_or_accommodates _ (fun _ _ ↦ ofProp_ne_undefined) P

/-! ### Free Enrichment -/

/-- Free Enrichment (62) is intersective modification by the restriction. -/
example (R : E → W → Prop) [∀ x, DecidablePred (R x)] (P : E → W → Trivalent) :
    Modifier.intersective (fun x w ↦ ofProp (R x w)) P = fun x w ↦ ofProp (R x w) ⊓ P x w :=
  rfl

/-- An enrichment trivial at `Y` and entailing the presupposition at `X` lets the presupposition
project at `Y` and accommodates it at `X`, so the antecedent and the elided clause of (26) can
share one λ-abstract and differ ((66)–(70)) ((71)). -/
theorem enrichment_projects_and_accommodates (P : E → W → Trivalent) (R : E → W → Prop)
    [∀ x, DecidablePred (R x)] {X Y : E} (hY : ∀ w, R Y w) (hX : ∀ w, R X w → P X w ≠ .undefined) :
    gapExt (fun w ↦ ofProp (R Y w) ⊓ P Y w) = gapExt (P Y) ∧
      gapExt (fun w ↦ ofProp (R X w) ⊓ P X w) = ∅ := by
  simp only [gapExt_ofProp_inf]
  exact ⟨Set.inter_eq_right.2 fun w _ ↦ hY w,
    Set.eq_empty_of_forall_notMem fun w h ↦ hX w h.1 h.2⟩

/-- The antecedent is the shared λ-abstract at an alternative to the elided clause's focused
argument, so it lies in that clause's focus value and semantic parallelism holds ((71)). The
focus monad puts the arguments and the clause meanings in one universe. -/
example {E W : Type u} (P : E → W → Trivalent) (R : E → W → Prop)
    [∀ x, DecidablePred (R x)] (X Y : E) :
    (fun w ↦ (ofProp (R Y w) ⊓ P Y w)ᶜ) ∈
      ((fun x w ↦ (ofProp (R x w) ⊓ P x w)ᶜ) <$> WithAlternatives.focused X).alternatives := by
  rw [WithAlternatives.alternatives_map_focused]; exact ⟨Y, rfl⟩

/-- Enrichment by definedness is local accommodation by `A` (§5.2). -/
theorem enrichment_by_definedness (P : E → W → Trivalent) :
    (fun x w ↦ ofProp (P x w ≠ .undefined) ⊓ P x w) = fun x w ↦ ofProp (P x w = .true) :=
  funext fun _ ↦ funext fun _ ↦ ofProp_ne_undefined_inf_self _

-- (75)
theorem enrichment_eq_meetMiddle (R : Prop) [Decidable R] (a : Trivalent) :
    ofProp R ⊓ a = meetMiddle (ofProp R) a :=
  (meetMiddle_eq_inf_of_left_ne_undefined _ _ ofProp_ne_undefined).symm

/-! ### Partial accommodation -/

/-- Enriching a trigger that presupposes `S ∩ T` by `S` accommodates `S` and leaves the
conditional presupposition that `S` implies `T` (§5.2.1), while `A` above the trigger leaves no
presupposition at all ((35), `Trivalent.gapExt_ofProp`), as does the substrate's
accommodation of every trigger at once
(`Presupposition.Formula.isBivalent_middleKleene_accommodate`). -/
theorem partial_accommodation (S T : Set W) [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
    {f : W → Trivalent} (hf : IsBivalent f) :
    gapExt (fun w ↦ ofProp (w ∈ S) ⊓ Trivalent.restrict (· ∈ S ∩ T) f w) = S \ T := by
  ext w; by_cases hS : w ∈ S <;> by_cases hT : w ∈ T <;> simp [hS, hT, hf.ne_undefined]

/-- One of the two presuppositions of a double trigger, *notice* (36) or *return the book to the
library* (38). -/
inductive Slot where
  | first
  | second
  deriving DecidableEq, Fintype

/-- The other presupposition of the pair. -/
def Slot.other : Slot → Slot
  | .first => .second
  | .second => .first

/-- The presupposition a slot picks out of a pair. -/
def Slot.set (S T : Set W) : Slot → Set W
  | .first => S
  | .second => T

instance {S T : Set W} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] :
    (q : Slot) → DecidablePred (· ∈ Slot.set S T q)
  | .first => inferInstanceAs (DecidablePred (· ∈ S))
  | .second => inferInstanceAs (DecidablePred (· ∈ T))

/-- The restriction that accommodates the presuppositions in `A` and lets the others project:
where the presuppositions outside `A` hold, those in `A` hold too. It is trivial when `A` is
empty, and when `A` has both it is the trigger's whole presupposition, the enrichment that is
Bochvar's `A` (`enrichment_by_definedness`). -/
def restriction (S T : Set W) (A : Finset Slot) : Set W :=
  {w | (∀ q ∉ A, w ∈ q.set S T) → ∀ q ∈ A, w ∈ q.set S T}

instance {S T : Set W} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (A : Finset Slot) :
    DecidablePred (· ∈ restriction S T A) := fun w ↦
  inferInstanceAs (Decidable ((∀ q ∉ A, w ∈ q.set S T) → ∀ q ∈ A, w ∈ q.set S T))

/-- The presupposition at `q` projects from a sentence with gap `G` when the sentence is undefined
wherever that presupposition fails. -/
def Projects (S T G : Set W) (q : Slot) : Prop := (q.set S T)ᶜ ⊆ G

/-- The gap that projects the presuppositions outside `A`: the worlds where one of them fails. -/
def projectedGap (S T : Set W) (A : Finset Slot) : Set W := {w | ∃ q ∉ A, w ∉ q.set S T}

section Projects

variable {S T : Set W}

theorem forall_slot {p : Slot → Prop} : (∀ q, p q) ↔ p .first ∧ p .second :=
  ⟨fun h ↦ ⟨h _, h _⟩, fun h q ↦ by cases q; exacts [h.1, h.2]⟩

theorem inter_eq_setOf_forall : S ∩ T = {w | ∀ q : Slot, w ∈ q.set S T} := by
  ext w; exact (forall_slot (p := fun q ↦ w ∈ q.set S T)).symm

@[simp] theorem restriction_empty : restriction S T ∅ = Set.univ := by
  ext w; simp [restriction]

/-- Accommodating both presuppositions is enriching by the trigger's presupposition. -/
@[simp] theorem restriction_univ : restriction S T Finset.univ = S ∩ T := by
  ext w
  simp only [restriction, Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true,
    forall_const]
  exact forall_slot (p := fun q ↦ w ∈ q.set S T)

/-- The restriction for `A` cuts the trigger's gap down to the gap that projects the rest. -/
theorem restriction_inter_compl (A : Finset Slot) :
    restriction S T A ∩ (S ∩ T)ᶜ = projectedGap S T A := by
  ext w
  constructor
  · rintro ⟨hR, hn⟩
    by_contra h
    have hp : ∀ q ∉ A, w ∈ q.set S T := fun q hq ↦ by_contra fun hw ↦ h ⟨q, hq, hw⟩
    have hall : ∀ q : Slot, w ∈ q.set S T := fun q ↦ by
      by_cases hq : q ∈ A
      · exact hR hp q hq
      · exact hp q hq
    exact hn ⟨hall .first, hall .second⟩
  · rintro ⟨q, hq, hw⟩
    refine ⟨fun h ↦ absurd (h q hq) hw, fun h ↦ hw ?_⟩
    cases q
    · exact h.1
    · exact h.2

theorem nonempty_other_diff (hST : (S \ T).Nonempty) (hTS : (T \ S).Nonempty) (q : Slot) :
    (q.other.set S T \ q.set S T).Nonempty := by
  cases q
  · exact hTS
  · exact hST

/-- The unenriched trigger presupposes both of its presuppositions. -/
theorem projects_compl_inter (q : Slot) : Projects S T (S ∩ T)ᶜ q := by
  cases q
  · exact fun w hw h ↦ hw h.1
  · exact fun w hw h ↦ hw h.2

/-- A sentence with no gap presupposes neither, when neither presupposition entails the other. -/
theorem not_projects_empty (hST : (S \ T).Nonempty) (hTS : (T \ S).Nonempty) (q : Slot) :
    ¬ Projects S T ∅ q := fun h ↦
  let ⟨_, hw⟩ := nonempty_other_diff hST hTS q
  h hw.2

/-- The gap that projects the presuppositions outside `A` presupposes exactly those, when
neither presupposition entails the other. -/
theorem projects_projectedGap_iff (hST : (S \ T).Nonempty) (hTS : (T \ S).Nonempty)
    {A : Finset Slot} {r : Slot} : Projects S T (projectedGap S T A) r ↔ r ∉ A := by
  refine ⟨fun h hr ↦ ?_, fun hr w hw ↦ ⟨r, hr, hw⟩⟩
  obtain ⟨w, hw⟩ := nonempty_other_diff hST hTS r
  obtain ⟨q, hq, hwq⟩ := h hw.2
  obtain rfl : q = r.other := by
    cases q <;> cases r <;> first | rfl | exact absurd hr hq
  exact hwq hw.1

/-- The patterns of accommodation are told apart by their gaps: two sets of accommodated
presuppositions with one gap are the same set. -/
theorem projectedGap_injective (hST : (S \ T).Nonempty) (hTS : (T \ S).Nonempty) :
    Function.Injective (projectedGap S T) := fun A B h ↦ by
  ext r
  rw [← not_iff_not, ← projects_projectedGap_iff hST hTS, h,
    projects_projectedGap_iff hST hTS]

/-- Enriching by the accommodated presupposition itself, as in `partial_accommodation`, leaves
only the conditional presupposition: where neither presupposition holds the sentence is defined,
so the other one is not presupposed. That is the scenario of (34a), whose public figures are
dead. -/
theorem not_projects_diff (h : (S ∪ T)ᶜ.Nonempty) : ¬ Projects S T (S \ T) .second :=
  fun hp ↦
    let ⟨_, hw⟩ := h
    hw (.inl (hp fun hT ↦ hw (.inr hT)).1)

variable [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] {f : W → Trivalent}

theorem gapExt_trigger (hf : IsBivalent f) :
    gapExt (Trivalent.restrict (· ∈ S ∩ T) f) = (S ∩ T)ᶜ := by
  rw [gapExt_restrict, (isBivalent_iff_gapExt_eq_empty f).1 hf, Set.union_empty]; rfl

/-- Enriching a trigger that presupposes `S ∩ T` by the restriction for `A` leaves the gap that
projects the presuppositions outside `A`, with no condition on those in `A`. -/
theorem gapExt_enriched (hf : IsBivalent f) (A : Finset Slot) :
    gapExt (fun w ↦ ofProp (w ∈ restriction S T A) ⊓
      Trivalent.restrict (· ∈ S ∩ T) f w) = projectedGap S T A := by
  rw [gapExt_ofProp_inf (fun w ↦ w ∈ restriction S T A), gapExt_trigger hf]
  exact restriction_inter_compl A

/-- An operator applied pointwise that keeps defined values defined leaves the trigger
presupposing both of its presuppositions or neither: it cannot accommodate one and project the
other. -/
theorem pointwise_projects_all_or_none (hST : (S \ T).Nonempty) (hTS : (T \ S).Nonempty)
    (hf : IsBivalent f) (g : Trivalent → Trivalent) (hg : ∀ a, a ≠ .undefined → g a ≠ .undefined) :
    (∀ q, Projects S T (gapExt (g ∘ Trivalent.restrict (· ∈ S ∩ T) f)) q) ∨
      ∀ q, ¬ Projects S T
        (gapExt (g ∘ Trivalent.restrict (· ∈ S ∩ T) f)) q := by
  rcases pointwise_projects_or_accommodates g hg
    (fun _ : Unit ↦ Trivalent.restrict (· ∈ S ∩ T) f) with h | h
  · exact .inl fun q ↦ by rw [h (), gapExt_trigger hf]; exact projects_compl_inter q
  · exact .inr fun q ↦ by rw [h ()]; exact not_projects_empty hST hTS q

end Projects

/-! ### The range of each account -/

open Classical in
/-- The gaps Free Enrichment can leave on a predicate are the subsets of the predicate's gap:
enrichment removes any part of a presupposition and adds none. -/
theorem range_gapExt_enrichment (P : W → Trivalent) :
    Set.range (fun R : Set W ↦ gapExt fun w ↦ ofProp (w ∈ R) ⊓ P w) = 𝒫 (gapExt P) := by
  ext G
  simp only [Set.mem_range, Set.mem_powerset_iff, gapExt_ofProp_inf (fun w ↦ w ∈ _)]
  exact ⟨fun ⟨R, h⟩ ↦ h ▸ Set.inter_subset_right, fun h ↦ ⟨G, Set.inter_eq_left.2 h⟩⟩

/-- The gaps an operator applied pointwise can leave are the predicate's gap and the empty one,
so its range lies in that of Free Enrichment (Table 1). -/
theorem gapExt_pointwise (g : Trivalent → Trivalent) (hg : ∀ a, a ≠ .undefined → g a ≠ .undefined)
    (P : W → Trivalent) : gapExt (g ∘ P) = gapExt P ∨ gapExt (g ∘ P) = ∅ :=
  (pointwise_projects_or_accommodates g hg fun _ : Unit ↦ P).imp (· ()) (· ())

/-! ### The reported inferences

For each sentence of (34), (38) and (39) the source reports which presuppositions of the trigger
follow. The presuppositions a clause accommodates are read off those judgments. -/

section Inferences

open Examples (Inference)

/-- The clauses whose presuppositions the source reports on: the sentences of (34) and (38), and
in each discourse of (39) speaker A's sentence and speaker B's elided one. -/
inductive Clause where
  | ex34a | ex34b | ex38a | ex38b | ex38c | ex39aA | ex39aB | ex39bA | ex39bB
  deriving DecidableEq, Fintype

/-- The clause a reported inference is about. -/
def Clause.of : Inference → Clause
  | .inf34a_alive | .inf34a_unpopular => .ex34a
  | .inf34b_alive | .inf34b_unpopular => .ex34b
  | .inf38a_possession | .inf38a_ownership => .ex38a
  | .inf38b_possession | .inf38b_ownership => .ex38b
  | .inf38c_possession | .inf38c_ownership => .ex38c
  | .inf39a_A_alive | .inf39a_A_unpopular => .ex39aA
  | .inf39a_B_alive | .inf39a_B_unpopular => .ex39aB
  | .inf39b_A_alive | .inf39b_A_unpopular => .ex39bA
  | .inf39b_B_alive | .inf39b_B_unpopular => .ex39bB

/-- The presupposition a reported inference is about: of *notice*, that its subject is alive and
that its complement is true; of *return*, that the subject has the book and that it is the
library's. -/
def Slot.of : Inference → Slot
  | .inf34a_alive | .inf34b_alive | .inf39a_A_alive | .inf39a_B_alive | .inf39b_A_alive
  | .inf39b_B_alive | .inf38a_possession | .inf38b_possession | .inf38c_possession => .first
  | .inf34a_unpopular | .inf34b_unpopular | .inf39a_A_unpopular | .inf39a_B_unpopular
  | .inf39b_A_unpopular | .inf39b_B_unpopular | .inf38a_ownership | .inf38b_ownership
  | .inf38c_ownership => .second

/-- The presuppositions a clause accommodates, read off the judgments: those whose hypothesis
the source reports not to follow. -/
def accommodated (c : Clause) : Finset Slot :=
  (Finset.univ.filter fun i : Inference ↦ Clause.of i = c ∧ i.row.label = .nonEntailment).image Slot.of

/-- A reported inference follows exactly when its clause does not accommodate its
presupposition. -/
theorem label_eq_entailment_iff :
    ∀ i : Inference, i.row.label = .entailment ↔ Slot.of i ∉ accommodated (Clause.of i) := by
  decide

/-- The plain sentence (38a) and speaker A's sentences in (39) accommodate nothing, and each
other clause accommodates one presupposition and projects the other. -/
example : accommodated .ex38a = ∅ ∧ accommodated .ex39aA = ∅ ∧ accommodated .ex39bA = ∅ ∧
    accommodated .ex34a = {.first} ∧ accommodated .ex34b = {.second} ∧
    accommodated .ex38b = {.first} ∧ accommodated .ex38c = {.second} ∧
    accommodated .ex39aB = {.first} ∧ accommodated .ex39bB = {.second} := by
  decide

variable {S T : Set W} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] {f : W → Trivalent}

/-- Free Enrichment derives each reported inference: enriching the trigger by the restriction for
what its clause accommodates, the sentence presupposes a presupposition exactly when the source
reports that it follows ((34), (38), (39)). What a clause accommodates is read off the same
judgments, and some restriction exists for each of the four patterns, so the claim is that the
reported patterns lie in the range of Free Enrichment. -/
theorem enrichment_derives (hST : (S \ T).Nonempty) (hTS : (T \ S).Nonempty)
    (hf : IsBivalent f) (i : Inference) :
    i.row.label = .entailment ↔
      Projects S T (gapExt fun w ↦ ofProp (w ∈ restriction S T (accommodated (Clause.of i))) ⊓
        Trivalent.restrict (· ∈ S ∩ T) f w) (Slot.of i) := by
  rw [gapExt_enriched hf, projects_projectedGap_iff hST hTS, label_eq_entailment_iff]

/-- No operator applied pointwise derives the reported inferences: (34a) does not imply that the
public figures are alive and does imply that they are unpopular, and such an operator leaves both
presuppositions or neither. -/
theorem pointwise_not_derives (hST : (S \ T).Nonempty) (hTS : (T \ S).Nonempty)
    (hf : IsBivalent f) (g : Trivalent → Trivalent) (hg : ∀ a, a ≠ .undefined → g a ≠ .undefined) :
    ¬ ∀ i : Inference, i.row.label = .entailment ↔
      Projects S T (gapExt (g ∘ Trivalent.restrict (· ∈ S ∩ T) f))
        (Slot.of i) := by
  intro h
  rcases pointwise_projects_all_or_none hST hTS hf g hg with hall | hnone
  · exact absurd ((h .inf34a_alive).2 (hall _)) (by decide)
  · exact hnone _ ((h .inf34a_unpopular).1 (by decide))

end Inferences

/-! ### Projection and accommodation -/

/-- In a knowledge-monotone context `C`, the reading on which the presupposition projects entails
the reading on which it is accommodated locally (§4.1). -/
theorem projection_entails_accommodation {C : Trivalent → Trivalent}
    (hC : ∀ a b, a ≤ₖ b → C a ≤ₖ C b) {a : Trivalent}
    (h : C a = .true) : C (ofProp (a = .true)) = .true := by
  have := hC _ _ (kLE_ofProp_eq_true a)
  rw [h] at this
  rcases kLE_iff.1 this with h' | h'
  · exact absurd h' (by decide)
  · exact h'.symm

/-- Ann's sentence in (26) entails its locally accommodated reading. -/
example {a : Trivalent} (h : aᶜ = .true) : (ofProp (a = .true))ᶜ = .true :=
  projection_entails_accommodation (fun _ _ ↦ compl_kLE_compl) h

end StrongKleene

/-! ### Composition

The derivation of `Examples.ex_26`. -/

section Composition

open Interpreter PhraseStructure PhraseStructure.Tree

/-- The domains of the derivation: the days `D` as the entities. -/
abbrev domains (D : Type) : Domains := { entity := D }

/-- The words of (26): the days, negation, and *take the lab rat out of its cage*. -/
inductive Word (D : Type) where
  | day (d : D)
  | not
  | takeOut

/-- The words and traces of (26) by semantic type: a day, negation of a truth value, *take out*
a function from days to partial truth values, and a trace a day. -/
inductive Item (D : Type) : Ty Base → Type
  | day (d : D) : Item D (.e)
  | not : Item D (.t ⇒ .t)
  | takeOut : Item D (.e ⇒ .comp .M .t)
  | trace (n : ℕ) : Item D (.e)

/-- The item a leaf is. -/
def items {D : Type} : Word D ⊕ ℕ → List (Σ a, Item D a)
  | .inl (.day d) => [⟨_, .day d⟩]
  | .inl .not => [⟨_, .not⟩]
  | .inl .takeOut => [⟨_, .takeOut⟩]
  | .inr n => [⟨_, .trace n⟩]

variable {D W : Type}

/-- The λ-abstract `[λ₁ [not [t₁ take-out]]]` that the antecedent and the elided clause share. -/
def vp : Tree Unit (Word D) := .binder 1 (.bin (.leaf .not) (.bin (.tr 1) (.leaf .takeOut)))

/-- The clause `[d vp]`, the antecedent of (26) at Monday and its elided clause at Wednesday. -/
def clause (d : D) : Tree Unit (Word D) := .bin (.leaf (.day d)) vp

variable (P : W → D →. Prop) (R : D → W → Prop) (w : W) (g : ℕ → D) (d : D)

open Classical in
/-- The lexicon of (26) at a world `w`, where *take out* is the partial predicate `P w` enriched
by `R` (62). -/
noncomputable def Item.val : {a : Ty Base} → Item D a → (ℕ → D) → a.Dom (domains D).Dom
  | _, .day d => fun _ ↦ d
  | _, .not => fun _ p ↦ ¬ p
  | _, .takeOut => fun _ d ↦ if R d w then P w d else Part.some False
  | _, .trace n => fun i ↦ i n

/-- The meanings of a tree at a world, relative to an assignment of days to indices: by
functional application through effects, and abstraction over an index. -/
noncomputable def meanings (t : Tree Unit (Word D)) :
    List (Σ a : Ty Base, (ℕ → D) → a.Dom (domains D).Dom) :=
  t.values ((effectDriven application).withAbstraction fun _ ↦ .e)
    (ManySorted.Language.withAbstraction.structure (Assignments.total (domains D).Dom fun _ ↦ .e))
    (Item.val P R w) items

open Classical in
-- (67): the clause has one meaning, a partial truth value at each assignment.
theorem meanings_clause : meanings P R w (clause d) =
    [⟨.comp .M .t, fun _ ↦ (if R d w then P w d else Part.some False).map Not⟩] :=
  rfl

open Classical in
/-- The three-valued readout of the clause's meaning is the Strong Kleene negation of the
enriched predicate, so the derivation and `enrichment_projects_and_accommodates` describe one
object ((67)). -/
theorem ofPart_clause :
    ofPart ((if R d w then P w d else Part.some False).map Not) =
      (ofProp (R d w) ⊓ ofPart (P w d))ᶜ := by
  rw [ofPart_map_not, ofPart_ite_some_false]

/-- A clause fails of its presupposition at an assignment when it has a meaning undefined
there. -/
def PresupFailure : Prop :=
  ∃ v, (⟨.comp .M .t, v⟩ : Σ a : Ty Base, (ℕ → D) → a.Dom (domains D).Dom) ∈
    meanings P R w (clause d) ∧ ¬ (v g).Dom

/-- The clause fails exactly where the enrichment holds and the predicate is undefined ((68),
(70)). -/
theorem presupFailure_clause : PresupFailure P R w g d ↔ R d w ∧ ¬ (P w d).Dom := by
  classical
  simp only [PresupFailure, meanings_clause, List.mem_singleton, Sigma.mk.injEq, heq_eq_eq,
    true_and, exists_eq_left]
  by_cases h : R d w <;> simp [h]

/-- With an enrichment trivial at `Y` and entailing the presupposition at `X`, the clause shared
by the antecedent and the elided clause fails at `Y` exactly where the presupposition does and
never fails at `X` ((66)–(70)). -/
theorem clause_projects_and_accommodates {X Y : D} (hY : ∀ w, R Y w)
    (hX : ∀ w, R X w → (P w X).Dom) :
    (PresupFailure P R w g Y ↔ ¬ (P w Y).Dom) ∧ ¬ PresupFailure P R w g X := by
  simp only [presupFailure_clause]
  exact ⟨and_iff_right (hY w), fun h ↦ h.2 (hX w h.1)⟩

theorem presupFailure_clause_iff_mem_gapExt [DecidablePred (R d)] :
    PresupFailure P R w g d ↔ w ∈ gapExt fun w ↦ ofProp (R d w) ⊓ ofPart (P w d) := by
  rw [presupFailure_clause, gapExt_ofProp_inf, Set.mem_inter_iff, mem_gapExt,
    ofPart_eq_undefined_iff, Set.mem_ofPred_eq]

/-- `A` (7) maps the value 1 to 1 and the other two values to 0, so it is a function from partial
truth values to truth values, and a word of that type takes a partial truth value by functional
application: `A` is a possible word meaning, as the paper has it. -/
example : (typeDriven (application (B := Base))).binary () (.comp .M .t ⇒ .t) (.comp .M .t) =
    [⟨.t, .fa⟩] :=
  rfl

end Composition

end ChatainSchlenker2026
