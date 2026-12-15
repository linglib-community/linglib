/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Feature.Person.Decomposition
public import Linglib.Syntax.Feature.Person.Deixis
public import Linglib.Morphology.Exponence.SubsetRule
public import Linglib.Languages.English.Auxiliaries
public import Linglib.Languages.English.Verbs.Basic

/-!
# Nevins 2007: the representation of third person

Nevins argues that the third person has person features of its own: every person value is fully
specified for two binary features, [±participant] and [±author], with [+F] holding of a referent
whose participant set bears $F$ and [−F] of one whose set does not. The first person is
[+author, +participant], the second [−author, +participant] and the third [−author,
−participant], and no person is [+author, −participant]. These bundles follow from the
participant sets each person covers.

Morphology refers to the third person. Under the Subset Principle a rule applies in the contexts
extending its bundle, so with privative features, where the third person has none, a rule
applying to the third person singular applies to the first person singular as well. The English
present, with *-s* in the third person singular alone, is then an ABA pattern across the third
person plural, the third person singular and the first person singular, which no rule set
without two rules of one exponent realizes, whatever the score. With binary features a rule for
[−participant, +singular] beside an elsewhere rule realizes it.

A feature is *contrastive* for a person when both of its values occur with the person's values
of the other features, and plus is the *marked* value of each. A probe Agrees with several goals
at once, relativizing its search for each feature to its contrastive or its marked values, or
to none of them. Two conditions hold for each relativization: *Contiguous Agree*, that no goal
outside the domain of the relativization dominates one inside, and *Matched Values*, that the
goals inside share a value of the feature. With a dative dominating an accusative, the nine
choices of relativization for the two features yield the weak, the strong, the Me-First and the
ultrastrong Person Case Constraint, no constraint, a Me-Last constraint, and no convergent
derivation at all. No choice yields a You-First constraint, a constraint against a first person
dative alone, or one against combining the first with the third person.

## Implementation notes

A search relativized to all values of a feature is one that the probe does not relativize for
it, and it imposes neither condition, as the cells of the typology for all values require. The
features of a person are those that every referent it covers has, so the first person, covering
the speaker with and without the addressee, has the values of [±participant] and [±author] and
no value of [±addressee]. The number of an agreement context is the set of its number values, so
that a rule for the singular applies to singular subjects alone.

## TODO

The Spanish, Catalan, Greek, Romanian and Classical Arabic clitic combinations are not entered
as data. Spurious *se*, the Basque constraint on *g-* and *z-*, the Menominee suffix *-w*, which
needs a context with several arguments, and the argument against [±hearer] are not modelled.

## References

* [nevins-2007]
* [harley-ritter-2002]
* [halle-1997]
* [bonet-1991]
-/

@[expose] public section

namespace Nevins2007

open Person SpeechAct Morphology English

/-! ### Person features -/

/-- (43): a person value has a feature value when every referent it covers has it. -/
def Has (p : Person) (v : ValuedFeature) : Prop := ∀ s ∈ p.participantSets, v.Holds s

instance : DecidableRel Has := fun p v ↦
  inferInstanceAs (Decidable (∀ s ∈ p.participantSets, v.Holds s))

/-- The two features, [±participant] and [±author]. -/
def features : Finset Feature := {.participant, .speaker}

/-- (44): the binary bundle of a person, its values of the two features. -/
def bundle (p : Person) : Finset ValuedFeature :=
  Finset.univ.filter fun v ↦ v.feature ∈ features ∧ Has p v

/-- The first person is [+author, +participant], the second [−author, +participant] and the
third [−author, −participant]. -/
theorem bundle_first_second_third :
    bundle .first = {⟨.participant, .plus⟩, ⟨.speaker, .plus⟩} ∧
      bundle .second = {⟨.participant, .plus⟩, ⟨.speaker, .minus⟩} ∧
      bundle .third = {⟨.participant, .minus⟩, ⟨.speaker, .minus⟩} := by
  decide

-- (44d)
theorem not_has_speaker_plus_and_participant_minus (p : Person) :
    ¬ (Has p ⟨.speaker, .plus⟩ ∧ Has p ⟨.participant, .minus⟩) := by
  cases p <;> decide

/-! ### Third person in exponence -/

section Exponence

variable {B : Type*}

/-- The context of a present-tense verb whose subject has person `p` and number `n`, under a
decomposition `b` of the persons into bundles. -/
def context (b : Person → B) (p : Person) (n : Nouns.numberSystem) : B × Finset Number :=
  (b p, {(n : Number)})

/-- Where the third person's bundle lies below the first person's, as with privative features,
no rule set without two rules of one exponent realizes the English present, under any score. -/
theorem not_realize_presentForm [SemilatticeInf B] [DecidableLE B] {b : Person → B}
    (hb : b .third ≤ b .first) {v : RuleSet (SubsetRule (B × Finset Number) Verbs.Verb.Cell)}
    (hv : v.Antihomophonous) {α : Type*} [LinearOrder α] (f : SubsetRule _ _ → α) :
    ¬ ∀ p n, v.realize f (context b p n) =
      some (Auxiliaries.presentForm .thirdSg .plainPresent p n) := fun h ↦ by
  have := SubsetRule.realize_eq_of_inf_le_of_le hv
    (x := context b .third ⟨.plural, by decide⟩) (y := context b .third ⟨.singular, by decide⟩)
    (z := context b .first ⟨.singular, by decide⟩) ⟨inf_le_left, inf_le_right⟩ ⟨hb, le_rfl⟩
    (by rw [h, h]; rfl)
  rw [h, h] at this
  exact absurd this (by decide)

theorem toFeatures_third_le_first : toFeatures features .third ≤ toFeatures features .first := by
  decide

private theorem strictMono_card {β γ : Type*} :
    StrictMono fun c : Finset β × Finset γ ↦ c.1.card + c.2.card := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  show a.card + b.card < c.card + d.card
  rcases Prod.mk_lt_mk.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have := Finset.card_lt_card h₁; have := Finset.card_le_card h₂; omega
  · have := Finset.card_le_card h₁; have := Finset.card_lt_card h₂; omega

/-- (35): *-s* for [−participant, +singular], and the zero suffix elsewhere. -/
def vocabulary : RuleSet (SubsetRule (Finset ValuedFeature × Finset Number) Verbs.Verb.Cell) :=
  [⟨({⟨.participant, .minus⟩}, {.singular}), .thirdSg⟩, ⟨⊥, .plainPresent⟩]

/-- With binary features, the vocabulary of *-s* and an elsewhere zero realizes the English
present, the rule realizing more features winning. -/
theorem realize_vocabulary (p : Person) (n : Nouns.numberSystem) :
    vocabulary.realize ((fun c ↦ c.1.card + c.2.card) ∘ SubsetRule.features)
        (context bundle p n) = some (Auxiliaries.presentForm .thirdSg .plainPresent p n) := by
  refine (SubsetRule.realize_pair_bot strictMono_card (bot_lt_iff_ne_bot.2 fun h ↦
    Finset.singleton_ne_empty Number.singular (congrArg Prod.snd h)) _ _ _).trans ?_
  revert p n
  decide

theorem antihomophonous_vocabulary : vocabulary.Antihomophonous := by
  simp [vocabulary, RuleSet.Antihomophonous, Set.InjOn]

end Exponence

/-! ### Contrastiveness and markedness -/

/-- (46): a feature is contrastive for a person when both of its values occur with the
person's values of the other features. -/
def Contrastive (f : Feature) (p : Person) : Prop :=
  ∀ α, ∃ q : Person, (∀ v ∈ bundle p, v.feature ≠ f → v ∈ bundle q) ∧ ⟨f, α⟩ ∈ bundle q

instance (f : Feature) : DecidablePred (Contrastive f) := fun _ ↦ by
  unfold Contrastive; infer_instance

theorem contrastive_speaker_iff {p : Person} : Contrastive .speaker p ↔ p ≠ .third := by
  cases p <;> decide

theorem contrastive_participant_iff {p : Person} : Contrastive .participant p ↔ p ≠ .first := by
  cases p <;> decide

/-! ### Relativized Multiple Agree -/

/-- (48): the values of a feature to which a probe may relativize its search. -/
inductive Relativization where
  /-- The contrastive values. -/
  | contrastive
  /-- The marked values, plus for each feature (47). -/
  | marked
  deriving DecidableEq, Repr, Fintype

/-- The domain of a relativization of `f`: the persons for which `f` is contrastive, or those
with its marked value. -/
def Relativization.Domain : Relativization → Feature → Person → Prop
  | .contrastive, f, p => Contrastive f p
  | .marked, f, p => Has p ⟨f, .plus⟩

instance : (R : Relativization) → (f : Feature) → DecidablePred (R.Domain f)
  | .contrastive, f => inferInstanceAs (DecidablePred (Contrastive f))
  | .marked, f => fun p ↦ inferInstanceAs (Decidable (Has p ⟨f, .plus⟩))

/-- (62): Contiguous Agree, that no goal outside a domain dominates a goal inside it, the goals
listed from the highest. -/
def ContiguousAgree (D : Person → Prop) (goals : List Person) : Prop :=
  goals.Pairwise fun y x ↦ D x → D y

/-- (63): Matched Values, that the goals inside a domain share a value of `f`. -/
def MatchedValues (D : Person → Prop) (f : Feature) (goals : List Person) : Prop :=
  ∃ α, ∀ x ∈ goals, D x → Has x ⟨f, α⟩

/-- A relativization of `f` is satisfied when both conditions hold of its domain. -/
def Relativization.Satisfies (R : Relativization) (f : Feature) (goals : List Person) : Prop :=
  ContiguousAgree (R.Domain f) goals ∧ MatchedValues (R.Domain f) f goals

instance (R : Relativization) (f : Feature) (goals : List Person) :
    Decidable (R.Satisfies f goals) := by
  unfold Relativization.Satisfies ContiguousAgree MatchedValues; infer_instance

/-- A probe's relativizations of [±participant] and [±author], `none` where it sees every
value. -/
structure Probe where
  /-- The relativization of [±participant]. -/
  participant : Option Relativization
  /-- The relativization of [±author]. -/
  author : Option Relativization
  deriving DecidableEq, Repr, Fintype

/-- A derivation converges when the goals satisfy each relativization of the probe. -/
def Probe.Converges (P : Probe) (goals : List Person) : Prop :=
  (∀ R ∈ P.participant, R.Satisfies .participant goals) ∧
    ∀ R ∈ P.author, R.Satisfies .speaker goals

instance (P : Probe) (goals : List Person) : Decidable (P.Converges goals) := by
  unfold Probe.Converges; infer_instance

/-! ### The Person Case Constraint -/

/-- The patterns of person combinations a dative and an accusative clitic form. -/
inductive Pattern where
  | noPCC
  | weak
  | strong
  | meFirst
  | ultrastrong
  | meLast
  | impossible
  | youFirst
  | meAndNobody
  | noMeAndHim
  deriving DecidableEq, Repr, Fintype

/-- The combinations of a dative of person `d` dominating an accusative of person `a` that a
pattern admits. -/
def Pattern.Licit : Pattern → Person → Person → Prop
  | .noPCC, _, _ => True
  | .weak, d, a => a ≠ .third → d ≠ .third
  | .strong, _, a => a = .third
  | .meFirst, d, a => d ≠ .first → a ≠ .first
  | .ultrastrong, d, a => (d ≠ .first → a ≠ .first) ∧ (a ≠ .third → d ≠ .third)
  | .meLast, d, a => a = .first ∧ d ≠ .first
  | .impossible, _, _ => False
  | .youFirst, d, a => a = .second → d = .second
  | .meAndNobody, d, a => d = .first → a = .first
  | .noMeAndHim, d, a => ¬ (d = .first ∧ a = .third) ∧ ¬ (d = .third ∧ a = .first)

instance : (P : Pattern) → (d a : Person) → Decidable (P.Licit d a) := by
  intro P d a; cases P <;> unfold Pattern.Licit <;> infer_instance

/-- (78): the pattern of each choice of relativizations. -/
def typology : Probe → Pattern
  | ⟨none, none⟩ => .noPCC
  | ⟨none, some .contrastive⟩ => .strong
  | ⟨none, some .marked⟩ => .meFirst
  | ⟨some .contrastive, none⟩ => .meLast
  | ⟨some .contrastive, some _⟩ => .impossible
  | ⟨some .marked, none⟩ => .weak
  | ⟨some .marked, some .contrastive⟩ => .strong
  | ⟨some .marked, some .marked⟩ => .ultrastrong

/-- Each probe's derivations converge on exactly the combinations of distinct persons its
pattern in the typology admits. -/
theorem converges_iff_licit (P : Probe) {d a : Person} (h : d ≠ a) :
    P.Converges [d, a] ↔ (typology P).Licit d a := by
  revert P d a
  decide

/-- No probe yields the You-First pattern, the pattern against a first person dative alone, or
the pattern against combining the first and the third person. -/
theorem not_forall_converges_iff (P : Probe) :
    ∀ X ∈ ({.youFirst, .meAndNobody, .noMeAndHim} : Finset Pattern),
      ¬ ∀ d a : Person, d ≠ a → (P.Converges [d, a] ↔ X.Licit d a) := by
  revert P
  decide

end Nevins2007
