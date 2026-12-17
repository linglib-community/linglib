module

public import Linglib.Data.Examples.DenicEtAl2021
public import Linglib.Data.Examples.Fragment
public import Linglib.Data.Examples.Readers
public import Linglib.Languages.English.Auxiliaries
public import Linglib.Languages.English.Determiners
public import Linglib.Languages.English.NumeralModifiers
public import Linglib.Languages.English.PolarityItems
public import Linglib.Languages.English.Verbs.Basic
public import Linglib.Semantics.Polarity.Context.Quantifier
public import Mathlib.Basic.Rel

/-!
# Denić, Homer, Rothschild and Chemla (2021): Polarity items and monotonicity inferences

A monotonicity inference replaces a noun by one with a larger or a smaller extension, as *The
purple alien saw doves* gives *The purple alien saw birds*. Participants judged such inferences
in ten environments, with and without a polarity item in the premise. This file predicts which of
the paper's inferences are valid from the sentences themselves. A small grammar of the stimuli
pairs each derivation with its words, spelled by the entries of the English language files, and
with its truth conditions in a model. The parses of a sentence are the derivations spelled like it,
the fibre of the grammar over its words, and an inference is predicted valid when every parse of
the premise entails every parse of the conclusion.

The environments sort by the monotonicity of their denotation. The inferences from subset to
superset are valid in an upward entailing environment, those from superset to subset in a
downward entailing one, and neither in the scope of *exactly 12*. A noun under two downward
entailing operators, as in *every alien who did not see any doves*, is in an upward entailing
environment, yet it allows a negative polarity item. Its relative clause is downward entailing, so
a condition on constituents is met where one on the sentence is not.

A sentence with *some* has two parses, since *some* can take scope over the sentence. It is then in
an upward entailing environment whatever the sentence is, so *Exactly 12 aliens saw some doves*
entails *Exactly 12 aliens saw some birds* on the wide parses of both and not on the narrow ones.

## Implementation notes

* *Some* and *any* with narrow scope denote what the bare noun does, existential quantification
  over its extension.
* *Every* and *no* have the readings of their entries, and *many* and *few*, whose entries leave
  the standard to context, are *at least* and *at most* the standard of the model.
* *Only 12* is the conjunction of *at least 12* and *at most 12*, with the lower bound entailed and
  not presupposed, since the paper classes it with *exactly 12*.
* *Purple*, *hairy*, *siamese*, *spent*, *only*, *without* and the relative and demonstrative
  pronouns of the sentence frames have no entries here and are spelled in the grammar.
* The environment and direction recorded with each inference are checked against the parses and
  feed no prediction.

## TODO

* The effect the paper measures, that a negative polarity item raises the ratings of downward
  inferences and lowers those of upward ones in the scope of *exactly 12* and *only 12*, is one on
  graded responses and is not formalized.

## References

* [denic-homer-rothschild-chemla-2021]
-/

@[expose] public section

namespace DenicEtAl2021

open English Examples PolarityItem.Context Quantifier Set
open scoped Denotes

/-! ### Environments -/

/-- Finitely many individuals, with what the sentence frames say of them. -/
structure Scene where
  /-- The individuals. -/
  ι : Type
  /-- There are finitely many individuals. -/
  [fin : Fintype ι]
  /-- The aliens. -/
  alien : Set ι
  /-- The referent of *the purple alien* or *this animal*. -/
  subject : ι
  /-- The individuals that are hairy, or that spent a year. -/
  main : Set ι
  /-- The standard of *many* and *few*. -/
  standard : ℕ

attribute [instance] Scene.fin

/-- An environment as a function of the extension of the verb phrase in it. -/
def Examples.Environment.denote (s : Scene) : Environment → Set s.ι → Prop
  | .positive => fun V ↦ s.subject ∈ V
  | .every => Det.every s.alien
  | .many => Det.atLeast s.standard s.alien
  | .negative => fun V ↦ s.subject ∈ Vᶜ
  | .no => Det.no s.alien
  | .few => Det.atMost s.standard s.alien
  | .exactly12 => Det.exactly 12 s.alien
  | .only12 => Det.atLeast 12 s.alien ⊓ Det.atMost 12 s.alien
  | .everyNot => universalRestrictor ⟨s.ι, s.main⟩ ∘ withoutClause ⟨s.ι, s.alien⟩
  | .noWithout => nobody ⟨s.ι, s.alien⟩ ∘ withoutClause ⟨s.ι, s.main⟩

/-- An environment is upward entailing. -/
def UE (e : Environment) : Prop := ∀ s, Monotone (e.denote s)

/-- An environment is downward entailing. -/
def DE (e : Environment) : Prop := ∀ s, Antitone (e.denote s)

-- *Every*, *no* and *exactly* denote in an environment what their entries do.
theorem every_mem_denote : (fun _ _ ↦ Det.every : Det.Family.{0}) ∈ ⟦Determiners.every⟧ :=
  QuantificationalDeterminer.mem_denote_iff.2 ⟨.every, by decide, rfl⟩

theorem no_mem_denote : (fun _ _ ↦ Det.no : Det.Family.{0}) ∈ ⟦Determiners.no⟧ :=
  QuantificationalDeterminer.mem_denote_iff.2 ⟨.no, by decide, rfl⟩

theorem exactly12_iff (s : Scene) (V : Set s.ι) : Environment.exactly12.denote s V ↔
    ∀ m ∈ NumeralModifiers.exactly.readings, (s.alien ∩ V).ncard ∈ m {12} := by
  simp [Environment.denote, NumeralModifiers.exactly, Det.exactly_apply, Comparison.interval]

/-- A scene with one individual, an alien of which the main predicate holds or not. -/
def single (main : Set Unit) (standard : ℕ) : Scene := ⟨Unit, univ, (), main, standard⟩

/-- A scene with thirteen aliens. -/
def thirteen : Scene := ⟨Fin 13, univ, 0, univ, 1⟩

theorem denote_only12 (s : Scene) :
    Environment.only12.denote s = Environment.exactly12.denote s := by
  simp [Environment.denote, Det.exactly_eq_atLeast_inf_atMost]

theorem ue_everyNot : UE .everyNot :=
  fun _ _ _ h hV ↦ Subset.trans (sdiff_subset_sdiff_right h) hV

theorem ue_noWithout : UE .noWithout :=
  fun s _ _ h ↦ Det.antitone_no s.alien (sdiff_subset_sdiff_right h)

theorem not_de {e : Environment} (s : Scene) (h : e.denote s univ) (h' : ¬ e.denote s ∅) :
    ¬ DE e :=
  fun hd ↦ h' (hd s (empty_subset _) h)

theorem not_ue {e : Environment} (s : Scene) (h : e.denote s ∅) (h' : ¬ e.denote s univ) :
    ¬ UE e :=
  fun hu ↦ h' (hu s (empty_subset _) h)

theorem not_ue_exactly12 : ¬ UE .exactly12 :=
  fun h ↦ Det.not_monotone_exactly (α := Fin 13) (by simp) (h thirteen)

theorem not_de_exactly12 : ¬ DE .exactly12 :=
  fun h ↦ Det.not_antitone_exactly (α := Fin 13) (by simp) (by simp) (h thirteen)

instance : DecidablePred UE
  | .positive => isTrue fun _ _ _ h hV ↦ h hV
  | .every => isTrue fun _ ↦ Det.monotone_every _
  | .many => isTrue fun _ ↦ Det.monotone_atLeast _ _
  | .everyNot => isTrue ue_everyNot
  | .noWithout => isTrue ue_noWithout
  | .negative => isFalse <| not_ue (single ∅ 0) (notMem_empty _) fun h ↦ h trivial
  | .no => isFalse <| not_ue (single ∅ 0) (fun _ _ ↦ id) fun h ↦ h (a := ()) trivial trivial
  | .few => isFalse <| not_ue (single ∅ 0)
    (by simp [Environment.denote, single, Det.atMost_apply])
    (by simp [Environment.denote, single, Det.atMost_apply])
  | .exactly12 => isFalse not_ue_exactly12
  | .only12 => isFalse fun h ↦ not_ue_exactly12 fun s ↦ denote_only12 s ▸ h s

instance : DecidablePred DE
  | .negative => isTrue fun _ _ _ h hV ↦ compl_subset_compl.2 h hV
  | .no => isTrue fun _ ↦ Det.antitone_no _
  | .few => isTrue fun _ ↦ Det.antitone_atMost _ _
  | .positive => isFalse <| not_de (single ∅ 0) (mem_univ _) (notMem_empty _)
  | .every => isFalse <| not_de (single ∅ 0) (subset_univ _) fun h ↦ h (mem_univ ())
  | .many => isFalse <| not_de (single ∅ 1)
    (by simp [Environment.denote, single, Det.atLeast_apply])
    (by simp [Environment.denote, single, Det.atLeast_apply])
  | .everyNot => isFalse <| not_de (single ∅ 0) (fun _ h ↦ h.2 trivial)
    fun h ↦ h (a := ()) ⟨trivial, id⟩
  | .noWithout => isFalse <| not_de (single univ 0) (fun _ _ h ↦ h.2 trivial)
    fun h ↦ h (a := ()) trivial ⟨trivial, id⟩
  | .exactly12 => isFalse not_de_exactly12
  | .only12 => isFalse fun h ↦ not_de_exactly12 fun s ↦ denote_only12 s ▸ h s

/-! ### A grammar of the stimuli -/

/-- The quantificational determiners of the subjects. -/
inductive Quant where
  | every | many | no | few
  deriving DecidableEq, Fintype

/-- The English entry of a determiner. -/
def Quant.entry : Quant → QuantificationalDeterminer
  | .every => Determiners.every
  | .many => Determiners.many
  | .no => Determiners.no
  | .few => Determiners.few

/-- The sentence frames with a verb phrase headed by *see*. -/
inductive Frame where
  /-- *The purple alien saw …* -/
  | positive
  /-- *The purple alien didn't see …* -/
  | negative
  /-- A determiner with *alien* in a number. -/
  | quant (q : Quant) (n : Nouns.numberSystem)
  /-- *Exactly 12 aliens saw …* -/
  | exactly12
  /-- *Only 12 aliens saw …* -/
  | only12
  /-- *Every alien who did not see … is hairy* -/
  | everyNot
  /-- *No alien spent a year without seeing …* -/
  | noWithout
  deriving DecidableEq, Fintype

/-- The environment of the object of *see* in a frame. -/
def Frame.environment : Frame → Environment
  | positive => .positive
  | negative => .negative
  | quant .every _ => .every
  | quant .many _ => .many
  | quant .no _ => .no
  | quant .few _ => .few
  | exactly12 => .exactly12
  | only12 => .only12
  | everyNot => .everyNot
  | noWithout => .noWithout

/-- The object of *see*, with the scope of *some*. -/
inductive Object where
  | bare | any | someNarrow | someWide
  deriving DecidableEq, Fintype

/-- The smaller and the larger noun of a pair, *dove* and *bird* or *siamese cat* and *cat*. -/
inductive Noun where
  | sub | sup
  deriving DecidableEq, Fintype

/-- The derivations of the stimuli. -/
inductive Derivation where
  /-- A frame with an object of *see*. -/
  | see (f : Frame) (o : Object) (n : Noun)
  /-- *This animal is a cat*, with or without negation and *at all*. -/
  | animal (negated atAll : Bool) (n : Noun)
  deriving DecidableEq, Fintype

namespace Derivation

/-- The determiner of the subject selects its number. -/
def Agrees : Derivation → Prop
  | see (.quant q n) _ _ => ∀ m ∈ q.entry.numberRestriction, m = n
  | _ => True

instance : DecidablePred Agrees
  | see (.quant q n) _ _ => inferInstanceAs (Decidable (∀ m ∈ q.entry.numberRestriction, m = n))
  | see .positive _ _ | see .negative _ _ | see .exactly12 _ _ | see .only12 _ _
  | see .everyNot _ _ | see .noWithout _ _ | animal .. => isTrue trivial

/-- The words of the object of *see*. -/
def objectWords (o : Object) (n : Noun) : List String :=
  (match o with
    | .bare => []
    | .any => [PolarityItems.any.form]
    | .someNarrow | .someWide => [Determiners.some_.form]) ++
  ((match n with | .sub => Nouns.dove | .sup => Nouns.bird).realize .plural).toList

/-- *Alien* in a number. -/
def aliens (n : Number) : List String := (Nouns.alien.realize n).toList

/-- The words of a derivation, spelled by the entries. -/
def words : Derivation → List String
  | see f o n =>
    let saw := Verbs.see.realize .past
    let obj := objectWords o n
    match f with
    | .positive => [Determiners.the.form, "purple"] ++ aliens .singular ++ [saw] ++ obj
    | .negative => [Determiners.the.form, "purple"] ++ aliens .singular ++
        [Auxiliaries.didnt.form, Verbs.see.realize .base] ++ obj
    | .quant q m => [q.entry.form] ++ aliens m ++ [saw] ++ obj
    | .exactly12 => [NumeralModifiers.exactly.form, "12"] ++ aliens .plural ++ [saw] ++ obj
    | .only12 => ["only", "12"] ++ aliens .plural ++ [saw] ++ obj
    | .everyNot => [Determiners.every.form] ++ aliens .singular ++
        ["who", Auxiliaries.did.form, "not", Verbs.see.realize .base] ++ obj ++ ["is", "hairy"]
    | .noWithout => [Determiners.no.form] ++ aliens .singular ++
        ["spent", "a", Nouns.year.form, "without", Verbs.see.realize .presentParticiple] ++ obj
  | animal neg atAll n => ["this", "animal", if neg then "isn't" else "is", "a"] ++
      (match n with | .sub => ["siamese"] | .sup => []) ++ [Nouns.cat.form] ++
      if atAll then [PolarityItems.atAll.form] else []

/-- The environment a derivation puts its noun in. -/
def environment : Derivation → Environment
  | see f _ _ => f.environment
  | animal neg _ _ => if neg then .negative else .positive

/-- The noun of a derivation. -/
def noun : Derivation → Noun
  | see _ _ n | animal _ _ n => n

/-- A derivation in which *some* takes scope over the sentence. -/
def IsWide (d : Derivation) : Prop := ∃ f n, d = see f .someWide n

instance : DecidablePred IsWide := fun d ↦ by unfold IsWide; infer_instance

/-- A derivation with a negative polarity item. -/
def HasNPI (d : Derivation) : Prop :=
  (∃ f n, d = see f .any n) ∨ ∃ b n, d = animal b true n

instance : DecidablePred HasNPI := fun d ↦ by unfold HasNPI; infer_instance

end Derivation

/-! ### Truth conditions -/

/-- A scene with the things seen, and an extension for each noun of a pair. -/
structure Model extends Scene where
  /-- The things seen. -/
  β : Type
  /-- Who saw what. -/
  saw : SetRel ι β
  /-- The doves and the birds. -/
  birds : Noun → Set β
  /-- The siamese cats and the cats. -/
  cats : Noun → Set ι
  /-- Doves are birds. -/
  birds_subset : birds .sub ⊆ birds .sup
  /-- Siamese cats are cats. -/
  cats_subset : cats .sub ⊆ cats .sup

namespace Derivation

variable {d e : Derivation} {M : Model}

/-- The truth conditions of a derivation in a model. -/
def Holds (M : Model) : Derivation → Prop
  | d@(see _ .someWide n) => ∃ y ∈ M.birds n, d.environment.denote M.toScene (M.saw.preimage {y})
  | d@(see _ _ n) => d.environment.denote M.toScene (M.saw.preimage (M.birds n))
  | d@(animal _ _ n) => d.environment.denote M.toScene (M.cats n)

end Derivation

/-- The fragment of English of the stimuli, with truth at a model. -/
def fragment : Fragment Derivation Model where
  derivations := Finset.univ.filter Derivation.Agrees
  words := Derivation.words
  interpret d := {M | d.Holds M}

-- *Some* gives a sentence two parses, and a determiner with a noun in the wrong number none.
theorem parses_ex25 : fragment.parses "Exactly 12 aliens saw some doves." =
    {.see .exactly12 .someNarrow .sub, .see .exactly12 .someWide .sub} := by
  decide +kernel

theorem parses_every_aliens : fragment.parses "Every aliens saw doves." = ∅ := by
  decide +kernel

namespace Derivation

variable {d e : Derivation} {M : Model}

/-- The noun of a derivation is the object of *see*. -/
def IsSee : Derivation → Prop
  | see .. => True
  | animal .. => False

instance : DecidablePred IsSee
  | see .. => isTrue trivial
  | animal .. => isFalse id

/-- The extension of the verb phrase with the extension of the noun. -/
def vp (M : Model) : Derivation → Set M.ι
  | see _ _ n => M.saw.preimage (M.birds n)
  | animal _ _ n => M.cats n

theorem mem_interpret_iff (hd : ¬ d.IsWide) :
    M ∈ fragment.interpret d ↔ d.environment.denote M.toScene (d.vp M) := by
  match d with
  | see _ .someWide _ => exact absurd ⟨_, _, rfl⟩ hd
  | see _ .bare _ | see _ .any _ | see _ .someNarrow _ | animal .. => rfl

theorem holds_of_isWide (hd : d.IsWide) (h : d.Holds M) :
    ∃ V ⊆ d.vp M, d.environment.denote M.toScene V := by
  obtain ⟨_, n, rfl⟩ := hd
  obtain ⟨y, hy, hs⟩ := h
  exact ⟨_, SetRel.preimage_mono (singleton_subset_iff.2 hy), hs⟩

theorem vp_subset (h : d.IsSee ↔ e.IsSee) (hd : d.noun = .sub) (he : e.noun = .sup) :
    d.vp M ⊆ e.vp M := by
  match d, e with
  | see .., see .. => cases hd; cases he; exact SetRel.preimage_mono M.birds_subset
  | animal .., animal .. => cases hd; cases he; exact M.cats_subset
  | see .., animal .. => exact (h.1 trivial).elim
  | animal .., see .. => exact (h.2 trivial).elim

-- In an upward entailing environment a sentence entails the one with the larger noun, on either
-- scope of *some* in the first.
theorem entails_of_ue (he : d.environment = e.environment) (hs : d.IsSee ↔ e.IsSee)
    (hu : UE d.environment) (hd : d.noun = .sub) (hn : e.noun = .sup) (hw : ¬ e.IsWide) :
    fragment.interpret d ⊆ fragment.interpret e := fun M h ↦ by
  rw [mem_interpret_iff hw, ← he]
  by_cases hd' : d.IsWide
  · obtain ⟨V, hV, h⟩ := holds_of_isWide hd' h
    exact hu _ (hV.trans (vp_subset hs hd hn)) h
  · exact hu _ (vp_subset hs hd hn) ((mem_interpret_iff hd').1 h)

-- In a downward entailing environment a sentence entails the one with the smaller noun.
theorem entails_of_de (he : d.environment = e.environment) (hs : d.IsSee ↔ e.IsSee)
    (hu : DE d.environment) (hd : d.noun = .sup) (hn : e.noun = .sub) (hd' : ¬ d.IsWide)
    (hw : ¬ e.IsWide) : fragment.interpret d ⊆ fragment.interpret e := fun M h ↦ by
  rw [mem_interpret_iff hw, ← he]
  exact hu _ (vp_subset hs.symm hn hd) ((mem_interpret_iff hd').1 h)

/-- The model in which the noun pairs have the extensions `V ⊆ W` and everyone saw themselves. -/
def reflexiveModel (s : Scene) {V W : Set s.ι} (h : V ⊆ W) : Model where
  toScene := s
  β := s.ι
  saw := SetRel.id
  birds n := match n with | .sub => V | .sup => W
  cats n := match n with | .sub => V | .sup => W
  birds_subset := h
  cats_subset := h

theorem vp_reflexiveModel {s : Scene} {V W : Set s.ι} (h : V ⊆ W) :
    d.vp (reflexiveModel s h) = match d.noun with | .sub => V | .sup => W := by
  match d with
  | see _ _ .sub | see _ _ .sup => simp [vp, reflexiveModel, noun]
  | animal _ _ .sub | animal _ _ .sup => rfl

theorem not_entails_of_not_ue (he : d.environment = e.environment) (hu : ¬ UE d.environment)
    (hd : d.noun = .sub) (hn : e.noun = .sup) (hd' : ¬ d.IsWide) (hw : ¬ e.IsWide) :
    ¬ fragment.interpret d ⊆ fragment.interpret e := fun h ↦ hu fun s V W hVW hV ↦ by
  have := @h (reflexiveModel s hVW)
  rw [mem_interpret_iff hd', mem_interpret_iff hw, vp_reflexiveModel, vp_reflexiveModel, hd, hn,
    ← he] at this
  exact this hV

theorem not_entails_of_not_de (he : d.environment = e.environment) (hu : ¬ DE d.environment)
    (hd : d.noun = .sup) (hn : e.noun = .sub) (hd' : ¬ d.IsWide) (hw : ¬ e.IsWide) :
    ¬ fragment.interpret d ⊆ fragment.interpret e := fun h ↦ hu fun s V W hVW hW ↦ by
  have := @h (reflexiveModel s hVW)
  rw [mem_interpret_iff hd', mem_interpret_iff hw, vp_reflexiveModel, vp_reflexiveModel, hd, hn,
    ← he] at this
  exact this hW

/-- With wide scope in both, a sentence with *some* entails the one with the larger noun in every
frame. -/
theorem entails_wide (f : Frame) : 
    fragment.interpret (see f .someWide .sub) ⊆ fragment.interpret (see f .someWide .sup) :=
  fun M ⟨y, hy, h⟩ ↦ ⟨y, M.birds_subset hy, h⟩

end Derivation

/-! ### The inferences -/

open Derivation

/-- The conditions under which `entails_of_ue` and `entails_of_de` apply. -/
def Supports (d e : Derivation) : Prop :=
  d.environment = e.environment ∧ (d.IsSee ↔ e.IsSee) ∧ ¬ e.IsWide ∧
    (UE d.environment ∧ d.noun = .sub ∧ e.noun = .sup ∨
      DE d.environment ∧ d.noun = .sup ∧ e.noun = .sub ∧ ¬ d.IsWide)

/-- The conditions under which `not_entails_of_not_ue` and `not_entails_of_not_de` apply. -/
def Refutes (d e : Derivation) : Prop :=
  d.environment = e.environment ∧ ¬ d.IsWide ∧ ¬ e.IsWide ∧
    (¬ UE d.environment ∧ d.noun = .sub ∧ e.noun = .sup ∨
      ¬ DE d.environment ∧ d.noun = .sup ∧ e.noun = .sub)

instance : DecidableRel Supports := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
instance : DecidableRel Refutes := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem Supports.entails {d e : Derivation} :
    Supports d e → fragment.interpret d ⊆ fragment.interpret e
  | ⟨he, hs, hw, .inl ⟨hu, hd, hn⟩⟩ => entails_of_ue he hs hu hd hn hw
  | ⟨he, hs, hw, .inr ⟨hu, hd, hn, hd'⟩⟩ => entails_of_de he hs hu hd hn hd' hw

theorem Refutes.not_entails {d e : Derivation} :
    Refutes d e → ¬ fragment.interpret d ⊆ fragment.interpret e
  | ⟨he, hd', hw, .inl ⟨hu, hd, hn⟩⟩ => not_entails_of_not_ue he hu hd hn hd' hw
  | ⟨he, hd', hw, .inr ⟨hu, hd, hn⟩⟩ => not_entails_of_not_de he hu hd hn hd' hw

/-- The direction of an inference from a sentence with the noun. -/
def Noun.direction : Noun → Direction
  | .sub => .subsetToSuperset
  | .sup => .supersetToSubset

theorem length_premises : ∀ i : Inference, i.row.premises.length = 1 := by
  decide

-- The grammar covers every inference but the two training items, (11) and (12); the environment
-- and direction recorded with an inference are those of its parses; and the parses meet the
-- conditions of the entailment its label states or denies.
theorem checked : ∀ i : Inference, i ≠ .ex_11 → i ≠ .ex_12 →
    fragment.Covers i.row ∧ ∀ s ∈ i.row.premises,
      (∀ d ∈ fragment.parses s, i.environment = some d.environment ∧
        i.direction = some d.noun.direction) ∧
      if i.row.label = .entailment then
        ∀ d ∈ fragment.parses s, ∀ e ∈ fragment.parses i.row.hypothesis, Supports d e
      else ∃ d ∈ fragment.parses s, ∃ e ∈ fragment.parses i.row.hypothesis, Refutes d e := by
  decide +kernel

/-- An inference of the paper is an entailment just in case the fragment predicts it to be one,
every parse of its premise entailing every parse of its conclusion. -/
theorem label_eq_entailment_iff (i : Inference) (h₁ : i ≠ .ex_11) (h₂ : i ≠ .ex_12) :
    i.row.label = .entailment ↔ fragment.PredictsEntailment i.row := by
  rw [Fragment.predictsEntailment_iff_of_length_eq_one (length_premises i)]
  have hs := (checked i h₁ h₂).2
  by_cases h : i.row.label = .entailment
  · exact iff_of_true h fun s hm d hd e he ↦ ((ite_eq_left h ▸ (hs s hm).2 :) d hd e he).entails
  · obtain ⟨s, hm⟩ := List.exists_mem_of_length_pos (length_premises i ▸ Nat.one_pos)
    obtain ⟨d, hd, e, he, hr⟩ := (ite_eq_right h ▸ (hs s hm).2 :)
    exact iff_of_false h fun ha ↦ hr.not_entails (ha s hm d hd e he)

/-- *Exactly 12 aliens saw some doves* entails *Exactly 12 aliens saw some birds* on some parses of
the two and not on others, (25). -/
theorem entails_on_some_parses : ∀ s ∈ Inference.ex_25.row.premises,
    (∃ d ∈ fragment.parses s, ∃ e ∈ fragment.parses Inference.ex_25.row.hypothesis,
      fragment.interpret d ⊆ fragment.interpret e) ∧
    ∃ d ∈ fragment.parses s, ∃ e ∈ fragment.parses Inference.ex_25.row.hypothesis,
      ¬ fragment.interpret d ⊆ fragment.interpret e :=
  List.forall_mem_singleton.2
    ⟨⟨_, by decide +kernel, _, by decide +kernel, entails_wide .exactly12⟩,
      see .exactly12 .someNarrow .sub, by decide +kernel, see .exactly12 .someNarrow .sup,
      by decide +kernel, Refutes.not_entails (by decide)⟩

/-! ### Negative polarity items -/

/-- Of the sentences with a negative polarity item that the grammar parses, the accepted ones are
those whose environment is not upward entailing, and the doubly negative one, whose environment
is. -/
theorem npi_accepted_iff : ∀ x : Example, ∀ d ∈ fragment.parses x.datum.primaryText, d.HasNPI →
    (x.datum.judgment.band = .accepted ↔
      ¬ UE d.environment ∨ d.environment = .everyNot) := by
  decide +kernel

-- The sentences it covers, (3), (4), (8b), (22b).
theorem npi_parsed :
    Example.all.filter (fun x ↦ ∃ d ∈ fragment.parses x.datum.primaryText, d.HasNPI) =
      [.ex_3, .ex_4, .ex_8b, .ex_22b] := by
  decide +kernel

/-- The relative clause of *every alien who did not see any doves* is a downward entailing
constituent of a sentence that is upward and not downward entailing, (22b). -/
theorem antitone_withoutClause_and_ue_everyNot :
    (∀ p, Antitone (withoutClause p)) ∧ UE .everyNot ∧ ¬ DE .everyNot :=
  ⟨fun _ _ _ ↦ sdiff_subset_sdiff_right, by decide, by decide⟩

end DenicEtAl2021
