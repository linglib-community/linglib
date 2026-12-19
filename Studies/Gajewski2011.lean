module

public import Linglib.Data.Examples.Gajewski2011
public import Linglib.Data.Examples.Fragment
public import Linglib.Languages.English.Auxiliaries
public import Linglib.Languages.English.Complementizers
public import Linglib.Languages.English.Coordination
public import Linglib.Languages.English.Determiners
public import Linglib.Languages.English.Indefinites
public import Linglib.Languages.English.NumeralModifiers
public import Linglib.Languages.English.PolarityItems
public import Linglib.Languages.English.Pronouns
public import Linglib.Languages.English.Verbs.Aspectual
public import Linglib.Languages.English.Verbs.Basic
public import Linglib.Languages.English.Verbs.Communication
public import Linglib.Languages.English.Verbs.Psych
public import Linglib.Semantics.Exhaustification.Determiner
public import Linglib.Semantics.Polarity.Context.Attitude
public import Linglib.Semantics.Polarity.Context.Clause
public import Linglib.Semantics.Polarity.Context.Focus
public import Studies.Zwarts1998

/-!
# Gajewski (2011): Licensing strong NPIs

Weak negative polarity items such as *any* and *ever* occur under every downward entailing
operator, and under *only*, conditionals and adversatives, which are downward entailing only
modulo presupposition. Strong items such as *in weeks*, *either* and punctual *until* occur under
*no* and not under *at most five*, *only*, a conditional or an adversative. Zwarts's condition on
the strong items is anti-additivity. Gajewski's is downward entailment alone, checked on a richer
meaning: a weak item ignores the presupposition and the direct implicature of the operator over
it, and a strong item counts both.

This file predicts the judgments from the sentences. A small grammar pairs each derivation with
its words, spelled by the entries of the English language files, and with its truth conditions in
a model. A derivation puts a verb phrase under an operator, and the operator denotes a function
from properties to trivalent propositions, whatever its category. The two conditions are then one
definition each, and a sentence is predicted acceptable when the operator of its parse licenses
every polarity item in the verb phrase. The same parses give the paper's entailments.

A downward entailing meaning that is true of some property is true of the empty one, the property
that nothing has. *Few* and *at most five* implicate that some individual has the property, *only*
presupposes that the focused one does, and a conditional and an adversative presuppose that their
clause is possible. Among the operators that license weak items, the ones that license strong items
are therefore those whose enriched meaning is true of the empty property.

*Few* is downward entailing, not anti-additive, and attested with strong items. On Gajewski's
account it fails only through its implicature, and an operator close enough to the end of its scale
can be read with its stronger scale-mate left off, in which case it has none. Close enough means
*Intolerant*: false of each argument or of its complement. *Few* is Intolerant and *at most five*
is not. Every anti-additive function that is not constant is Intolerant, and Intolerance is
Zwarts's consistency.

## Implementation notes

* The conditions of the paper are stated on constituents of a logical form and also cover
  intervention by an operator between the licenser and the item. Here they are read on the
  meaning of the licenser as a function of the verb phrase, which is the case of a single licenser
  with nothing between.
* The paper states the condition on implicatures and the one on presuppositions separately. No
  operator here has both an implicature and a presupposition, and the enriched meaning counts the
  two at once.
* *At most five* is enriched by the weaker of the paper's two operators, which denies some
  alternative and not every stronger one. *Between 5 and 10* has no alternatives here, and its plain
  meaning already fails.
* *Only* ranges over all the individuals of the model, and the conditional has the meaning of von
  Fintel's counterfactual over a modal horizon.
* *Between*, *only*, *sorry*, the numerals, *Camels*, *weeks* and *Friday* have no entries
  here and are spelled in the grammar.
* The licenser and strength recorded with each example are checked against the parses. They feed a
  statement only for the three attested sentences with *few* that are outside the grammar.

## TODO

* The proportional reading of *few* is Intolerant and the cardinal reading is not, which the paper
  uses to exclude strong items from existential sentences. The library has one *few*, the
  proportional one.
* Strong items are reported bad in the restrictors of *every* and *no*, which the paper attributes
  to an existence presupposition. The library's *every* and *no* carry no presupposition in
  their restrictors and would license the strong items there.
* The paper leaves *fewer than one*, *exactly zero* and *fewer than a third* unexplained.

## References

* [gajewski-2011]
* [zwarts-1998]
* [von-fintel-1999]
* [chierchia-2004]
-/

@[expose] public section

namespace Gajewski2011

open English Examples Negation Negation.Strength PolarityItem Presupposition Quantifier Trivalent

/-! ### Intolerance -/

section Intolerant

variable {B : Type*} [BooleanAlgebra B] {f : B → Prop}

/-- (81): a function is trivial when it is constant. -/
def Trivial (f : B → Prop) : Prop := (∀ x, f x) ∨ ∀ x, ¬f x

/-- (80): a function is Intolerant when, unless it is trivial, it is false of each element or of
its complement. -/
def Intolerant (f : B → Prop) : Prop := ¬Trivial f → ∀ x, ¬f x ∨ ¬f xᶜ

/-- An anti-additive function is Intolerant, Appendix 2. -/
theorem intolerant_of_antiAdditive (h : HasStrength f antiAdditive) : Intolerant f := by
  intro hn x
  by_contra hx
  rw [not_or, not_not, not_not] at hx
  have htop : f ⊤ := by
    have := (eq_iff_iff.1 (h x xᶜ)).2 hx
    rwa [sup_compl_eq_top] at this
  exact hn (.inl fun y ↦ (HasStrength.of_le (s := monotoneDecreasing) h (by decide)) le_top htop)

/-- Intolerance of a function that is not trivial is the consistency of [zwarts-1998]. -/
theorem intolerant_iff_consistent (hn : ¬Trivial f) :
    Intolerant f ↔ Zwarts1998.Consistent {x | f x} :=
  ⟨fun h x hc hx ↦ (h hn x).elim (· hx) (· hc), fun h _ x ↦ by
    by_contra hx
    rw [not_or, not_not, not_not] at hx
    exact h x hx.2 hx.1⟩

theorem intolerant_few {ι : Type*} [Finite ι] (A : Set ι) : Intolerant (Det.few A) :=
  fun _ x ↦ not_and_or.1 fun ⟨h, h'⟩ ↦ by
    rw [Det.few_apply] at h h'
    rw [Set.sdiff_compl] at h'
    exact absurd h (not_lt_of_gt (by rwa [← Set.sdiff_eq] at h'))

-- (83) makes the point for *fewer than 4*.
theorem not_intolerant_atMostFive :
    ¬ Intolerant (Det.atMost 5 (Set.univ : Set (Fin 6))) := fun h ↦ by
  refine (h ?_ {0}).elim (· ?_) (· ?_)
  · rintro (h | h)
    · simpa [Det.atMost_apply] using h Set.univ
    · simpa [Det.atMost_apply] using h ∅
  · simp [Det.atMost_apply]
  · rw [Det.atMost_apply, Set.univ_inter, Set.ncard_compl]
    simp

end Intolerant

/-! ### Operators -/

/-- The quantificational determiners of the examples. -/
inductive Quant where
  | no | few | atMostFive | betweenFiveAndTen | some | all | most
  deriving DecidableEq, Fintype

namespace Quant

/-- The denotation of a determiner. -/
def det {ι : Type*} : Quant → Det ι
  | no => Det.no
  | few => Det.few
  | atMostFive => Det.atMost 5
  | betweenFiveAndTen => Det.between 5 10
  | some => Det.some
  | all => Det.every
  | most => Det.most

/-- The scale of a determiner, (47) and (58) for the negative ones. -/
def scale {ι : Type*} : Quant → Set (Det ι)
  | no | few => {Det.no, Det.few, Det.everyᶜ}
  | some | all | most => {Det.some, Det.most, Det.every}
  | atMostFive => Set.range Det.atMost
  | betweenFiveAndTen => ∅

/-- A determiner with its direct implicature, by the weaker operator for *at most five*, (107). -/
def enriched {ι : Type*} (q : Quant) : Det ι :=
  if q = atMostFive then q.det.weaklyExhaustified q.scale else q.det.exhaustified q.scale

end Quant

/-- The individuals, worlds and attitudes that the operators are interpreted in. -/
structure Frame where
  /-- The individuals. -/
  ι : Type
  /-- The worlds. -/
  W : Type
  /-- There are finitely many individuals. -/
  [fin : Fintype ι]
  /-- The students and the doctors. -/
  noun : Bool → Set ι
  /-- John. -/
  john : ι
  /-- Mary. -/
  mary : ι
  /-- Bill. -/
  bill : ι
  /-- The modal horizon of the conditional. -/
  horizon : W → Set W
  /-- The worlds where Bill is keeping it a secret. -/
  secret : Set W
  /-- Mary's belief worlds. -/
  dox : W → Set W
  /-- The domain of Mary's preferences. -/
  base : W → Set W
  /-- The ordering source of Mary's preferences. -/
  g : W → Set (Set W)

attribute [instance] Frame.fin

/-- The operators that the verb phrases of the examples are in the scope of. -/
inductive Operator where
  /-- *Bill didn't …* -/
  | negation
  /-- A determiner with *student* or *doctor* in a number. -/
  | quant (q : Quant) (doctor : Bool) (n : Nouns.numberSystem)
  /-- *Only John …* -/
  | only
  /-- *If Bill …, he is keeping it a secret* -/
  | conditional
  /-- *Mary is sorry that she …* -/
  | adversative
  deriving DecidableEq, Fintype

namespace Operator

open Classical in
/-- An operator as a function of a property, with the determiners interpreted by `D`. -/
noncomputable def eval (F : Frame) (D : Quant → Det F.ι) :
    Operator → (F.ι → Set F.W) → F.W → Trivalent
  | negation => fun P w ↦ ofProp (w ∉ P F.bill)
  | quant q a _ => fun P w ↦ ofProp (D q (F.noun a) {x | w ∈ P x})
  | only => Context.onlyFocus ⟨F.ι, F.W, F.john⟩
  | conditional => fun P ↦ Context.conditionalAntecedent ⟨F.W, F.W, F.horizon, F.secret⟩ (P F.bill)
  | adversative => fun P ↦ Context.adversative ⟨F.W, F.dox, F.base, F.g⟩ (P F.mary)

/-- The plain meaning of an operator. -/
noncomputable abbrev denote (o : Operator) (F : Frame) : (F.ι → Set F.W) → F.W → Trivalent :=
  o.eval F Quant.det

/-- The meaning of an operator with its direct implicature. -/
noncomputable abbrev enriched (o : Operator) (F : Frame) : (F.ι → Set F.W) → F.W → Trivalent :=
  o.eval F Quant.enriched

/-- An operator licenses a weak item if it is downward entailing with its presupposition granted,
and a strong item if it is also downward entailing with its implicature and its presupposition
counted, (59), (66), (93) and (94). -/
def Licenses (o : Operator) : Examples.Strength → Prop
  | .weak => ∀ F, StrawsonAntitone (o.denote F)
  | .strong => (∀ F, StrawsonAntitone (o.denote F)) ∧ ∀ F, Antitone fun P ↦ posExt (o.enriched F P)

/-! #### Weak items -/

open Classical in
theorem licenses_weak_quant {q : Quant} {a : Bool} {n : Nouns.numberSystem}
    (h : ∀ {ι : Type} [Fintype ι] (A : Set ι), Antitone (q.det A)) :
    (quant q a n).Licenses .weak :=
  fun F ↦ strawsonAntitone_ofProp_iff.2 fun _ _ hPQ _ ↦ h (F.noun a) fun x hx ↦ hPQ x hx

/-- The frame in which five individuals are all students and doctors, with one world. -/
def five : Frame where
  ι := Fin 5
  W := Unit
  noun _ := Set.univ
  john := 0
  mary := 0
  bill := 0
  horizon _ := Set.univ
  secret := Set.univ
  dox _ := Set.univ
  base _ := Set.univ
  g _ := ∅

open Classical in
theorem not_licenses_weak_quant {q : Quant} {a : Bool} {n : Nouns.numberSystem}
    (h : q.det (Set.univ : Set (Fin 5)) Set.univ) (h' : ¬ q.det (Set.univ : Set (Fin 5)) ∅) :
    ¬ (quant q a n).Licenses .weak := fun hw ↦
  h' <| by
    have := strawsonAntitone_ofProp_iff.1 (hw five) (bot_le (a := fun _ ↦ Set.univ)) ()
    simpa [five] using this (by simpa [five] using h)

theorem licenses_weak_negation : negation.Licenses .weak := fun F ↦
  strawsonAntitone_iff.2 fun _ _ hPQ _ h ↦ by
    simp only [denote, eval, ofProp_eq_true_iff, ne_eq, ofProp_eq_false_iff, not_not] at h ⊢
    exact fun hw ↦ h (hPQ F.bill hw)

theorem licenses_weak_only : only.Licenses .weak :=
  fun F ↦ Context.strawsonAntitone_onlyFocus ⟨F.ι, F.W, F.john⟩

theorem licenses_weak_conditional : conditional.Licenses .weak := fun F ↦
  StrawsonAntitone.comp_monotone (g := fun P : F.ι → Set F.W ↦ P F.bill)
    (Context.strawsonAntitone_conditionalAntecedent ⟨F.W, F.W, F.horizon, F.secret⟩)
    fun _ _ h ↦ h F.bill

theorem licenses_weak_adversative : adversative.Licenses .weak := fun F ↦
  StrawsonAntitone.comp_monotone (g := fun P : F.ι → Set F.W ↦ P F.mary)
    (Context.strawsonAntitone_adversative ⟨F.W, F.dox, F.base, F.g⟩) fun _ _ h ↦ h F.mary

theorem licenses_weak_quant_iff {q : Quant} {a : Bool} {n : Nouns.numberSystem} :
    (quant q a n).Licenses .weak ↔ q ∈ [Quant.no, .few, .atMostFive] := by
  cases q
  case no => exact iff_of_true (licenses_weak_quant fun A ↦ Det.antitone_no A) (by decide)
  case few => exact iff_of_true (licenses_weak_quant fun A ↦ Det.scopeAntitone_few A) (by decide)
  case atMostFive =>
    exact iff_of_true (licenses_weak_quant fun A ↦ Det.antitone_atMost 5 A) (by decide)
  case betweenFiveAndTen =>
    exact iff_of_false (not_licenses_weak_quant (show Det.between 5 10 _ _ by decide)
      (show ¬ Det.between 5 10 _ _ by decide)) (by decide)
  case some =>
    exact iff_of_false (not_licenses_weak_quant ⟨0, trivial, trivial⟩ fun ⟨_, _, h⟩ ↦ h)
      (by decide)
  case all =>
    exact iff_of_false (not_licenses_weak_quant (fun _ ↦ id) fun h ↦ h (a := 0) trivial)
      (by decide)
  case most =>
    exact iff_of_false (not_licenses_weak_quant (show Det.most _ _ by decide)
      (show ¬ Det.most _ _ by decide)) (by decide)

/-! #### Strong items -/

/-- An operator that licenses a strong item is true of the empty property wherever its enriched
meaning is true of any. -/
theorem Licenses.enriched_bot {o : Operator} (h : o.Licenses .strong) {F : Frame}
    {P : F.ι → Set F.W} {w : F.W} (hw : o.enriched F P w = .true) : o.enriched F ⊥ w = .true :=
  h.2 F bot_le hw

theorem few_le_compl_every {ι : Type*} [Finite ι] (A : Set ι) :
    Det.few A ≤ (Det.everyᶜ : Det ι) A := fun V h hA ↦ by
  rw [Det.few_apply, Set.sdiff_eq_empty.2 hA, Set.ncard_empty] at h
  exact absurd h (Nat.not_lt_zero _)

theorem enriched_no {ι : Type*} [Finite ι] : (Quant.enriched .no : Det ι) = Det.no := by
  refine funext fun A ↦ Det.exhaustified_eq_of_forall_le ?_
  rintro _ (rfl | rfl | rfl) V hV V' hV'
  · exact hV'
  · rw [Det.few_apply] at hV ⊢
    rw [Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_left.2 hV'), Set.ncard_empty, Set.ncard_pos]
    obtain ⟨x, hx, -⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_zero_of_lt hV)
    exact ⟨x, hx, hV' hx⟩
  · obtain ⟨x, hx, -⟩ := Set.not_subset.1 hV
    exact fun h ↦ hV' hx (h hx)

theorem enriched_atMostFive {ι : Type*} [Finite ι] :
    (Quant.enriched .atMostFive : Det ι) = Det.atMost 5 ⊓ Det.some :=
  Det.weaklyExhaustified_atMost 5

theorem enriched_few_iff {ι : Type*} [Finite ι] {A V : Set ι} :
    Quant.enriched .few A V ↔ Det.few A V ∧ (Det.no A V → Det.few A ≤ Det.no A) := by
  refine Det.exhaustified_iff.trans (and_congr_right fun _ ↦ ⟨fun h ↦ h _ (.inl rfl), ?_⟩)
  rintro h _ (rfl | rfl | rfl) hV
  exacts [h hV, le_rfl, few_le_compl_every A]

-- Where an enriched meaning is true of a property and not of the empty one, strong items are out.
theorem not_licenses_strong {o : Operator} (F : Frame) {P : F.ι → Set F.W} {w : F.W}
    (hw : o.enriched F P w = .true) (h : o.enriched F ⊥ w ≠ .true) : ¬ o.Licenses .strong :=
  fun hs ↦ h (hs.enriched_bot hw)

theorem enriched_quant_iff {q : Quant} {a : Bool} {n : Nouns.numberSystem} {F : Frame}
    {P : F.ι → Set F.W} {w : F.W} : (quant q a n).enriched F P w = .true ↔
      q.enriched (F.noun a) {x | w ∈ P x} := by
  simp [enriched, eval]

theorem licenses_strong_negation : negation.Licenses .strong :=
  ⟨licenses_weak_negation, fun F P Q hPQ w h ↦ by
    simp only [mem_posExt, enriched, eval, ofProp_eq_true_iff] at h ⊢
    exact fun hw ↦ h (hPQ F.bill hw)⟩

theorem licenses_strong_no {a : Bool} {n : Nouns.numberSystem} :
    (quant .no a n).Licenses .strong :=
  ⟨licenses_weak_quant fun A ↦ Det.antitone_no A, fun F P Q hPQ w h ↦ by
    rw [mem_posExt, enriched_quant_iff, enriched_no] at h ⊢
    exact Det.antitone_no _ (fun x hx ↦ hPQ x hx) h⟩

/-- The property that the individual `0` has in `five`. -/
def first : five.ι → Set five.W := fun x ↦ {_ω | x = (0 : Fin 5)}

theorem enriched_first_few {a : Bool} {n : Nouns.numberSystem} :
    (quant .few a n).enriched five first () = .true :=
  enriched_quant_iff.2 <| enriched_few_iff.2
    ⟨show Det.few (Set.univ : Set (Fin 5)) {x | x = 0} by decide,
      fun h ↦ (h (a := (0 : Fin 5)) trivial rfl).elim⟩

theorem enriched_bot_few {a : Bool} {n : Nouns.numberSystem} :
    (quant .few a n).enriched five ⊥ () ≠ .true := fun h ↦
  have hle := (enriched_few_iff.1 (enriched_quant_iff.1 h)).2 fun _ _ hx ↦ hx
  have h0 := hle {x : Fin 5 | x = 0}
    (show Det.few (Set.univ : Set (Fin 5)) {x | x = 0} by decide)
  h0 (a := (0 : Fin 5)) trivial rfl

theorem enriched_first_atMostFive {a : Bool} {n : Nouns.numberSystem} :
    (quant .atMostFive a n).enriched five first () = .true := by
  rw [enriched_quant_iff, enriched_atMostFive]
  exact ⟨show Det.atMost 5 (Set.univ : Set (Fin 5)) {x | x = 0} by decide,
    (0 : Fin 5), trivial, rfl⟩

theorem enriched_bot_atMostFive {a : Bool} {n : Nouns.numberSystem} {F : Frame} {w : F.W} :
    (quant .atMostFive a n).enriched F ⊥ w ≠ .true := by
  rw [Ne, enriched_quant_iff, enriched_atMostFive]
  exact fun ⟨_, _, _, h⟩ ↦ h

theorem enriched_first_only : only.enriched five first () = .true :=
  (Focus.only_eq_eq_true_iff (Set.mem_univ _)).2 ⟨rfl, fun _ _ h ↦ h⟩

theorem enriched_bot_only {F : Frame} {w : F.W} : only.enriched F ⊥ w ≠ .true :=
  fun h ↦ ((Focus.only_eq_eq_true_iff (Set.mem_univ _)).1 h).1

theorem enriched_first_conditional : conditional.enriched five first () = .true :=
  Conditional.horizonCounterfactual_eq_true_iff.2 ⟨⟨(), trivial, rfl⟩, fun _ _ ↦ trivial⟩

theorem enriched_bot_conditional {F : Frame} {w : F.W} : conditional.enriched F ⊥ w ≠ .true :=
  fun h ↦ let ⟨⟨_, _, h⟩, _⟩ := Conditional.horizonCounterfactual_eq_true_iff.1 h; h

theorem enriched_bot_adversative {F : Frame} {w : F.W} : adversative.enriched F ⊥ w ≠ .true := by
  simp [enriched, eval, Context.adversative, Desire.BestWorlds.regret, Desire.IsContingent]

theorem not_licenses_strong_adversative : ¬ adversative.Licenses .strong := fun h ↦
  Context.not_hasStrength_adversative fun p x y hxy ↦
    have := h.2 ⟨Unit, p.W, fun _ ↦ ∅, (), (), (), fun _ ↦ ∅, ∅, p.dox, p.base, p.g⟩
    @this (fun _ ↦ x) (fun _ ↦ y) fun _ ↦ hxy

theorem licenses_strong_quant_iff {q : Quant} {a : Bool} {n : Nouns.numberSystem} :
    (quant q a n).Licenses .strong ↔ q = .no := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ licenses_strong_no⟩
  have hw := licenses_weak_quant_iff.1 h.1
  cases q
  case no => rfl
  case few => exact (not_licenses_strong five enriched_first_few enriched_bot_few h).elim
  case atMostFive =>
    exact (not_licenses_strong five enriched_first_atMostFive enriched_bot_atMostFive h).elim
  all_goals exact absurd hw (by decide)

theorem not_licenses_strong_only : ¬ only.Licenses .strong :=
  not_licenses_strong five enriched_first_only enriched_bot_only

theorem not_licenses_strong_conditional : ¬ conditional.Licenses .strong :=
  not_licenses_strong five enriched_first_conditional enriched_bot_conditional

instance : ∀ (o : Operator) (s : Examples.Strength), Decidable (o.Licenses s)
  | negation, .weak => isTrue licenses_weak_negation
  | negation, .strong => isTrue licenses_strong_negation
  | quant .., .weak => decidable_of_iff _ licenses_weak_quant_iff.symm
  | quant .., .strong => decidable_of_iff _ licenses_strong_quant_iff.symm
  | only, .weak => isTrue licenses_weak_only
  | only, .strong => isFalse not_licenses_strong_only
  | conditional, .weak => isTrue licenses_weak_conditional
  | conditional, .strong => isFalse not_licenses_strong_conditional
  | adversative, .weak => isTrue licenses_weak_adversative
  | adversative, .strong => isFalse not_licenses_strong_adversative

/-- Among the operators that license weak items, the ones that license strong items are those whose
enriched meaning is always true of the empty property. -/
theorem licenses_strong_iff {o : Operator} (ho : o.Licenses .weak) :
    o.Licenses .strong ↔ ∀ F w, o.enriched F ⊥ w = .true := by
  match o with
  | negation => exact iff_of_true licenses_strong_negation fun _ _ ↦ by simp [enriched, eval]
  | only => exact iff_of_false not_licenses_strong_only fun h ↦ enriched_bot_only (h five ())
  | conditional =>
    exact iff_of_false not_licenses_strong_conditional fun h ↦ enriched_bot_conditional (h five ())
  | adversative =>
    exact iff_of_false not_licenses_strong_adversative fun h ↦ enriched_bot_adversative (h five ())
  | quant q .. =>
    rw [licenses_strong_quant_iff]
    have := licenses_weak_quant_iff.1 ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    obtain rfl | rfl | rfl := this
    · refine iff_of_true rfl fun _ _ ↦ ?_
      rw [enriched_quant_iff, enriched_no]
      exact fun _ _ h ↦ h
    · exact iff_of_false (by decide) fun h ↦ enriched_bot_few (h five ())
    · exact iff_of_false (by decide) fun h ↦ enriched_bot_atMostFive (h five ())

-- With *no* left off its scale, (78), *few* has no direct implicature.
theorem antitone_few_truncated {ι : Type*} [Finite ι] (A : Set ι) :
    Antitone (Det.few.exhaustified ((Quant.scale .few : Set (Det ι)) \ {Det.no}) A) := by
  rw [Det.exhaustified_eq_of_forall_le]
  · exact Det.scopeAntitone_few A
  · rintro _ ⟨rfl | rfl | rfl, h⟩ _ _
    exacts [absurd rfl h, le_rfl, few_le_compl_every A]

end Operator

/-! ### A grammar of the examples -/

/-- The polarity items. -/
inductive Item where
  | any | ever | inWeeks | either | until_
  deriving DecidableEq

/-- The weak items are *any* and *ever*, (3), and the strong ones *in weeks*, *either* and
punctual *until*, (9). -/
def Item.strength : Item → Examples.Strength
  | any | ever => .weak
  | inWeeks | either | until_ => .strong

/-- The verbs of the entailments. -/
inductive Habit where
  | smoke | drink
  deriving DecidableEq, Fintype

/-- The verb phrases of the examples. -/
inductive VP where
  /-- *smoke*, *drink* -/
  | habit (h : Habit)
  /-- *smoke Camels* -/
  | smokeCamels
  /-- *smoke or drink* -/
  | or (h h' : Habit)
  /-- *ever say anything* -/
  | everSayAnything
  /-- *have (ever) seen anyone* -/
  | seenAnyone (ever : Bool)
  /-- *have seen Mary in weeks* -/
  | seenMaryInWeeks
  /-- *like pancakes, either* -/
  | likePancakesEither
  /-- *leave* or *arrive until Friday* or *until one's birthday* -/
  | until_ (leave friday : Bool)
  /-- *ever talk to anyone* -/
  | everTalkToAnyone
  /-- *have talked to Bill in weeks* -/
  | talkedToBillInWeeks
  deriving DecidableEq, Fintype

/-- The derivations of the examples. -/
inductive Derivation where
  /-- A verb phrase under an operator. -/
  | clause (o : Operator) (v : VP)
  /-- Two clauses with the same quantificational subject, as in *No student smokes and no student
  drinks*. -/
  | and (q : Quant) (doctor : Bool) (n : Nouns.numberSystem) (h h' : Habit)
  deriving DecidableEq, Fintype

/-- The English entry of a habit. -/
def Habit.entry : Habit → Verbs.Verb
  | smoke => Verbs.smoke
  | drink => Verbs.drink

namespace VP

/-- The polarity items in a verb phrase. -/
def items : VP → List Item
  | habit _ | smokeCamels | or _ _ => []
  | everSayAnything | everTalkToAnyone | seenAnyone Bool.true => [.ever, .any]
  | seenAnyone Bool.false => [.any]
  | seenMaryInWeeks | talkedToBillInWeeks => [.inWeeks]
  | likePancakesEither => [.either]
  | until_ _ _ => [.until_]

/-- The words of a verb phrase whose subject has the number `n`, in the past or the present as
the examples have it, or in the base form. -/
def words (n : Number) (base : Bool) (v : VP) : List String :=
  let past (v : Verbs.Verb) := v.realize (if base then .base else .past)
  let present (v : Verbs.Verb) :=
    v.realize (if base then .base else if n = .singular then .thirdSg else .plainPresent)
  let have_ := if n = .singular ∧ !base then Auxiliaries.has.form else Auxiliaries.have_.form
  match v with
  | habit h => [present h.entry]
  | smokeCamels => [present Verbs.smoke, "Camels"]
  | or h h' => [present h.entry, Coordination.or_.morph.form, present h'.entry]
  | everSayAnything => [PolarityItems.ever.form, past Verbs.say, Indefinites.anything.form]
  | seenAnyone e => [have_] ++ (if e then [PolarityItems.ever.form] else []) ++
      [Verbs.see.realize .pastParticiple, Indefinites.anyone.form]
  | seenMaryInWeeks =>
    [have_, Verbs.see.realize .pastParticiple, Nouns.mary.form, PolarityItems.inWeeks.form]
  | likePancakesEither =>
    [present Verbs.like] ++ (Nouns.pancake.realize .plural).toList ++ [PolarityItems.either.form]
  | until_ leave friday => [past (if leave then Verbs.leave else Verbs.arrive),
      PolarityItems.until_.form] ++ if friday then ["Friday"] else
        if n = .singular then [Pronouns.his.form, Nouns.birthday.form] else
          [Pronouns.their.form] ++ (Nouns.birthday.realize .plural).toList
  | everTalkToAnyone => [PolarityItems.ever.form, past Verbs.talk, "to", Indefinites.anyone.form]
  | talkedToBillInWeeks => [have_, Verbs.talk.realize .pastParticiple, "to", Nouns.bill.form,
      PolarityItems.inWeeks.form]

end VP

namespace Quant

/-- The words of a determiner. -/
def words : Quant → List String
  | no => [Determiners.no.form]
  | few => [Determiners.few.form]
  | atMostFive => [NumeralModifiers.atMost.form, "5"]
  | betweenFiveAndTen => ["between", "5", "and", "10"]
  | some => [Determiners.some_.form]
  | all => [Determiners.all.form]
  | most => [Determiners.most.form]

/-- The number a determiner selects, read from its entry. -/
def numberRestriction : Quant → Option Number
  | no => Determiners.no.numberRestriction
  | few => Determiners.few.numberRestriction
  | atMostFive | betweenFiveAndTen => Option.some .plural
  | some => Determiners.some_.numberRestriction
  | all => Determiners.all.numberRestriction
  | most => Determiners.most.numberRestriction

/-- A determiner agrees with a noun in the number `n`. -/
def Agrees (q : Quant) (n : Number) : Prop := ∀ m ∈ q.numberRestriction, m = n

instance (q : Quant) : DecidablePred q.Agrees :=
  fun n ↦ inferInstanceAs (Decidable (∀ m ∈ q.numberRestriction, m = n))

/-- The words of a determiner phrase. -/
def phrase (q : Quant) (doctor : Bool) (n : Number) : List String :=
  q.words ++ ((if doctor then Nouns.doctor else Nouns.student).realize n).toList

end Quant

namespace Derivation

/-- The determiner of a derivation agrees with its noun. -/
def Agrees : Derivation → Prop
  | clause (.quant q _ n) _ | and q _ n _ _ => q.Agrees n
  | _ => True

instance : DecidablePred Agrees
  | clause (.quant q _ n) _ | and q _ n _ _ => inferInstanceAs (Decidable (q.Agrees n))
  | clause .negation _ | clause .only _ | clause .conditional _ | clause .adversative _ =>
    isTrue trivial

/-- The words of a derivation, spelled by the entries. -/
def words : Derivation → List String
  | clause .negation v => [Nouns.bill.form, Auxiliaries.didnt.form] ++ v.words .singular true
  | clause (.quant q a n) v => q.phrase a n ++ v.words n false
  | clause .only v => ["only", Nouns.john.form] ++ v.words .singular false
  | clause .conditional v => [Complementizers.if_.form, Nouns.bill.form] ++
      v.words .singular false ++ [Pronouns.he.form, Auxiliaries.is_.form,
        Verbs.keep.realize .presentParticiple, Pronouns.it.form, "a", Nouns.secret.form]
  | clause .adversative v => [Nouns.mary.form, Auxiliaries.is_.form, "sorry",
      Complementizers.that.form, Pronouns.she.form] ++ v.words .singular false
  | and q a n h h' => q.phrase a n ++ (VP.habit h).words n false ++
      [Coordination.and_.morph.form] ++ q.phrase a n ++ (VP.habit h').words n false

end Derivation

/-- A frame with an extension for each verb phrase. -/
structure Model extends Frame where
  /-- Who does what in which world. -/
  vp : VP → ι → Set W
  /-- Smoking Camels is smoking. -/
  smokeCamels_le : vp .smokeCamels ≤ vp (.habit .smoke)
  /-- Disjunction is union. -/
  vp_or : ∀ h h', vp (.or h h') = vp (.habit h) ⊔ vp (.habit h')

/-- A derivation is true in a world of a model. -/
def Derivation.Holds (M : Model) (w : M.W) : Derivation → Prop
  | clause o v => o.denote M.toFrame (M.vp v) w = .true
  | and q a n h h' => (Operator.quant q a n).denote M.toFrame (M.vp (.habit h)) w = .true ∧
      (Operator.quant q a n).denote M.toFrame (M.vp (.habit h')) w = .true

/-- The fragment of English of the examples, with truth at a world of a model. -/
def fragment : Fragment Derivation (Σ M : Model, M.W) where
  derivations := Finset.univ.filter Derivation.Agrees
  words := Derivation.words
  interpret d := {p | d.Holds p.1 p.2}

-- A determiner with a noun in the wrong number has no parse.
theorem parses_few_student : fragment.parses "Few student ever said anything." = ∅ := by
  decide +kernel

/-! ### The judgments -/

/-- The label the examples record for an operator. -/
def Operator.label : Operator → Examples.Licenser
  | negation => .not
  | quant .no .. => .no
  | quant .few .. => .few
  | quant .atMostFive .. => .atMostFive
  | quant .betweenFiveAndTen .. => .betweenFiveAndTen
  | quant .some .. => .some
  | quant .all .. => .all
  | quant .most .. => .most
  | only => .only
  | conditional => .conditional
  | adversative => .sorry

namespace Derivation

/-- The operator of a derivation. -/
def operator : Derivation → Operator
  | clause o _ => o
  | and q a n _ _ => .quant q a n

/-- The polarity items of a derivation. -/
def items : Derivation → List Item
  | clause _ v => v.items
  | and .. => []

/-- A derivation is licensed if its operator licenses each of its polarity items. -/
def Licensed (d : Derivation) : Prop := ∀ i ∈ d.items, d.operator.Licenses i.strength

instance : DecidablePred Licensed := fun d ↦
  inferInstanceAs (Decidable (∀ i ∈ d.items, d.operator.Licenses i.strength))

end Derivation

-- The grammar covers every example but three attested ones with *few*, (16)–(18); the parses have
-- the operator and the strength recorded with the example; and they are licensed where it is
-- accepted.
theorem checked : ∀ x : Example, (x ∉ [Example.ex16, .ex17, .ex18] →
      (fragment.parses x.datum.primaryText).Nonempty) ∧ ∀ d ∈ fragment.parses x.datum.primaryText,
    (x.licenser = some d.operator.label ∧ d.items ≠ [] ∧
      ∀ i ∈ d.items, x.strength = some i.strength) ∧
    (x.datum.judgment.band = .accepted ↔ d.Licensed) := by
  decide +kernel

/-- A sentence is acceptable just in case the operator of its parse licenses each of its polarity
items. -/
theorem accepted_iff_licensed (x : Example) {d : Derivation}
    (hd : d ∈ fragment.parses x.datum.primaryText) :
    x.datum.judgment.band = .accepted ↔ d.Licensed :=
  ((checked x).2 d hd).2

/-- Strong items are attested under *few*, (16)–(18), which does not license them with *no* on its
scale. -/
theorem few_attested : ∀ x ∈ [Example.ex16, .ex17, .ex18],
    x.licenser = some .few ∧ x.strength = some .strong ∧ x.datum.judgment.band = .accepted ∧
      ∀ a n, ¬ (Operator.quant .few a n).Licenses .strong := by
  decide +kernel

/-! ### The entailments -/

/-- The singular. -/
abbrev sg : Nouns.numberSystem := ⟨.singular, by decide⟩

/-- The plural. -/
abbrev pl : Nouns.numberSystem := ⟨.plural, by decide⟩

theorem parses_inferences : ∀ i : Inference,
    (i.row.premises.map fragment.parses, fragment.parses i.row.hypothesis) = match i with
    | .inf5 => ([{.clause (.quant .no false sg) (.habit .smoke)}],
        {.clause (.quant .no false sg) .smokeCamels})
    | .inf6 => ([{.clause (.quant .betweenFiveAndTen false pl) (.habit .smoke)}],
        {.clause (.quant .betweenFiveAndTen false pl) .smokeCamels})
    | .inf12a => ([{.clause (.quant .no false sg) (.or .smoke .drink)}],
        {.and .no false sg .smoke .drink})
    | .inf12b => ([{.and .no false sg .smoke .drink}],
        {.clause (.quant .no false sg) (.or .smoke .drink)})
    | .inf13 => ([{.and .few false pl .smoke .drink}],
        {.clause (.quant .few false pl) (.or .smoke .drink)}) := by
  decide +kernel

namespace Derivation

theorem denote_quant_iff {q : Quant} {a : Bool} {n : Nouns.numberSystem} {F : Frame}
    {P : F.ι → Set F.W} {w : F.W} :
    (Operator.quant q a n).denote F P w = .true ↔ q.det (F.noun a) {x | w ∈ P x} := by
  simp [Operator.denote, Operator.eval]

/-- The extensions of the verb phrases of the entailments from those of their parts. -/
def ext (smoke camels drink : Set (Fin 5)) : VP → Set (Fin 5)
  | .habit .smoke | .or .smoke .smoke => smoke
  | .habit .drink | .or .drink .drink => drink
  | .or .smoke .drink => smoke ∪ drink
  | .or .drink .smoke => drink ∪ smoke
  | .smokeCamels => camels
  | _ => ∅

/-- The model on `five` with the given extensions. -/
def fiveWith (smoke camels drink : Set (Fin 5)) (h : camels ⊆ smoke) : Model where
  toFrame := Operator.five
  vp v := fun x : Fin 5 ↦ {_ω : Unit | x ∈ ext smoke camels drink v}
  smokeCamels_le := fun _ _ hx ↦ h hx
  vp_or := by
    rintro (_ | _) (_ | _) <;> funext x <;> ext ⟨⟩
    exacts [or_self_iff.symm, .rfl, .rfl, or_self_iff.symm]

end Derivation

open Derivation in
/-- An inference of the paper is an entailment just in case the fragment predicts it to be one,
every parse of its premise entailing every parse of its conclusion. -/
theorem label_eq_entailment_iff (i : Inference) :
    i.row.label = .entailment ↔ fragment.PredictsEntailment i.row := by
  rw [Fragment.predictsEntailment_iff_of_length_eq_one (by revert i; decide)]
  have hp := parses_inferences i
  rw [Prod.mk.injEq] at hp
  rw [hp.2, ← List.forall_mem_map (f := fragment.parses)
    (P := fun c ↦ ∀ d ∈ c, ∀ e ∈ _, fragment.interpret d ⊆ fragment.interpret e), hp.1]
  cases i <;> simp only [List.mem_singleton, Finset.mem_singleton, forall_eq]
  case inf5 =>
    refine iff_of_true rfl fun ⟨M, w⟩ h ↦ denote_quant_iff.2 ?_
    exact Det.antitone_no _ (fun x hx ↦ M.smokeCamels_le x hx) (denote_quant_iff.1 h)
  case inf6 =>
    refine iff_of_false (by decide) fun h ↦ ?_
    have := denote_quant_iff.1 (@h ⟨fiveWith Set.univ {0, 1} ∅ (Set.subset_univ _), ()⟩
      (denote_quant_iff.2 (show Det.between 5 10 (Set.univ : Set (Fin 5)) Set.univ by decide)))
    exact absurd this (show ¬ Det.between 5 10 (Set.univ : Set (Fin 5))
      {x | x ∈ ({0, 1} : Set (Fin 5))} by decide)
  case inf12a =>
    refine iff_of_true rfl fun ⟨M, w⟩ h ↦ ?_
    have h := denote_quant_iff.1 h
    rw [M.vp_or] at h
    exact ⟨denote_quant_iff.2 fun _ ha hx ↦ h ha (.inl hx),
      denote_quant_iff.2 fun _ ha hx ↦ h ha (.inr hx)⟩
  case inf12b =>
    refine iff_of_true rfl fun ⟨M, w⟩ h ↦ denote_quant_iff.2 ?_
    rw [M.vp_or]
    exact fun _ ha hx ↦ hx.elim (denote_quant_iff.1 h.1 ha) (denote_quant_iff.1 h.2 ha)
  case inf13 =>
    refine iff_of_false (by decide) fun h ↦ ?_
    have := denote_quant_iff.1 (@h ⟨fiveWith {0, 1} ∅ {2, 3} (Set.empty_subset _), ()⟩
      ⟨denote_quant_iff.2 (show Det.few (Set.univ : Set (Fin 5))
        {x | x ∈ ({0, 1} : Set (Fin 5))} by decide),
        denote_quant_iff.2 (show Det.few (Set.univ : Set (Fin 5))
          {x | x ∈ ({2, 3} : Set (Fin 5))} by decide)⟩)
    exact absurd this
      (show ¬ Det.few (Set.univ : Set (Fin 5)) {x | x ∈ ({0, 1} ∪ {2, 3} : Set (Fin 5))} by decide)

end Gajewski2011
