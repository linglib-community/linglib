module

public import Linglib.Languages.English.PolarityItems
public import Linglib.Semantics.Embedding.Doubt
public import Linglib.Semantics.Embedding.NegRaising.Basic
public import Linglib.Semantics.Embedding.Preference.BestWorlds
public import Linglib.Semantics.Conditionals.Horizon
public import Linglib.Semantics.Degree.Superlative
public import Linglib.Semantics.Focus.Particles
public import Linglib.Semantics.Quantifier.NegationStrength
public import Linglib.Semantics.Presupposition.TwoDimensional
public import Linglib.Logic.Modal.Defs
public import Linglib.Data.Examples.Gajewski2007
public import Linglib.Data.Examples.Readers
public import Linglib.Data.Examples.Gloss
public import Linglib.Logic.Trivalent.Quantifier

/-!
# Gajewski (2007): Neg-Raising and Polarity

Gajewski gives a presuppositional account of neg-raising and argues for it from the licensing of
strict negative polarity items. Following Bartsch, a neg-raising predicate such as *think*
presupposes that its subject is settled about the complement, so its negation is the predicate over
the negated complement. Strict NPIs such as punctual *until* and *in years* need an anti-additive
environment, as Zwarts proposes, and the presupposition makes a negated neg-raising predicate
anti-additive where a negated universal is not. Since the presupposition of a complement projects
into the subject's beliefs whatever the attitude, the negation lowers through *think* into the
complement of *want* but not through *want* into the complement of *think*, the asymmetry of stacked
neg-raising predicates that Horn reports.

The negation of *it is true that* does not license strict NPIs. If *true* asserts the presupposition
of its complement and disjunction filters symmetrically, then this environment is downward entailing
but not anti-additive. With the Strong Kleene disjunction it would be anti-additive.

Entailment here is standard entailment, not entailment modulo presupposition. *Only DP*,
adversatives, and conditional antecedents are anti-additive modulo presupposition and do not license
strict NPIs, so anti-additivity modulo presupposition is not the licensing condition. Superlatives
are anti-additive modulo presupposition in the same way and do license them, which is left open.

## Main results

* `Gajewski2007.not_isAntiAdditive_posExt_notStack`: the negation of *want* over *think* is not
  anti-additive.
* `Gajewski2007.judgments_predicted`: the strict polarity items of the examples are admitted where
  the paper accepts them.

## Implementation notes

* The neg-raising predicate of Appendix 2 is the library's `NegRaising.box`, over a modal base and
  the worlds into which the complement's presupposition projects. Its negation over a
  presuppositionless complement is `NegRaising.negation`.
* An environment is a sentence as a function of the proposition in the NPI's clause, and its
  anti-additivity is the anti-additive strength of the truth set (`Trivalent.posExt`): standard
  entailment, which Appendix 1 argues is the relevant notion. The licensing principle is stated as
  the paper states it, as anti-additivity of that function, with no further condition.
* The schematic environments NOT(SOME(_)) and NOT(EVERY(_)) are the functions the library gives the
  scope of *nobody* and the complement of *doubt*. *Only DP*, adversatives, conditional antecedents
 , and superlatives are the library's functions for those constructions.
* The stressed reading without neg-raising cancels the presupposition with Beaver and Krahmer's
  assertion operator, so it negates `fun w ↦ (p w).assert`.
* The model (7) of Appendix 2 lists no belief worlds for the higher subject. The frame here adds
  one, at which the lower subject is opinionated, so that the projected presupposition is not
  vacuous.
* *No one thinks* is the negated Weak Kleene existential `Trivalent.existsWeak` over the subtype of
  people, which projects the excluded middle universally, and negated *know* is the complement of
  `Presupposition.factive`.
* The complement in the NPI's clause is presuppositionless, a set of worlds, except under *it's not
  true that*. There it is two-dimensional, and the anti-additivity of the environment is stated with
  `ConventionalImplicature.TwoDim.orFilter` as the disjunction of complements.

## TODO

* The paper defines the function of an environment from the sentence: replace the item by a variable
  in a constituent and abstract over it, (56). Here each environment is given its function directly,
  and the constituent and the abstraction are not represented.
* The Romance n-words of A.3 are not formalized.

## References

* [gajewski-2007]
* [bartsch-1973]
* [zwarts-1998]
* [von-fintel-1999]
* [horn-1978]
* [karttunen-peters-1979]
* [heim-1983]
* [heim-1992]
* [beaver-krahmer-2001]
-/

@[expose] public section

namespace Gajewski2007

open ModalLogic Presupposition ConventionalImplicature PolarityItem NegRaising SetRel

variable {W : Type*}

variable {R H : SetRel W W} {w : W}

/-! ### The environments EVERY(NOT(_)) and NOT(EVERY(_)) ((48)–(56)) -/

/-- The EVERY of (92) and (110) is universal quantification with existential import over the
successors of a world, as a function on propositions. -/
def every (R : SetRel W W) (s : Set W) : Set W := R.dom ∩ R.core s

@[simp] theorem mem_every {s : Set W} :
    w ∈ every R s ↔ (∃ u, w ~[R] u) ∧ ∀ ⦃u⦄, w ~[R] u → u ∈ s := .rfl

theorem every_inter (R : SetRel W W) (p q : Set W) : every R (p ∩ q) = every R p ∩ every R q := by
  rw [every, every, every, core_inter, Set.inter_inter_distrib_left]

@[simp] theorem every_empty (R : SetRel W W) : every R ∅ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, hu⟩, h⟩ ↦ h hu

-- (92a)
theorem isAntiAdditive_every {V : Type*} {g : Set V → Set W}
    (hg : Negation.HasStrength g .antiAdditive) :
    Negation.HasStrength (every R ∘ g) .antiAdditive :=
  hg.map_inf_comp (every_inter R)

-- (2)
theorem not_compl_core_subset :
    ¬ ∀ (W : Type) (R : SetRel W W) (p : Set W), (R.core p)ᶜ ⊆ R.core pᶜ :=
  fun h ↦ h Bool .univ {true} (fun hb ↦ by simpa using @hb false trivial)
    (Set.mem_univ (true, true)) rfl

-- (51b), (53), (65)
theorem not_isAntiAdditive_compl_core :
    ¬ Negation.HasStrength (fun p : Set Bool ↦ (SetRel.core (.univ : SetRel Bool Bool) p)ᶜ)
      .antiAdditive := by
  rw [Negation.hasStrength_antiAdditive_iff_mem]
  intro h
  refine (h {true} {false} true).2 ⟨fun hb ↦ by simpa using @hb false trivial,
    fun hb ↦ by simpa using @hb true trivial⟩ fun v _ ↦ ?_
  cases v <;> simp

/-! ### Negated neg-raising predicates ((57)–(65))

The neg-raising predicate (59) is `NegRaising.box`. Its negation (60) is true exactly where
the predicate holds of the negated complement (61), `NegRaising.posExt_negation`, which is
EVERY(NOT(_)), and so it is anti-additive ((62)–(64)),
`NegRaising.posExt_negation_sup`. -/

-- (61)
theorem posExt_negation_eq_every (R H : SetRel W W) (p : Set W) :
    Trivalent.posExt (negation R H p) = every R pᶜ :=
  posExt_negation R H p

-- (1)
theorem posExt_negation_subset (R H : SetRel W W) (p : Set W) :
    Trivalent.posExt (negation R H p) ⊆ R.core pᶜ :=
  (posExt_negation R H p).trans_subset Set.inter_subset_right

open Classical in
/-- A neg-raising predicate under stressed negation, where the assertion operator cancels the
excluded middle (fn. 7 (ii)). -/
noncomputable def notNRStressed (R : SetRel W W) (p : Set W) : W → Trivalent := fun w ↦
  (box R R (fun u ↦ Trivalent.ofProp (u ∈ p)) w).assertᶜ

-- §2.1.3
theorem posExt_notNRStressed (R : SetRel W W) (p : Set W) :
    Trivalent.posExt (notNRStressed R p) = (R.core p)ᶜ := by
  ext w
  simp only [notNRStressed, box, Trivalent.mem_posExt, Trivalent.compl_eq_true_iff,
    Trivalent.assert_eq_false_iff, Trivalent.condEvent_eq_true_iff,
    Trivalent.ofProp_eq_true_iff, ne_eq, Trivalent.ofProp_ne_undefined, not_false_eq_true, Box,
    implies_true, true_and, not_and, Set.mem_compl_iff, mem_core]
  exact ⟨fun h hall ↦ h (.inl hall) hall, fun h _ ↦ h⟩

/-- Negated *know*, a factive universal without neg-raising. -/
noncomputable def notKnow (R : SetRel W W) (p : Set W) : W → Trivalent :=
  (factive (Box R) (· ∈ p))ᶜ

-- (58b)
theorem not_isAntiAdditive_posExt_notKnow :
    ¬ Negation.HasStrength (fun p : Set (Fin 3) ↦ Trivalent.posExt (notKnow .univ p))
      .antiAdditive := by
  rw [Negation.hasStrength_antiAdditive_iff_mem]
  intro h
  have := (h {0, 1} {0, 2} 0).2
  simp only [notKnow, Trivalent.mem_posExt, Pi.compl_apply, Trivalent.compl_eq_true_iff,
    factive_eq_false_iff, Box, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union] at this
  revert this
  decide

/-! ### *It's not true that* (Appendix to §2) -/

/-- (76): *It's not true that p*, where *true* asserts both contents of its complement. -/
noncomputable def notTrue (p : TwoDim W (W → Prop)) : Set W := (Trivalent.posExt p.toTrivalent)ᶜ

-- (81)
theorem notTrue_orFilter_subset (p q : TwoDim W (W → Prop)) :
    notTrue (p.orFilter q) ⊆ notTrue p ∩ notTrue q := by
  intro w
  simp only [notTrue, Set.mem_compl_iff, Trivalent.mem_posExt, Set.mem_inter_iff,
    TwoDim.toTrivalent_orFilter_eq_true_iff]
  tauto

/-- The inference from two complements to their disjunction holds under *it's not true that* if and
only if no world makes both assertions true and both presuppositions false. -/
theorem notTrue_inter_subset_iff (p q : TwoDim W (W → Prop)) :
    notTrue p ∩ notTrue q ⊆ notTrue (p.orFilter q) ↔
      ∀ w, p.atIssue w ∧ q.atIssue w → p.notAtIssue w ∨ q.notAtIssue w := by
  refine forall_congr' fun w ↦ ?_
  simp only [notTrue, Set.mem_compl_iff, Trivalent.mem_posExt, Set.mem_inter_iff,
    TwoDim.toTrivalent_orFilter_eq_true_iff]
  simp only [TwoDim.toTrivalent_eq_true_iff]
  tauto

-- (79)
theorem not_notTrue_inter_subset [Nonempty W] :
    ¬ ∀ p q : TwoDim W (W → Prop), notTrue p ∩ notTrue q ⊆ notTrue (p.orFilter q) := by
  obtain ⟨w⟩ := ‹Nonempty W›
  intro h
  simpa using (notTrue_inter_subset_iff _ _).1 (h (.mk ⊤ ⊥) (.mk ⊤ ⊥)) w

-- *It's not true that* would be anti-additive with the Strong Kleene disjunction.
theorem compl_posExt_sup (p q : W → Trivalent) :
    (Trivalent.posExt (p ⊔ q))ᶜ = (Trivalent.posExt p)ᶜ ∩ (Trivalent.posExt q)ᶜ := by
  ext w
  simp

/-! ### Negative quantifiers (§3.1) -/

open Classical in
/-- *No one thinks p* (83) has the excluded middle projecting universally from the scope of the
quantifier ([heim-1983]). -/
noncomputable def noOneNR {E : Type*} (O : Set E) (B : E → SetRel W W) (p : Set W) :
    W → Trivalent := fun w ↦
  (Trivalent.existsWeak fun x : O ↦ box (B x) (B x) (fun u ↦ Trivalent.ofProp (u ∈ p)) w)ᶜ

-- (87), (89)
theorem posExt_noOneNR {E : Type*} (O : Set E) (B : E → SetRel W W) (p : Set W) :
    Trivalent.posExt (noOneNR O B p) = ⋂ x ∈ O, every (B x) pᶜ := by
  ext w
  simp [noOneNR, box_eq_false_iff, Box]

-- (90)
theorem isAntiAdditive_posExt_noOneNR {E : Type*} (O : Set E) (B : E → SetRel W W) :
    Negation.HasStrength (fun p ↦ Trivalent.posExt (noOneNR O B p)) .antiAdditive := by
  rw [show (fun p ↦ Trivalent.posExt (noOneNR O B p)) = fun p ↦ ⋂ x ∈ O, every (B x) pᶜ from
    funext (posExt_noOneNR O B)]
  exact Negation.hasStrength_antiAdditive_iInf fun _ ↦
    Negation.hasStrength_antiAdditive_iInf fun _ ↦
    isAntiAdditive_every (Negation.hasStrength_compl _)

/-! ### Stacked neg-raising predicates (§3.2–3.3, Appendix 2) -/

open Classical in
/-- Negation over a neg-raising predicate over another. -/
noncomputable def notStack (R₁ H₁ R₂ H₂ : SetRel W W) (p : Set W) : W → Trivalent :=
  (box R₁ H₁ (box R₂ H₂ fun u ↦ Trivalent.ofProp (u ∈ p)))ᶜ

open Classical in
-- (107), (110), Appendix 2, (9), (13)
theorem posExt_notStack_self (R₁ R₂ H₂ : SetRel W W) (p : Set W) :
    Trivalent.posExt (notStack R₁ R₁ R₂ H₂ p) = every R₁ (every R₂ pᶜ) := by
  ext w
  have h u : box R₂ H₂ (fun u ↦ Trivalent.ofProp (u ∈ p)) u = .false ↔ u ∈ every R₂ pᶜ := by
    rw [← posExt_negation_eq_every R₂ H₂]
    simp [negation]
  simp only [notStack, Trivalent.mem_posExt, Pi.compl_apply, Trivalent.compl_eq_true_iff,
    box_self_eq_false_iff, h, mem_every, Box]

-- (95)
theorem posExt_notStack_self_subset (R₁ R₂ H₂ : SetRel W W) (p : Set W) :
    Trivalent.posExt (notStack R₁ R₁ R₂ H₂ p) ⊆ R₁.core (R₂.core pᶜ) :=
  (posExt_notStack_self R₁ R₂ H₂ p).trans_subset fun _ hw _ hu ↦ (hw.2 hu).2

-- (97a)
theorem isAntiAdditive_posExt_notStack_self (R₁ R₂ H₂ : SetRel W W) :
    Negation.HasStrength (fun p ↦ Trivalent.posExt (notStack R₁ R₁ R₂ H₂ p)) .antiAdditive := by
  rw [show (fun p ↦ Trivalent.posExt (notStack R₁ R₁ R₂ H₂ p)) = every R₁ ∘ (every R₂ ∘ compl) from
    funext (posExt_notStack_self R₁ R₂ H₂)]
  exact isAntiAdditive_every (isAntiAdditive_every (Negation.hasStrength_compl _))

-- (111), (113), Appendix 2, (3)
theorem posExt_notStack (R₁ H₁ R₂ : SetRel W W) (p : Set W) :
    Trivalent.posExt (notStack R₁ H₁ R₂ R₂ p) =
      H₁.core (R₂.core p ∪ R₂.core pᶜ) ∩ every R₁ (R₂.core p)ᶜ := by
  ext w
  simp only [notStack, Trivalent.mem_posExt, Pi.compl_apply, Trivalent.compl_eq_true_iff,
    box_eq_false_iff, Set.mem_inter_iff, mem_every, mem_core, Set.mem_union, Set.mem_compl_iff]
  simp only [ne_eq, box, Trivalent.condEvent_eq_undefined_iff, Trivalent.condEvent_eq_true_iff,
    Trivalent.ofProp_eq_true_iff, Trivalent.ofProp_ne_undefined, not_false_eq_true, Box,
    implies_true, true_and, not_not, not_and]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun u _ ↦
    ⟨fun h hall ↦ h (.inl hall) hall, fun h _ ↦ h⟩

/-! The model (7) of Appendix 2 for *c doesn't want a to believe that p*. The evaluation world is
`0`, c's desire worlds are `1` and `2`, a believes `3` and `4` possible at `1` and `5` and `6` at
`2`, and `p` holds at `3` and `5`, `q` at `4` and `6`. World `7` is a belief world of c at which a
is opinionated. -/

/-- c's desire alternatives (7a). -/
abbrev desC : SetRel (Fin 8) (Fin 8) := {x | x.1 = 0 ∧ (x.2 = 1 ∨ x.2 = 2)}

/-- c's belief alternatives. -/
abbrev belC : SetRel (Fin 8) (Fin 8) := {x | x.1 = 0 ∧ x.2 = 7}

/-- a's belief alternatives (7b). -/
abbrev belA : SetRel (Fin 8) (Fin 8) :=
  {x | (x.1 = 1 ∧ (x.2 = 3 ∨ x.2 = 4)) ∨ (x.1 = 2 ∧ (x.2 = 5 ∨ x.2 = 6)) ∨ (x.1 = 7 ∧ x.2 = 7)}

-- In each of c's desire worlds a has a belief world outside the proposition.
private theorem mem_posExt_notStack_iff (s : Set (Fin 8)) :
    0 ∈ Trivalent.posExt (notStack desC belC belA belA s) ↔
      (3 ∉ s ∨ 4 ∉ s) ∧ (5 ∉ s ∨ 6 ∉ s) := by
  rw [posExt_notStack]
  simp [em]

-- (96), (114)
theorem not_posExt_notStack_subset :
    ¬ Trivalent.posExt (notStack desC belC belA belA {3, 5}) ⊆ desC.core (belA.core {3, 5}ᶜ) :=
  fun h ↦ h ((mem_posExt_notStack_iff _).2 ⟨.inr (by simp), .inr (by simp)⟩)
    (show (0, 1) ∈ desC from ⟨rfl, .inl rfl⟩) (show (1, 3) ∈ belA from .inl ⟨rfl, .inl rfl⟩)
    (Set.mem_insert 3 _)

/-- *Not want think* is not anti-additive ((97b), Appendix 2 (6)–(8)): c wants a not to believe
`p` and not to believe `q`, while a believes `p ∨ q` in each of c's desire worlds. -/
theorem not_isAntiAdditive_posExt_notStack :
    ¬ Negation.HasStrength (fun p ↦ Trivalent.posExt (notStack desC belC belA belA p))
      .antiAdditive := by
  rw [Negation.hasStrength_antiAdditive_iff_mem]
  intro h
  have := (mem_posExt_notStack_iff _).1 ((h {3, 5} {4, 6} 0).2
    ⟨(mem_posExt_notStack_iff _).2 ⟨.inr (by simp), .inr (by simp)⟩,
      (mem_posExt_notStack_iff _).2 ⟨.inl (by simp), .inl (by simp)⟩⟩)
  simp at this

/-! ### The environments as licensers

Each environment of the paper is a licenser of the library's licensing theory. A presupposing
licenser holds a strength of negation on its truth sets, which is the standard entailment that
Appendix 1 argues for. -/

/-- The beliefs of each of a nonempty set of people. -/
structure People where
  /-- The worlds. -/
  W : Type
  /-- The individuals. -/
  E : Type
  /-- The people. -/
  O : Set E
  /-- The belief alternatives of each individual. -/
  B : E → SetRel W W
  nonempty : O.Nonempty

/-- Two stacked neg-raising predicates, of which one is doxastic and the other projects the
presupposition of its complement into its subject's beliefs. -/
structure Stack where
  /-- The worlds. -/
  W : Type
  /-- The modal base of the higher predicate. -/
  upper : SetRel W W
  /-- The modal base of the lower predicate. -/
  lower : SetRel W W
  /-- The belief alternatives of the subject of the predicate that is not doxastic. -/
  beliefs : SetRel W W

/-- The environments in which the paper places a strict NPI. -/
inductive Environment
  /-- Sentential negation, (12b). -/
  | negation
  /-- A negated neg-raising predicate, as in *doesn't think*, (15). -/
  | notThink
  /-- *Only DP*, (123). -/
  | onlyDP
  /-- An adversative, (126). -/
  | adversative
  /-- The antecedent of a conditional, (127). -/
  | conditional
  /-- The relative clause of a superlative, (132). -/
  | superlative
  /-- No licenser, (12a), (13a). -/
  | positive
  /-- NOT(SOME(_)), as in *not a single*, *not allowed*, *can't*, and *not possible*. -/
  | notSome
  /-- NOT(EVERY(_)), as in *not every*, *didn't claim*, *not required*, and *not certain*. -/
  | notEvery
  /-- A neg-raising predicate under stressed negation, fn. 7 (ii). -/
  | notThinkStressed
  /-- Negated *know*, (58b). -/
  | notKnow
  /-- The negation of *true* or *the case*, (75). -/
  | notTrue
  /-- A negative quantifier over a neg-raising predicate, (83). -/
  | noOneThinks
  /-- A negated doxastic neg-raising predicate over another, as in *don't believe … wanted*. -/
  | notThinkWant
  /-- A negated bouletic or deontic neg-raising predicate over a doxastic one, as in *don't want …
  believe* and *shouldn't think*. -/
  | notWantThink
  deriving DecidableEq, Repr

/-- The environment is anti-additive with respect to the position of the item, (55) and (56): what
it says, as a function of what stands in that position, is anti-additive in every model, a
presupposition being counted with what is said. NOT(SOME(_)) is the scope of *nobody* and
NOT(EVERY(_)) the complement of *doubt*, over individuals or accessible worlds alike (48). The
position under *true* ranges over complements with presuppositions, (78). -/
def Environment.AntiAdditive : Environment → Prop
  | .negation => ∀ α : Type,
      Negation.HasStrength (compl : (α → Prop) → α → Prop) .antiAdditive
  | .notThink => ∀ (W : Type) (R H : SetRel W W), Negation.HasStrength
      (fun p ↦ Trivalent.posExt (NegRaising.negation R H p)) .antiAdditive
  | .onlyDP => ∀ (ι W : Type) (x : ι), Negation.HasStrength
      (fun P : ι → Set W ↦ Trivalent.posExt (Focus.only (· = ·) Set.univ P x)) .antiAdditive
  | .adversative => ∀ (W : Type) (dox base : W → Set W) (g : W → Set (Set W)),
      Negation.HasStrength
        (fun p ↦ Trivalent.posExt (Desire.BestWorlds.regret dox base g p)) .antiAdditive
  | .conditional => ∀ (I W : Type) (horizon : I → Set W) (q : Set W), Negation.HasStrength
      (fun p ↦ Trivalent.posExt (Conditional.horizonCounterfactual horizon p q)) .antiAdditive
  | .superlative => ∀ (E D W : Type) [LinearOrder D] (μ : E → D) (x : E), Negation.HasStrength
      (fun C ↦ Trivalent.posExt (trivalentSuperlative (fun _ : W ↦ Set.Iic ∘ μ) C x)) .antiAdditive
  | .positive => Negation.HasStrength (id : Prop → Prop) .antiAdditive
  | .notSome => ∀ (ι : Type) (A : Set ι),
      Negation.HasStrength (Quantifier.Det.no A) .antiAdditive
  | .notEvery => ∀ (W : Type) (R : SetRel W W) (w : W),
      Negation.HasStrength (Clause.Embedding.doubtVerb R w) .antiAdditive
  | .notThinkStressed => ∀ (W : Type) (R : SetRel W W), Negation.HasStrength
      (fun x ↦ Trivalent.posExt (notNRStressed R x)) .antiAdditive
  | .notKnow => ∀ (W : Type) (R : SetRel W W), Negation.HasStrength
      (fun x ↦ Trivalent.posExt (Gajewski2007.notKnow R x)) .antiAdditive
  | .notTrue => ∀ (W : Type) (p q : TwoDim W (W → Prop)),
      Gajewski2007.notTrue (p.orFilter q) = Gajewski2007.notTrue p ∩ Gajewski2007.notTrue q
  | .noOneThinks => ∀ p : People, Negation.HasStrength
      (fun x ↦ Trivalent.posExt (noOneNR p.O p.B x)) .antiAdditive
  | .notThinkWant => ∀ p : Stack, Negation.HasStrength
      (fun x ↦ Trivalent.posExt (notStack p.upper p.upper p.lower p.beliefs x)) .antiAdditive
  | .notWantThink => ∀ p : Stack, Negation.HasStrength
      (fun x ↦ Trivalent.posExt (notStack p.upper p.beliefs p.lower p.lower x)) .antiAdditive

theorem not_antitone_posExt_antecedent :
    ¬ Antitone fun p : Set Unit ↦ Trivalent.posExt
      (Conditional.horizonCounterfactual (fun _ : Unit ↦ .univ) p .univ) :=
  Conditional.not_antitone_posExt_horizonCounterfactual (i := ()) ⟨(), by simp⟩

theorem not_antitone_posExt_superlative :
    ¬ Antitone fun C ↦ Trivalent.posExt
      (trivalentSuperlative (fun _ : Unit ↦ Set.Iic ∘ fun _ : Unit ↦ (0 : ℕ)) C ()) :=
  not_antitone_posExt_trivalentSuperlative (w := ()) ⟨0, le_refl (0 : ℕ)⟩

theorem antiAdditive_noOneThinks : Environment.noOneThinks.AntiAdditive :=
  fun p ↦ isAntiAdditive_posExt_noOneNR p.O p.B

theorem antiAdditive_notThinkWant : Environment.notThinkWant.AntiAdditive :=
  fun p ↦ isAntiAdditive_posExt_notStack_self p.upper p.lower p.beliefs

theorem not_antiAdditive_notThinkStressed : ¬ Environment.notThinkStressed.AntiAdditive :=
  fun h ↦ absurd (h Bool .univ)
    (by simpa only [posExt_notNRStressed] using not_isAntiAdditive_compl_core)

theorem not_antiAdditive_notKnow : ¬ Environment.notKnow.AntiAdditive :=
  fun h ↦ not_isAntiAdditive_posExt_notKnow (h (Fin 3) .univ)

theorem not_antiAdditive_notTrue : ¬ Environment.notTrue.AntiAdditive :=
  fun h ↦ not_notTrue_inter_subset (W := Unit) fun p q ↦ (h Unit p q).ge

theorem not_antiAdditive_notWantThink : ¬ Environment.notWantThink.AntiAdditive :=
  fun h ↦ not_isAntiAdditive_posExt_notStack (h ⟨Fin 8, desC, belA, belC⟩)

instance (e : Environment) : Decidable e.AntiAdditive :=
  match e with
  | .negation => isTrue fun _ ↦ Negation.hasStrength_compl .antiAdditive
  | .notThink => isTrue (NegRaising.hasStrength_posExt_negation_iff.2 le_rfl)
  | .onlyDP => isFalse fun h ↦
      Focus.not_antitone_posExt_only_eq ((h Bool Unit true).of_le bot_le)
  | .adversative => isFalse fun h ↦
      Desire.BestWorlds.not_antitone_posExt_regret ((h Bool _ _ _).of_le bot_le)
  | .conditional => isFalse fun h ↦ not_antitone_posExt_antecedent
      ((h Unit Unit (fun _ ↦ .univ) .univ).of_le bot_le)
  | .superlative => isFalse fun h ↦ not_antitone_posExt_superlative
      ((h Unit ℕ Unit (fun _ ↦ 0) ()).of_le bot_le)
  | .positive => isFalse fun h ↦ by simpa using h True False
  | .notSome => isTrue (Quantifier.Det.hasStrength_no_iff.2 le_rfl)
  | .notEvery => isFalse fun h ↦
      absurd (Clause.Embedding.hasStrength_doubtVerb_iff.1 h) (by decide)
  | .notThinkStressed => isFalse not_antiAdditive_notThinkStressed
  | .notKnow => isFalse not_antiAdditive_notKnow
  | .notTrue => isFalse not_antiAdditive_notTrue
  | .noOneThinks => isTrue antiAdditive_noOneThinks
  | .notThinkWant => isTrue antiAdditive_notThinkWant
  | .notWantThink => isFalse not_antiAdditive_notWantThink

/-! ### The paper's judgments -/

open Examples

/-- A link from an example to the lexical entry of its strict NPI and to the environment in which
the item stands. -/
structure Link where
  /-- The polarity item. -/
  item : PolarityItem
  /-- The environment of the item. -/
  environment : Environment

open English.PolarityItems in
/-- The links of the examples. Stress cancels neg-raising in fn. 7 (ii), *claim* and *know* do not
neg-raise, and in (98)–(99) *should* and *ought* take the place of *want*. -/
def links : List (Datum × Link) :=
  [(ex_12a, ⟨until_, .positive⟩), (ex_12b, ⟨until_, .negation⟩),
    (ex_13a, ⟨inYears, .positive⟩), (ex_13b, ⟨inYears, .negation⟩),
    (ex_14a, ⟨until_, .notEvery⟩), (ex_14b, ⟨inYears, .notEvery⟩),
    (ex_15a, ⟨until_, .notThink⟩),
    (ex_15b, ⟨inYears, .notThink⟩),
    (ex_54a, ⟨inYears, .notSome⟩), (ex_54b, ⟨inYears, .notEvery⟩),
    (ex_57, ⟨until_, .notThink⟩),
    (ex_58a, ⟨inYears, .notThink⟩), (ex_58b, ⟨inYears, .notKnow⟩),
    (ex_68a, ⟨until_, .notEvery⟩), (ex_68b, ⟨until_, .notSome⟩),
    (ex_69a, ⟨inYears, .notEvery⟩), (ex_69b, ⟨inYears, .notSome⟩),
    (ex_71a, ⟨inYears, .notSome⟩), (ex_71b, ⟨inYears, .notSome⟩),
    (ex_72a, ⟨inYears, .notEvery⟩), (ex_72b, ⟨inYears, .notEvery⟩),
    (ex_73, ⟨inYears, .notEvery⟩), (ex_74, ⟨inYears, .notSome⟩),
    (ex_75a, ⟨inWeeks, .notTrue⟩), (ex_75b, ⟨until_, .notTrue⟩),
    (ex_83, ⟨until_, .noOneThinks⟩),
    (ex_97a, ⟨until_, .notThinkWant⟩), (ex_97b, ⟨until_, .notWantThink⟩),
    (ex_98a, ⟨until_, .notThinkWant⟩), (ex_98b, ⟨until_, .notWantThink⟩),
    (ex_99a, ⟨until_, .notThinkWant⟩), (ex_99b, ⟨until_, .notWantThink⟩),
    (ex_123a, ⟨until_, .onlyDP⟩), (ex_123b, ⟨inYears, .onlyDP⟩),
    (ex_123c, ⟨either, .onlyDP⟩),
    (ex_126a, ⟨until_, .adversative⟩), (ex_126b, ⟨inYears, .adversative⟩),
    (ex_127a, ⟨until_, .conditional⟩),
    (ex_127b, ⟨inYears, .conditional⟩),
    (ex_132a, ⟨inYears, .superlative⟩), (ex_132b, ⟨until_, .superlative⟩),
    (fn7ii, ⟨inYears, .notThinkStressed⟩)]

-- Every example is linked, and the words of each link's item occur in its example in order, so
-- a link to the wrong item fails; *in years* is printed around a numeral, as *in at least 2
-- years*.
theorem links_attested :
    links.map (·.1) = Examples.all ∧ ∀ p ∈ links,
      (Gloss.tokens p.2.item.form).Sublist (Gloss.tokens p.1.primaryText) := by
  decide +kernel

private theorem links_admits :
    ∀ p ∈ links, p.2.environment ≠ .superlative → p.1 ≠ ex_74 →
      (p.1.judgment = .acceptable ↔ p.2.environment.AntiAdditive) := by
  decide +kernel

/-- The licenser of each example's environment admits the class of strict NPIs, which require
anti-additive strength, exactly when the paper judges the example acceptable (55), the
superlatives of (132) and the finite clause boundary of (74) aside. -/
theorem judgments_predicted :
    ∀ p ∈ links, p.2.environment ≠ .superlative → p.1 ≠ ex_74 →
      (p.1.judgment = .acceptable ↔ p.2.environment.AntiAdditive) :=
  links_admits

/-- Strict NPIs are acceptable in superlative relative clauses, which are Strawson downward
entailing and not anti-additive, the exception the paper leaves open (132). -/
theorem superlative_exception :
    ∀ p ∈ links, p.2.environment = .superlative →
      p.1.judgment = .acceptable ∧
        (∀ (E D W : Type) [LinearOrder D] (μ : E → D) (x : E), StrawsonAntitone
          fun C ↦ trivalentSuperlative (fun _ : W ↦ Set.Iic ∘ μ) C x) ∧
        ¬ p.2.environment.AntiAdditive := by
  have h : ∀ p ∈ links, p.2.environment = .superlative →
      p.1.judgment = .acceptable ∧ ¬ p.2.environment.AntiAdditive := by
    decide +kernel
  exact fun p hp he ↦ ⟨(h p hp he).1,
    fun _ _ _ _ _ ↦ strawsonAntitone_trivalentSuperlative _, (h p hp he).2⟩

/-- *Only DP*, adversatives, conditional antecedents, and superlatives are anti-additive modulo
presupposition and not downward entailing outright. Strict NPIs are out under the first three,
(123), (126), and (127), so Strawson anti-additivity does not license them, and acceptable in a
superlative, (132). -/
theorem strawsonAntiAdditive_rows :
    ((∀ (ι W : Type) (x : ι), StrawsonAntiAdditive
          fun P : ι → Set W ↦ Focus.only (· = ·) Set.univ P x) ∧
      (∀ (W : Type) (dox base : W → Set W) (g : W → Set (Set W)),
        StrawsonAntiAdditive (Desire.BestWorlds.regret dox base g)) ∧
      (∀ (I W : Type) (horizon : I → Set W) (q : Set W),
        StrawsonAntiAdditive (Conditional.horizonCounterfactual horizon · q)) ∧
      ∀ (E D W : Type) [LinearOrder D] (μ : E → D) (x : E),
        StrawsonAntiAdditive fun C ↦ trivalentSuperlative (fun _ : W ↦ Set.Iic ∘ μ) C x) ∧
    ((¬ ∀ (ι W : Type) (x : ι), Antitone
          fun P : ι → Set W ↦ Trivalent.posExt (Focus.only (· = ·) Set.univ P x)) ∧
      (¬ ∀ (W : Type) (dox base : W → Set W) (g : W → Set (Set W)),
        Antitone fun p ↦ Trivalent.posExt (Desire.BestWorlds.regret dox base g p)) ∧
      (¬ ∀ (I W : Type) (horizon : I → Set W) (q : Set W),
        Antitone fun p ↦ Trivalent.posExt (Conditional.horizonCounterfactual horizon p q)) ∧
      ¬ ∀ (E D W : Type) [LinearOrder D] (μ : E → D) (x : E),
        Antitone fun C ↦ Trivalent.posExt (trivalentSuperlative (fun _ : W ↦ Set.Iic ∘ μ) C x)) ∧
    ∀ p ∈ links, ∀ e ∈ [Environment.onlyDP, .adversative, .conditional, .superlative],
      p.2.environment = e → (p.1.judgment = .acceptable ↔ e = .superlative) :=
  ⟨⟨fun _ _ ↦ Focus.strawsonAntiAdditive_only_eq,
      fun _ ↦ Desire.BestWorlds.strawsonAntiAdditive_regret,
      fun _ _ ↦ Conditional.strawsonAntiAdditive_horizonCounterfactual,
      fun _ _ _ _ μ x ↦ strawsonAntiAdditive_trivalentSuperlative_Iic x μ⟩,
    ⟨fun h ↦ Focus.not_antitone_posExt_only_eq (h Bool Unit true),
      fun h ↦ Desire.BestWorlds.not_antitone_posExt_regret (h Bool _ _ _),
      fun h ↦ not_antitone_posExt_antecedent (h Unit Unit _ _),
      fun h ↦ not_antitone_posExt_superlative (h Unit ℕ Unit _ ())⟩,
    by decide +kernel⟩

-- (74), (73)
theorem finite_boundary :
    ex_74.judgment = .questionable ∧ Environment.notSome.AntiAdditive := by
  decide +kernel

end Gajewski2007
