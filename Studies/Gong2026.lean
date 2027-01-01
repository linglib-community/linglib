module

public import Linglib.Data.Examples.Gong2026
public import Linglib.Syntax.Command.Closeness
public import Linglib.Syntax.Minimalist.Probe.Basic
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Copy

/-!
# Gong (2026): Two types of long-distance scrambling in Khalkha Mongolian

Khalkha Mongolian scrambles phrases out of finite complement clauses, to the front of the matrix
clause. A phrase that is not a *wh*-phrase may leave an embedded question. A *wh*-phrase may leave
one only if it is an argument, so *where* cannot be scrambled out of *The students asked where
Chinggis Khan was buried*. The paper concludes that the language has two movements, *ordinary* and
*wh* long-distance scrambling (LDS).

Each movement is driven by a feature of a head in the periphery of the clause. Features fall into
classes, and a phrase cannot move for a feature across a phrase that has a feature of the same class
or of a subclass. This is the featural version of Relativized Minimality. In an embedded question a
null operator is in the specifier of the question particle. Its feature belongs to a subclass of the
A′ features, as *wh* does not, so it intervenes in movement for *wh*. It does not intervene in
movement for the scrambling feature, whose class is independent. The goal of a probe is the closest
position with a feature of the class of the probe, and it is the phrase that is to move unless the
class of the probe includes the operators and the clause is a question.

The two movements also land in different specifiers, ordinary LDS in that of Asp and *wh* LDS in
that of a higher head *F*. In a relative clause the relative operator is in the specifier of *F*,
and a genitive subject in that of Asp. Hence a *wh*-phrase never lands in a relative clause, and
another phrase lands there only if the subject is nominative. With these assumptions the model gives
the judgments of the paper's examples.

A scrambled *wh*-phrase takes scope in the clause it has left. Following Saito, the copies of a
phrase do not have the same features, as each feature survives only where it is valued or selected.
A phrase is pronounced at its highest copy and bound as a variable at its lowest. Scope belongs to
the null operator, which scrambling does not move. In English and Japanese, where the *wh*-phrase
may itself be an operator, its operator feature survives at the highest copy or at one between.

## Implementation notes

* The paper does not derive why arguments escape the intervention of an operator, nor why no
  movement leaves an adjunct clause or a complex noun phrase. Both are assumed here. The
  trees do not tell arguments from adverbials, and place the phrase that moves next to the verb.
* An operator feature counts as an intervener only at the copy where it survives. The paper does not
  discuss the point, and the choice is ours. In a matrix question the null operator stops at the
  edge of the complement clause, between *F* and the *wh*-phrase. If that copy intervened, adverbial
  *wh*-phrases could not be scrambled out of declarative clauses either.
* A probe searches the tree as it is before the movement, so the intermediate landing site has no
  copy yet.
* The paper does not say where the feature of relativization is among the A′ features. It is put in
  the class of *wh*, and an operator would intervene if it were in the subclass too.
* A judgment of `?` or `??` counts as possible, as the paper treats it.

## TODO

* The improvement of a *wh*-phrase in an embedded question when there is another outside it.
* The Japanese questions with two question particles, and the account of them on which the
  *wh*-phrase is accompanied by a null operator.

## References

* [gong-2026]
* [saito-2003]
* [abels-2012b]
-/

@[expose] public section

namespace Gong2026

open Minimalist PhraseStructure Examples

/-! ### Features and their classes -/

/-- The features that a moving phrase carries. -/
inductive Feature
  /-- P, which is pronounced -/
  | phonetic
  /-- D, by which a phrase refers or is bound as a variable -/
  | referential
  /-- O*wh*, the feature of an operator -/
  | operator
  /-- *wh*, which drives movement and is not interpreted -/
  | wh
  /-- Σ, the scrambling feature, which drives movement and is not interpreted -/
  | scrambling
  /-- the feature that drives relativization -/
  | relative
  deriving DecidableEq, Fintype

/-- (66): the classes of the features that drive movement. -/
inductive FeatureClass
  /-- A′ -/
  | aBar
  /-- Op, the operators, a subclass of A′ -/
  | op
  /-- Σ -/
  | scrambling
  deriving DecidableEq, Fintype

/-- (66a): the operators are a subclass of A′, and Σ is independent of both. -/
instance : PartialOrder FeatureClass where
  le a b := a = b ∨ a = .op ∧ b = .aBar
  le_refl _ := .inl rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp
  le_antisymm a b := by cases a <;> cases b <;> simp

instance : DecidableLE FeatureClass := fun a b ↦
  inferInstanceAs (Decidable (a = b ∨ a = .op ∧ b = .aBar))

/-- (66b): the smallest class of a feature. -/
def Feature.featureClass : Feature → Option FeatureClass
  | .phonetic | .referential => none
  | .operator => some .op
  | .wh | .relative => some .aBar
  | .scrambling => some .scrambling

/-! ### The structures -/

/-- (33), (46): the heads of the clausal periphery, from the lowest to the highest. -/
inductive Head
  | asp
  | f
  | theme
  | force
  | comp

instance : LinearOrder Head :=
  LinearOrder.lift' Head.ctorIdx fun a b ↦ by cases a <;> cases b <;> simp [Head.ctorIdx]

/-- The items of the structures. -/
inductive Item
  /-- a phrase that is not a *wh*-phrase and may scramble -/
  | phrase
  /-- a *wh*-phrase of Khalkha, which is not an operator -/
  | whPhrase
  /-- a *wh*-phrase that is an operator, as in English -/
  | whOperator
  /-- the null operator of a question -/
  | nullOperator
  /-- what is relativized -/
  | relativeOperator
  /-- a phrase that plays no part -/
  | other
  /-- a verb -/
  | verb
  /-- a head of the periphery -/
  | head (h : Head)
  /-- Force with a question particle -/
  | q
  deriving DecidableEq

/-- The features of an item. -/
def Item.features : Item → Finset Feature
  | .phrase => {.phonetic, .referential, .scrambling}
  | .whPhrase => {.phonetic, .referential, .wh}
  | .whOperator => {.phonetic, .operator, .wh, .referential}
  | .nullOperator => {.operator}
  | .relativeOperator => {.relative}
  | _ => ∅

/-- The planar objects on the items. -/
abbrev Structure := PlanarSyntacticObject Item

/-- An item as a planar object. -/
abbrev leaf (i : Item) : Structure := FreeMagma.of i

/-- The phrase that a movement moves. -/
def mover : Movement → Item
  | .ordinary => .phrase
  | .wh => .whPhrase
  | .relative => .relativeOperator

/-- The head whose probe drives a movement, and in whose specifier the phrase lands. -/
def site : Movement → Head
  | .ordinary => .asp
  | .wh | .relative => .f

/-- The class of the feature that drives a movement. -/
def drivingClass : Movement → FeatureClass
  | .ordinary => .scrambling
  | .wh | .relative => .aBar

/-- The two complement clauses. -/
inductive Complement
  | declarative
  | interrogative
  deriving DecidableEq, Fintype

/-- The derivation before and after the movement out of the complement clause. -/
inductive Stage
  | before
  | after
  deriving DecidableEq, Fintype

/-- A phrase with a specifier that is filled by the movement. -/
def Stage.specifier : Stage → Structure → Structure → Structure
  | .before, _, s => s
  | .after, x, s => x * s

/-- The embedded verb phrase. The null operator of a question starts next to a *wh*-phrase, which
is the phrase that moves in *wh* LDS and another phrase otherwise. -/
def verbPhrase : Movement → Complement → Structure
  | .wh, _ => leaf .other * (leaf .nullOperator * (leaf .whPhrase * leaf .verb))
  | m, .interrogative =>
    leaf .nullOperator * (leaf .whPhrase * (leaf (mover m) * leaf .verb))
  | m, .declarative => leaf .other * (leaf (mover m) * leaf .verb)

/-- The complement clause. Its specifier is the intermediate landing site. The null operator is in
the specifier of the question particle, or at the edge on its way to the matrix clause. -/
def complementClause (s : Stage) (m : Movement) : Complement → Structure
  | .interrogative => s.specifier (leaf (mover m))
      ((leaf .nullOperator * (verbPhrase m .interrogative * leaf .q)) * leaf (.head .comp))
  | .declarative => s.specifier (leaf (mover m)) <| match m with
    | .wh => leaf .nullOperator * (verbPhrase m .declarative * leaf (.head .comp))
    | _ => verbPhrase m .declarative * leaf (.head .comp)

/-- (69), (71): the structure of a movement out of a complement clause. A *wh*-phrase from a
declarative takes scope in the matrix clause, which then has the question particle. -/
def clause (s : Stage) (m : Movement) (c : Complement) : Structure :=
  let vP := leaf .other * (complementClause s m c * leaf .verb)
  match m, c with
  | .ordinary, _ => s.specifier (leaf .phrase) (vP * leaf (.head .asp))
  | .wh, .declarative =>
    leaf .nullOperator *
      (s.specifier (leaf .whPhrase) (vP * leaf (.head .asp) * leaf (.head .f)) * leaf .q)
  | m, _ => s.specifier (leaf (mover m)) (vP * leaf (.head .asp) * leaf (.head .f))

/-! ### The features that survive at a copy -/

section Copies

variable (t : Structure)

/-- Two positions are sisters. -/
def Sisters (a b : t.toTree.Positions) : Prop :=
  PhraseStructure.CCommands a b ∧ PhraseStructure.CCommands b a

instance : DecidableRel (Sisters t) := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- A position is the specifier of a head, the sister of the mother of the head. -/
def IsSpecifier (h : Item) (p : t.toTree.Positions) : Prop :=
  ∃ k : t.toTree.Positions, t.termAt k = .leaf h ∧ Sisters t (Order.pred k) p

instance (h : Item) : DecidablePred (IsSpecifier t h) := fun _ ↦
  inferInstanceAs (Decidable (∃ _, _))

/-- A position is an argument position, the complement or the specifier of a verb. -/
def IsSelected (p : t.toTree.Positions) : Prop :=
  (∃ k : t.toTree.Positions, t.termAt k = .leaf .verb ∧ Sisters t k p) ∨ IsSpecifier t .verb p

instance : DecidablePred (IsSelected t) := fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The places where a feature is not deleted. The phonetic feature survives at the highest copy,
the referential feature where the phrase is selected, and the operator feature in the specifier of
a question particle. The features that drive movement are deleted everywhere. -/
def Survives (p : t.toTree.Positions) : Feature → Prop
  | .phonetic => ¬ t.IsLowerCopy PhraseStructure.CCommands p
  | .referential => IsSelected t p
  | .operator => IsSpecifier t .q p
  | .wh | .scrambling | .relative => False

instance (p : t.toTree.Positions) : DecidablePred (Survives t p) := fun f ↦ by
  cases f <;> unfold Survives <;> infer_instance

/-- The features of a planar object, which has none unless it is an item. -/
def features : Structure → Finset Feature
  | .of i => i.features
  | .mul _ _ => ∅

/-- The features that survive at a position. -/
def kept (p : t.toTree.Positions) : Finset Feature :=
  (features (t.planarTermAt p)).filter (Survives t p)

/-- (68b), (76b): a phrase scrambled out of a complement clause has three copies. It is pronounced
at the highest and keeps its referential feature at the lowest, and nothing is left of it
between. -/
theorem kept_scrambled {m : Movement} (hm : m ≠ .relative) (c : Complement) :
    ∃ x y z : (clause .after m c).toTree.Positions,
      (∀ p, (clause .after m c).termAt p = .leaf (mover m) ↔ p = x ∨ p = y ∨ p = z) ∧
        PhraseStructure.CCommands x y ∧ PhraseStructure.CCommands y z ∧
          kept _ x = {.phonetic} ∧ kept _ y = ∅ ∧ kept _ z = {.referential} := by
  cases m <;> cases c <;> first | exact absurd rfl hm | decide +kernel

/-- (64): *Who did John see?* -/
def english : Structure :=
  leaf .whOperator * (leaf .q * (leaf .other * (leaf .verb * leaf .whOperator)))

/-- (80b): the Japanese (77), where the *wh*-phrase is an operator and the question is embedded. -/
def japanese : Structure :=
  leaf .whOperator * (leaf .other * ((leaf .whOperator *
    ((leaf .other * (leaf .whOperator * leaf .verb)) * leaf .q)) * leaf .verb))

/-- (64): in English the *wh*-phrase is pronounced where it is an operator. -/
theorem kept_english :
    ∃ x y : english.toTree.Positions, english.termAt x = .leaf .whOperator ∧
      english.termAt y = .leaf .whOperator ∧ PhraseStructure.CCommands x y ∧
        kept _ x = {.phonetic, .operator} ∧ kept _ y = {.referential} := by
  decide +kernel

/-- (80b): in Japanese the *wh*-phrase is pronounced, is an operator, and is selected at three
different copies. -/
theorem kept_japanese :
    ∃ x y z : japanese.toTree.Positions, japanese.termAt x = .leaf .whOperator ∧
      japanese.termAt y = .leaf .whOperator ∧ japanese.termAt z = .leaf .whOperator ∧
        PhraseStructure.CCommands x y ∧ PhraseStructure.CCommands y z ∧
          kept _ x = {.phonetic} ∧ kept _ y = {.operator} ∧ kept _ z = {.referential} := by
  decide +kernel

end Copies

/-! ### Radical reconstruction -/

section Scope

variable (t : Structure)

/-- The position `o` of an operator binds the position `p` of a variable. -/
def Binds (o p : t.toTree.Positions) : Prop :=
  .operator ∈ kept t o ∧ .referential ∈ kept t p ∧ PhraseStructure.CCommands o p

instance : DecidableRel (Binds t) := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- (73), (76): *wh* LDS does not change what the operator of an embedded question binds, the
*wh*-phrase at the copy that is selected. -/
theorem binds_whPhrase (s : Stage) :
    ∃ o p, (clause s .wh .interrogative).termAt p = .leaf .whPhrase ∧
      Binds (clause s .wh .interrogative) o p := by
  cases s <;> decide +kernel

/-- (73): the scrambled *wh*-phrase is pronounced outside the scope of that operator. -/
theorem not_cCommands_pronounced (o p : (clause .after .wh .interrogative).toTree.Positions)
    (hp : (clause .after .wh .interrogative).termAt p = .leaf .whPhrase)
    (hP : .phonetic ∈ kept _ p) (ho : .operator ∈ kept _ o) :
    ¬ PhraseStructure.CCommands o p := by
  revert o p; decide +kernel

/-- (72): a *wh*-phrase that starts as the subject of the matrix clause, outside the question. -/
def matrixSubject : Structure :=
  leaf .whPhrase * (((leaf .nullOperator *
    ((leaf .other * (leaf .other * leaf .verb)) * leaf .q)) * leaf (.head .comp)) * leaf .verb)

/-- (72): no operator binds a *wh*-phrase that starts outside the question, though it is where the
scrambled phrase is pronounced. -/
theorem not_binds_matrixSubject :
    Example.ex_72.datum.judgment = .ungrammatical ∧
      (∃ p, matrixSubject.termAt p = .leaf .whPhrase ∧ .referential ∈ kept _ p) ∧
        ∀ o p, ¬ Binds matrixSubject o p := by
  decide +kernel

end Scope

/-! ### Relativized Minimality -/

section Minimality

variable (t : Structure)

/-- A position has a feature of a class or of one of its subclasses. An operator feature counts
only where it survives. -/
def Bears (c : FeatureClass) (p : t.toTree.Positions) : Prop :=
  ∃ f ∈ features (t.planarTermAt p), (∃ d ∈ f.featureClass, d ≤ c) ∧
    (f = .operator → Survives t p f)

instance (c : FeatureClass) : DecidablePred (Bears t c) := fun _ ↦
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- The positions that a head c-commands. -/
def domain (h : Item) : Set t.toTree.Positions :=
  {p | ∃ k, t.termAt k = .leaf h ∧ PhraseStructure.CCommands k p}

instance (h : Item) : DecidablePred (· ∈ domain t h) := fun _ ↦
  inferInstanceAs (Decidable (∃ _, _))

/-- The goal of a probe for a class of features is a position with a feature of the class that the
probe inspects when closeness is measured by c-command. -/
def IsGoal (h : Item) (c : FeatureClass) (p : t.toTree.Positions) : Prop :=
  p ∈ (Probe.relativized (Bears t c)).inspected (ancestors {p | IsBranching p}) (domain t h) ∧
    Bears t c p

variable {t}

theorem Bears.isMax {c : FeatureClass} {p : t.toTree.Positions} (h : Bears t c p) :
    IsMax p := by
  obtain ⟨f, hf, -⟩ := h
  rw [RoseTree.Positions.isMax_iff, ← PlanarSyntacticObject.toTree_planarTermAt]
  cases hp : t.planarTermAt p with
  | of i => rfl
  | mul a b => simp [hp, features] at hf

/-- (65): a goal is found if and only if no other goal intervenes. -/
theorem isGoal_iff {h : Item} {c : FeatureClass} {p : t.toTree.Positions} :
    IsGoal t h c p ↔ (p ∈ domain t h ∧ Bears t c p) ∧ ∀ b, b ∈ domain t h ∧ Bears t c b →
      ¬ (PhraseStructure.CCommands b p ∧ ¬ PhraseStructure.CCommands p b) :=
  Probe.mem_inspected_and_sat_iff.trans <|
    minimalFor_ancestors_iff (S := {p | p ∈ domain t h ∧ Bears t c p})
      fun _ ha _ _ hne hle ↦ hne (ha.2.isMax.eq_of_le hle)

instance (h : Item) (c : FeatureClass) : DecidablePred (IsGoal t h c) := fun _ ↦
  decidable_of_iff _ isGoal_iff.symm

end Minimality

/-- The probe that drives a movement finds the phrase that is to move. -/
def Attracts (m : Movement) (c : Complement) : Prop :=
  ∃ p, (clause .before m c).termAt p = .leaf (mover m) ∧
    IsGoal (clause .before m c) (.head (site m)) (drivingClass m) p

instance (m : Movement) (c : Complement) : Decidable (Attracts m c) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- (67), (70): the operator of a question intervenes exactly in the movements that are driven by
a class that includes the operators. -/
theorem attracts_iff (m : Movement) (c : Complement) :
    Attracts m c ↔ c = .interrogative → ¬ .op ≤ drivingClass m := by
  cases m <;> cases c <;> decide +kernel

/-- In a matrix question a copy of the null operator is between *F* and the *wh*-phrase of a
declarative complement clause, and its operator feature has not survived. -/
theorem exists_nullOperator_between :
    ∃ k o p, (clause .before .wh .declarative).termAt k = .leaf (.head .f) ∧
      (clause .before .wh .declarative).termAt o = .leaf .nullOperator ∧
        (clause .before .wh .declarative).termAt p = .leaf .whPhrase ∧
          PhraseStructure.CCommands k o ∧ PhraseStructure.CCommands o p ∧ kept _ o = ∅ := by
  decide +kernel

/-! ### Landing sites -/

/-- The specifiers that are free in a clause. A phrase before a thematic topic is in a higher
specifier and one after it in a lower one. A relative clause has neither ThemeP nor what is above
it, its operator is in the specifier of *F*, and a genitive subject is in the specifier of Asp. -/
def IsFree (h : Head) : Landing → Prop
  | .matrix => True
  | .aboveTopic => .theme < h
  | .belowTopic => h < .theme
  | .relativeNominative => h < .theme ∧ h ≠ .f
  | .relativeGenitive => h < .theme ∧ h ≠ .f ∧ h ≠ .asp

instance (h : Head) : DecidablePred (IsFree h) := fun l ↦ by
  cases l <;> unfold IsFree <;> infer_instance

/-- (50), (51), (54): only ordinary LDS can land in a relative clause, and only if the subject is
nominative. -/
theorem isFree_relative_iff (m : Movement) :
    (IsFree (site m) .relativeNominative ↔ m = .ordinary) ∧
      ¬ IsFree (site m) .relativeGenitive := by
  cases m <;> decide

/-! ### The judgments -/

/-- The complement clause that a movement leaves, if it does not leave a strong island. -/
def complement : Domain → Option Complement
  | .declarative => some .declarative
  | .interrogative => some .interrogative
  | .adjunct | .complexNP => none

/-- A movement is possible if it leaves no strong island, no operator intervenes unless an argument
moves, and the landing site is free. -/
def Licit (m : Movement) (r : Role) (d : Domain) (l : Option Landing) : Prop :=
  (∃ c ∈ complement d, r = .argument ∨ Attracts m c) ∧ ∀ h ∈ l, IsFree (site m) h

/-- Table 1, with the examples of strong islands, relativization, topics, and relative clauses: a
movement is ungrammatical exactly if it is not possible. -/
theorem ungrammatical_iff (x : Example) {m : Movement} {r : Role} {d : Domain}
    (hm : x.movement = some m) (hr : x.role = some r) (hd : x.domain = some d) :
    x.datum.judgment = .ungrammatical ↔ ¬ Licit m r d x.landing := by
  simp only [Licit, attracts_iff]
  cases x <;> cases hm <;> cases hr <;> cases hd <;> decide

end Gong2026
