module

public import Linglib.Syntax.QuantifierRaising
public import Linglib.Syntax.Tree.ConstituentStructure
public import Linglib.Semantics.Composition.Extension
public import Linglib.Semantics.Composition.Sorts
public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Semantics.Quantifier.Continuation
public import Linglib.Semantics.Quantifier.Global
public import Linglib.Syntax.Tree.Cat
public import Linglib.Languages.English.Determiners
public import Linglib.Data.Examples.Barker2027

/-!
# Barker (2027): Scope

Barker's survey takes Quantifier Raising as the general theory of scope and asks what restricts
it. The orders in which the quantifiers of *someone saw everyone* raise give its two readings. The
one formal constraint is that a logical form have a type analysis, which raising the subject alone
does not give it, and with Lift raising derives the shifted verb of Flexible Montague Grammar.
Among the empirical constraints, a tensed clause is an island for *every* and not for *each*. No
theory that sees a scope-taker through its readings fits both, while one that names the determiner
does.

## Implementation notes

* A tree's words are determiner entries of the English language file and other words as strings, and
  *everyone* is the determiner *every* with the noun *one*.
* A tensed clause has the category `S`; an infinitival clause is a projection of *to*, a
  particle.
* The inverse reading of a row is available when the embedded quantifier takes scope over the
  subject in some logical form of the sentence, whatever steps derive it. The article's examples of
  relative and adjunct clauses, (19) and (20a), are in the rows and are not given trees.
* The trees of the section on theories of scope are unlabelled, as the article's are, and their
  words are a separate type from the words of the island examples: those are strings, which have
  no denotations. A logical form is interpreted by Heim and Kratzer's rules, Functional
  Application and Predicate Abstraction, which the article adopts.
* The type of each index is given with a logical form. The article reads it off the constituent
  that moved.

## TODO

* The island examples are judged by the scope a constituent takes in the logical forms, and their
  readings are labels of the rows. They are not the meanings of logical forms.
* That Value Raising and Argument Raising are derivable in general, of which (16) is an instance,
  is not stated: it says that the rules of one system are term-definable in another.
* Cooper storage, Combinatory Categorial Grammar, and continuations are not formalized here, so
  that they assign the readings Quantifier Raising does is not stated.

## References

* [barker-2027]
* [may-1985]
* [heim-kratzer-1998]
-/

@[expose] public section

namespace Barker2027

open PhraseStructure PhraseStructure.Tree English.Determiners

/-- A word is a determiner entry of the language file or another word. -/
abbrev Word := QuantificationalDeterminer ⊕ String

/-! ### Scope by Quantifier Raising

The article's logical forms are interpreted by Function Application and Predicate Abstraction
over an arbitrary model. -/

section Composition

open Interpreter ManySorted Quantifier

/-- The words of the examples of the sections on scope ambiguity and on theories of scope. -/
inductive Lexeme
  | amy | saw | someone | everyone | mother
  deriving DecidableEq, Repr

/-- The lexical items by type are a name, a transitive verb, two generalized quantifiers, and a
relational noun. -/
inductive Item : Ty Base → Type
  | amy : Item .e
  | saw : Item .eet
  | someone : Item .ett
  | everyone : Item .ett
  | mother : Item (.e ⇒ .e)

/-- The item of each word. -/
def items : Lexeme → List (Σ a, Item a)
  | .amy => [⟨_, .amy⟩]
  | .saw => [⟨_, .saw⟩]
  | .someone => [⟨_, .someone⟩]
  | .everyone => [⟨_, .everyone⟩]
  | .mother => [⟨_, .mother⟩]

/-- A model of the examples consists of an individual, the people, a relation of what is seen to who
sees it, and each individual's mother. -/
structure Model (E : Type) where
  /-- Amy. -/
  amy : E
  /-- The people. -/
  person : Set E
  /-- `saw x y`: `y` saw `x`, the object first as in the article's `saw x amy`. -/
  saw : E → E → Prop
  /-- An individual's mother. -/
  mother : E → E

variable {E : Type} (M : Model E)

/-- The domains of the model: the entities `E`. -/
abbrev domains (E : Type) : Domains := { entity := E }

/-- The denotation of an item: *someone* and *everyone* are *some* and *every* over the
people. -/
def Item.val : {a : Ty Base} → Item a → a.Dom (domains E).Dom
  | _, .amy => M.amy
  | _, .saw => M.saw
  | _, .someone => toCont (Det.some M.person)
  | _, .everyone => toCont (Det.every M.person)
  | _, .mother => M.mother

/-- The meanings of a logical form whose indices have the types `Γ`, by Function Application
and Predicate Abstraction. -/
def meanings (Γ : ℕ → Ty Base) (t : Tree Unit Lexeme) :
    List (Σ a : Ty Base, (∀ n, (Γ n).Dom (domains E).Dom) → a.Dom (domains E).Dom) :=
  match t.toConstituentStructure? with
  | some s => s.interpret application (domains E).Dom Γ (fun i _ ↦ i.val M) items
  | none => []

/-- A logical form is coherent when it has a type analysis: each node is an instance of Function
Application or Predicate Abstraction. -/
def Coherent (Γ : ℕ → Ty Base) (t : Tree Unit Lexeme) : Prop :=
  ∃ s ∈ t.toConstituentStructure?, s.derive application Γ items ≠ []

/-- Traces of individuals. -/
abbrev ind : ℕ → Ty Base := fun _ ↦ .e

/-- *Amy saw everyone*, as it is pronounced. -/
def amySawEveryone : Tree Unit Lexeme := .bin (.word .amy) (.bin (.word .saw) (.word .everyone))

/-- The logical form of *Amy saw everyone*: the quantifier raised to the edge of the sentence. -/
def amySawEveryoneLF : Tree Unit Lexeme := amySawEveryone.raiseOf 1 (.word .everyone)

theorem derive_amySawEveryoneLF :
    amySawEveryoneLF.toConstituentStructure?.map (·.derive application ind items) =
      some [⟨.t, .binary (.inl .fa) (.leaf (.word .everyone))
        (.unary (.inr (.index 1 .t)) (.binary (.inl .ba) (.leaf (.word .amy))
          (.binary (.inl .fa) (.leaf (.word .saw)) (.leaf (.trace 1)))))⟩] := rfl

theorem meanings_amySawEveryone :
    meanings M ind amySawEveryoneLF = [⟨.t, fun _ ↦ Det.every M.person {x | M.saw x M.amy}⟩] :=
  rfl

theorem uninterpretable_amySawEveryone :
    amySawEveryone.toConstituentStructure?.map (·.derive application ind items) = some [] :=
  rfl

/-- (5) *Someone saw everyone*. -/
def someoneSawEveryone : Tree Unit Lexeme :=
  .bin (.word .someone) (.bin (.word .saw) (.word .everyone))

/-- The logical form of the linear scoping: the object raised, and the subject over it. -/
def linear : Tree Unit Lexeme :=
  (someoneSawEveryone.raiseOf 1 (.word .everyone)).raiseOf 2 (.word .someone)

/-- The logical form of the inverse scoping: the subject raised, and the object over it. -/
def inverse : Tree Unit Lexeme :=
  (someoneSawEveryone.raiseOf 2 (.word .someone)).raiseOf 1 (.word .everyone)

/-- The relative scope of the quantifiers of (5) depends on the order in which they raise: with
*someone* raised last there is one person who saw everyone, and with *everyone* raised last
each person may have been seen by another. -/
theorem meanings_linear_inverse :
    meanings M ind linear =
        [⟨.t, fun _ ↦ Det.some M.person {y | Det.every M.person {x | M.saw x y}}⟩] ∧
      meanings M ind inverse =
        [⟨.t, fun _ ↦ Det.every M.person {x | Det.some M.person {y | M.saw x y}}⟩] :=
  ⟨rfl, rfl⟩

theorem meanings_objectRaised :
    meanings M ind (someoneSawEveryone.raiseOf 1 (.word .everyone)) =
      [⟨.t, fun _ ↦ Det.every M.person {x | Det.some M.person {y | M.saw x y}}⟩] :=
  rfl

/-- Type coherence is a constraint of its own: raising the subject of (5) alone is a step of
Quantifier Raising, and its result has no type analysis, the object still where it cannot
compose. -/
theorem isLogicalForm_not_coherent :
    IsLogicalForm ⊥ someoneSawEveryone (someoneSawEveryone.raiseOf 2 (.word .someone)) ∧
      ¬ Coherent ind (someoneSawEveryone.raiseOf 2 (.word .someone)) :=
  ⟨(IsLogicalForm.refl _).raiseOf rfl (passesNoIsland_bot _ _) 2,
    fun ⟨_, hs, h⟩ ↦ h (by obtain rfl := Option.some.inj hs; rfl)⟩

-- §3.1.3: other modes of combination can be added, and a logical form keeps its meanings
theorem mem_interpret_withModification {Γ : ℕ → Ty Base} {t : Tree Unit Lexeme}
    {d : Σ a : Ty Base, (∀ n, (Γ n).Dom (domains E).Dom) → a.Dom (domains E).Dom}
    (hd : d ∈ meanings M Γ t) :
    ∃ s ∈ t.toConstituentStructure?,
      d ∈ s.interpret (application.sum predicateModification) (domains E).Dom Γ
        (fun i _ ↦ i.val M) items := by
  cases hs : t.toConstituentStructure? with
  | none => simp [meanings, hs] at hd
  | some s =>
    exact ⟨s, rfl, ConstituentStructure.mem_interpret_sum Γ _ items
      (by simpa [meanings, hs] using hd)⟩

/-! ### Lift and Flexible Montague Grammar

Lift (9) is a manipulation of logical forms as Quantifier Raising is: `A` becomes `[n [tₙ A]]`,
the trace of the type of a function of `A`. With it, raising derives the type shifts of Flexible
Montague Grammar. -/

/-- (9) applied to *Amy*: `[1 [t₁ Amy]]`. -/
def liftedAmy : Tree Unit Lexeme := .binder 1 (.bin (.tr 1) (.word .amy))

theorem meanings_liftedAmy :
    meanings M (fun _ ↦ .et) liftedAmy = [⟨.ett, fun _ P ↦ P M.amy⟩] := rfl

/-- The types of the indices of (16): the first two are of quantifier type, the others of
individuals. -/
def argumentRaisingTypes (n : ℕ) : Ty Base := if n = 1 ∨ n = 2 then .ett else .e

/-- (16) `[1 [2 [t₁ [4 [t₂ [3 [t₃ [saw t₄]]]]]]]]`, derived from *saw* by two Lifts and two steps
of raising. -/
def argumentRaising : Tree Unit Lexeme :=
  .binder 1 (.binder 2 (.bin (.tr 1) (.binder 4 (.bin (.tr 2) (.binder 3
    (.bin (.tr 3) (.bin (.word .saw) (.tr 4))))))))

/-- The standard interpretation of (16) is the verb of (14), *saw* with both arguments raised
and the first to combine taking scope over the second: `λQ λP. Q(λx. P(λy. saw x y))`. Argument
Raising is here a theorem of Quantifier Raising with Lift. -/
theorem meanings_argumentRaising :
    meanings M argumentRaisingTypes argumentRaising =
      [⟨.ett ⇒ .ett ⇒ .t, fun _ Q P ↦ Q fun x ↦ P fun y ↦ M.saw x y⟩] := rfl

end Composition

/-! ### Theories of islands -/

/-- The island theories that see a scope-taker through the readings of its determiners and a phrase
through its category: a phrase whose category satisfies `Q` is an island for a constituent with a
determiner whose readings satisfy `P`. -/
def ofReadings (P : Finset Quantifier.Det.Symbol → Prop) (Q : Cat → Prop) :
    Tree Cat Word → Tree Cat Word → Prop :=
  IslandFor {w | ∃ d ∈ w.getLeft?, P d.readings} {c | Q c}

/-- The classic theory: a tensed clause is an island for a universal. -/
def tensedClause : Tree Cat Word → Tree Cat Word → Prop :=
  ofReadings (.every ∈ ·) (· = .S)

/-- A tensed clause is an island for *every*, and not for *each*. -/
def everyIsland : Tree Cat Word → Tree Cat Word → Prop :=
  IslandFor {.inl every} {.S}

/-! ### The examples -/

/-- A row with its tree and its two quantifiers. -/
structure Case where
  /-- The article's example. -/
  row : Datum
  /-- The sentence as it is pronounced. -/
  tree : Tree Cat Word
  /-- The embedded quantifier. -/
  embedded : Tree Cat Word
  /-- The subject of the sentence. -/
  subject : Tree Cat Word

/-- The embedded quantifier takes scope over the subject in some logical form of the sentence. -/
def Case.InverseScope (I : Tree Cat Word → Tree Cat Word → Prop) (c : Case) : Prop :=
  CanScopeOver I c.tree c.embedded c.subject

/-- A word that is not a determiner entry is its string. -/
local instance : Coe String Word := ⟨.inr⟩

/-- *Everyone*, the determiner *every* with *one*. -/
def everyone : Tree Cat Word := ltree% [N [Det ⟨.inl every⟩] [N "one"]]

/-- *Each speaker*. -/
def eachSpeaker : Tree Cat Word := ltree% [N [Det ⟨.inl each⟩] [N "speaker"]]

/-- (18a) *Someone asked [everyone to leave]*. -/
def ex18a : Case where
  row := Examples.ex_18a
  tree := ltree% [S [Pron "someone"] [V [V "asked"] [Neg (everyone) [Neg [Neg "to"] [V "leave"]]]]]
  embedded := everyone
  subject := ltree% [Pron "someone"]

/-- (18b) *Someone thought [everyone left]*. -/
def ex18b : Case where
  row := Examples.ex_18b
  tree := ltree% [S [Pron "someone"] [V [V "thought"] [S (everyone) [V "left"]]]]
  embedded := everyone
  subject := ltree% [Pron "someone"]

/-- (20b) *A student made sure that [each speaker had a ride]*. -/
def ex20b : Case where
  row := Examples.ex_20b
  tree := ltree% [S [N [Det "a"] [N "student"]]
    [V [V "made"] [Adj "sure"]
      [C [C "that"] [S (eachSpeaker) [V [V "had"] [N [Det "a"] [N "ride"]]]]]]]
  embedded := eachSpeaker
  subject := ltree% [N [Det "a"] [N "student"]]

/-- The examples with trees. -/
def cases : List Case := [ex18a, ex18b, ex20b]

/-! ### What the theories predict -/

open scoped SetRel

theorem inverseScope_islandFor_iff {K : Set Word} {Q : Set Cat} :
    ∀ c ∈ cases, c.InverseScope (IslandFor K Q) ↔
      ∃ p ∈ c.tree.addressOf? c.embedded, ∃ q ∈ c.tree.addressOf? c.subject,
        p ~[C[topSegmentsWhere (IslandFor K Q c.embedded) c.tree]] q := by
  intro c hc
  obtain ⟨p, hp, q, hq, hpq, htop, haw, hbw⟩ : ∃ p ∈ c.tree.addressOf? c.embedded,
      ∃ q ∈ c.tree.addressOf? c.subject, IncompRel (· ≤ ·) p q ∧
        ¬ AdjoinsAt c.tree p.parent p ∧ (∀ w ∈ c.embedded.yield, c.tree.yield.count w = 1) ∧
        (∃ w ∈ c.subject.yield, c.tree.yield.count w = 1) := by
    revert c; decide
  rw [Option.mem_def] at hp hq
  simp only [hp, hq, Option.mem_def, Option.some.injEq, exists_eq_left']
  exact canScopeOver_islandFor_iff (RoseTree.getElem?_of_addressOf? hp)
    (RoseTree.getElem?_of_addressOf? hq) hpq htop haw hbw

theorem tensedClause_ex18 :
    ex18a.InverseScope tensedClause ∧ ¬ ex18b.InverseScope tensedClause :=
  ⟨(inverseScope_islandFor_iff _ (by simp [cases])).2 (by decide),
    (inverseScope_islandFor_iff _ (by simp [cases])).not.2 (by decide)⟩

-- (18b)
theorem inverseScope_bot_ex18b : ex18b.InverseScope ⊥ :=
  canScopeOver_bot (p := .of 1 * (.of 1 * .of 0)) (q := .of 0) rfl rfl (by decide)

/-- No island theory that sees a scope-taker through the readings of its determiners keeps
*everyone* in the tensed clause of (18b) and lets *each speaker* out of the tensed clause of
(20b), since *every* and *each* have one reading. -/
theorem not_fits_ofReadings (P : Finset Quantifier.Det.Symbol → Prop) (Q : Cat → Prop) :
    ¬ (¬ ex18b.InverseScope (ofReadings P Q) ∧ ex20b.InverseScope (ofReadings P Q)) := by
  rintro ⟨h18, h20⟩
  have out {K : Set Word} {R : Set Cat} (hK : ∀ d, P d.readings → .inl d ∈ K)
      (hR : ∀ x, Q x → x ∈ R) (h : (.of 1 * (.of 1 * .of 0) : GornAddress)
        ~[C[topSegmentsWhere (IslandFor K R everyone) ex18b.tree]] .of 0) : False :=
    h18 (CanScopeOver.mono (islandFor_mono (by rintro (d | _) ⟨_, ⟨⟩, h⟩; exact hK d h) hR)
      (canScopeOver_of_commands rfl rfl (by decide) h))
  by_cases hP : P every.readings
  · have stay {x : Cat} (hx : Q x) : ex20b.InverseScope (IslandFor {.inl each} {x}) :=
      h20.mono (islandFor_mono (by rintro _ rfl; exact ⟨each, rfl, hP⟩) (by rintro _ rfl; exact hx))
    by_cases hV : Q .V
    · exact absurd ((inverseScope_islandFor_iff _ (by simp [cases])).1 (stay hV))
        (by decide)
    by_cases hS : Q .S
    · exact absurd ((inverseScope_islandFor_iff _ (by simp [cases])).1 (stay hS))
        (by decide)
    exact out (K := Set.univ) (R := {.V, .S}ᶜ) (fun _ _ ↦ trivial)
      (by rintro x hx (rfl | rfl); exacts [hV hx, hS hx]) (by decide)
  · exact out (K := {.inl every}ᶜ ∩ {w | w.isLeft}) (R := Set.univ)
      (fun d hd ↦ ⟨by rintro ⟨⟩; exact hP hd, rfl⟩) (fun _ _ ↦ trivial) (by decide)

/-- The theory on which a tensed clause is an island for *every* and not for *each* gives each
example its judgment. -/
theorem rows_everyIsland : ∀ c ∈ cases,
    (c.row.readings.lookup "∀ > ∃" = some .acceptable ↔ c.InverseScope everyIsland) := by
  intro c hc
  rw [everyIsland, inverseScope_islandFor_iff c hc]
  revert c
  decide

end Barker2027
