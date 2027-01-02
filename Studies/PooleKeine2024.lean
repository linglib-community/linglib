/-
Copyright (c) 2027 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Data.Examples.PooleKeine2024
public import Linglib.Semantics.Composition.Interpret
public import Linglib.Semantics.Composition.Rules
public import Linglib.Semantics.Composition.Sorts
public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Syntax.Binding.Basic
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Binder
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Position

/-!
# Poole and Keine (2024): Not all reconstruction effects are syntactic

A moved phrase can be interpreted as if it had not moved. In *How many students who hate Anton does
he hope will buy him a beer?* the question can be about a number of students and not about
particular ones, so that *how many* takes scope under *hope*. Two mechanisms give such a reading.
The higher copy of the phrase can be neglected, and the phrase is then interpreted where it started.
Or the phrase stays where it landed and binds a trace of the type $⟨et,t⟩$ of quantifiers. They
differ in Condition C, by which nothing binds a name. Neglect puts a name inside the phrase back
under a pronoun that the phrase has crossed, and a trace does not.

Long scrambling in Hindi takes a phrase out of a finite clause and always reconstructs for scope.
The paper shows that it does so even where Condition C would be violated in the lower position. In
the same configuration the phrase cannot be opaque, that is, its noun cannot be evaluated at the
situations that the attitude verb introduces. The paper concludes that long scrambling has both
mechanisms, following Lechner, where Romero and Fox had argued for neglect alone. An opaque
interpretation needs a situation pronoun bound in the lower clause, and only a phrase that is
interpreted there contains one.

Here the three ways of interpreting a movement, the two above and a trace of type $e$, give three
objects built by Merge, and the logical form of each is computed from where its terms merge again.
The meanings of the logical forms, and whether Condition C holds in them, determine which mechanism
has which reading. A trace of type $e$ gives surface scope, a trace of type $⟨et,t⟩$ gives
reconstruction for scope alone, and neglect gives reconstruction for scope, for opacity, and for
the binding of pronouns. It follows that reconstruction for opacity is never possible in a
Condition C configuration, whatever mechanisms a type of movement has, and that reconstruction for
scope is possible there exactly if the movement has the trace of type $⟨et,t⟩$. The paper's typology
allows any set of mechanisms for a type of movement, and any two sets differ in some reading. A
trace of type $e$ also lets the moved phrase bind a pronoun that it crosses, and the other two do
not, which is the paper's account of weak crossover in Hindi.

## Implementation notes

* The sentences are schematic, with the words of the paper's example about a ghost. The determiner
  is any quantifier, so that the results apply to *how many* `n` for each number `n`. Questions are
  left out, as in the paper.
* The name and the pronoun corefer in every model.
* An item at the edge of each clause abstracts over its situation. Situation pronouns are marks for
  this item, as the pronoun of a quantificational subject is a mark for the subject.
* The moved phrase first moves to the edge of the lower clause, leaving a trace of type $e$, since a
  quantifier cannot be the object of a verb. The paper leaves this step out of its logical forms.
* The trace of type $e$ is computed for the same sentence as the others, though scrambling with such
  a trace does not leave a finite clause in Hindi.
* A reading is available if some logical form has it in every model. The models that tell the
  readings apart have two individuals and two situations.
* The sentences that are compared with the paper's judgments are those with long scrambling across
  an attitude verb. Those about scope with respect to another quantifier are left out.

## TODO

* Traces of type $⟨s,⟨et,t⟩⟩$, which would allow an opaque interpretation from the higher position.
  The paper suspects that limits on abstraction over situations exclude them.
* Trace Conversion, and the movement of predicates.

## References

* [poole-keine-2024]
* [lechner-1998]
* [romero-1998]
* [fox-1999]
* [percus-2000]
-/

@[expose] public section

namespace PooleKeine2024

open Minimalist ManySorted Interpreter ConstituentStructure PlanarSyntacticObject Examples

/-! ### Objects with movement -/

/-- The clauses of a sentence. -/
inductive Clause
  | matrix
  | embedded
  deriving DecidableEq, Fintype

/-- The items that bind: the abstraction over the situation of a clause, and a quantificational
subject. -/
inductive Operator
  | situation (c : Clause)
  | everyGirl
  deriving DecidableEq, Fintype

/-- The items of the sentences, which are schematic: *a ghost that loves Pratap*, *he thinks that
Sangita saw*. -/
inductive Item
  | det
  | ghost
  | loves
  | pratap
  | he
  | thinks
  | sangita
  | saw
  | sister
  | op (o : Operator)
  deriving DecidableEq

/-- The traces and bound pronouns. -/
inductive Label
  /-- A pronoun bound by an operator. -/
  | pro (o : Operator)
  /-- The trace of the moved phrase in the position of the object. -/
  | object
  /-- The trace of type `e` of the moved phrase at the edge of the embedded clause. -/
  | individual
  /-- The trace of type `⟨et,t⟩` of the moved phrase at the edge of the embedded clause. -/
  | quantifier
  deriving DecidableEq

/-- The planar objects with marks. -/
abbrev Object : Type := PlanarSyntacticObject (Item ⊕ Label)

/-- A noun phrase, whose only marks are pronouns. -/
abbrev Phrase : Type := PlanarSyntacticObject (Item ⊕ Operator)

/-- A phrase as an object. -/
def Phrase.toObject (D : Phrase) : Object := FreeMagma.map (Sum.map id .pro) D

/-- The term that a mark stands for when `D` is the phrase that moves. -/
def antecedent (D : Phrase) : Label → SyntacticObject Item
  | .pro o => .leaf (.op o)
  | _ => toSyntacticObject (FreeMagma.map (Sum.elim id .op) D)

/-- The logical forms. -/
abbrev LF : Type := ConstituentStructure (Node Label) (Item ⊕ Label)

/-- The logical form of an object in which `D` moves. -/
def logicalForm (D : Phrase) (p : Object) : LF := withBinders (antecedent D) p

/-- An item as an object. -/
abbrev item (a : Item) : Object := .of (.inl a)

/-- A mark as an object. -/
abbrev mark (i : Label) : Object := .of (.inr i)

/-- The phrase *a ghost that loves* `n`, whose determiner takes the situation pronoun of the
clause `c`. -/
def ghostThatLoves (c : Clause) (n : Item ⊕ Operator) : Phrase :=
  (.of (.inl .det) * .of (.inr (.situation c))) *
    (.of (.inl .ghost) * (.of (.inl .loves) * .of n))

/-- The embedded clause *that Sangita saw*, with `X` at its edge binding the object. -/
def clause (X : Object) : Object :=
  item (.op (.situation .embedded)) *
    (X * ((item .sangita * (item .saw * mark .object)) * mark (.pro (.situation .embedded))))

/-- The matrix clause in which `m` thinks that `C`. -/
def thinks (m C : Object) : Object := (m * (item .thinks * C)) * mark (.pro (.situation .matrix))

/-- The mechanisms for interpreting movement. -/
inductive Mechanism
  /-- A trace of type `e`. -/
  | individual
  /-- A trace of type `⟨et,t⟩`. -/
  | quantifier
  /-- Neglect of the higher copy. -/
  | neglect
  deriving DecidableEq, Fintype

/-- The object in which `D` has moved over the matrix clause `F`, as each mechanism interprets
it. -/
def moved (F : Object → Object) (D : Phrase) : Mechanism → Object
  | .individual => item (.op (.situation .matrix)) * (D.toObject * F (clause (mark .individual)))
  | .quantifier => item (.op (.situation .matrix)) * (D.toObject * F (clause (mark .quantifier)))
  | .neglect => item (.op (.situation .matrix)) * F (clause D.toObject)

/-! ### Meanings -/

/-- The interpretation of the items over individuals `E` and situations `S`. -/
structure Model (E S : Type) where
  /-- The determiner. -/
  det : Quantifier.Det E
  /-- *ghost* -/
  ghost : E → Set S
  /-- *loves* -/
  loves : E → E → Set S
  /-- *saw* -/
  saw : E → E → Set S
  /-- The situations compatible with what an individual thinks in a situation. -/
  acc : E → S → Set S
  /-- The girls. -/
  girl : Set E
  /-- *sister of* -/
  sister : E → E
  /-- *Pratap* -/
  pratap : E
  /-- *Sangita* -/
  sangita : E

/-- The type of a trace or a pronoun. -/
def Label.type : Label → Ty Base
  | .pro .everyGirl | .object | .individual => .e
  | .pro (.situation _) => .s
  | .quantifier => (.e ⇒ .t) ⇒ .t

variable {E S : Type}

/-- The domains of the types over individuals `E` and situations `S`. -/
abbrev Dom (E S : Type) : Base → Type := Domains.Dom { entity := E, world := S }

/-- An assignment of values to the traces and pronouns. -/
abbrev Assignment (E S : Type) : Type := ∀ i : Label, i.type.Dom (Dom E S)

/-- Functional Application and Predicate Modification. -/
abbrev grammar : Language (Ty Base) := application.sum generalizedPredicateModification

/-- The denotations of the items. The name and the pronoun corefer. -/
def Model.denote (M : Model E S) : Item → Σ a : Ty Base, a.Dom (Dom E S)
  | .det => ⟨.s ⇒ (.e ⇒ .s ⇒ .t) ⇒ (.e ⇒ .t) ⇒ .t, fun r P Q ↦ M.det {x | P x r} {x | Q x}⟩
  | .ghost => ⟨.e ⇒ .s ⇒ .t, fun x s ↦ s ∈ M.ghost x⟩
  | .loves => ⟨.e ⇒ .e ⇒ .s ⇒ .t, fun y x s ↦ s ∈ M.loves x y⟩
  | .saw => ⟨.e ⇒ .e ⇒ .s ⇒ .t, fun y x s ↦ s ∈ M.saw x y⟩
  | .pratap | .he => ⟨.e, M.pratap⟩
  | .sangita => ⟨.e, M.sangita⟩
  | .sister => ⟨.e ⇒ .e, M.sister⟩
  | .thinks => ⟨(.s ⇒ .t) ⇒ .e ⇒ .s ⇒ .t, fun p x s ↦ ∀ t ∈ M.acc x s, p t⟩
  | .op .everyGirl => ⟨(.e ⇒ .t) ⇒ .t, fun P ↦ ∀ x ∈ M.girl, P x⟩
  | .op (.situation _) => ⟨(.s ⇒ .t) ⇒ .s ⇒ .t, id⟩

/-- The meanings of a logical form relative to an assignment. -/
def Model.meanings (M : Model E S) (t : LF) :
    List (Σ a : Ty Base, Assignment E S → a.Dom (Dom E S)) :=
  t.interpret grammar (Dom E S) Label.type (fun x _ ↦ x) fun a ↦ [M.denote a]

variable (M : Model E S)

/-- The ghosts that love `y` in the situation `s`. -/
def Model.ghostsLoving (y : E) (s : S) : Set E := {x | s ∈ M.ghost x ∩ M.loves x y}

/-- The logical form of *a ghost that loves* `n`. -/
def ghostForm (c : Clause) (n : Item ⊕ Label) : LF :=
  tree% [[⟨Item.det⟩ (.tr (.pro (.situation c)))] [⟨Item.ghost⟩ [⟨Item.loves⟩ (.leaf n)]]]

/-- The logical form of *that Sangita saw*, with `X` at its edge. -/
def clauseForm (X : LF) : LF :=
  tree% [⟨Item.op (.situation .embedded)⟩ [λ (Label.pro (.situation .embedded)) [(X)
    [λ (Label.object) [[⟨Item.sangita⟩ [⟨Item.saw⟩ (.tr .object)]]
      (.tr (.pro (.situation .embedded)))]]]]]

/-- The logical form of *`m` thinks that `C`*. -/
def thinksForm (m C : LF) : LF :=
  tree% [[(m) [⟨Item.thinks⟩ (C)]] (.tr (.pro (.situation .matrix)))]

/-- The logical form of a matrix clause. -/
def rootForm (C : LF) : LF :=
  tree% [⟨Item.op (.situation .matrix)⟩ [λ (Label.pro (.situation .matrix)) (C)]]

/-- The item of the two that is in the moved phrase. -/
def _root_.PooleKeine2024.Examples.Order.inPhrase : Order → Item
  | .nameFirst => .pratap
  | .pronounFirst => .he

/-- The item of the two that is the matrix subject. -/
def _root_.PooleKeine2024.Examples.Order.subject : Order → Item
  | .nameFirst => .he
  | .pronounFirst => .pratap

/-- *A ghost that loves `n`, `m` thinks that Sangita saw*. -/
def sentence (k : Mechanism) (c : Clause) (o : Order) : Object :=
  moved (thinks (item o.subject)) (ghostThatLoves c (.inl o.inPhrase)) k

/-- The logical form of the sentence. -/
def form (k : Mechanism) (c : Clause) (o : Order) : LF :=
  logicalForm (ghostThatLoves c (.inl o.inPhrase)) (sentence k c o)

theorem form_individual (c : Clause) (o : Order) : form .individual c o =
    rootForm (tree% [(ghostForm c (.inl o.inPhrase)) [λ (Label.individual)
      (thinksForm (.word o.subject) (clauseForm (.tr .individual)))]]) := by
  cases c <;> cases o <;> rfl

theorem form_quantifier (c : Clause) (o : Order) : form .quantifier c o =
    rootForm (tree% [(ghostForm c (.inl o.inPhrase)) [λ (Label.quantifier)
      (thinksForm (.word o.subject) (clauseForm (.tr .quantifier)))]]) := by
  cases c <;> cases o <;> rfl

theorem form_neglect (c : Clause) (o : Order) : form .neglect c o =
    rootForm (thinksForm (.word o.subject) (clauseForm (ghostForm c (.inl o.inPhrase)))) := by
  cases c <;> cases o <;> rfl

variable {M} {X m C : LF}

theorem meanings_pm {P P' : Assignment E S → E → S → Prop}
    (h₁ : M.meanings X = [⟨.e ⇒ .s ⇒ .t, P⟩]) (h₂ : M.meanings C = [⟨.e ⇒ .s ⇒ .t, P'⟩]) :
    M.meanings (.bin X C) = [⟨.e ⇒ .s ⇒ .t, fun g x s ↦ P g x s ∧ P' g x s⟩] := by
  simp only [Model.meanings] at h₁ h₂ ⊢
  have h : (Ty.s ⇒ .t : Ty Base).Conjoinable := trivial
  simp [h₁, h₂, h, Application.rules_fn_self]
  rfl

theorem meanings_ghostForm (c : Clause) {n : Item ⊕ Label} {y : Assignment E S → E}
    (h : M.meanings (.leaf n) = [⟨.e, y⟩]) :
    M.meanings (ghostForm c n) = [⟨(.e ⇒ .t) ⇒ .t, fun g P ↦
      M.det (M.ghostsLoving (y g) (g (.pro (.situation c)))) {x | P x}⟩] :=
  Eq.trans (interpret_fa (interpret_fa (interpret_word_eq rfl) (interpret_tr ..)) <|
    meanings_pm (interpret_word_eq rfl) <| interpret_fa (interpret_word_eq rfl) h) rfl

theorem meanings_clauseForm_quantifier {f : Assignment E S → (E → Prop) → Prop}
    (h : M.meanings X = [⟨(.e ⇒ .t) ⇒ .t, f⟩]) :
    M.meanings (clauseForm X) = [⟨.s ⇒ .t, fun g t ↦
      f (Function.update g (.pro (.situation .embedded)) t) fun x ↦ t ∈ M.saw M.sangita x⟩] :=
  Eq.trans (interpret_fa (interpret_word_eq rfl) <| interpret_binder_eq _ <| interpret_fa h <|
    interpret_binder_eq _ <| interpret_fa (interpret_ba (interpret_word_eq rfl) <|
      interpret_fa (interpret_word_eq rfl) (interpret_tr ..)) (interpret_tr ..)) rfl

theorem meanings_clauseForm_individual {x : Assignment E S → E}
    (h : M.meanings X = [⟨.e, x⟩]) :
    M.meanings (clauseForm X) = [⟨.s ⇒ .t, fun g t ↦ t ∈ M.saw M.sangita
      (x (Function.update g (.pro (.situation .embedded)) t))⟩] :=
  Eq.trans (interpret_fa (interpret_word_eq rfl) <| interpret_binder_eq _ <| interpret_ba h <|
    interpret_binder_eq _ <| interpret_fa (interpret_ba (interpret_word_eq rfl) <|
      interpret_fa (interpret_word_eq rfl) (interpret_tr ..)) (interpret_tr ..)) rfl

theorem meanings_thinksForm {x : Assignment E S → E} {p : Assignment E S → S → Prop}
    (hm : M.meanings m = [⟨.e, x⟩]) (hC : M.meanings C = [⟨.s ⇒ .t, p⟩]) :
    M.meanings (thinksForm m C) = [⟨.t, fun g ↦
      ∀ t ∈ M.acc (x g) (g (.pro (.situation .matrix))), p g t⟩] :=
  Eq.trans (interpret_fa (interpret_ba hm <| interpret_fa (interpret_word_eq rfl) hC)
    (interpret_tr ..)) rfl

theorem meanings_rootForm {p : Assignment E S → Prop} (h : M.meanings C = [⟨.t, p⟩]) :
    M.meanings (rootForm C) = [⟨.s ⇒ .t, fun g s ↦
      p (Function.update g (.pro (.situation .matrix)) s)⟩] :=
  Eq.trans (interpret_fa (interpret_word_eq rfl) <| interpret_binder_eq _ h) rfl

theorem meanings_subject {o : Order} :
    M.meanings (.word o.subject) = [⟨.e, fun _ ↦ M.pratap⟩] := by
  cases o <;> exact interpret_word_eq rfl

theorem meanings_inPhrase {o : Order} :
    M.meanings (.leaf (.inl o.inPhrase)) = [⟨.e, fun _ ↦ M.pratap⟩] := by
  cases o <;> exact interpret_word_eq rfl

/-- The situation at which *ghost* is evaluated, where `s` and `t` are the situations of the two
clauses. A pronoun in the higher copy is not bound by the abstraction over `t`, so its value is that
of the assignment. -/
def ghostSituation (g : Assignment E S) (s t : S) (k : Mechanism) : Clause → S
  | .matrix => s
  | .embedded => if k = .neglect then t else g (.pro (.situation .embedded))

variable (M) in
/-- The proposition of the sentence, relative to an assignment. -/
def proposition (g : Assignment E S) (s : S) (k : Mechanism) (c : Clause) : Prop :=
  match k with
  | .individual => M.det (M.ghostsLoving M.pratap (ghostSituation g s s .individual c))
      {x | ∀ t ∈ M.acc M.pratap s, t ∈ M.saw M.sangita x}
  | _ => ∀ t ∈ M.acc M.pratap s,
      M.det (M.ghostsLoving M.pratap (ghostSituation g s t k c)) {x | t ∈ M.saw M.sangita x}

/-- The sentence has one meaning under each mechanism. -/
theorem meanings_form (k : Mechanism) (c : Clause) (o : Order) :
    M.meanings (form k c o) = [⟨.s ⇒ .t, fun g s ↦ proposition M g s k c⟩] := by
  cases k
  · rw [form_individual]
    refine Eq.trans (meanings_rootForm <| interpret_fa (meanings_ghostForm c meanings_inPhrase) <|
      interpret_binder_eq _ <| meanings_thinksForm meanings_subject <|
      meanings_clauseForm_individual (interpret_tr ..)) ?_
    cases c <;> rfl
  · rw [form_quantifier]
    have h : M.meanings (.tr .quantifier) =
        [⟨(.e ⇒ .t) ⇒ .t, fun g ↦ (g .quantifier : (E → Prop) → Prop)⟩] := interpret_tr ..
    refine Eq.trans (meanings_rootForm <| interpret_ba (meanings_ghostForm c meanings_inPhrase) <|
      interpret_binder_eq _ <| meanings_thinksForm meanings_subject <|
      meanings_clauseForm_quantifier h) ?_
    cases c <;> rfl
  · rw [form_neglect]
    refine Eq.trans (meanings_rootForm <| meanings_thinksForm meanings_subject <|
      meanings_clauseForm_quantifier (meanings_ghostForm c meanings_inPhrase)) ?_
    cases c <;> rfl

/-! ### Condition C -/

/-- The item at a position. -/
def itemAt (p : Object) (a : p.toTree.Positions) : Option Item :=
  match p.planarTermAt a with
  | .of (.inl i) => some i
  | _ => none

/-- The positions of the name and of the pronoun are coindexed. -/
def Coindexed (p : Object) (a b : p.toTree.Positions) : Prop :=
  (itemAt p a = some .pratap ∨ itemAt p a = some .he) ∧
    (itemAt p b = some .pratap ∨ itemAt p b = some .he)

/-- The binding configuration of an object, under c-command. -/
def configuration (p : Object) : Binding.Configuration p.toTree.Positions where
  commands := PhraseStructure.CCommands
  domain _ := Set.univ

/-- An object meets Condition C if nothing binds the name in it. -/
def ConditionC (p : Object) : Prop :=
  ∀ b, itemAt p b = some .pratap →
    (configuration p).Condition (Coindexed p) ∅ b .rExpression

instance (p : Object) : DecidableRel (configuration p).commands :=
  fun a b ↦ inferInstanceAs (Decidable (PhraseStructure.CCommands a b))

instance (p : Object) : DecidableRel (Coindexed p) := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance (p : Object) : Decidable (ConditionC p) :=
  inferInstanceAs (Decidable (∀ b, itemAt p b = some .pratap →
    ¬ ∃ a, a ≠ b ∧ Coindexed p a b ∧ (configuration p).commands a b))

set_option maxRecDepth 20000 in
/-- A violation of Condition C arises only if the higher copy is neglected and the moved phrase has
the name. -/
theorem conditionC_sentence_iff (k : Mechanism) (c : Clause) (o : Order) :
    ConditionC (sentence k c o) ↔ k ≠ .neglect ∨ o = .pronounFirst := by
  revert k c o
  decide

/-! ### The readings -/

/-- The readings of a phrase that has moved over an intensional operator. -/
inductive Reading
  /-- Surface scope, with a transparent restrictor. -/
  | surface
  /-- Reconstructed scope, with a transparent restrictor. -/
  | scope
  /-- Reconstructed scope, with an opaque restrictor. -/
  | scopeAndOpacity
  deriving DecidableEq, Fintype

variable (M) in
/-- The proposition of the sentence on a reading. -/
def Model.holds (s : S) : Reading → Prop
  | .surface => M.det (M.ghostsLoving M.pratap s)
      {x | ∀ t ∈ M.acc M.pratap s, t ∈ M.saw M.sangita x}
  | .scope => ∀ t ∈ M.acc M.pratap s,
      M.det (M.ghostsLoving M.pratap s) {x | t ∈ M.saw M.sangita x}
  | .scopeAndOpacity => ∀ t ∈ M.acc M.pratap s,
      M.det (M.ghostsLoving M.pratap t) {x | t ∈ M.saw M.sangita x}

/-- A reading is available to a type of movement, given by its mechanisms, if one of them with one
situation pronoun gives an object that meets Condition C and has the reading in every model. -/
def Available (T : Finset Mechanism) (o : Order) (ρ : Reading) : Prop :=
  ∃ k ∈ T, ∃ c, ConditionC (sentence k c o) ∧ ∀ (E S : Type) (M : Model E S),
    M.meanings (form k c o) = [⟨.s ⇒ .t, fun _ s ↦ M.holds s ρ⟩]

theorem proposition_eq_holds {k : Mechanism} {c : Clause} {o : Order} {ρ : Reading}
    (h : M.meanings (form k c o) = [⟨.s ⇒ .t, fun _ s ↦ M.holds s ρ⟩]) (g : Assignment E S)
    (s : S) : proposition M g s k c = M.holds s ρ := by
  have := (meanings_form k c o).symm.trans h
  simp only [List.cons.injEq, and_true, Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact congrFun (congrFun this g) s

/-- The assignment of `r` to every pronoun and every trace of type `e`. -/
def constant (r : Bool) : Assignment Bool Bool
  | .pro (.situation _) | .pro .everyGirl | .object | .individual => r
  | .quantifier => fun _ ↦ True

/-- A model with two individuals and two situations, in which Pratap considers the situations `acc`,
both individuals are ghosts that love him in the situations `g`, and Sangita saw `x` in the
situations `v x`. -/
def witness (acc g : Set Bool) (v : Bool → Set Bool) : Model Bool Bool where
  det := Quantifier.Det.some
  ghost _ := g
  loves _ _ := Set.univ
  saw _ := v
  acc _ _ := acc
  girl := ∅
  sister := id
  pratap := false
  sangita := false

/-- In each of the two situations Sangita saw a different ghost. -/
abbrev different : Model Bool Bool := witness .univ .univ fun x ↦ {x}

/-- There are ghosts only in the actual situation, which Pratap does not consider. -/
abbrev actual : Model Bool Bool := witness {true} {false} fun _ ↦ .univ

theorem proposition_different (g : Assignment Bool Bool) (k : Mechanism) (c : Clause) :
    proposition different g false k c ↔ k ≠ .individual := by
  cases k <;> simp [proposition, witness, Model.ghostsLoving, Quantifier.Det.some, Set.Nonempty]

theorem holds_different (ρ : Reading) : different.holds false ρ ↔ ρ ≠ .surface := by
  cases ρ <;> simp [Model.holds, witness, Model.ghostsLoving, Quantifier.Det.some, Set.Nonempty]

theorem proposition_actual (g : Assignment Bool Bool) (k : Mechanism) (c : Clause) :
    proposition actual g false k c ↔ ghostSituation g false true k c = false := by
  have h : ghostSituation g false false .individual c = ghostSituation g false true .individual c :=
    by cases c <;> rfl
  cases k <;> simp [proposition, witness, Model.ghostsLoving, Quantifier.Det.some, Set.Nonempty, h]

theorem holds_actual (ρ : Reading) : actual.holds false ρ ↔ ρ ≠ .scopeAndOpacity := by
  cases ρ <;> simp [Model.holds, witness, Model.ghostsLoving, Quantifier.Det.some, Set.Nonempty]

theorem ghostSituation_constant (r : Bool) (k : Mechanism) (c : Clause) :
    ghostSituation (constant r) false true k c = false ↔
      c = .matrix ∨ k ≠ .neglect ∧ r = false := by
  cases c
  · exact iff_of_true rfl (.inl rfl)
  · cases k <;> cases r <;> decide

/-- With a trace of type `e` the sentence has surface scope, with one of type `⟨et,t⟩` it
reconstructs for scope alone, and with neglect it also reconstructs for opacity if the pronoun
belongs to the embedded clause. -/
theorem forall_meanings_form_iff (k : Mechanism) (c : Clause) (o : Order) (ρ : Reading) :
    (∀ (E S : Type) (M : Model E S),
      M.meanings (form k c o) = [⟨.s ⇒ .t, fun _ s ↦ M.holds s ρ⟩]) ↔
    (k, c, ρ) ∈ ({(.individual, .matrix, .surface), (.quantifier, .matrix, .scope),
      (.neglect, .matrix, .scope), (.neglect, .embedded, .scopeAndOpacity)} :
        Finset (Mechanism × Clause × Reading)) := by
  constructor
  · intro h
    have h₁ := proposition_eq_holds (h _ _ different) (constant false) false
    have h₂ (r : Bool) := proposition_eq_holds (h _ _ actual) (constant r) false
    simp only [proposition_different, holds_different, proposition_actual, holds_actual,
      ghostSituation_constant, eq_iff_iff] at h₁ h₂
    have h₃ := h₂ false
    have h₄ := h₂ true
    clear h h₂
    cases k <;> cases c <;> cases ρ <;> simp_all
  · intro h E S M
    rw [meanings_form]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl

variable {T : Finset Mechanism} {o : Order}

/-- Surface scope needs a trace of type `e`. Reconstruction for scope needs a trace of type
`⟨et,t⟩`, or neglect where Condition C is not at stake. Reconstruction for opacity needs neglect
where Condition C is not at stake. -/
theorem available_iff (ρ : Reading) : Available T o ρ ↔
    match ρ with
    | .surface => .individual ∈ T
    | .scope => .quantifier ∈ T ∨ .neglect ∈ T ∧ o = .pronounFirst
    | .scopeAndOpacity => .neglect ∈ T ∧ o = .pronounFirst := by
  simp only [Available, conditionC_sentence_iff, forall_meanings_form_iff]
  cases ρ <;> simp
  aesop

/-- No type of movement reconstructs for opacity in a Condition C configuration. -/
theorem not_available_scopeAndOpacity : ¬ Available T .nameFirst .scopeAndOpacity := by
  simp [available_iff]

/-- A type of movement reconstructs for scope in a Condition C configuration exactly if it has the
trace of type `⟨et,t⟩`. -/
theorem available_scope_nameFirst_iff :
    Available T .nameFirst .scope ↔ .quantifier ∈ T := by
  simp [available_iff]

/-- Types of movement with different mechanisms have different readings. -/
theorem available_injective : Function.Injective Available := by
  intro T T' h
  have h₁ := congrFun₂ h .nameFirst .surface
  have h₂ := congrFun₂ h .nameFirst .scope
  have h₃ := congrFun₂ h .pronounFirst .scopeAndOpacity
  simp only [available_iff, eq_iff_iff, and_true, reduceCtorEq, and_false, or_false] at h₁ h₂ h₃
  ext k
  cases k <;> assumption

/-! ### Long scrambling in Hindi -/

/-- Long scrambling is interpreted with a trace of type `⟨et,t⟩` or by neglect. -/
def longScrambling : Finset Mechanism := {.quantifier, .neglect}

/-- The readings that the paper's names cover. -/
def readingsNamed : String → Finset Reading
  | "surface scope" | "surface scope, transparent" => {.surface}
  | "reconstructed scope" => {.scope, .scopeAndOpacity}
  | "reconstructed scope, transparent" => {.scope}
  | "opaque" | "reconstructed scope, opaque" => {.scopeAndOpacity}
  | "transparent" => {.surface, .scope}
  | _ => ∅

/-- Long scrambling has the readings that the paper reports. -/
theorem acceptable_iff_available (x : Example) {o : Order} (ho : x.order = some o) :
    ∀ r ∈ x.datum.readings,
      r.2 = .acceptable ↔ ∃ ρ ∈ readingsNamed r.1, Available longScrambling o ρ := by
  simp only [Available, conditionC_sentence_iff, forall_meanings_form_iff]
  cases x <;> cases ho <;> decide

/-! ### Binding -/

/-- The matrix clause *every girl thinks that `C`*, whose subject has made a short step. -/
def everyGirlThinks (C : Object) : Object :=
  item (.op .everyGirl) * thinks (mark (.pro .everyGirl)) C

/-- *A ghost that loves her, every girl thinks that Sangita saw*. -/
def boundForm (k : Mechanism) : LF :=
  logicalForm (ghostThatLoves .matrix (.inr .everyGirl))
    (moved everyGirlThinks (ghostThatLoves .matrix (.inr .everyGirl)) k)

theorem boundForm_neglect : boundForm .neglect =
    rootForm (tree% [⟨Item.op .everyGirl⟩ [λ (Label.pro .everyGirl)
      (thinksForm (.tr (.pro .everyGirl))
        (clauseForm (ghostForm .matrix (.inr (.pro .everyGirl)))))]]) := rfl

theorem boundForm_quantifier : boundForm .quantifier =
    rootForm (tree% [(ghostForm .matrix (.inr (.pro .everyGirl))) [λ (Label.quantifier)
      [⟨Item.op .everyGirl⟩ [λ (Label.pro .everyGirl)
        (thinksForm (.tr (.pro .everyGirl)) (clauseForm (.tr .quantifier)))]]]]) := rfl

/-- With neglect, a quantificational subject binds a pronoun in the phrase that has moved over
it. -/
theorem meanings_boundForm_neglect :
    M.meanings (boundForm .neglect) = [⟨.s ⇒ .t, fun _ s ↦ ∀ x ∈ M.girl, ∀ t ∈ M.acc x s,
      M.det (M.ghostsLoving x s) {y | t ∈ M.saw M.sangita y}⟩] := by
  rw [boundForm_neglect]
  exact Eq.trans (meanings_rootForm <| interpret_fa (interpret_word_eq rfl) <|
    interpret_binder_eq _ <| meanings_thinksForm (interpret_tr ..) <|
    meanings_clauseForm_quantifier (meanings_ghostForm _ (interpret_tr ..))) rfl

-- with a trace of type `⟨et,t⟩` the pronoun is free
theorem meanings_boundForm_quantifier :
    M.meanings (boundForm .quantifier) = [⟨.s ⇒ .t, fun g s ↦ ∀ x ∈ M.girl, ∀ t ∈ M.acc x s,
      M.det (M.ghostsLoving (g (.pro .everyGirl)) s) {y | t ∈ M.saw M.sangita y}⟩] := by
  rw [boundForm_quantifier]
  have h : M.meanings (.tr .quantifier) =
      [⟨(.e ⇒ .t) ⇒ .t, fun g ↦ (g .quantifier : (E → Prop) → Prop)⟩] := interpret_tr ..
  exact Eq.trans (meanings_rootForm <| interpret_ba (meanings_ghostForm _ (interpret_tr ..)) <|
    interpret_binder_eq _ <| interpret_fa (interpret_word_eq rfl) <| interpret_binder_eq _ <|
    meanings_thinksForm (interpret_tr ..) <| meanings_clauseForm_quantifier h) rfl

/-- *A ghost that loves Pratap, its sister thinks that Sangita saw*, where the pronoun is a mark for
the moved phrase. -/
def crossoverForm (k : Mechanism) : LF :=
  logicalForm (ghostThatLoves .matrix (.inl .pratap))
    (moved (thinks (item .sister * mark .individual)) (ghostThatLoves .matrix (.inl .pratap)) k)

theorem crossoverForm_individual : crossoverForm .individual =
    rootForm (tree% [(ghostForm .matrix (.inl .pratap)) [λ (Label.individual)
      (thinksForm (tree% [⟨Item.sister⟩ (.tr .individual)]) (clauseForm (.tr .individual)))]]) :=
  rfl

theorem crossoverForm_quantifier : crossoverForm .quantifier =
    rootForm (tree% [(ghostForm .matrix (.inl .pratap)) [λ (Label.individual) [λ (Label.quantifier)
      (thinksForm (tree% [⟨Item.sister⟩ (.tr .individual)]) (clauseForm (.tr .quantifier)))]]]) :=
  rfl

theorem crossoverForm_neglect : crossoverForm .neglect =
    rootForm (thinksForm (tree% [⟨Item.sister⟩ (.tr .individual)])
      (clauseForm (ghostForm .matrix (.inl .pratap)))) :=
  rfl

theorem meanings_sister : M.meanings (tree% [⟨Item.sister⟩ (.tr .individual)]) =
    [⟨.e, fun g ↦ M.sister (g .individual)⟩] :=
  Eq.trans (interpret_fa (interpret_word_eq rfl) (interpret_tr ..)) rfl

/-- With a trace of type `e` the moved phrase binds a pronoun that it crosses. -/
theorem meanings_crossoverForm_individual :
    M.meanings (crossoverForm .individual) = [⟨.s ⇒ .t, fun _ s ↦
      M.det (M.ghostsLoving M.pratap s)
        {x | ∀ t ∈ M.acc (M.sister x) s, t ∈ M.saw M.sangita x}⟩] := by
  rw [crossoverForm_individual]
  exact Eq.trans (meanings_rootForm <| interpret_fa
    (meanings_ghostForm (y := fun _ ↦ M.pratap) _ (interpret_word_eq rfl)) <|
    interpret_binder_eq _ <| meanings_thinksForm meanings_sister <|
    meanings_clauseForm_individual (interpret_tr ..)) rfl

/-- With a trace of type `⟨et,t⟩` it cannot, since pronouns are of type `e`. -/
theorem meanings_crossoverForm_quantifier : M.meanings (crossoverForm .quantifier) = [] := by
  rw [crossoverForm_quantifier]
  have h : M.meanings (.tr .quantifier) =
      [⟨(.e ⇒ .t) ⇒ .t, fun g ↦ (g .quantifier : (E → Prop) → Prop)⟩] := interpret_tr ..
  have h₁ := meanings_ghostForm (M := M) (n := .inl .pratap) (y := fun _ ↦ M.pratap) .matrix
    (interpret_word_eq rfl)
  have h₂ := interpret_binder_eq .individual <| interpret_binder_eq .quantifier <|
    meanings_thinksForm (M := M) meanings_sister (meanings_clauseForm_quantifier h)
  have h₃ : M.meanings (.bin (ghostForm .matrix (.inl .pratap)) (.binder .individual
      (.binder .quantifier (thinksForm (tree% [⟨Item.sister⟩ (.tr .individual)])
        (clauseForm (.tr .quantifier)))))) = [] := by
    simp only [Model.meanings] at h₁ ⊢
    rw [interpret_bin, h₁, h₂]
    rfl
  simp only [Model.meanings] at h₃
  simp [Model.meanings, rootForm, h₃]

-- with neglect the pronoun is free
theorem meanings_crossoverForm_neglect :
    M.meanings (crossoverForm .neglect) = [⟨.s ⇒ .t, fun g s ↦
      ∀ t ∈ M.acc (M.sister (g .individual)) s,
        M.det (M.ghostsLoving M.pratap s) {x | t ∈ M.saw M.sangita x}⟩] := by
  rw [crossoverForm_neglect]
  exact Eq.trans (meanings_rootForm <| meanings_thinksForm meanings_sister <|
    meanings_clauseForm_quantifier (meanings_ghostForm (y := fun _ ↦ M.pratap) _
      (interpret_word_eq rfl))) rfl

end PooleKeine2024
