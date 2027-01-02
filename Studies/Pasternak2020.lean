/-
Copyright (c) 2027 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Composition.Interpret
public import Linglib.Semantics.Composition.Rules
public import Linglib.Semantics.Composition.Sorts
public import Linglib.Semantics.Quantifier.Basic

/-!
# Pasternak (2020): Compositional trace conversion

If movement is merging a phrase again, the lower position holds the phrase itself and not a trace.
In the inverse scope reading of *A student likes every teacher*, *every teacher* is then a
quantifier where it lands and should be a variable where it started. Trace conversion replaces the
lower determiner by a bound definite one, so that the lower copy means "the teacher $z$". As an
operation on logical forms it alters a structure that is already built, and as a rule of
interpretation it gives one phrase two meanings.

The paper gives the phrase one meaning in both positions, relative to a *swap state*. A state
provides, for each index and each quantifier, a quantifier that is used in its place, and the
determiner *every* with index 2 denotes whatever the state swaps in for the universal quantifier at
2. Abstraction over 2 makes a predicate of individuals: it is true of $z$ if its body is true at
the state that swaps in "the $z$" at 2. A sentence is interpreted at the state that swaps every
quantifier for itself, so a phrase is a quantifier unless an abstraction intervenes.

Here the logical forms contain the same phrase twice, and their meanings are computed for the two
scopes of the sentence. An abstraction that swaps in a whole quantifier gives scope
reconstruction. The noun of the moved phrase restricts the lower position, so two verb phrases that
phrases have moved out of can have the same meaning only if the nouns agree, which accounts for
the ellipsis in *Polly visited every town that is near the one Erik did* and its absence with
*lake* for *one*. The same abstraction over worlds and degrees gives *must* scope over negation and
lets the *than*-clause of a comparative merge after *-er* has moved.

## Implementation notes

* A swap state is an assignment whose indices have the type of functions from quantifiers to
  quantifiers. The paper's abstraction is then the library's abstraction over an index followed by
  an operator that takes an individual $z$ to the constant function to "the $z$". The paper has
  the two as one abstractor.
* The state for quantifiers over individuals, the one for worlds, and the one for degrees are
  parts of one assignment, as is the world of evaluation.
* A predicate can be undefined of an individual, and a quantifier counts the individuals that its
  arguments are true of.
* The denotations of the modals and of *-er* are arbitrary, as the paper leaves them open. With a
  restrictor, *must* has to be conservative for the meaning to be that of the traditional logical
  form, since the restrictor is also interpreted below.
* The paper gives no denotation for the operator of a relative clause, and here it is arbitrary.
* States of lower type, which swap quantifiers without their restrictors, are left out, as is the
  combination with assignments for pronouns.

## References

* [pasternak-2020]
* [fox-2002]
* [sauerland-2004b]
* [bhatt-pancheva-2004]
* [iatridou-zeijlstra-2013]
* [heim-kratzer-1998]
-/

@[expose] public section

namespace Pasternak2020

open ManySorted Interpreter ConstituentStructure

/-! ### Swap states -/

/-- The type of a truth value that may be undefined. -/
abbrev o : Ty Base := .comp .M .t

/-- The type of a predicate of things of sort `a`, which may be undefined of some. -/
abbrev pred (a : Base) : Ty Base := .base a ⇒ o

/-- The type of a quantifier over things of sort `a` with its restrictor. -/
abbrev quant (a : Base) : Ty Base := pred a ⇒ pred a ⇒ o

/-- What a constituent is interpreted relative to. -/
inductive Label
  /-- The swap at the index `n` for the quantifiers over things of sort `a`. -/
  | swap (a : Base) (n : ℕ)
  /-- The world of evaluation. -/
  | world
  deriving DecidableEq

/-- A swap gives a quantifier for a quantifier. -/
abbrev Label.type : Label → Ty Base
  | .swap a _ => quant a ⇒ quant a
  | .world => .s

variable {M : Domains}

/-- A swap state with a world of evaluation. -/
abbrev State (M : Domains) : Type := ∀ i : Label, i.type.Dom M.Dom

/-- A partial truth value is true. -/
def Holds (p : Part Prop) : Prop := ∃ q ∈ p, q

@[simp] theorem holds_some {q : Prop} : Holds (Part.some q) ↔ q := by
  simp [Holds, Part.mem_some_iff, -eq_iff_iff]

@[simp] theorem holds_assert {q : Prop} {p : q → Part Prop} :
    Holds (Part.assert q p) ↔ ∃ h, Holds (p h) := by
  simp only [Holds, Part.mem_assert_iff]
  exact ⟨fun ⟨r, ⟨h, hr⟩, h'⟩ ↦ ⟨h, r, hr, h'⟩, fun ⟨h, r, hr, h'⟩ ↦ ⟨r, ⟨h, hr⟩, h'⟩⟩

@[simp] theorem map_not_some {q : Prop} : (Part.some q).map Not = Part.some (¬ q) :=
  Part.map_some ..

/-- A determiner denotation on predicates that may be undefined, which counts the things that they
are true of. -/
def ofDet {α : Type} (D : Quantifier.Det α) (P Q : α → Part Prop) : Part Prop :=
  .some (D {x | Holds (P x)} {x | Holds (Q x)})

/-- (43), (73): the bound definite determiner for `z`, which is undefined where the restrictor is
not true of `z`, and otherwise applies the scope to `z`. -/
def the {α : Type} (z : α) (P Q : α → Part Prop) : Part Prop :=
  .assert (Holds (P z)) fun _ ↦ Q z

section The

variable {α : Type} {z : α} {P Q : α → Part Prop}

@[simp] theorem holds_the : Holds (the z P Q) ↔ Holds (P z) ∧ Holds (Q z) := by
  simp [the]

@[simp] theorem dom_the : (the z P Q).Dom ↔ Holds (P z) ∧ (Q z).Dom := by
  simp [the, Part.assert]

/-- Negation keeps the presupposition of the bound definite determiner. -/
@[simp] theorem map_not_the : (the z P Q).map Not = the z P fun x ↦ (Q x).map Not :=
  rfl

end The

/-- (51), (76): the state that swaps every quantifier for itself. -/
def stay (w : M.world) : State M
  | .swap _ _ => id
  | .world => w

/-! ### The fragment -/

/-- The nouns of the examples. -/
inductive Noun
  | student | teacher | town | lake
  deriving DecidableEq

/-- The items of the examples. -/
inductive Item
  | some (n : ℕ)
  | every (n : ℕ)
  /-- The silent operator of a relative clause. -/
  | op (n : ℕ)
  | noun (N : Noun)
  | like
  | visit
  | leave
  | not
  | rivka
  /-- *can*, with a restrictor. -/
  | can (n : ℕ)
  /-- *must*, with a restrictor. -/
  | must (n : ℕ)
  /-- *must*, without a restrictor. -/
  | must' (n : ℕ)
  /-- The silent restrictor of a modal. -/
  | res
  | er (n : ℕ)
  /-- The type shift that gives a quantifier a trivial restrictor. -/
  | top
  | tall
  | jo
  | al
  /-- The operator by which an abstract over a swap is one over the individual swapped in. -/
  | bind (a : Base)
  /-- The operator by which an abstract over a swap is one over the quantifier swapped in. -/
  | reconstruct (a : Base)

/-- The interpretation of the items. -/
structure Model (M : Domains) [LinearOrder M.degree] where
  /-- The nouns. -/
  noun : Noun → Set M.entity
  /-- The silent operator of a relative clause. -/
  op : Quantifier.Det M.entity
  /-- *like* -/
  like : M.entity → M.entity → Prop
  /-- *visit* -/
  visit : M.entity → M.entity → Prop
  /-- *leave* -/
  leave : M.entity → Set M.world
  /-- *Rivka* -/
  rivka : M.entity
  /-- *can*, at a world. -/
  can : M.world → Quantifier.Det M.world
  /-- *must*, at a world. -/
  must : M.world → Quantifier.Det M.world
  /-- *must* without a restrictor, at a world. -/
  must' : M.world → Quantifier M.world
  /-- The worlds that the context restricts a modal to. -/
  res : Set M.world
  /-- *-er* -/
  er : Quantifier.Det M.degree
  /-- The height of an individual. -/
  height : M.entity → M.degree
  /-- *Jo* -/
  jo : M.entity
  /-- *Al* -/
  al : M.entity

variable [LinearOrder M.degree] (A : Model M)

/-- The type of an item and its value at a state. A quantificational item has the value that the
state swaps in at its index for the quantifier it stands for. -/
def Model.denote : Item → Σ a : Ty Base, State M → a.Dom M.Dom
  | .some n => ⟨quant .e, fun s ↦ s (.swap .e n) (ofDet .some)⟩
  | .every n => ⟨quant .e, fun s ↦ s (.swap .e n) (ofDet .every)⟩
  | .op n => ⟨quant .e, fun s ↦ s (.swap .e n) (ofDet A.op)⟩
  | .noun N => ⟨pred .e, fun _ x ↦ .some (x ∈ A.noun N)⟩
  | .like => ⟨(pred .e ⇒ o) ⇒ (pred .e ⇒ o) ⇒ o, fun _ Q Q' ↦
      Q' fun x ↦ Q fun y ↦ .some (A.like x y)⟩
  | .visit => ⟨(pred .e ⇒ o) ⇒ pred .e, fun _ Q x ↦ Q fun y ↦ .some (A.visit x y)⟩
  | .leave => ⟨pred .e, fun s x ↦ .some (s .world ∈ A.leave x)⟩
  | .not => ⟨o ⇒ o, fun _ p ↦ p.map Not⟩
  | .rivka => ⟨.e, fun _ ↦ A.rivka⟩
  | .can n => ⟨quant .s, fun s ↦ s (.swap .s n) (ofDet (A.can (s .world)))⟩
  | .must n => ⟨quant .s, fun s ↦ s (.swap .s n) (ofDet (A.must (s .world)))⟩
  | .must' n => ⟨pred .s ⇒ o, fun s ↦
      s (.swap .s n) (ofDet fun _ ↦ A.must' (s .world)) fun _ ↦ .some True⟩
  | .res => ⟨pred .s, fun _ w ↦ .some (w ∈ A.res)⟩
  | .er n => ⟨quant .d, fun s ↦ s (.swap .d n) (ofDet A.er)⟩
  | .top => ⟨quant .d ⇒ pred .d ⇒ o, fun _ K ↦ K fun _ ↦ .some True⟩
  | .tall => ⟨(pred .d ⇒ o) ⇒ pred .e, fun _ G x ↦ G fun d ↦ .some (d ≤ A.height x)⟩
  | .jo => ⟨.e, fun _ ↦ A.jo⟩
  | .al => ⟨.e, fun _ ↦ A.al⟩
  | .bind a => ⟨((quant a ⇒ quant a) ⇒ o) ⇒ pred a, fun _ F z ↦ F fun _ ↦ the z⟩
  | .reconstruct a => ⟨((quant a ⇒ quant a) ⇒ o) ⇒ (pred a ⇒ o) ⇒ o, fun _ F Q ↦ F fun _ _ ↦ Q⟩

/-- The logical forms. -/
abbrev LF : Type := ConstituentStructure (Node Label) (Item ⊕ Label)

/-- Functional Application, and Predicate Modification, which does not apply here. -/
abbrev grammar : Language (Ty Base) := application.sum generalizedPredicateModification

/-- The meanings of a logical form relative to a state. -/
def Model.meanings (t : LF) : List (Σ a : Ty Base, State M → a.Dom M.Dom) :=
  t.interpret grammar M.Dom Label.type
    (W := fun a ↦ State M → a.Dom M.Dom) (fun x ↦ x) fun i ↦ [A.denote i]

/-- Abstraction over the index `n` of the quantifiers over things of sort `a`. -/
def lam (a : Base) (n : ℕ) (X : LF) : LF := tree% [⟨Item.bind a⟩ [λ (Label.swap a n) (X)]]

/-- Reconstructing abstraction. -/
def lam' (a : Base) (n : ℕ) (X : LF) : LF :=
  tree% [⟨Item.reconstruct a⟩ [λ (Label.swap a n) (X)]]

/-- The abstraction over the world of evaluation. -/
def int (X : LF) : LF := .binder .world X

/-- A determiner phrase. -/
def dp (D : ℕ → Item) (n : ℕ) (N : Noun) : LF := tree% [⟨D n⟩ ⟨Item.noun N⟩]

variable {A} {X Y : LF}

theorem meanings_word (i : Item) : A.meanings (.word i) = [A.denote i] := by
  simp [Model.meanings]

/-- (45), (75): an abstract is true of `z` if its body is true at the state that swaps in the bound
determiner for `z`. -/
theorem meanings_lam {a : Base} (n : ℕ) {f : State M → Part Prop}
    (h : A.meanings X = [⟨o, f⟩]) : A.meanings (lam a n X) =
      [⟨pred a, fun s z ↦ f (Function.update s (.swap a n) fun _ ↦ the z)⟩] :=
  Eq.trans (interpret_fa (meanings_word _) (interpret_binder_eq _ h)) rfl

/-- (60): a reconstructing abstract is true of a quantifier if its body is true at the state that
swaps in that quantifier. -/
theorem meanings_lam' {a : Base} (n : ℕ) {f : State M → Part Prop}
    (h : A.meanings X = [⟨o, f⟩]) : A.meanings (lam' a n X) =
      [⟨(pred a ⇒ o) ⇒ o, fun s Q ↦ f (Function.update s (.swap a n) fun _ _ ↦ Q)⟩] :=
  Eq.trans (interpret_fa (meanings_word _) (interpret_binder_eq _ h)) rfl

theorem meanings_int {a : Ty Base} {f : State M → a.Dom M.Dom} (h : A.meanings X = [⟨a, f⟩]) :
    A.meanings (int X) = [⟨.s ⇒ a, fun s w ↦ f (Function.update s .world w)⟩] :=
  interpret_binder_eq _ h

theorem meanings_some (n : ℕ) (N : Noun) : A.meanings (dp .some n N) = [⟨pred .e ⇒ o, fun s Q ↦
    s (.swap .e n) (ofDet .some) (fun x ↦ .some (x ∈ A.noun N)) Q⟩] :=
  Eq.trans (interpret_fa (meanings_word _) (meanings_word _)) rfl

theorem meanings_every (n : ℕ) (N : Noun) : A.meanings (dp .every n N) = [⟨pred .e ⇒ o, fun s Q ↦
    s (.swap .e n) (ofDet .every) (fun x ↦ .some (x ∈ A.noun N)) Q⟩] :=
  Eq.trans (interpret_fa (meanings_word _) (meanings_word _)) rfl

theorem meanings_not {f : State M → Part Prop} (h : A.meanings X = [⟨o, f⟩]) :
    A.meanings (tree% [⟨Item.not⟩ (X)]) = [⟨o, fun s ↦ (f s).map Not⟩] :=
  Eq.trans (interpret_fa (meanings_word _) h) rfl

variable (A) in
/-- A logical form means `p` at the world `w` if it has one meaning, which at the state that swaps
nothing is `p`. -/
def Model.Means (t : LF) (w : M.world) (p : Part Prop) : Prop :=
  ∃ f : State M → Part Prop, A.meanings t = [⟨o, f⟩] ∧ f (stay w) = p

/-! ### Determiner phrases -/

/-- *A student likes every teacher*, with both phrases where they start. -/
def base : LF := tree% [(dp .some 1 .student) [⟨Item.like⟩ (dp .every 2 .teacher)]]

/-- The sentence after movement of the subject. -/
def surface : LF := tree% [(dp .some 1 .student) (lam .e 1 base)]

/-- (3): the sentence after movement of the object over the subject. -/
def inverse : LF := tree% [(dp .every 2 .teacher) (lam .e 2 surface)]

theorem meanings_base : A.meanings base = [⟨o, fun s ↦
    s (.swap .e 1) (ofDet .some) (fun x ↦ .some (x ∈ A.noun .student)) fun x ↦
      s (.swap .e 2) (ofDet .every) (fun y ↦ .some (y ∈ A.noun .teacher)) fun y ↦
        .some (A.like x y)⟩] :=
  Eq.trans (interpret_ba (meanings_some 1 _) (interpret_fa (meanings_word _) (meanings_every 2 _)))
    rfl

theorem meanings_surface : A.meanings surface = [⟨o, fun s ↦
    s (.swap .e 1) (ofDet .some) (fun x ↦ .some (x ∈ A.noun .student)) fun x ↦
      the x (fun x ↦ .some (x ∈ A.noun .student)) fun x ↦
        s (.swap .e 2) (ofDet .every) (fun y ↦ .some (y ∈ A.noun .teacher)) fun y ↦
          .some (A.like x y)⟩] :=
  Eq.trans (interpret_fa (meanings_some 1 _) (meanings_lam 1 meanings_base)) rfl

/-- Movement of the subject gives the subject wide scope. -/
theorem means_surface (w : M.world) : A.Means surface w
    (.some (∃ x ∈ A.noun .student, ∀ y ∈ A.noun .teacher, A.like x y)) := by
  refine ⟨_, meanings_surface, ?_⟩
  simp [stay, ofDet, Quantifier.Det.some, Quantifier.Det.every, Set.Nonempty,
    Set.subset_def]

/-- (52): movement of the object over the subject gives the object wide scope. -/
theorem means_inverse (w : M.world) : A.Means inverse w
    (.some (∀ y ∈ A.noun .teacher, ∃ x ∈ A.noun .student, A.like x y)) := by
  refine ⟨_, Eq.trans (interpret_fa (meanings_every 2 _) (meanings_lam 2 meanings_surface)) rfl, ?_⟩
  simp [stay, ofDet, Quantifier.Det.some, Quantifier.Det.every, Set.Nonempty,
    Set.subset_def]
  exact forall₂_congr fun y hy ↦ exists_congr fun x ↦ by tauto

/-- *not every student leave*, with the subject where it starts. -/
def notLeave : LF := tree% [⟨Item.not⟩ [(dp .every 1 .student) ⟨Item.leave⟩]]

theorem meanings_notLeave : A.meanings notLeave = [⟨o, fun s ↦
    (s (.swap .e 1) (ofDet .every) (fun x ↦ .some (x ∈ A.noun .student)) fun x ↦
      .some (s .world ∈ A.leave x)).map Not⟩] :=
  meanings_not <| Eq.trans (interpret_fa (meanings_every 1 _) (meanings_word _)) rfl

/-- (54a): *every student didn't leave* on its surface scope. -/
theorem means_lam_notLeave (w : M.world) :
    A.Means (tree% [(dp .every 1 .student) (lam .e 1 notLeave)]) w
      (.some (∀ x ∈ A.noun .student, w ∉ A.leave x)) := by
  refine ⟨_, Eq.trans
    (interpret_fa (meanings_every 1 _) (meanings_lam 1 meanings_notLeave)) rfl, ?_⟩
  simp +contextual [stay, ofDet, Quantifier.Det.every, Set.subset_def]

/-- (63): with reconstructing abstraction the moved phrase has scope under negation. -/
theorem means_lam'_notLeave (w : M.world) :
    A.Means (tree% [(dp .every 1 .student) (lam' .e 1 notLeave)]) w
      (.some (¬ ∀ x ∈ A.noun .student, w ∈ A.leave x)) := by
  refine ⟨_, Eq.trans
    (interpret_ba (meanings_every 1 _) (meanings_lam' 1 meanings_notLeave)) rfl, ?_⟩
  simp [stay, ofDet, Quantifier.Det.every, Set.subset_def]

-- (54b): the higher copy is not interpreted
theorem means_notLeave (w : M.world) :
    A.Means notLeave w (.some (¬ ∀ x ∈ A.noun .student, w ∈ A.leave x)) := by
  refine ⟨_, meanings_notLeave, ?_⟩
  simp [stay, ofDet, Quantifier.Det.every, Set.subset_def]

/-! ### Ellipsis -/

variable (A) in
/-- Two constituents have the same meaning up to the indices `n` and `m` if they have the same
value whenever the state swaps in the bound determiner for one individual at the two indices. -/
def Model.Matches (X : LF) (n : ℕ) (Y : LF) (m : ℕ) : Prop :=
  ∃ (a : Ty Base) (f f' : State M → a.Dom M.Dom), A.meanings X = [⟨a, f⟩] ∧
    A.meanings Y = [⟨a, f'⟩] ∧ ∀ (s : State M) (z : M.entity),
      f (Function.update s (.swap .e n) fun _ ↦ the z) =
        f' (Function.update s (.swap .e m) fun _ ↦ the z)

/-- The verb phrase *visited every `N`*, which *every `N`* moves out of. -/
def visitedEvery (n : ℕ) (N : Noun) : LF := tree% [⟨Item.visit⟩ (dp .every n N)]

/-- The verb phrase of a relative clause on the noun `N`, whose operator moves with a copy of the
noun. -/
def visitedOp (n : ℕ) (N : Noun) : LF := tree% [⟨Item.visit⟩ (dp .op n N)]

theorem meanings_visitedEvery (n : ℕ) (N : Noun) : A.meanings (visitedEvery n N) =
    [⟨pred .e, fun s x ↦ s (.swap .e n) (ofDet .every) (fun y ↦ .some (y ∈ A.noun N)) fun y ↦
      .some (A.visit x y)⟩] :=
  Eq.trans (interpret_fa (meanings_word _) (meanings_every n N)) rfl

theorem meanings_visitedOp (n : ℕ) (N : Noun) : A.meanings (visitedOp n N) =
    [⟨pred .e, fun s x ↦ s (.swap .e n) (ofDet A.op) (fun y ↦ .some (y ∈ A.noun N)) fun y ↦
      .some (A.visit x y)⟩] :=
  Eq.trans (interpret_fa (meanings_word _) (interpret_fa (meanings_word _) (meanings_word _))) rfl

/-- The verb phrase of a clause with *every `N`* has the meaning of the verb phrase of a relative
clause on `N'` exactly if the nouns have the same extension. So *visited every town that is near
the lake Erik did* has no licensed ellipsis, and the sentence with *one* for *lake* does. -/
theorem matches_visited_iff [Nonempty M.world] (n m : ℕ) (N N' : Noun) :
    A.Matches (visitedEvery n N) n (visitedOp m N') m ↔ A.noun N = A.noun N' := by
  constructor
  · rintro ⟨a, f, f', h, h', hf⟩
    rw [meanings_visitedEvery] at h
    rw [meanings_visitedOp] at h'
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (List.singleton_inj.1 h)
    obtain rfl := eq_of_heq h
    obtain rfl := eq_of_heq (Sigma.mk.inj (List.singleton_inj.1 h')).2
    ext z
    obtain ⟨w⟩ := ‹Nonempty M.world›
    simpa using congrArg Part.Dom (congrFun (hf (stay w) z) z)
  · intro h
    exact ⟨_, _, _, meanings_visitedEvery n N, meanings_visitedOp m N', fun s z ↦ by simp [h]⟩

/-! ### Modals -/

/-- *Rivka leave the party*. -/
def rivkaLeave : LF := tree% [⟨Item.leave⟩ ⟨Item.rivka⟩]

theorem meanings_rivkaLeave : A.meanings (int rivkaLeave) = [⟨pred .s, fun _ w ↦
    .some (w ∈ A.leave A.rivka)⟩] :=
  Eq.trans (meanings_int <| interpret_fa (meanings_word _) (meanings_word _)) rfl

/-- (77a): *Rivka cannot leave the party*. -/
def cannot : LF := tree% [⟨Item.not⟩ [[⟨Item.can 1⟩ ⟨Item.res⟩] (int rivkaLeave)]]

/-- (86): negation has scope over *can*. -/
theorem means_cannot (w : M.world) :
    A.Means cannot w (.some (¬ A.can w A.res (A.leave A.rivka))) := by
  refine ⟨_, meanings_not <| Eq.trans (interpret_fa (interpret_fa (meanings_word _)
    (meanings_word _)) meanings_rivkaLeave) rfl, ?_⟩
  simp [stay, ofDet]

/-- (77b): *Rivka must not leave the party*. -/
def mustNot : LF :=
  tree% [[⟨Item.must 1⟩ ⟨Item.res⟩]
    (lam .s 1 (tree% [⟨Item.not⟩ [[⟨Item.must 1⟩ ⟨Item.res⟩] (int rivkaLeave)]]))]

/-- (91): a conservative *must* has scope over negation. -/
theorem means_mustNot (w : M.world) (h : (A.must w).Conservative) :
    A.Means mustNot w (.some (A.must w A.res (A.leave A.rivka)ᶜ)) := by
  have h₁ : A.meanings (tree% [⟨Item.must 1⟩ ⟨Item.res⟩]) = [⟨pred .s ⇒ o, fun s ↦
      s (.swap .s 1) (ofDet (A.must (s .world))) fun w ↦ .some (w ∈ A.res)⟩] :=
    Eq.trans (interpret_fa (meanings_word _) (meanings_word _)) rfl
  refine ⟨_, Eq.trans (interpret_fa h₁ <| meanings_lam 1 <| meanings_not <|
    interpret_fa h₁ meanings_rivkaLeave) rfl, ?_⟩
  simp [stay, ofDet]
  rw [h _ (A.leave A.rivka)ᶜ]
  rfl

/-- (92): the sentence with a modal that has no restrictor in the syntax. -/
def mustNot' : LF :=
  tree% [⟨Item.must' 1⟩ (lam .s 1 (tree% [⟨Item.not⟩ [⟨Item.must' 1⟩ (int rivkaLeave)]]))]

/-- (98): the modal has scope over negation without the restrictor as well. -/
theorem means_mustNot' (w : M.world) :
    A.Means mustNot' w (.some (A.must' w (A.leave A.rivka)ᶜ)) := by
  refine ⟨_, Eq.trans (interpret_fa (meanings_word _) <| meanings_lam 1 <| meanings_not <|
    interpret_fa (meanings_word _) meanings_rivkaLeave) rfl, ?_⟩
  simp [stay, ofDet]
  rfl

/-! ### Comparatives -/

/-- `x` *is tall*, with *-er* of index `n` in the position of its degree. -/
def isTall (x : Item) (n : ℕ) : LF := tree% [⟨x⟩ [⟨Item.tall⟩ [⟨Item.top⟩ ⟨Item.er n⟩]]]

/-- (111): *Jo is taller than Al is*, with the *than*-clause merged after *-er* has moved. -/
def taller : LF := tree% [[⟨Item.er 1⟩ (lam .d 2 (isTall .al 2))] (lam .d 1 (isTall .jo 1))]

theorem meanings_isTall {x : Item} {y : M.entity} (n : ℕ) (h : A.denote x = ⟨.e, fun _ ↦ y⟩) :
    A.meanings (isTall x n) = [⟨o, fun s ↦ s (.swap .d n) (ofDet A.er) (fun _ ↦ .some True)
      fun d ↦ .some (d ≤ A.height y)⟩] :=
  Eq.trans (interpret_ba ((meanings_word x).trans (by rw [h])) <| interpret_fa (meanings_word _) <|
    interpret_fa (meanings_word _) (meanings_word _)) rfl

/-- (125): *-er* relates the degrees to which Al is tall to those to which Jo is. -/
theorem means_taller (w : M.world) :
    A.Means taller w (.some (A.er (.Iic (A.height A.al)) (.Iic (A.height A.jo)))) := by
  refine ⟨_, Eq.trans (interpret_fa (interpret_fa (meanings_word _) <|
    meanings_lam 2 <| meanings_isTall 2 rfl) <| meanings_lam 1 <| meanings_isTall 1 rfl) rfl, ?_⟩
  simp [stay, ofDet]
  rfl

/-- (103b): *-er* holds of two sets of degrees if some degree is in the second and not in the
first. -/
def er {D : Type} : Quantifier.Det D := fun A B ↦ (B \ A).Nonempty

theorem er_Iic {D : Type} [LinearOrder D] (a b : D) : er (.Iic a) (.Iic b) ↔ a < b :=
  ⟨fun ⟨_, h, h'⟩ ↦ (not_le.1 h').trans_le h, fun h ↦ ⟨b, le_rfl, not_le.2 h⟩⟩

/-- With this *-er* the sentence says that Jo's height exceeds Al's. -/
theorem means_taller_er (h : A.er = er) (w : M.world) :
    A.Means taller w (.some (A.height A.al < A.height A.jo)) := by
  simpa only [h, er_Iic] using means_taller (A := A) w

end Pasternak2020
