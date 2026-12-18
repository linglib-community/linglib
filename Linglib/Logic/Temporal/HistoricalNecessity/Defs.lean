/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Setoid.Basic
public import Mathlib.Order.Monotone.Defs
public import Linglib.Logic.Modal.Basic
public import Linglib.Logic.Modal.Index.Basic
public import Linglib.Logic.Propositional.Basic

/-!
# Tense and historical necessity: frames, language and satisfaction

A frame for tense with necessity is a set of points with a relation for the tenses and a relation
for each necessity. This file defines the formulas of that language and the truth of a formula at
a point, where `G` and `H` are necessity along the tense relation and its converse and each other
necessity is necessity along its own relation. No conditions on the relations are built in: a law
that needs a necessity relation to be an equivalence relation, a step along the tense relation
followed by a step along a necessity relation to be a step along the second followed by a step
along the first, or the tense relation to be linear, is a theorem with that hypothesis.

A *T × W frame* is a family of equivalence relations on worlds indexed by times, *historical
equivalence*, that is antitone in the time. Its points are the world–time indices, its tense
relation moves the time within a world, and historical necessity is necessity along historical
equivalence at the time of the index.

## Main definitions

* `Temporal.Operator`: the tenses `G` and `H` and a necessity `nec m` for each `m`, with
  `Temporal.Operator.rel` the relation each is necessity along.
* `Temporal.Formula`: formulas in atoms, negation, conjunction and the operators.
* `Temporal.Formula.interpretation`: the interpretation of the language in the propositions about
  the points of a frame.
* `Temporal.Formula.Sat`: truth of a formula at a point, given a relation for the tenses and a
  relation for each necessity.
* `Temporal.TWFrame`: an antitone family of historical equivalences on worlds.
* `Temporal.TWFrame.ofDatedFacts`: the T × W frame in which worlds are equivalent at a time when
  they agree on the facts dated up to it.
* `Temporal.TWFrame.historical`: the relation between indices that historical necessity
  quantifies along on a T × W frame, where the tenses quantify along `Index.future`.

## Implementation notes

* The points, the two kinds of relation and the conditions on them as separate hypotheses are
  the frames of [zanardo-1996].
* [von-kutschera-1997] takes negation and material implication as the primitive connectives;
  `Formula` takes negation and conjunction, with `Formula.imp` and `Formula.or` derived.
* The formulas are the propositional formulas over the operators and one binary connective, and
  truth is the value of a formula under an interpretation, so the atoms and the operators that
  occur in a formula, and the results about any such value, are those of propositional formulas. A
  formula without the future tense is one in which `G` does not occur.
* The necessities are indexed by a type. [thomason-1984] has one, historical necessity, and
  [von-kutschera-1997] adds truth in all worlds at the time.
* The sources order time linearly. A T × W frame here is over any preorder, and the theorems that
  need linearity assume it.

## References

* [thomason-1984]
* [zanardo-1996]
* [von-kutschera-1997]
-/

@[expose] public section

open scoped SetRel ModalLogic

namespace Temporal

/-! ### The language -/

/-- The operators of the language: the tenses `G` and `H` and a necessity for each `m : M`. -/
inductive Operator (M : Type*) where
  /-- `G`, "it will always be that". -/
  | G : Operator M
  /-- `H`, "it has always been that". -/
  | H : Operator M
  /-- The necessity `m`. -/
  | nec : M → Operator M
  deriving DecidableEq

/-- The relation an operator is necessity along: the tense relation `F` for `G`, its converse for
`H`, and `R m` for the necessity `m`. -/
def Operator.rel {M I : Type*} (F : SetRel I I) (R : M → SetRel I I) : Operator M → SetRel I I
  | .G => F
  | .H => F.inv
  | .nec m => R m

/-- Formulas with the tenses `G` and `H` and a necessity for each `m : M`: the formulas in
negation, the operators and one binary connective, conjunction. -/
abbrev Formula (M Atom : Type*) : Type _ := Propositional.Formula (Operator M) Unit Atom

namespace Formula

variable {M Atom I : Type*}

/-- A sentential constant. -/
@[match_pattern] abbrev atom (p : Atom) : Formula M Atom := Propositional.Formula.atom p

/-- Negation. -/
@[match_pattern] abbrev neg (a : Formula M Atom) : Formula M Atom := Propositional.Formula.neg a

/-- Conjunction. -/
@[match_pattern] abbrev and (a b : Formula M Atom) : Formula M Atom := .bin () a b

/-- `G`, "it will always be that". -/
@[match_pattern] abbrev G (a : Formula M Atom) : Formula M Atom := .op .G a

/-- `H`, "it has always been that". -/
@[match_pattern] abbrev H (a : Formula M Atom) : Formula M Atom := .op .H a

/-- The necessity `m`. -/
@[match_pattern] abbrev nec (m : M) (a : Formula M Atom) : Formula M Atom := .op (.nec m) a

/-- The possibility dual to the necessity `m`. -/
def poss (m : M) (a : Formula M Atom) : Formula M Atom := .neg (.nec m (.neg a))

/-- The future tense `F`, `¬G¬`. -/
def Fut (a : Formula M Atom) : Formula M Atom := .neg (.G (.neg a))

/-- The past tense `P`, `¬H¬`. -/
def Pst (a : Formula M Atom) : Formula M Atom := .neg (.H (.neg a))

/-- Material implication, `¬(a ∧ ¬b)`. -/
protected def imp (a b : Formula M Atom) : Formula M Atom := .neg (.and a (.neg b))

/-- Disjunction, `¬(¬a ∧ ¬b)`. -/
protected def or (a b : Formula M Atom) : Formula M Atom := .neg (.and (.neg a) (.neg b))

/-- The interpretation of the language in the propositions about the points of a frame: `G` and
`H` are necessity along the relation `F` and its converse, and `nec m` is necessity along
`R m`. -/
def interpretation (F : SetRel I I) (R : M → SetRel I I) :
    Propositional.Interpretation (Operator M) Unit (I → Prop) where
  neg p i := ¬ p i
  op o := □[o.rel F R]
  bin _ p q i := p i ∧ q i

/-- `a.Sat F R V i` is the truth of the formula `a` at the point `i` under the valuation `V`,
where `G` and `H` are necessity along the relation `F` and its converse and `nec m` is necessity
along `R m`. -/
def Sat (F : SetRel I I) (R : M → SetRel I I) (V : Atom → I → Prop) (a : Formula M Atom) :
    I → Prop :=
  a.eval (interpretation F R) V

end Formula

/-! ### T × W frames -/

/-- A *T × W frame* on worlds `World` and times `T` is an antitone family of equivalence relations
on `World` indexed by `T` ([thomason-1984], [von-kutschera-1997]). -/
structure TWFrame (World T : Type*) [Preorder T] where
  /-- Historical equivalence `∼ₜ`, relating worlds that share their history up to `t`. -/
  sim : T → Setoid World
  /-- Worlds that share their history up to a time share it up to every earlier time. -/
  antitone_sim : Antitone sim

namespace TWFrame

variable {T World : Type*} [Preorder T]

/-- `F.alt t` is historical equivalence at `t` as a relation between worlds. -/
def alt (F : TWFrame World T) (t : T) : SetRel World World := {(w, v) | F.sim t w v}

@[simp] theorem mem_alt {F : TWFrame World T} {t : T} {w v : World} :
    w ~[F.alt t] v ↔ F.sim t w v := Iff.rfl

instance (F : TWFrame World T) (t : T) : (F.alt t).IsRefl := ⟨(F.sim t).refl'⟩

instance (F : TWFrame World T) (t : T) : (F.alt t).IsSymm := ⟨fun _ _ ↦ (F.sim t).symm'⟩

instance (F : TWFrame World T) (t : T) : (F.alt t).IsTrans := ⟨fun _ _ _ ↦ (F.sim t).trans'⟩

/-- The frame in which two worlds are historically equivalent at `t` when they agree on every
fact dated at or before `t`. -/
def ofDatedFacts {Fact : Type*} (time : Fact → T) (holds : World → Fact → Prop) :
    TWFrame World T where
  sim t := ⟨fun w w' ↦ ∀ f, time f ≤ t → (holds w f ↔ holds w' f),
    ⟨fun _ _ _ ↦ Iff.rfl, fun h f hf ↦ (h f hf).symm, fun h₁ h₂ f hf ↦ (h₁ f hf).trans (h₂ f hf)⟩⟩
  antitone_sim _ _ hle _ _ h f hf := h f (hf.trans hle)

@[simp] theorem sim_ofDatedFacts {Fact : Type*} {time : Fact → T} {holds : World → Fact → Prop}
    {t : T} {w v : World} :
    (ofDatedFacts time holds).sim t w v ↔ ∀ f, time f ≤ t → (holds w f ↔ holds v f) :=
  Iff.rfl

/-- `F.historical` relates an index `⟨w, t⟩` to the indices `⟨v, t⟩` with `v` historically
equivalent to `w` at `t`. -/
abbrev historical (F : TWFrame World T) : SetRel (Index World T) (Index World T) :=
  Index.modal F.alt

end TWFrame

end Temporal
