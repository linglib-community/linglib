module

public import Linglib.Semantics.Composition.Interpret
public import Linglib.Semantics.Composition.Rules
public import Linglib.Semantics.Composition.Sorts
public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Semantics.Situation.Quantifier
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.DeriveFintype

/-!
# Schwarz (2012): Situation Pronouns in Determiner Phrases

The noun of a quantified noun phrase may be evaluated at another situation than the verb of its
clause. If everyone in this room were outside, the room would be empty, and the people meant are in
the room. Verbs, weak noun phrases, and the parts of a modified noun do not allow this. Schwarz
derives both facts from the place of situation pronouns. Every predicate has a situation argument,
but only a strong determiner takes a situation pronoun, as its first argument. The pronoun is free,
or a binder $\Sigma$ identifies it with the situation of a clause.

The paper has three entries for *every* and takes them to be one, simplified where the full entry is
not needed. In the first the restrictor holds at the resource situation. In the second, for
Kusumoto's sentence *every fugitive is in jail*, it holds in some part of it. In the third, for
donkey sentences, each part of the resource situation that exemplifies the restrictor is part of a
situation in which the scope holds. The first two agree if the restrictor is persistent. The last
two agree if the scope is persistent and the resource situation is part of the situation that the
sentence is about.

Each of the phenomena that the paper brings together lies outside those conditions. In a transparent
interpretation under an attitude verb the resource situation is in another world, where the third
entry is false as soon as something exemplifies the restrictor. That someone is in jail throughout a
situation is not persistent, and the third entry makes Kusumoto's sentence false where the second
makes it true. That a donkey is the only one in a situation is not persistent either, and there the
second entry fails and the third does not. No one of the entries gives all three. Domain restriction
is within the conditions if the resource situation is part of the situation that the sentence is
about.

Zweig's sentences are about quantifiers in the restrictor and scope of a donkey sentence. *Every man
who owns a farm beats every donkey in it* is true whatever he beats if the pronoun of the second
*every* is bound in the scope of the first, and has its intuitive truth conditions if the pronoun is
bound by the whole sentence. *Every farmer who owns a donkey which has no fleas grooms it* is false
where the only donkey has fleas, since the donkey is without them in a smaller situation. A pronoun
on *no* does not help, because it leaves the situation of the verb as it was.

## Implementation notes

* $\Sigma$ is abstraction over the index of a situation pronoun followed by a word that applies the
  result to one situation twice. The paper has no other abstraction over situations. With
  abstraction over any index the types allow a transparent verb, so its explanation of the
  restriction on verbs rests on where pronouns and binders occur as well as on types.
* The pronoun of a donkey sentence is the definite *the donkey* with a situation pronoun bound in
  the scope of *every*, which gives the paper's truth conditions. The definite is the quantifier
  `Quantifier.Det.the`, though the paper takes definites not to be quantificational.
* Exemplification is `Situation.Exemplifies`, the notion that the paper names. The third entry is
  `Situation.resourceUniversal`.
* In the models of donkey sentences a situation is a finite set of facts.

## TODO

* The paper notes that situations of different worlds are related by counterparts and sets this
  aside. An entry for *every* that relates the two situations by counterparts and not by parthood
  could allow transparent interpretations; the paper does not state one.
* Weak and strong *exactly three*, and the comparison with Keshet's Situation Economy.

## References

* [schwarz-2012]
* [zweig-2006]
* [kusumoto-2005]
* [percus-2000]
* [keshet-2010]
* [buring-2004]
* [kratzer-1989]
-/

@[expose] public section

namespace Schwarz2012

open Interpreter ManySorted Situation Quantifier

/-! ### The grammar -/

section Composition

variable {E S : Type}

/-- Functional Application, and the Predicate Modification of (24b), at type `⟨e,⟨s,t⟩⟩`. -/
abbrev grammar : Language (Ty Base) := application.sum generalizedPredicateModification

/-- The domains of the types over individuals `E` and situations `S`. -/
abbrev Dom (E S : Type) : Base → Type := Domains.Dom { entity := E, world := S }

/-- A word is a denotation with its type. -/
abbrev Word (E S : Type) : Type := Σ a : Ty Base, a.Dom (Dom E S)

/-- The logical forms. -/
abbrev LF (E S : Type) : Type := ConstituentStructure Node (Word E S ⊕ ℕ)

/-- The indices 0 and 1 are those of situation pronouns and the others those of individuals. -/
abbrev index : ℕ → Ty Base
  | 0 | 1 => .s
  | _ => .e

/-- An assignment of situations and individuals to the indices. -/
abbrev Assignment (E S : Type) : Type := ∀ n, (index n).Dom (Dom E S)

/-- The meanings of a logical form relative to an assignment. -/
def meanings (t : LF E S) : List (Σ a : Ty Base, Assignment E S → a.Dom (Dom E S)) :=
  t.interpret grammar (Dom E S) index (fun x _ ↦ x) fun w ↦ [w]

theorem meanings_word (w : Word E S) : meanings (.word w) = [⟨w.1, fun _ ↦ w.2⟩] := rfl
theorem meanings_tr (n : ℕ) : meanings (E := E) (S := S) (.tr n) = [⟨index n, fun g ↦ g n⟩] := rfl

theorem meanings_fa {t₁ t₂ : LF E S} {a b : Ty Base}
    {f : Assignment E S → (a ⇒ b).Dom (Dom E S)} {x : Assignment E S → a.Dom (Dom E S)}
    (h₁ : meanings t₁ = [⟨a ⇒ b, f⟩]) (h₂ : meanings t₂ = [⟨a, x⟩]) :
    meanings (.bin t₁ t₂) = [⟨b, fun g ↦ f g (x g)⟩] := by
  simp only [meanings] at h₁ h₂ ⊢
  simp [h₁, h₂]

theorem meanings_ba {t₁ t₂ : LF E S} {a b : Ty Base}
    {f : Assignment E S → (a ⇒ b).Dom (Dom E S)} {x : Assignment E S → a.Dom (Dom E S)}
    (h₁ : meanings t₁ = [⟨a, x⟩]) (h₂ : meanings t₂ = [⟨a ⇒ b, f⟩]) :
    meanings (.bin t₁ t₂) = [⟨b, fun g ↦ f g (x g)⟩] := by
  simp only [meanings] at h₁ h₂ ⊢
  simp [h₁, h₂]

theorem meanings_pm {t₁ t₂ : LF E S} {f f' : Assignment E S → E → S → Prop}
    (h₁ : meanings t₁ = [⟨.e ⇒ .s ⇒ .t, f⟩]) (h₂ : meanings t₂ = [⟨.e ⇒ .s ⇒ .t, f'⟩]) :
    meanings (.bin t₁ t₂) = [⟨.e ⇒ .s ⇒ .t, fun g x s ↦ f g x s ∧ f' g x s⟩] := by
  simp only [meanings] at h₁ h₂ ⊢
  have h : (Ty.s ⇒ .t : Ty Base).Conjoinable := trivial
  simp [h₁, h₂, h, Application.rules_fn_self]
  rfl

theorem meanings_binder (n : ℕ) {t : LF E S} {a : Ty Base}
    {f : Assignment E S → a.Dom (Dom E S)} (h : meanings t = [⟨a, f⟩]) :
    meanings (.binder n t) = [⟨index n ⇒ a, fun g v ↦ f (Function.update g n v)⟩] := by
  simp only [meanings] at h ⊢
  simp [h]

/-! ### The lexicon -/

/-- The denotations of a determiner that takes a situation pronoun: the situation, the restrictor,
and the scope. -/
abbrev Entry (E S : Type) : Type := S → (E → Set S) → (E → Set S) → Set S

/-- (29), (30): a noun, a verb, or an adjective, of type `⟨e,⟨s,t⟩⟩`. -/
def pred (P : E → Set S) : Word E S := ⟨.e ⇒ .s ⇒ .t, fun x s ↦ s ∈ P x⟩

/-- A transitive verb, which takes its object first. -/
def rel (R : E → E → Set S) : Word E S := ⟨.e ⇒ .e ⇒ .s ⇒ .t, fun y x s ↦ s ∈ R x y⟩

/-- A strong determiner, whose first argument is a situation pronoun. -/
def strong (Q : Entry E S) : Word E S :=
  ⟨.s ⇒ (.e ⇒ .s ⇒ .t) ⇒ (.e ⇒ .s ⇒ .t) ⇒ .s ⇒ .t,
    fun r P P' s ↦ s ∈ Q r (fun x ↦ {t | P x t}) fun x ↦ {t | P' x t}⟩

/-- A weak determiner, which takes no situation pronoun and evaluates its two predicates at one
situation. -/
def weak (D : Det E) : Word E S :=
  ⟨(.e ⇒ .s ⇒ .t) ⇒ (.e ⇒ .s ⇒ .t) ⇒ .s ⇒ .t, fun P P' s ↦ D {x | P x s} {x | P' x s}⟩

/-- A determiner whose restrictor is evaluated at the situation of its pronoun. -/
def ofDet (D : Det E) : Entry E S := fun r P P' ↦ {s | D {x | r ∈ P x} {x | s ∈ P' x}}

/-- The word that with abstraction over a situation pronoun below it makes (33), the binder
$\Sigma$ of a pronoun by the situation of its clause. -/
def sigma : Word E S := ⟨(.s ⇒ .s ⇒ .t) ⇒ .s ⇒ .t, fun p s ↦ p s s⟩

/-- An attitude verb that quantifies over the situations `acc x s`. -/
def attitude (acc : E → S → Set S) : Word E S :=
  ⟨(.s ⇒ .t) ⇒ .e ⇒ .s ⇒ .t, fun p x s ↦ ∀ t ∈ acc x s, p t⟩

variable (Q Q' : Entry E S) (D : Det E) (N N' V : E → Set S) (R R' : E → E → Set S)
  (acc : E → S → Set S) (m : E)

/-! ### Transparent and opaque interpretations -/

/-- (28): *every man laughed*. -/
def quantified : LF E S := tree% [[[⟨strong Q⟩ (.tr 0)] ⟨pred N⟩] ⟨pred V⟩]

-- (32)
theorem meanings_quantified :
    meanings (quantified Q N V) = [⟨.s ⇒ .t, fun g s ↦ s ∈ Q (g 0) N V⟩] := rfl

-- (36a): bound above the attitude verb, the pronoun makes the noun transparent
theorem meanings_transparent :
    meanings (tree% [⟨sigma⟩ [λ 0 [⟨⟨.e, m⟩⟩ [⟨attitude acc⟩ (quantified Q N V)]]]]) =
      [⟨.s ⇒ .t, fun _ s ↦ ∀ t ∈ acc m s, t ∈ Q s N V⟩] :=
  Eq.trans (meanings_fa (meanings_word _) <| meanings_binder 0 <| meanings_ba (meanings_word _) <|
    meanings_fa (meanings_word _) <| meanings_quantified Q N V) rfl

-- (36b): bound below the attitude verb, the pronoun makes the noun opaque
theorem meanings_opaque :
    meanings (tree% [⟨⟨.e, m⟩⟩ [⟨attitude acc⟩ [⟨sigma⟩ [λ 0 (quantified Q N V)]]]]) =
      [⟨.s ⇒ .t, fun _ s ↦ ∀ t ∈ acc m s, t ∈ Q t N V⟩] :=
  Eq.trans (meanings_ba (meanings_word _) <| meanings_fa (meanings_word _) <|
    meanings_fa (meanings_word _) <| meanings_binder 0 <| meanings_quantified Q N V) rfl

/-! ### The restrictions on transparent interpretations -/

-- (39): a noun and its modifier are evaluated at one situation
theorem meanings_modified :
    meanings (tree% [[[⟨strong Q⟩ (.tr 0)] [⟨pred N⟩ ⟨pred N'⟩]] ⟨pred V⟩]) =
      [⟨.s ⇒ .t, fun g s ↦ s ∈ Q (g 0) (fun x ↦ N x ∩ N' x) V⟩] := rfl

-- (38): under an attitude verb a weak noun phrase has the opaque interpretation, whatever the
-- assignment
theorem meanings_weak :
    meanings (tree% [⟨⟨.e, m⟩⟩ [⟨attitude acc⟩ [[⟨weak D⟩ ⟨pred N⟩] ⟨pred V⟩]]]) =
      [⟨.s ⇒ .t, fun _ s ↦ ∀ t ∈ acc m s, D {x | t ∈ N x} {x | t ∈ V x}⟩] :=
  Eq.trans (meanings_ba (meanings_word _) <| meanings_fa (meanings_word _) <|
    meanings_fa (meanings_fa (meanings_word _) (meanings_word _)) (meanings_word _)) rfl

-- §3.3: no predicate and no weak determiner combines with a situation pronoun
theorem meanings_pred_pronoun : meanings (tree% [⟨pred V⟩ (.tr 0)]) = [] := rfl

theorem meanings_weak_pronoun :
    meanings (tree% [⟨weak (S := S) D⟩ (.tr 0)]) = [] := rfl

/-- With abstraction over situation pronouns apart from $\Sigma$, the types admit a transparent
verb: a clause combines with a pronoun as its situation, and vacuous abstraction restores the type
that the attitude verb selects. -/
theorem meanings_clause_pronoun :
    meanings (tree% [⟨⟨.e, m⟩⟩ [⟨attitude acc⟩ [λ 1 [[(.tr 2) ⟨pred V⟩] (.tr 0)]]]]) =
      [⟨.s ⇒ .t, fun g s ↦ ∀ t ∈ acc m s, g 0 ∈ V (g 2)⟩] :=
  Eq.trans (meanings_ba (meanings_word _) <| meanings_fa (meanings_word _) <| meanings_binder 1 <|
    meanings_fa (meanings_ba (meanings_tr 2) (meanings_word _)) (meanings_tr 0)) rfl

/-! ### Donkey sentences -/

/-- (42a): *every farmer who owns a donkey beats it*, where `t` is the restrictor of the indefinite
and the pronoun is the definite *the donkey*, its situation bound in the scope of *every*. -/
def donkey (t : LF E S) : LF E S :=
  tree% [⟨sigma⟩ [λ 0 [[[⟨strong Q⟩ (.tr 0)]
      [⟨pred N⟩ [λ 2 [[⟨weak Det.some⟩ (t)] [λ 3 [(.tr 2) [⟨rel R⟩ (.tr 3)]]]]]]]
    [λ 2 [⟨sigma⟩ [λ 1 [[[⟨strong (ofDet Det.the)⟩ (.tr 1)] ⟨pred N'⟩]
      [λ 3 [(.tr 2) [⟨rel R'⟩ (.tr 3)]]]]]]]]]]

/-- The proposition that the donkey sentence expresses, where `M s` is the restrictor of the
indefinite in a sentence about `s`. -/
def donkeyProp (M : S → E → Set S) : Set S :=
  {s | s ∈ Q s (fun x ↦ N x ∩ {t | Det.some {y | t ∈ M s y} {y | t ∈ R x y}})
    fun x ↦ {t | Det.the {y | t ∈ N' y} {y | t ∈ R' x y}}}

theorem meanings_donkey {t : LF E S} {M : S → E → Set S}
    (h : meanings t = [⟨.e ⇒ .s ⇒ .t, fun g y s ↦ s ∈ M (g 0) y⟩]) :
    meanings (donkey Q N N' R R' t) =
      [⟨.s ⇒ .t, fun _ s ↦ s ∈ donkeyProp Q N N' R R' M⟩] := by
  refine Eq.trans (meanings_fa (meanings_word _) <| meanings_binder 0 <|
    meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 0)) <|
      meanings_pm (meanings_word _) <| meanings_binder 2 <|
      meanings_fa (meanings_fa (meanings_word _) h) <| meanings_binder 3 <|
      meanings_ba (meanings_tr 2) <| meanings_fa (meanings_word _) (meanings_tr 3)) <|
    meanings_binder 2 <| meanings_fa (meanings_word _) <| meanings_binder 1 <|
    meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 1)) (meanings_word _)) <|
    meanings_binder 3 <| meanings_ba (meanings_tr 2) <|
    meanings_fa (meanings_word _) (meanings_tr 3)) ?_
  rfl

/-- *donkey which has no fleas*, in Zweig's (9). -/
def withNo (F : E → Set S) (H : E → E → Set S) (no : LF E S) : LF E S :=
  tree% [⟨pred N⟩ [λ 4 [[(no) ⟨pred F⟩] [λ 5 [(.tr 4) [⟨rel H⟩ (.tr 5)]]]]]]

theorem meanings_withNo_weak (F : E → Set S) (H : E → E → Set S) :
    meanings (withNo N F H (tree% ⟨weak Det.no⟩)) = [⟨.e ⇒ .s ⇒ .t, fun _ y s ↦
      s ∈ N y ∩ {t | Det.no {z | t ∈ F z} {z | t ∈ H y z}}⟩] := by
  refine Eq.trans (meanings_pm (meanings_word _) <| meanings_binder 4 <|
    meanings_fa (meanings_fa (meanings_word _) (meanings_word _)) <| meanings_binder 5 <|
    meanings_ba (meanings_tr 4) <| meanings_fa (meanings_word _) (meanings_tr 5)) ?_
  rfl

-- A situation pronoun on *no* moves the evaluation of *fleas* and leaves that of *has*
theorem meanings_withNo_strong (F : E → Set S) (H : E → E → Set S) :
    meanings (withNo N F H (tree% [⟨strong (ofDet Det.no)⟩ (.tr 0)])) =
      [⟨.e ⇒ .s ⇒ .t, fun g y s ↦
        s ∈ N y ∩ {t | Det.no {z | g 0 ∈ F z} {z | t ∈ H y z}}⟩] := by
  refine Eq.trans (meanings_pm (meanings_word _) <| meanings_binder 4 <|
    meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 0)) (meanings_word _)) <|
    meanings_binder 5 <| meanings_ba (meanings_tr 4) <|
    meanings_fa (meanings_word _) (meanings_tr 5)) ?_
  rfl

/-- Zweig's (10): *every man who owns a farm beats every donkey in it*, where `i` is the index of
the pronoun of the second *every*. The index 0 is bound by the whole sentence and the index 1 by the
scope of the first *every*. -/
def nested (F : E → Set S) (I : E → E → Set S) (i : ℕ) : LF E S :=
  tree% [⟨sigma⟩ [λ 0 [[[⟨strong Q⟩ (.tr 0)]
      [⟨pred N⟩ [λ 2 [[⟨weak Det.some⟩ ⟨pred F⟩] [λ 3 [(.tr 2) [⟨rel R⟩ (.tr 3)]]]]]]]
    [λ 2 [⟨sigma⟩ [λ 1 [[[⟨strong Q⟩ (.tr i)]
        [⟨pred N'⟩ [λ 4 [[[⟨strong (ofDet Det.the)⟩ (.tr 1)] ⟨pred F⟩]
          [λ 3 [(.tr 4) [⟨rel I⟩ (.tr 3)]]]]]]]
      [λ 3 [(.tr 2) [⟨rel R'⟩ (.tr 3)]]]]]]]]]]

/-- The proposition that Zweig's (10) expresses when the resource situation of the second *every* is
`k s t`, for `s` the situation of the sentence and `t` that of the scope of the first *every*. -/
def nestedProp (F : E → Set S) (I : E → E → Set S) (k : S → S → S) : Set S :=
  {s | s ∈ Q s (fun x ↦ N x ∩ {t | Det.some {y | t ∈ F y} {y | t ∈ R x y}}) fun x ↦
    {t | t ∈ Q (k s t) (fun y ↦ N' y ∩ {u | Det.the {z | t ∈ F z} {z | u ∈ I y z}}) (R' x)}}

theorem meanings_nested_topic (F : E → Set S) (I : E → E → Set S) :
    meanings (nested Q N N' R R' F I 0) =
      [⟨.s ⇒ .t, fun _ s ↦ s ∈ nestedProp Q N N' R R' F I fun s _ ↦ s⟩] := by
  refine Eq.trans (meanings_fa (meanings_word _) <| meanings_binder 0 <|
    meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 0)) <|
      meanings_pm (meanings_word _) <| meanings_binder 2 <|
      meanings_fa (meanings_fa (meanings_word _) (meanings_word _)) <| meanings_binder 3 <|
      meanings_ba (meanings_tr 2) <| meanings_fa (meanings_word _) (meanings_tr 3)) <|
    meanings_binder 2 <| meanings_fa (meanings_word _) <| meanings_binder 1 <|
    meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 0)) <|
      meanings_pm (meanings_word _) <| meanings_binder 4 <|
      meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 1)) (meanings_word _)) <|
      meanings_binder 3 <| meanings_ba (meanings_tr 4) <|
      meanings_fa (meanings_word _) (meanings_tr 3)) <|
    meanings_binder 3 <| meanings_ba (meanings_tr 2) <|
    meanings_fa (meanings_word _) (meanings_tr 3)) ?_
  rfl

theorem meanings_nested_local (F : E → Set S) (I : E → E → Set S) :
    meanings (nested Q N N' R R' F I 1) =
      [⟨.s ⇒ .t, fun _ s ↦ s ∈ nestedProp Q N N' R R' F I fun _ t ↦ t⟩] := by
  refine Eq.trans (meanings_fa (meanings_word _) <| meanings_binder 0 <|
    meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 0)) <|
      meanings_pm (meanings_word _) <| meanings_binder 2 <|
      meanings_fa (meanings_fa (meanings_word _) (meanings_word _)) <| meanings_binder 3 <|
      meanings_ba (meanings_tr 2) <| meanings_fa (meanings_word _) (meanings_tr 3)) <|
    meanings_binder 2 <| meanings_fa (meanings_word _) <| meanings_binder 1 <|
    meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 1)) <|
      meanings_pm (meanings_word _) <| meanings_binder 4 <|
      meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 1)) (meanings_word _)) <|
      meanings_binder 3 <| meanings_ba (meanings_tr 4) <|
      meanings_fa (meanings_word _) (meanings_tr 3)) <|
    meanings_binder 3 <| meanings_ba (meanings_tr 2) <|
    meanings_fa (meanings_word _) (meanings_tr 3)) ?_
  rfl

/-! ### Domain restriction -/

-- (65): *everyone is asleep and is being monitored by a research assistant*
theorem meanings_monitored :
    meanings (tree% [[[⟨strong Q⟩ (.tr 0)] ⟨pred N⟩]
      [⟨pred V⟩ [λ 2 [[⟨weak Det.some⟩ ⟨pred N'⟩] [λ 3 [(.tr 3) [⟨rel R⟩ (.tr 2)]]]]]]]) =
      [⟨.s ⇒ .t, fun g s ↦ s ∈ Q (g 0) N fun x ↦
        V x ∩ {t | Det.some {y | t ∈ N' y} {y | t ∈ R y x}}⟩] := by
  refine Eq.trans (meanings_fa (meanings_fa (meanings_fa (meanings_word _) (meanings_tr 0))
    (meanings_word _)) <| meanings_pm (meanings_word _) <| meanings_binder 2 <|
    meanings_fa (meanings_fa (meanings_word _) (meanings_word _)) <| meanings_binder 3 <|
    meanings_ba (meanings_tr 3) <| meanings_fa (meanings_word _) (meanings_tr 2)) ?_
  rfl

end Composition

/-! ### Three entries for *every* -/

section Entries

variable {E S : Type*} [PartialOrder S] {r s : S} {N V : E → Set S}

/-- (31): the restrictor holds at the resource situation. -/
def simpleEvery (r : S) (N V : E → Set S) : Set S := {s | ∀ x, r ∈ N x → s ∈ V x}

/-- (47): the restrictor holds somewhere in the resource situation. -/
def partEvery (r : S) (N V : E → Set S) : Set S := {s | ∀ x, (∃ t ≤ r, t ∈ N x) → s ∈ V x}

/-- (31) and (47) agree if the restrictor is persistent. -/
theorem partEvery_eq_simpleEvery (hN : ∀ x, IsUpperSet (N x)) :
    partEvery r N V = simpleEvery r N V :=
  Set.ext fun _ ↦ forall_congr' fun x ↦
    imp_congr_left ⟨fun ⟨_, ht, h⟩ ↦ hN x ht h, fun h ↦ ⟨r, le_rfl, h⟩⟩

variable [TopologicalSpace S]

/-- (43) and (47) agree at a situation that contains the resource situation if the scope is
persistent. -/
theorem mem_resourceUniversal_iff_mem_partEvery [Topology.IsLowerSet S] [WellFoundedLT S]
    (hr : r ≤ s) (hV : ∀ x, IsUpperSet (V x)) :
    s ∈ resourceUniversal r N V ↔ s ∈ partEvery r N V :=
  mem_resourceUniversal_iff_of_le hr hV

/-- With the entry (43), a transparent interpretation relative to situations of other worlds is true
only if there are no such situations or nothing exemplifies the restrictor. -/
theorem transparent_resourceUniversal_iff {c : ClosureOperator S} (hc : IsWorldMap c) {A : Set S}
    (hA : ∀ t ∈ A, c s ≠ c t) :
    (∀ t ∈ A, t ∈ resourceUniversal s N V) ↔
      A = ∅ ∨ ∀ x, ∀ t ≤ s, ¬ Exemplifies (N x) t := by
  obtain rfl | ⟨a, ha⟩ := A.eq_empty_or_nonempty
  · simp
  · exact ⟨fun h ↦ .inr <| (mem_resourceUniversal_iff_of_apply_ne hc (hA a ha)).1 (h a ha),
      fun h t ht ↦ (mem_resourceUniversal_iff_of_apply_ne hc (hA t ht)).2 <|
        h.resolve_left (Set.ne_empty_iff_nonempty.2 ⟨a, ha⟩)⟩

end Entries

/-! ### Models -/

attribute [local instance] Topology.lowerSet

local instance {S : Type*} [Preorder S] : Topology.IsLowerSet S := ⟨rfl⟩

local instance {S : Type*} [LE S] [Fintype S] [DecidableLE S] {P : S → Prop} [DecidablePred P]
    (r : S) : Decidable (∃ t ≤ r, P t) := inferInstanceAs (Decidable (∃ t, t ≤ r ∧ P t))

/-! #### Everyone in this room -/

namespace Room

/-- The actual world and the world of Mary's beliefs. -/
inductive World
  | actual
  | belief
  deriving DecidableEq, Fintype

instance : PartialOrder World where
  le := Eq
  le_refl := .refl
  le_trans _ _ _ := .trans
  le_antisymm _ _ h _ := h

instance : DecidableLE World := inferInstanceAs (DecidableEq World)

/-- One person is in the room. -/
def inRoom (_ : Unit) : Set World := {.actual}

/-- Mary believes that the person is outside. -/
def outside (_ : Unit) : Set World := {.belief}

theorem mem_simpleEvery : World.belief ∈ simpleEvery .actual inRoom outside := fun _ _ ↦ rfl

theorem mem_partEvery : World.belief ∈ partEvery .actual inRoom outside := fun _ _ ↦ rfl

theorem not_mem_resourceUniversal :
    World.belief ∉ resourceUniversal .actual inRoom outside := fun h ↦
  nomatch le_of_mem_resourceUniversal (x := ()) h le_rfl
    (Minimal.exemplifies ⟨rfl, fun _ _ h ↦ (h : _ = _).symm.le⟩)

end Room

/-! #### Every fugitive -/

namespace Fugitive

/-- Two past situations, the present one, and the world that they are part of. -/
inductive Sit
  | past₁
  | past₂
  | now
  | world
  deriving DecidableEq, Fintype

/-- Parthood: the other situations are parts of the world. -/
protected def Sit.le (a b : Sit) : Prop := a = b ∨ b = .world

instance : DecidableRel Sit.le := fun _ _ ↦ by unfold Sit.le; infer_instance

instance : PartialOrder Sit where
  le := Sit.le
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLE Sit := inferInstanceAs (DecidableRel Sit.le)

/-- The situations throughout which each of two people is a fugitive, at different times. -/
def fugitive : Bool → Set Sit
  | true => {.past₁}
  | false => {.past₂}

/-- The situation throughout which both are in jail. -/
def inJail (_ : Bool) : Set Sit := {.now}

theorem not_exists_simpleEvery_restrictor : ¬ ∃ r, ∀ x, r ∈ fugitive x := by
  rintro ⟨r, h⟩
  cases (h true : r = .past₁)
  exact nomatch (h false : Sit.past₁ = .past₂)

theorem mem_partEvery : Sit.now ∈ partEvery .world fugitive inJail := fun _ _ ↦ rfl

theorem not_mem_resourceUniversal (s : Sit) : s ∉ resourceUniversal .world fugitive inJail := by
  intro h
  obtain ⟨t, h₁, -, rfl : t = .now⟩ := h true .past₁ (.inr rfl)
    (Minimal.exemplifies ⟨rfl, fun y hy _ ↦ (hy : y = .past₁) ▸ le_rfl⟩)
  exact absurd h₁ (by decide)

end Fugitive

/-! #### Situations as sets of facts -/

/-- A situation is a set of facts out of `n`, and its parts are the subsets. The proposition that a
fact obtains is true in the situations that contain it, and `none` never obtains. -/
def obtains {n : ℕ} (i : Option (Fin n)) : Set (Finset (Fin n)) := {s | ∃ j ∈ i, j ∈ s}

instance {n : ℕ} (i : Option (Fin n)) : DecidablePred (· ∈ obtains i) :=
  fun s ↦ inferInstanceAs (Decidable (∃ j ∈ i, j ∈ s))

/-- Evaluate a sentence in a model of facts. -/
local macro "decide_facts" : tactic => `(tactic|
  (simp only [donkeyProp, nestedProp, partEvery, simpleEvery, mem_resourceUniversal, Det.the,
    Det.some, Det.no, Set.mem_ofPred_eq, Set.subset_def, Set.Nonempty, Set.mem_inter_iff,
    Set.mem_compl_iff]
   set_option synthInstance.maxSize 1000 in decide))

/-! #### Donkeys -/

namespace Donkey

/-- A farmer and two donkeys. -/
inductive Ent
  | farmer
  | donkey₁
  | donkey₂
  deriving DecidableEq, Fintype

/-- The farmer is a farmer in every situation. -/
def farmer (x : Ent) : Set (Finset (Fin 4)) := {_s | x = .farmer}

/-- The facts 0 and 1: there is each donkey, and the farmer owns it. -/
def donkey : Ent → Set (Finset (Fin 4))
  | .donkey₁ => obtains (some 0)
  | .donkey₂ => obtains (some 1)
  | .farmer => obtains none

/-- The farmer owns each donkey there is. -/
def owns (x y : Ent) : Set (Finset (Fin 4)) := {s | x = .farmer ∧ s ∈ donkey y}

/-- The facts 2 and 3: the farmer beats each donkey. -/
def beats : Ent → Ent → Set (Finset (Fin 4))
  | .farmer, .donkey₁ => obtains (some 2)
  | .farmer, .donkey₂ => obtains (some 3)
  | _, _ => obtains none

instance (x : Ent) : DecidablePred (· ∈ farmer x) :=
  fun _ ↦ inferInstanceAs (Decidable (x = .farmer))

instance (x : Ent) : DecidablePred (· ∈ donkey x) := by
  cases x <;> unfold donkey <;> infer_instance

instance (x y : Ent) : DecidablePred (· ∈ owns x y) :=
  fun s ↦ inferInstanceAs (Decidable (x = .farmer ∧ s ∈ donkey y))

instance (x y : Ent) : DecidablePred (· ∈ beats x y) := by
  cases x <;> cases y <;> unfold beats <;> infer_instance

-- With the entry (43) the donkey sentence is true where the farmer beats both donkeys
theorem mem_donkeyProp_resourceUniversal :
    Finset.univ ∈ donkeyProp resourceUniversal farmer donkey owns beats fun _ ↦ donkey := by
  decide_facts

theorem not_mem_donkeyProp_resourceUniversal :
    {0, 1, 2} ∉ donkeyProp resourceUniversal farmer donkey owns beats fun _ ↦ donkey := by
  decide_facts

-- With the entry (47) it is false there, since no donkey is unique
theorem not_mem_donkeyProp_partEvery :
    Finset.univ ∉ donkeyProp partEvery farmer donkey owns beats fun _ ↦ donkey := by
  decide_facts

end Donkey

/-! #### Donkeys without fleas -/

namespace Fleas

/-- A farmer, a donkey, and a flea. -/
inductive Ent
  | farmer
  | donkey
  | flea
  deriving DecidableEq, Fintype

/-- The farmer is a farmer in every situation. -/
def farmer (x : Ent) : Set (Finset (Fin 2)) := {_s | x = .farmer}

/-- The fact 0: there is a donkey, and the farmer owns it. -/
def donkey : Ent → Set (Finset (Fin 2))
  | .donkey => obtains (some 0)
  | _ => obtains none

/-- The farmer owns each donkey there is. -/
def owns (x y : Ent) : Set (Finset (Fin 2)) := {s | x = .farmer ∧ s ∈ donkey y}

/-- The fact 1: there is a flea, and the donkey has it. -/
def flea : Ent → Set (Finset (Fin 2))
  | .flea => obtains (some 1)
  | _ => obtains none

/-- The donkey has each flea there is. -/
def has (x y : Ent) : Set (Finset (Fin 2)) := {s | x = .donkey ∧ s ∈ flea y}

/-- The farmer grooms nothing. -/
def grooms (_ _ : Ent) : Set (Finset (Fin 2)) := obtains none

instance (x : Ent) : DecidablePred (· ∈ farmer x) :=
  fun _ ↦ inferInstanceAs (Decidable (x = .farmer))

instance (x : Ent) : DecidablePred (· ∈ donkey x) := by
  cases x <;> unfold donkey <;> infer_instance

instance (x : Ent) : DecidablePred (· ∈ flea x) := by
  cases x <;> unfold flea <;> infer_instance

instance (x y : Ent) : DecidablePred (· ∈ owns x y) :=
  fun s ↦ inferInstanceAs (Decidable (x = .farmer ∧ s ∈ donkey y))

instance (x y : Ent) : DecidablePred (· ∈ has x y) :=
  fun s ↦ inferInstanceAs (Decidable (x = .donkey ∧ s ∈ flea y))

instance (x y : Ent) : DecidablePred (· ∈ grooms x y) :=
  inferInstanceAs (DecidablePred (· ∈ obtains none))

/-- *donkey which has no fleas*, with *fleas* evaluated at the situation `k s t`. -/
def clean (k : Finset (Fin 2) → Finset (Fin 2) → Finset (Fin 2)) (s : Finset (Fin 2)) (y : Ent) :
    Set (Finset (Fin 2)) :=
  donkey y ∩ {t | Det.no {z | k s t ∈ flea z} {z | t ∈ has y z}}

/-- Zweig's (9), *every farmer who owns a donkey which has no fleas grooms it*, is false with the
entry (43) where the only donkey has a flea. -/
theorem not_mem_donkeyProp_resourceUniversal :
    Finset.univ ∉ donkeyProp resourceUniversal farmer donkey owns grooms
      (clean fun _ t ↦ t) := by
  unfold clean; decide_facts

-- A situation pronoun on *no* bound by the whole sentence does not change that
theorem not_mem_donkeyProp_resourceUniversal_strong :
    Finset.univ ∉ donkeyProp resourceUniversal farmer donkey owns grooms
      (clean fun s _ ↦ s) := by
  unfold clean; decide_facts

-- With the entry (31) the sentence is true, as no one owns a donkey without fleas
theorem mem_donkeyProp_simpleEvery :
    Finset.univ ∈ donkeyProp simpleEvery farmer donkey owns grooms (clean fun _ t ↦ t) := by
  unfold clean; decide_facts

end Fleas

/-! #### Every donkey in it -/

namespace Farm

/-- A man, a farm, and a donkey. -/
inductive Ent
  | man
  | farm
  | donkey
  deriving DecidableEq, Fintype

/-- The man is a man in every situation. -/
def man (x : Ent) : Set (Finset (Fin 3)) := {_s | x = .man}

/-- The fact 0: there is a farm, and the man owns it. -/
def farm : Ent → Set (Finset (Fin 3))
  | .farm => obtains (some 0)
  | _ => obtains none

/-- The man owns each farm there is. -/
def owns (x y : Ent) : Set (Finset (Fin 3)) := {s | x = .man ∧ s ∈ farm y}

/-- The fact 1: there is a donkey, and it is in the farm. -/
def donkey : Ent → Set (Finset (Fin 3))
  | .donkey => obtains (some 1)
  | _ => obtains none

/-- Each donkey there is is in the farm. -/
def isIn (x y : Ent) : Set (Finset (Fin 3)) := {s | y = .farm ∧ s ∈ donkey x}

/-- The fact 2: the man beats the donkey. -/
def beats : Ent → Ent → Set (Finset (Fin 3))
  | .man, .donkey => obtains (some 2)
  | _, _ => obtains none

instance (x : Ent) : DecidablePred (· ∈ man x) :=
  fun _ ↦ inferInstanceAs (Decidable (x = .man))

instance (x : Ent) : DecidablePred (· ∈ farm x) := by
  cases x <;> unfold farm <;> infer_instance

instance (x : Ent) : DecidablePred (· ∈ donkey x) := by
  cases x <;> unfold donkey <;> infer_instance

instance (x y : Ent) : DecidablePred (· ∈ owns x y) :=
  fun s ↦ inferInstanceAs (Decidable (x = .man ∧ s ∈ farm y))

instance (x y : Ent) : DecidablePred (· ∈ isIn x y) :=
  fun s ↦ inferInstanceAs (Decidable (y = .farm ∧ s ∈ donkey x))

instance (x y : Ent) : DecidablePred (· ∈ beats x y) := by
  cases x <;> cases y <;> unfold beats <;> infer_instance

/-- With the pronoun of the second *every* bound in the scope of the first, Zweig's (10), *every man
who owns a farm beats every donkey in it*, is true whether or not the man beats the donkey. -/
theorem mem_nestedProp_local (s : Finset (Fin 3)) :
    s ∈ nestedProp resourceUniversal man donkey owns beats farm isIn fun _ t ↦ t := by
  revert s; decide_facts

-- With the pronoun bound by the whole sentence, it is true where he does and false where he does
-- not
theorem mem_nestedProp_topic :
    Finset.univ ∈ nestedProp resourceUniversal man donkey owns beats farm isIn fun s _ ↦ s := by
  decide_facts

theorem not_mem_nestedProp_topic :
    {0, 1} ∉ nestedProp resourceUniversal man donkey owns beats farm isIn fun s _ ↦ s := by
  decide_facts

end Farm

/-! #### Everyone is asleep -/

namespace Sleep

/-- The subject of an experiment and a research assistant. -/
inductive Ent
  | subject
  | assistant
  deriving DecidableEq, Fintype

/-- The facts 0 and 1: there is the subject, asleep, and there is the assistant. -/
def person : Ent → Set (Finset (Fin 3))
  | .subject => obtains (some 0)
  | .assistant => obtains (some 1)

/-- The subject is asleep wherever they are. -/
def asleep (x : Ent) : Set (Finset (Fin 3)) := {s | x = .subject ∧ s ∈ person x}

/-- The research assistant is one wherever they are. -/
def assistant (x : Ent) : Set (Finset (Fin 3)) := {s | x = .assistant ∧ s ∈ person x}

/-- The fact 2: the assistant monitors the subject. -/
def monitors : Ent → Ent → Set (Finset (Fin 3))
  | .assistant, .subject => obtains (some 2)
  | _, _ => obtains none

instance (x : Ent) : DecidablePred (· ∈ person x) := by
  cases x <;> unfold person <;> infer_instance

instance (x : Ent) : DecidablePred (· ∈ asleep x) :=
  fun s ↦ inferInstanceAs (Decidable (x = .subject ∧ s ∈ person x))

instance (x : Ent) : DecidablePred (· ∈ assistant x) :=
  fun s ↦ inferInstanceAs (Decidable (x = .assistant ∧ s ∈ person x))

instance (x y : Ent) : DecidablePred (· ∈ monitors x y) := by
  cases x <;> cases y <;> unfold monitors <;> infer_instance

-- With the entry (43), (65) is true relative to a resource situation that contains the subject
-- alone, and false relative to the whole situation
theorem mem_resourceUniversal_monitored :
    Finset.univ ∈ resourceUniversal {0} person fun x ↦
      asleep x ∩ {t | Det.some {y | t ∈ assistant y} {y | t ∈ monitors y x}} := by
  decide_facts

theorem not_mem_resourceUniversal_monitored :
    Finset.univ ∉ resourceUniversal Finset.univ person fun x ↦
      asleep x ∩ {t | Det.some {y | t ∈ assistant y} {y | t ∈ monitors y x}} := by
  decide_facts

end Sleep

end Schwarz2012
