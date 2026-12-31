module

public import Linglib.Semantics.Composition.Interpret
public import Studies.ChampollionBernard2024
public import Studies.Schwarz2012

/-!
# Bernard and Champollion (2024): Negative Events and Compositional Semantics

If someone saw Mary not leave, then there is something that they saw. Bernard and Champollion take
it to be an event, and take *not* to map a set of events $P$ to a set of events $Neg(P)$. Some
events are not actual, and the *Principle of Negation* says that some event in $Neg(P)$ is actual
if and only if no event in $P$ is. A negated sentence then has the truth conditions that
truth-functional negation gives it, and it describes events as other sentences do.

The principle makes negation downward entailing and cancels double negations, and the laws of
Excluded Middle and Noncontradiction hold. The parts and the sums of actual events are actual, so
the actual events are the parts of one event, the world. The exclusion relation of the companion
paper on truthmaker semantics defines a negation that satisfies the principle at every world.

*Not* is below the subject and must be interpreted above it. An actual event in $Neg(P)$ for $P$ the
leavings means that nobody left, whoever its agent is. The subject therefore moves out of the
scope of *not* and leaves a trace there. The same clause under *see* gives *I saw Mary not leave*,
which entails that Mary did not leave if what is seen is actual. *No* and *every* are defined from
*some* and event negation.

## Negation in small situations

Zweig's sentences are a test of event negation that the paper does not discuss. In a semantics that
quantifies over minimal situations, a donkey with fleas is without them in a situation small enough
to leave the fleas out, and *every farmer who owns a donkey which has no fleas grooms it* comes out
false. With event negation a situation counts as one in which the donkey has no fleas only if it
contains a negative event, and no part of a world in which the donkey has fleas contains one. The
sentence then has its intuitive truth conditions under Schwarz's entry for *every*. So does *every
man who owns a farm beats every donkey in it* if the second *every* is the event quantifier, and
its situation pronoun is not needed.

The principle is about the whole world, so event negation behaves like Zweig's global persistence
and shares its limitation. *Some student who made no errors got a B* can be true of one exam though
the student made an error in another, and with event negation it is false in every situation. The
paper suggests for tensed sentences that negation applies to a contextually restricted predicate.
The negation of the errors in the situation of the exam is instantiated if and only if that
situation contains no error.

## Implementation notes

* Thematic roles combine with verbs by the composition rule of Event Identification, which the paper
  states as a type shift.
* A thematic role is a function from events to individuals, defined on all events.
* The truth conditions of Zweig's first two sentences are stated for a world with one donkey or one
  farm. The scenario with three farmers and three donkeys is a model of its own, a world of the
  canonical frame.
* The noun in *every donkey in it* is a set of individuals for each farm, as nouns are in the
  paper's entries for quantifiers.

## TODO

* The comparison with the maximal events of Krifka's negation, and with the accounts of
  Higginbotham and Schein.

## References

* [bernard-champollion-2024]
* [champollion-bernard-2024]
* [higginbotham-1983]
* [zweig-2006]
* [schwarz-2012]
-/

@[expose] public section

open SetFamily Truthmaker ChampollionBernard2024

namespace BernardChampollion2024

variable {E V : Type*}

/-! ### The Principle of Negation -/

section Principle

variable {A P Q : Set V} {Neg : Set V → Set V}

/-- (6): A predicate of events is instantiated if an actual event satisfies it. -/
def Instantiated (A P : Set V) : Prop := (P ∩ A).Nonempty

/-- (7): Some `P` event is actual if and only if no event in `Neg P` is. -/
def PrincipleOfNegation (A : Set V) (Neg : Set V → Set V) : Prop :=
  ∀ P, Instantiated A P ↔ ¬ Instantiated A (Neg P)

theorem Instantiated.mono (h : P ⊆ Q) (hP : Instantiated A P) : Instantiated A Q :=
  Set.Nonempty.mono (Set.inter_subset_inter_left _ h) hP

theorem PrincipleOfNegation.instantiated_neg (h : PrincipleOfNegation A Neg) :
    Instantiated A (Neg P) ↔ ¬ Instantiated A P := by
  rw [h P, not_not]

-- (11)
theorem PrincipleOfNegation.downward (h : PrincipleOfNegation A Neg) (hPQ : P ⊆ Q)
    (hQ : Instantiated A (Neg Q)) : Instantiated A (Neg P) :=
  h.instantiated_neg.2 fun hP ↦ h.instantiated_neg.1 hQ (hP.mono hPQ)

-- (13)
theorem PrincipleOfNegation.neg_neg (h : PrincipleOfNegation A Neg) :
    Instantiated A (Neg (Neg P)) ↔ Instantiated A P := by
  rw [h.instantiated_neg, ← h P]

-- §5: the principle does not make negation an involution
theorem exists_neg_neg_ne : ∃ (A : Set (Fin 3)) (Neg : Set (Fin 3) → Set (Fin 3)),
    PrincipleOfNegation A Neg ∧ ∃ P, Neg (Neg P) ≠ P := by
  classical
  refine ⟨{0}, fun P ↦ if 0 ∈ P then {1} else {0}, fun P ↦ ?_, {2}, ?_⟩
  · by_cases h : 0 ∈ P <;> simp [Instantiated, h]
  · simp

-- §6: a model in which every event is actual
theorem principleOfNegation_univ [Nonempty V] :
    PrincipleOfNegation Set.univ fun P : Set V ↦ {_e | P = ∅} := fun P ↦ by
  obtain rfl | h := P.eq_empty_or_nonempty
  · simp [Instantiated]
  · simp [Instantiated, h, h.ne_empty]

end Principle

/-! ### Actual events -/

section Lattice

variable [CompleteLattice V] {w : V} {P Q : Set V} {Neg : Set V → Set V}

-- (18), (19): The parts of actual events and the sums of actual events are actual if and only if
-- the actual events are the parts of one event
theorem isLowerSet_and_sSup_mem_iff {A : Set V} :
    (IsLowerSet A ∧ ∀ P ⊆ A, sSup P ∈ A) ↔ ∃ w, A = Set.Iic w := by
  refine ⟨fun ⟨hl, hs⟩ ↦ ⟨sSup A, Set.ext fun e ↦ ⟨le_sSup, fun h ↦ hl h (hs A subset_rfl)⟩⟩, ?_⟩
  rintro ⟨w, rfl⟩
  exact ⟨IsLowerSet.Iic w, fun P hP ↦ sSup_le hP⟩

theorem instantiated_Iic : Instantiated (Set.Iic w) P ↔ w ∈ upperClosure P :=
  Iff.rfl

/-- In a world of an E-frame, the negation defined by exclusion satisfies the Principle of
Negation. -/
theorem principleOfNegation_neg {excl : V → V → Prop} (hE : IsEFrame excl)
    (hw : Maximal (· ∈ possible excl) w) : PrincipleOfNegation (Set.Iic w) (neg excl) := fun P ↦ by
  rw [instantiated_Iic, instantiated_Iic,
    mem_upperClosure_neg_iff hE.harmony hE.possibleFusion hw, not_not]

omit [CompleteLattice V] in
theorem instantiated_union {A : Set V} :
    Instantiated A (P ∪ Q) ↔ Instantiated A P ∨ Instantiated A Q := by
  rw [Instantiated, Set.union_inter_distrib_right, Set.union_nonempty]; rfl

theorem instantiated_sups : Instantiated (Set.Iic w) (P ⊻ Q) ↔
    Instantiated (Set.Iic w) P ∧ Instantiated (Set.Iic w) Q := by
  simp only [instantiated_Iic, upperClosure_sups, UpperSet.mem_sup_iff]

-- §7: the Law of Excluded Middle
theorem instantiated_union_neg (h : PrincipleOfNegation (Set.Iic w) Neg) :
    Instantiated (Set.Iic w) (P ∪ Neg P) := by
  rw [instantiated_union, h.instantiated_neg]; exact em _

-- §7: the Law of Noncontradiction
theorem instantiated_neg_sups_neg (h : PrincipleOfNegation (Set.Iic w) Neg) :
    Instantiated (Set.Iic w) (Neg (P ⊻ Neg P)) := by
  rw [h.instantiated_neg, instantiated_sups, h.instantiated_neg]; tauto

-- (20), (21)
theorem instantiated_neg_sups (h : PrincipleOfNegation (Set.Iic w) Neg) :
    Instantiated (Set.Iic w) (Neg (P ⊻ Q)) ↔ Instantiated (Set.Iic w) (Neg P ∪ Neg Q) := by
  rw [h.instantiated_neg, instantiated_sups, instantiated_union, h.instantiated_neg,
    h.instantiated_neg]
  tauto

end Lattice

/-! ### Quantifiers -/

section Quantifiers

variable {A : Set V} {Neg : Set V → Set V} {N : Set E} {R : E → Set V}

/-- (34a): *some student*. -/
def someOf (N : Set E) (R : E → Set V) : Set V := {e | ∃ x ∈ N, e ∈ R x}

/-- (34b): *no student*. -/
def noneOf (Neg : Set V → Set V) (N : Set E) (R : E → Set V) : Set V := Neg (someOf N R)

/-- (34c): *every student*. -/
def everyOf (Neg : Set V → Set V) (N : Set E) (R : E → Set V) : Set V :=
  Neg (someOf N fun x ↦ Neg (R x))

theorem instantiated_some : Instantiated A (someOf N R) ↔ ∃ x ∈ N, Instantiated A (R x) :=
  ⟨fun ⟨e, ⟨x, hx, he⟩, hA⟩ ↦ ⟨x, hx, e, he, hA⟩, fun ⟨x, hx, e, he, hA⟩ ↦ ⟨e, ⟨x, hx, he⟩, hA⟩⟩

theorem instantiated_no (h : PrincipleOfNegation A Neg) :
    Instantiated A (noneOf Neg N R) ↔ ∀ x ∈ N, ¬ Instantiated A (R x) := by
  rw [noneOf, h.instantiated_neg, instantiated_some]
  simp only [not_exists, not_and]

theorem instantiated_every (h : PrincipleOfNegation A Neg) :
    Instantiated A (everyOf Neg N R) ↔ ∀ x ∈ N, Instantiated A (R x) := by
  rw [everyOf, h.instantiated_neg, instantiated_some]
  simp only [h.instantiated_neg, not_exists, not_and, not_not]

end Quantifiers

/-! ### The fragment -/

section Composition

open Interpreter ManySorted

variable {E V : Type}

/-- Functional Application and Event Identification. -/
abbrev grammar : Language (Ty Base) := application.sum (eventIdentification .e .v)

/-- The domains of the types over individuals `E` and events `V`. -/
abbrev Dom (E V : Type) : Base → Type := Domains.Dom { entity := E, eventuality := V }

/-- A word is a denotation with its type. -/
abbrev Word (E V : Type) : Type := Σ a : Ty Base, a.Dom (Dom E V)

/-- The logical forms. -/
abbrev LF (E V : Type) : Type := ConstituentStructure Node (Word E V ⊕ ℕ)

/-- The meanings of a logical form relative to an assignment of individuals to the indices. -/
def meanings (t : LF E V) : List (Σ a : Ty Base, (ℕ → E) → a.Dom (Dom E V)) :=
  t.interpret grammar (Dom E V) (fun _ ↦ .e) (fun x _ ↦ x) fun w ↦ [w]

variable {t₁ t₂ : LF E V} {a b : Ty Base}

theorem meanings_word (w : Word E V) : meanings (.word w) = [⟨w.1, fun _ ↦ w.2⟩] := rfl
theorem meanings_tr (n : ℕ) :
    meanings (E := E) (V := V) (.tr n) = [⟨.e, fun g ↦ g n⟩] := rfl

theorem meanings_fa {f : (ℕ → E) → (a ⇒ b).Dom (Dom E V)} {x : (ℕ → E) → a.Dom (Dom E V)}
    (h₁ : meanings t₁ = [⟨a ⇒ b, f⟩]) (h₂ : meanings t₂ = [⟨a, x⟩])
    (h : EventIdentification.rules (B := Base) .e .v (a ⇒ b) a = [] := by rfl) :
    meanings (.bin t₁ t₂) = [⟨b, fun g ↦ f g (x g)⟩] := by
  simp only [meanings] at h₁ h₂ ⊢
  simp [h₁, h₂, h]

theorem meanings_ba {f : (ℕ → E) → (a ⇒ b).Dom (Dom E V)} {x : (ℕ → E) → a.Dom (Dom E V)}
    (h₁ : meanings t₁ = [⟨a, x⟩]) (h₂ : meanings t₂ = [⟨a ⇒ b, f⟩])
    (h : EventIdentification.rules (B := Base) .e .v a (a ⇒ b) = [] := by rfl) :
    meanings (.bin t₁ t₂) = [⟨b, fun g ↦ f g (x g)⟩] := by
  simp only [meanings] at h₁ h₂ ⊢
  simp [h₁, h₂, h]

theorem meanings_ei {f : (ℕ → E) → E → V → Prop} {P : (ℕ → E) → V → Prop}
    (h₁ : meanings t₁ = [⟨.e ⇒ .v ⇒ .t, f⟩]) (h₂ : meanings t₂ = [⟨.v ⇒ .t, P⟩]) :
    meanings (.bin t₁ t₂) = [⟨.e ⇒ .v ⇒ .t, fun g x e ↦ f g x e ∧ P g e⟩] := by
  simp only [meanings] at h₁ h₂ ⊢
  simp [h₁, h₂]
  rfl

theorem meanings_binder (n : ℕ) {f : (ℕ → E) → a.Dom (Dom E V)} (h : meanings t₁ = [⟨a, f⟩]) :
    meanings (.binder n t₁) = [⟨.e ⇒ a, fun g x ↦ f (Function.update g n x)⟩] := by
  simp only [meanings] at h ⊢
  simp [h]

/-- (25): a verb. -/
def verb (P : Set V) : Word E V := ⟨.v ⇒ .t, fun e ↦ e ∈ P⟩

/-- (27): a thematic role. -/
def role (θ : V → E) : Word E V := ⟨.e ⇒ .v ⇒ .t, fun x e ↦ θ e = x⟩

/-- (26): a name. -/
def name (x : E) : Word E V := ⟨.e, x⟩

/-- (30): *not*. -/
def negation (Neg : Set V → Set V) : Word E V := ⟨(.v ⇒ .t) ⇒ .v ⇒ .t, fun P e ↦ e ∈ Neg {e | P e}⟩

/-- (31): the closure operator. -/
def closure (A : Set V) : Word E V := ⟨(.v ⇒ .t) ⇒ .t, fun P ↦ Instantiated A {e | P e}⟩

/-- (34): a quantified noun phrase. -/
def quantifier (Q : (E → Set V) → Set V) : Word E V :=
  ⟨(.e ⇒ .v ⇒ .t) ⇒ .v ⇒ .t, fun R e ↦ e ∈ Q fun x ↦ {e | R x e}⟩

/-- (41): *see* with a nonfinite complement, where `th e` is the event perceived in `e`. -/
def see (S : Set V) (th : V → V) : Word E V :=
  ⟨(.v ⇒ .t) ⇒ .v ⇒ .t, fun P e ↦ e ∈ S ∧ P (th e)⟩

variable (A : Set V) (Neg : Set V → Set V) (L S : Set V) (ag exp : V → E) (th : V → V) (m i : E)

/-- The events in `P` whose participant in the role `θ` is `x`. -/
def withRole (θ : V → E) (P : Set V) (x : E) : Set V := {e | θ e = x ∧ e ∈ P}

-- (32): *Mary did not leave*
theorem meanings_not_leave :
    meanings (tree% [⟨closure A⟩ [⟨name m⟩ [λ 1 [⟨negation Neg⟩
        [(.tr 1) [⟨role ag⟩ ⟨verb L⟩]]]]]]) =
      [⟨.t, fun _ ↦ Instantiated A (Neg (withRole ag L m))⟩] :=
  Eq.trans (meanings_fa (meanings_word _) <| meanings_ba (meanings_word _) <|
    meanings_binder 1 <| meanings_fa (meanings_word _) <| meanings_ba (meanings_tr 1) <|
    meanings_ei (meanings_word _) (meanings_word _)) rfl

-- (23): negation below the subject
theorem meanings_not_leave_low :
    meanings (tree% [⟨closure A⟩ [⟨name m⟩ [⟨role ag⟩ [⟨negation Neg⟩ ⟨verb L⟩]]]]) =
      [⟨.t, fun _ ↦ Instantiated A (withRole ag (Neg L) m)⟩] := rfl

-- (34)
theorem meanings_quantifier (Q : (E → Set V) → Set V) :
    meanings (tree% [⟨closure A⟩ [⟨quantifier Q⟩ [λ 1 [(.tr 1) [⟨role ag⟩ ⟨verb L⟩]]]]]) =
      [⟨.t, fun _ ↦ Instantiated A (Q (withRole ag L))⟩] :=
  Eq.trans (meanings_fa (meanings_word _) <| meanings_fa (meanings_word _) <|
    meanings_binder 1 <| meanings_ba (meanings_tr 1) <|
    meanings_ei (meanings_word _) (meanings_word _)) rfl

-- (44): *I saw Mary not leave*
theorem meanings_see_not_leave :
    meanings (tree% [⟨closure A⟩ [⟨name i⟩ [⟨role exp⟩ [⟨see S th⟩
      [⟨name m⟩ [λ 1 [⟨negation Neg⟩ [(.tr 1) [⟨role ag⟩ ⟨verb L⟩]]]]]]]]]) =
      [⟨.t, fun _ ↦ Instantiated A (withRole exp {e | e ∈ S ∧ th e ∈ Neg (withRole ag L m)} i)⟩] :=
  Eq.trans (meanings_fa (meanings_word _) <| meanings_ba (meanings_word _) <|
    meanings_ei (meanings_word _) <| meanings_fa (meanings_word _) <|
    meanings_ba (meanings_word _) <| meanings_binder 1 <| meanings_fa (meanings_word _) <|
    meanings_ba (meanings_tr 1) <|
    meanings_ei (meanings_word _) (meanings_word _)) rfl

variable {A Neg L S ag exp th m i}

-- With negation below the subject, *Mary did not leave* entails that nobody left
theorem not_instantiated_of_low (h : PrincipleOfNegation A Neg)
    (hm : Instantiated A (withRole ag (Neg L) m)) : ¬ Instantiated A L :=
  let ⟨e, he, hA⟩ := hm
  h.instantiated_neg.1 ⟨e, he.2, hA⟩

/-- If what is perceived is actual, *I saw Mary not leave* entails that Mary did not leave. -/
theorem not_leave_of_see (h : PrincipleOfNegation A Neg) (hv : ∀ e ∈ A, e ∈ S → th e ∈ A)
    (hs : Instantiated A (withRole exp {e | e ∈ S ∧ th e ∈ Neg (withRole ag L m)} i)) :
    ¬ Instantiated A (withRole ag L m) :=
  let ⟨e, he, hA⟩ := hs
  h.instantiated_neg.1 ⟨th e, he.2.2, hv e hA he.2.1⟩

end Composition

/-! ### Negation in small situations -/

section Situations

open Situation Schwarz2012 Quantifier

variable {E V : Type} [CompleteLattice V] {w r s : V} {Neg : Set V → Set V}

-- If a part of the world contains an event in `Neg P`, then no `P` event is actual
theorem notMem_upperClosure_of_le {P : Set V} (h : PrincipleOfNegation (Set.Iic w) Neg)
    (hs : s ≤ w) (hP : s ∈ upperClosure (Neg P)) : w ∉ upperClosure P :=
  h.instantiated_neg.1 ((upperClosure (Neg P)).upper hs hP)

/-- An event that negates the `P` events of a situation `r` is actual if and only if `r` contains
no `P` event. -/
theorem mem_upperClosure_neg_inter_Iic {P : Set V} (h : PrincipleOfNegation (Set.Iic w) Neg)
    (hr : r ≤ w) : w ∈ upperClosure (Neg (P ∩ Set.Iic r)) ↔ r ∉ upperClosure P := by
  refine h.instantiated_neg.trans (not_congr ⟨?_, ?_⟩)
  · rintro ⟨e, ⟨he, her⟩, -⟩
    exact ⟨e, he, her⟩
  · rintro ⟨e, he, her⟩
    exact ⟨e, ⟨he, her⟩, her.trans hr⟩

variable [TopologicalSpace V] [Topology.IsLowerSet V] [WellFoundedLT V] {N D : E → Set V}
  {K O G : E → E → Set V}

-- A universal whose scope has a definite, in a world with at most one individual that satisfies
-- the description
theorem mem_resourceUniversal_the_iff (hN : ∀ x, IsUpperSet (N x)) (hD : ∀ y, IsUpperSet (D y))
    (hK : ∀ x y, IsUpperSet (K x y)) (hu : {y | w ∈ D y}.Subsingleton) :
    w ∈ resourceUniversal w N (fun x ↦ {t | Det.the {y | t ∈ D y} {y | t ∈ K x y}}) ↔
      ∀ x, w ∈ N x → ∃ y, w ∈ D y ∧ w ∈ K x y := by
  refine ⟨fun h x hx ↦ ?_, fun h x s₁ hs₁ hx ↦ ?_⟩
  · obtain ⟨s₁, hs₁, he⟩ := (hN x).mem_iff_exists_exemplifies_le.1 hx
    obtain ⟨s₂, -, hs₂, y, hy, hk⟩ := h x s₁ hs₁ he
    exact ⟨y, hD y hs₂ ((hy y).2 rfl), hK x y hs₂ hk⟩
  · obtain ⟨y, hy, hk⟩ := h x (hN x hs₁ hx.mem)
    exact ⟨w, hs₁, le_rfl, y, fun z ↦ ⟨fun hz ↦ hu hz hy, fun hz ↦ hz ▸ hy⟩, hk⟩

variable (Neg) in
/-- The proposition that `y` is a donkey without fleas, where `H y` are the events of its having
one. -/
def clean (D H : E → Set V) (y : E) : Set V := D y ∩ upperClosure (Neg (H y))

variable {H : E → Set V}

omit [TopologicalSpace V] [Topology.IsLowerSet V] [WellFoundedLT V] in
theorem isUpperSet_owner (hN : ∀ x, IsUpperSet (N x)) (hD : ∀ y, IsUpperSet (D y))
    (hO : ∀ x y, IsUpperSet (O x y)) (x : E) :
    IsUpperSet (N x ∩ {t | Det.some {y | t ∈ clean Neg D H y} {y | t ∈ O x y}}) :=
  fun _ _ hle ⟨hx, y, hy, ho⟩ ↦
    ⟨hN x hle hx, y, ⟨hD y hle hy.1, (upperClosure _).upper hle hy.2⟩, hO x y hle ho⟩

/-- Zweig's (9), *every farmer who owns a donkey which has no fleas grooms it*, in a world with at
most one donkey: the farmers who own it groom it unless it has fleas. -/
theorem mem_donkeyProp_clean_iff (h : PrincipleOfNegation (Set.Iic w) Neg)
    (hN : ∀ x, IsUpperSet (N x)) (hD : ∀ y, IsUpperSet (D y)) (hO : ∀ x y, IsUpperSet (O x y))
    (hG : ∀ x y, IsUpperSet (G x y)) (hu : {y | w ∈ D y}.Subsingleton) :
    w ∈ donkeyProp resourceUniversal N D O G (fun _ ↦ clean Neg D H) ↔
      ∀ x y, w ∈ N x → w ∈ D y → w ∈ O x y → w ∉ upperClosure (H y) → w ∈ G x y := by
  refine (mem_resourceUniversal_the_iff (isUpperSet_owner hN hD hO) hD hG hu).trans
    ⟨fun h' x y hx hy ho hf ↦ ?_, fun h' x ⟨hx, y, hy, ho⟩ ↦
      ⟨y, hy.1, h' x y hx hy.1 ho (h.instantiated_neg.1 hy.2)⟩⟩
  obtain ⟨z, hz, hg⟩ := h' x ⟨hx, y, ⟨hy, h.instantiated_neg.2 hf⟩, ho⟩
  exact hu hz hy ▸ hg

/-- Zweig's (10), *every man who owns a farm beats every donkey in it*, in a world with at most one
farm, where `J z` are the donkeys in the farm `z` and `B x y` the events of `x`'s beating `y`. -/
theorem mem_resourceUniversal_every_iff (h : PrincipleOfNegation (Set.Iic w) Neg) {J : E → Set E}
    {B : E → E → Set V} (hN : ∀ x, IsUpperSet (N x)) (hD : ∀ y, IsUpperSet (D y))
    (hO : ∀ x y, IsUpperSet (O x y)) (hu : {y | w ∈ D y}.Subsingleton) :
    w ∈ resourceUniversal w (fun x ↦ N x ∩ {t | Det.some {z | t ∈ D z} {z | t ∈ O x z}})
        (fun x ↦ {t | Det.the {z | t ∈ D z} {z | t ∈ upperClosure (everyOf Neg (J z) (B x))}}) ↔
      ∀ x z, w ∈ N x → w ∈ D z → w ∈ O x z → ∀ y ∈ J z, w ∈ upperClosure (B x y) := by
  refine (mem_resourceUniversal_the_iff (K := fun x z ↦ upperClosure (everyOf Neg (J z) (B x)))
    (N := fun x ↦ N x ∩ {t | Det.some {z | t ∈ D z} {z | t ∈ O x z}})
    (fun x _ _ hle ⟨hx, y, hy, ho⟩ ↦ ⟨hN x hle hx, y, hD y hle hy, hO x y hle ho⟩) hD
    (fun _ _ ↦ (upperClosure _).upper) hu).trans
    ⟨fun h' x z hx hz ho ↦ ?_, fun h' x ⟨hx, z, hz, ho⟩ ↦
      ⟨z, hz, (instantiated_every h).2 (h' x z hx hz ho)⟩⟩
  obtain ⟨z', hz', hb⟩ := h' x ⟨hx, z, hz, ho⟩
  exact hu hz' hz ▸ (instantiated_every h).1 hb

omit [TopologicalSpace V] [Topology.IsLowerSet V] [WellFoundedLT V] in
/-- Zweig's (19), *some student who made no errors got a B*, is false in every situation if each
student who got a B made an error somewhere in the world. -/
theorem not_some_no_errors (h : PrincipleOfNegation (Set.Iic w) Neg) (hs : s ≤ w)
    (hB : ∀ x, IsUpperSet (D x)) (he : ∀ x, w ∈ D x → w ∈ upperClosure (H x)) :
    ¬ Det.some {x | s ∈ upperClosure (Neg (H x))} {x | s ∈ D x} :=
  fun ⟨x, hx, hb⟩ ↦ notMem_upperClosure_of_le h hs hx (he x (hB x hs hb))

end Situations

/-! ### The three farmers -/

section Farmers

open Situation Schwarz2012 Quantifier Truthmaker.Canonical

attribute [local instance] Topology.lowerSet

local instance {S : Type*} [Preorder S] : Topology.IsLowerSet S := ⟨rfl⟩

/-- For each of three farmers there are the facts that he owns his donkey, that it has fleas, and
that he grooms it. -/
inductive Fact
  | owns (i : Fin 3)
  | fleas (i : Fin 3)
  | grooms (i : Fin 3)
  deriving DecidableEq

/-- An event is a set of facts and denials of facts. -/
abbrev Event : Type := Set (Fact × Bool)

/-- The donkey of the last farmer has fleas, and the other two farmers groom theirs. -/
def holds : Fact → Prop
  | .owns _ => True
  | .fleas i => i = 2
  | .grooms i => i ≠ 2

/-- The world of the scenario. -/
def world : Event := (worldEquiv holds).1

theorem principleOfNegation_world :
    PrincipleOfNegation (Set.Iic world) (neg Canonical.excl) :=
  principleOfNegation_neg isEFrame_excl (by rw [possible_excl]; exact (worldEquiv holds).2)

/-- The situations that contain the fact `f`. -/
def has (f : Fact) : Set Event := {t | (f, true) ∈ t}

/-- The proposition that the farmer `i` owns the donkey `j`, or grooms it, by the fact `f i`. -/
def own (f : Fin 3 → Fact) (i j : Fin 3) : Set Event := {t | i = j ∧ t ∈ has (f i)}

/-- The events of the donkey `i`'s having fleas. -/
def fleas (i : Fin 3) : Set Event := (atom (Fact.fleas i)).pro

theorem mem_clean {i : Fin 3} {t : Event} :
    t ∈ clean (neg Canonical.excl) (fun j ↦ has (.owns j)) fleas i ↔
      (Fact.owns i, true) ∈ t ∧ (Fact.fleas i, false) ∈ t := by
  rw [clean, fleas, neg_pro_atom]
  simp [has]

/-- Zweig's (9) is true in the scenario with event negation. -/
theorem mem_donkeyProp_world : world ∈ donkeyProp resourceUniversal (fun _ ↦ Set.univ)
    (fun j ↦ has (.owns j)) (own .owns) (own .grooms)
    fun _ ↦ clean (neg Canonical.excl) (fun j ↦ has (.owns j)) fleas := by
  intro i s₁ hs₁ he
  have key : ∀ t : Event, t ∈ (Set.univ ∩ {t : Event | Det.some
      {y | t ∈ clean (neg Canonical.excl) (fun j ↦ has (.owns j)) fleas y}
      {y | t ∈ own .owns i y}}) ↔ (Fact.owns i, true) ∈ t ∧ (Fact.fleas i, false) ∈ t := by
    intro t
    constructor
    · rintro ⟨-, j, hj, rfl, -⟩
      exact mem_clean.1 hj
    · exact fun h ↦ ⟨trivial, i, mem_clean.2 h, rfl, h.1⟩
  have hs := (key _).1 he.mem
  have hi : i ≠ 2 := fun h ↦ absurd ((mem_worldEquiv.1 (hs₁ hs.2)).2 h) (by simp)
  have hsub : s₁ ⊆ {(.owns i, true), (.fleas i, false)} := by
    refine (exemplifies_iff.1 he).elim (fun h ↦ ?_) fun h ↦ ?_
    · exact absurd ((key ∅).1 (h (Set.empty_subset s₁))).1 (Set.notMem_empty _)
    · exact h.le_of_le ((key _).2 ⟨.inl rfl, .inr rfl⟩) (Set.pair_subset hs.1 hs.2)
  refine ⟨insert (.grooms i, true) s₁, Set.subset_insert _ _, Set.insert_subset ?_ hs₁, i,
    fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ .inr (hj.symm ▸ hs.1)⟩, rfl, .inl rfl⟩
  · exact mem_worldEquiv.2 (iff_of_true rfl hi)
  · obtain hj | hj := hj
    · simp at hj
    · simpa using hsub hj

end Farmers

end BernardChampollion2024
