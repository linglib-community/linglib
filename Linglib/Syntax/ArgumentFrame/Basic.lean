/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Clause.Basic
public import Linglib.Syntax.Clause.Complementation
public import Linglib.Syntax.Clause.Marker
public import Linglib.Syntax.Alignment.Role
public import Linglib.Syntax.Category.Adposition.Basic
public import Linglib.Core.Data.List.Forall2

/-! # Argument frames

An *argument frame* of a predicate lists the positions it selects: its subject, if it selects one,
and its complements in order. The frame of a verb of putting is a nominal subject, a nominal
complement, and a spatial adpositional complement. The subject is the complement external to the
verb phrase and the others are internal to it, whatever participant fills it, so the sole argument
of an unaccusative verb is the subject of its frame.

A *position* is nominal, adpositional, clausal, predicative, implicit, incorporated, or expletive,
and says what may fill it. An adpositional position, for example, admits some types of case and may
select an adposition. One position is at most another, `p ≤ q`, if the two are of one kind and `p`
admits at most what `q` does, and a frame is at most another if the two have the same slots and it
is at most the other at each. The more specific frame is the smaller, so the frame whose infinitival
complement has an unpronounced subject lies below the frame with an infinitival complement.

The core slots of a frame are those realized as nominals, and the comparative roles S, A, P, R, and
T of its core slots are computed from their number and order.

## Main definitions

* `ArgumentFrame.Position`: an argument position, with what may fill it.
* `ArgumentFrame.Position.selection`: the selection of a clausal position.
* `ArgumentFrame`: a subject and complements, ordered slot by slot.
* `ArgumentFrame.markedBy`, `ArgumentFrame.bare`: a frame with the marker of its clausal
  complements.
* `ArgumentFrame.coreRank`: the rank of a core slot, the subject first.
* `ArgumentFrame.argumentRole`: the comparative role of a core slot.
* `ArgumentFrame.Site`: a slot of a frame or the subject of one of its complements.

## Implementation notes

* The subject is the subject position of the surface clause, `none` for a predicate that selects
  none, as an impersonal passive; a raising predicate selects a subject that none of its
  participants fills. Whether a verb's sole argument is an external or an internal argument in the
  thematic sense is a property of the verb's diatheses and voice, which the frame leaves open.
* What a position admits is a set of values, not an optional value, so a verb taking the indicative
  or the subjunctive has one position admitting both, and the order is inclusion. A frame that
  records nothing of an axis admits everything on it; `ArgumentFrame.codings` reads only the
  positions that restrict the complement type.
* A predicative complement, as *sad* in *that makes me sad*, is not a clause of any of the
  complement types, so it is a position of its own and not a clausal position restricting nothing,
  which would be the schema of every clause.
* The adposition selected is recorded as its lexical entry, so that a frame can be checked against
  the functions the entry marks. The entry's type is not finite, so a position records at most one
  adposition, and a position selecting none admits every adposition.
* The marker of a clausal position is recorded as its lexical entry, as an adposition is. An
  infinitive without a marker is a fact about its predicate and not the absence of a record, so a
  position distinguishes a clause with no marker from one whose marker is left open.
* The type of case of an adpositional position is that of the value its use marks, not of every
  value the adposition marks, since a grammaticised preposition has no meaning independent of its
  construction.
* The roles S, A, P, R, and T are computed from the frame, never stored.
* `ArgumentFrame` is not under `Verb` because complement-taking is cross-categorial: Noonan's
  complement-taking predicates include adjectives and nouns.
* A frame records positions and nothing of the dependencies between them: control is recorded on a
  diathesis, and attitude and factivity on `Clause.Embedding.Reading`.

## References

* [blake-2001]
* [bruening-2021]
* [comrie-1978]
* [creissels-2024]
* [fillmore-1986]
* [huddleston-pullum-2002]
* [levin-1993]
* [noonan-2007]
-/

@[expose] public section

/-- The interpretation of an unexpressed argument, after Fillmore and Bruening, with Levin's
understood-object alternations. -/
inductive ImplicitInterp where
  /-- An existentially bound argument, an unspecified someone or something. -/
  | indef
  /-- A pragmatically recoverable definite. -/
  | def
  /-- Understood as the subject itself (*Mary dressed*). -/
  | reflexive
  /-- Understood as the subject's members, each of the other (*Anne and Cathy met*). -/
  | reciprocal
  /-- Understood as a body part of the subject (*Mary waved*). -/
  | bodyPart
  deriving DecidableEq, Fintype, Repr

namespace ArgumentFrame

/-- An argument slot of a frame is that of the subject, `external`, or of the `i`-th
complement. -/
inductive Slot where
  | external
  | complement (i : ℕ)
  deriving DecidableEq, Repr

instance : Repr (Finset ImplicitInterp) :=
  ⟨fun s _ ↦ repr (ImplicitInterp.enumList.filter (· ∈ s))⟩

instance : Repr (Finset Case.Kind) :=
  ⟨fun s _ ↦ repr (Case.Kind.enumList.filter (· ∈ s))⟩

/-- An argument position of a frame is nominal; adpositional, with the types of case admitted and
the adposition selected, if one is; clausal, with the selection of its clause and the marker that
introduces it, if that is recorded; implicit, an unexpressed argument with the interpretations
admitted; predicative, a phrase predicated of the subject or the object; incorporated, a bare noun
incorporated or pseudo-incorporated into the verb, expressing the argument without projecting a
noun phrase ([creissels-2024] §17.1); or expletive. A set left out admits everything. -/
inductive Position where
  | nominal
  | adpositional (relation : Finset Case.Kind := Finset.univ)
      (adposition : Option Adposition := none)
  | clausal (selection : Clause.Selection := ⊤) (marker : Option (Option Clause.Marker) := none)
  | predicative
  | implicit (interp : Finset ImplicitInterp := Finset.univ)
  | incorporated
  | expletive
  deriving DecidableEq, Repr

namespace Position

/-- The adpositional position selecting `p` in a use marking `c`, a function `p` marks, or no
function, as for the grammatically selected *at* of *laugh at* ([huddleston-pullum-2002] p. 654);
its type of case is that of `c`, and every type where `c` has none. -/
def adposition (p : Option Adposition := none) (c : Option Case.Function := none)
    (_h : ∀ a ∈ p, ∀ x ∈ c, x ∈ a.functions := by decide) : Position :=
  .adpositional ((c.bind Case.Function.kind).elim Finset.univ ({·})) p

/-- The selection of the position's clause, if clausal; the selection admitting everything
otherwise. -/
def selection : Position → Clause.Selection
  | clausal k _ => k
  | _ => ⊤

/-- The types of case the position admits, if adpositional; every type otherwise. -/
def relation : Position → Finset Case.Kind
  | adpositional r _ => r
  | _ => Finset.univ

/-- The adposition the position selects, if adpositional and selecting one. -/
def adposition? : Position → Option Adposition
  | adpositional _ p => p
  | _ => none

/-- What introduces the position's clause: `some (some m)` for the marker `m`, `some none` for no
marker, and `none` if the position is not clausal or leaves this open. -/
def marker? : Position → Option (Option Clause.Marker)
  | clausal _ m => m
  | _ => none

/-- The interpretations the position admits, if implicit; every interpretation otherwise. -/
def interp : Position → Finset ImplicitInterp
  | implicit i => i
  | _ => Finset.univ

/-! ### Kind -/

/-- The category of a position. -/
inductive Kind where
  | nominal
  | adpositional
  | clausal
  | predicative
  | implicit
  | incorporated
  | expletive
  deriving DecidableEq, Repr

/-- The category of the position. -/
def kind : Position → Kind
  | nominal => .nominal
  | adpositional .. => .adpositional
  | clausal .. => .clausal
  | predicative => .predicative
  | implicit _ => .implicit
  | incorporated => .incorporated
  | expletive => .expletive

/-- The position is nominal, the core case. -/
abbrev IsNominal (p : Position) : Prop := p.kind = .nominal

/-- The position is adpositional. -/
abbrev IsAdpositional (p : Position) : Prop := p.kind = .adpositional

/-- The position is clausal. -/
abbrev IsClausal (p : Position) : Prop := p.kind = .clausal

/-- The position is expressed when it is nominal, adpositional, clausal, or predicative. -/
abbrev IsExpressed (p : Position) : Prop :=
  p.IsNominal ∨ p.IsAdpositional ∨ p.IsClausal ∨ p.kind = .predicative

/-- The position is a finite clause when every complement type it admits is finite. -/
def IsFinite (p : Position) : Prop := ∀ c ∈ p.selection.coding, c.IsFinite

instance : DecidablePred IsFinite :=
  fun p ↦ inferInstanceAs (Decidable (∀ c ∈ p.selection.coding, _))

/-! ### The order -/

variable {p q : Position}

/-- A position is determined by its kind and what it admits. -/
theorem eq_of_kind_eq (hk : p.kind = q.kind) (hs : p.selection = q.selection)
    (hr : p.relation = q.relation) (ha : p.adposition? = q.adposition?)
    (hm : p.marker? = q.marker?) (hi : p.interp = q.interp) : p = q := by
  cases p <;> cases q <;> simp_all [kind, selection, relation, adposition?, marker?, interp]

/-- A position is at most another, `p ≤ q`, when the two are of one kind and `p` admits at most
what `q` does: its clause's selection, its types of case, and its interpretations are at most
those of `q`, and it selects the adposition `q` selects, if `q` selects one, and has the marker `q`
records, if `q` records one. -/
instance : PartialOrder Position where
  le p q := p.kind = q.kind ∧ p.selection ≤ q.selection ∧ p.relation ⊆ q.relation ∧
    (∀ a ∈ q.adposition?, a ∈ p.adposition?) ∧ (∀ m ∈ q.marker?, m ∈ p.marker?) ∧
    p.interp ⊆ q.interp
  le_refl _ := ⟨rfl, le_rfl, subset_rfl, fun _ h ↦ h, fun _ h ↦ h, subset_rfl⟩
  le_trans _ _ _ := fun ⟨hk, hs, hr, ha, hm, hi⟩ ⟨hk', hs', hr', ha', hm', hi'⟩ ↦
    ⟨hk.trans hk', hs.trans hs', hr.trans hr', fun a h ↦ ha a (ha' a h),
      fun a h ↦ hm a (hm' a h), hi.trans hi'⟩
  le_antisymm _ _ := fun ⟨hk, hs, hr, ha, hm, hi⟩ ⟨_, hs', hr', ha', hm', hi'⟩ ↦
    eq_of_kind_eq hk (hs.antisymm hs') (hr.antisymm hr')
      (Option.ext fun a ↦ ⟨ha' a, ha a⟩)
      (Option.ext fun a ↦ ⟨hm' a, hm a⟩) (hi.antisymm hi')

theorem le_def : p ≤ q ↔ p.kind = q.kind ∧ p.selection ≤ q.selection ∧
    p.relation ⊆ q.relation ∧ (∀ a ∈ q.adposition?, a ∈ p.adposition?) ∧
      (∀ m ∈ q.marker?, m ∈ p.marker?) ∧ p.interp ⊆ q.interp := Iff.rfl

instance : DecidableLE Position := fun p q ↦
  inferInstanceAs (Decidable (p.kind = q.kind ∧ p.selection ≤ q.selection ∧
    p.relation ⊆ q.relation ∧ (∀ a ∈ q.adposition?, a ∈ p.adposition?) ∧
      (∀ m ∈ q.marker?, m ∈ p.marker?) ∧ p.interp ⊆ q.interp))

theorem kind_eq_of_le (h : p ≤ q) : p.kind = q.kind := h.1

theorem selection_mono : Monotone selection := fun _ _ h ↦ h.2.1

/-- `Position.selection` as a monotone map. -/
@[simps]
def selectionHom : Position →o Clause.Selection := ⟨selection, selection_mono⟩

end Position

end ArgumentFrame

/-- An argument frame is the subject position, if any, and the complement positions in order: the
complement external to the verb phrase and those internal to it ([huddleston-pullum-2002]
p. 216). -/
@[ext]
structure ArgumentFrame where
  /-- The subject position; `none` for a predicate that selects no subject. -/
  external : Option ArgumentFrame.Position := some .nominal
  /-- The complement positions in order. -/
  complements : List ArgumentFrame.Position
  deriving DecidableEq, Repr

namespace ArgumentFrame

/-- A frame is at most another, `f ≤ g`, when both or neither has a subject and the subject and
the complements of `f` are at most those of `g` one for one. -/
instance : PartialOrder ArgumentFrame where
  le f g := List.Forall₂ (· ≤ ·) f.external.toList g.external.toList ∧
    List.Forall₂ (· ≤ ·) f.complements g.complements
  le_refl _ := ⟨List.forall₂_refl _, List.forall₂_refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm f g h₁ h₂ := by
    have h := h₁.1.antisymm h₂.1
    refine ArgumentFrame.ext ?_ (h₁.2.antisymm h₂.2)
    cases hf : f.external <;> cases hg : g.external <;> simp_all

theorem le_def {f g : ArgumentFrame} : f ≤ g ↔
    List.Forall₂ (· ≤ ·) f.external.toList g.external.toList ∧
      List.Forall₂ (· ≤ ·) f.complements g.complements := Iff.rfl

instance : DecidableLE ArgumentFrame := fun _ _ ↦
  inferInstanceAs (Decidable (List.Forall₂ _ _ _ ∧ List.Forall₂ _ _ _))

/-! ### Slots -/

variable (fr : ArgumentFrame)

/-- The position at a slot. -/
def get? : Slot → Option Position
  | .external => fr.external
  | .complement i => fr.complements[i]?

/-- The filled slots, external first. -/
def slots : List Slot :=
  (fr.external.map fun _ ↦ Slot.external).toList ++
    (List.range fr.complements.length).map .complement

variable {fr} in
theorem mem_slots {s : Slot} : s ∈ fr.slots ↔ (fr.get? s).isSome := by
  cases s <;> cases h : fr.external <;> simp [slots, get?, h]

theorem nodup_slots : fr.slots.Nodup := by
  have h : ((List.range fr.complements.length).map Slot.complement).Nodup :=
    List.nodup_range.map fun _ _ ↦ Slot.complement.inj
  cases hx : fr.external <;> simp [slots, hx, h]

/-- The core argument slots are those realized as nominals. -/
def coreSlots : List Slot :=
  fr.slots.filter fun s ↦ (fr.get? s).any fun p ↦ decide p.IsNominal

variable {fr} in
theorem mem_coreSlots {s : Slot} : s ∈ fr.coreSlots ↔ fr.get? s = some .nominal := by
  rw [coreSlots, List.mem_filter, mem_slots]
  rcases h : fr.get? s with _ | p
  · simp
  · cases p <;> simp [Position.IsNominal, Position.kind]

/-- The number of core arguments. -/
def valency : ℕ := fr.coreSlots.length

/-- A frame is transitive when it has two or more core arguments. -/
def IsTransitive : Prop := 2 ≤ fr.valency

instance : Decidable fr.IsTransitive := inferInstanceAs (Decidable (_ ≤ _))

/-- The core objects are the core complements. -/
def coreObjects : List Slot := fr.coreSlots.filter (· != .external)

/-- The rank of a core slot, the subject first and the core objects after it in order. The subject
slot counts whether or not a nominal fills it, so the first core object has rank 1 in every
frame. -/
def coreRank : Slot → Option ℕ
  | .external => if .external ∈ fr.coreSlots then some 0 else none
  | s => (fr.coreObjects.idxOf? s).map (· + 1)

/-- The comparative argument role of a core slot is the role of its rank among the subject and the
core objects. The sole core object of a frame with a clausal or expletive subject is P. -/
def argumentRole (s : Slot) : Option ArgumentRole :=
  (fr.coreRank s).bind (ArgumentRole.ofRank (fr.coreObjects.length + 1))

/-! ### Shape predicates -/

/-- The frame has no complement. -/
def IsIntransitive : Prop := fr.complements = []

instance : Decidable fr.IsIntransitive := inferInstanceAs (Decidable (_ = _))

/-- Some complement of the frame is nominal. -/
def HasNominal : Prop := ∃ p ∈ fr.complements, p.IsNominal

instance : Decidable fr.HasNominal := inferInstanceAs (Decidable (∃ p ∈ _, _))

/-- Some complement of the frame is adpositional. -/
def HasAdpositional : Prop := ∃ p ∈ fr.complements, p.IsAdpositional

instance : Decidable fr.HasAdpositional := inferInstanceAs (Decidable (∃ p ∈ _, _))

/-- Some complement of the frame is clausal. -/
def HasClausal : Prop := ∃ p ∈ fr.complements, p.IsClausal

instance : Decidable fr.HasClausal := inferInstanceAs (Decidable (∃ p ∈ _, _))

/-- The subject of the frame is clausal, as in the clausal-subject frame of an object-experiencer
psychological verb. -/
def HasClausalSubject : Prop := ∃ p ∈ fr.external, p.IsClausal

instance : Decidable fr.HasClausalSubject := inferInstanceAs (Decidable (∃ p ∈ _, _))

/-- Some complement of the frame is a finite clause. -/
def HasFinite : Prop := ∃ p ∈ fr.complements, p.IsFinite

instance : Decidable fr.HasFinite := inferInstanceAs (Decidable (∃ p ∈ _, _))

/-- The frame with its `i`-th complement left unexpressed, with the interpretations `a`. -/
def leaveImplicit (i : ℕ) (a : Finset ImplicitInterp := Finset.univ) : ArgumentFrame :=
  { fr with complements := fr.complements.set i (.implicit a) }

/-- Add a nominal object before the complements of a frame, as for an object-control or causative
verb before its infinitive or predicative complement in *persuade him to leave* or *make him
sad*. -/
def withObject : ArgumentFrame := { fr with complements := .nominal :: fr.complements }

/-- The frame with its clausal complements introduced by the marker `m`, or by none, as *di*
introduces the infinitive in Italian *pensa di partire* 'he thinks he is leaving'. -/
def markedBy (m : Option Clause.Marker) : ArgumentFrame :=
  { fr with complements := fr.complements.map fun
    | .clausal k _ => .clausal k (some m)
    | p => p }

/-- The frame with its clausal complements introduced by no marker, as the infinitive of English
*make him leave* is. -/
def bare : ArgumentFrame := fr.markedBy none

/-- A site of a frame, for a dependency between positions, is one of its slots, or the subject of
the clause at one of its slots. -/
inductive Site where
  | slot (s : Slot)
  | subjectOf (s : Slot)
  deriving DecidableEq, Repr

/-- The indices of the frame's clausal complements. -/
def clausalIndices : List ℕ :=
  (List.range fr.complements.length).filter fun i ↦
    (fr.complements[i]?.map (·.kind)) = some .clausal

/-- The [noonan-2007] complement types the frame's complements are restricted to: those admitted
by a complement that does not admit them all. -/
def codings : Finset Clause.ComplementType :=
  Finset.univ.filter fun c ↦
    ∃ p ∈ fr.complements, p.selection.coding ≠ Finset.univ ∧ c ∈ p.selection.coding

/-! ### Smart constructors -/

/-- The intransitive frame has a subject and no complement. -/
def intransitive : ArgumentFrame := ⟨some .nominal, []⟩

/-- The impersonal frame has an expletive subject and no complement. -/
def impersonal : ArgumentFrame := ⟨some .expletive, []⟩

/-- The transitive frame has one nominal complement. -/
def np : ArgumentFrame := ⟨some .nominal, [.nominal]⟩

/-- The object-drop frame is the transitive frame with its object left unexpressed, with the
interpretations `a`. -/
def objectDrop (a : Finset ImplicitInterp := Finset.univ) : ArgumentFrame := np.leaveImplicit 0 a

/-- The double-object frame has two nominal complements. -/
def np_np : ArgumentFrame := ⟨some .nominal, [.nominal, .nominal]⟩

/-- The PP frame has one adpositional complement, selecting `p` in a use marking `c` when given. -/
def pp (p : Option Adposition := none) (c : Option Case.Function := none)
    (h : ∀ a ∈ p, ∀ x ∈ c, x ∈ a.functions := by decide) : ArgumentFrame :=
  ⟨some .nominal, [.adposition p c h]⟩

/-- The spatial PP frame has one spatial adpositional complement, whatever its adposition, as the
locative or directional phrase a verb of motion selects. -/
def spatialPP : ArgumentFrame := ⟨some .nominal, [.adpositional {.spatial}]⟩

/-- The NP + PP frame has a nominal plus an adpositional complement, selecting `p` in a use marking
`c` when given. -/
def np_pp (p : Option Adposition := none) (c : Option Case.Function := none)
    (h : ∀ a ∈ p, ∀ x ∈ c, x ∈ a.functions := by decide) : ArgumentFrame :=
  ⟨some .nominal, [.nominal, .adposition p c h]⟩

/-- The NP + spatial PP frame has a nominal and a spatial adpositional complement, whatever its
adposition, as the destination of a verb of putting or the path of an induced action. -/
def np_spatialPP : ArgumentFrame := ⟨some .nominal, [.nominal, .adpositional {.spatial}]⟩

/-- Finite declarative clause. -/
def finiteClause : ArgumentFrame :=
  ⟨some .nominal, [.clausal { coding := {.indicative}, types := {.declarative} }]⟩

/-- Finite declarative clause in the subjunctive. -/
def subjunctiveClause : ArgumentFrame :=
  ⟨some .nominal, [.clausal { coding := {.subjunctive}, types := {.declarative} }]⟩

/-- The clausal-subject frame has a finite declarative clause as its subject and a nominal
complement, as an object-experiencer psychological verb (*It worried Peti that ...*). -/
def clausalSubject : ArgumentFrame :=
  ⟨some (.clausal { coding := {.indicative}, types := {.declarative} }), [.nominal]⟩

/-- Infinitival declarative clause, its subject unrestricted. Its subject is equi-deleted, raised,
or marked by an adposition ([noonan-2007] §1.3.4), depending on a slot of the frame under equi and
raising. -/
def infinitival : ArgumentFrame :=
  ⟨some .nominal, [.clausal { coding := {.infinitive}, types := {.declarative} }]⟩

/-- Nominalized declarative clause, as the English gerund. -/
def gerund : ArgumentFrame :=
  ⟨some .nominal, [.clausal { coding := {.nominalized}, types := {.declarative} }]⟩

/-- The frame with one predicative complement; with an object, the complex-transitive frame of *that
makes me sad*. -/
def predicative : ArgumentFrame := ⟨some .nominal, [.predicative]⟩

/-- The frame of an embedded question. The sentence type is orthogonal to the [noonan-2007]
complement type, so every complement type is admitted. -/
def question : ArgumentFrame :=
  ⟨some .nominal, [.clausal { types := Clause.SentenceType.interrogatives }]⟩

/-! ### The order on frames -/

example : (⟨some .nominal,
    [.clausal { coding := {.infinitive}, types := {.declarative}, subject := {.null} }]⟩ :
    ArgumentFrame) ≤ infinitival := by decide

example : clausalSubject ≤ ⟨some .clausal, [.nominal]⟩ := by decide

example : ¬ infinitival ≤ question := by decide

example : ¬ finiteClause ≤ predicative := by decide

example : ¬ np ≤ intransitive := by decide

example : ¬ intransitive ≤ ⟨none, []⟩ := by decide

end ArgumentFrame
