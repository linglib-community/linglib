/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Clause.Basic
public import Linglib.Syntax.Feature.Case.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Tactic.DeriveFintype

/-!
# Complement clauses

A complement clause has, besides its sentence type, a complement type and a realization of its
subject. Noonan's cross-linguistic survey of complementation sorts complement clauses into six
complement types by the part of speech of the predicate, the relation of the subject to the
predicate, and the inflectional categories the clause carries. The subject of a complement
clause, where it has one of its own, is overt or unexpressed.

A predicate selects complement clauses, and a complementizer types them, in these three respects.
A *selection* is the set of complement types, the set of sentence types and the set of subject
realizations admitted, and the clauses it admits are the product of the three: the selection of
*if* is the polar and the alternative interrogative in the indicative, with every subject. One
selection is at most another, `k ≤ l`, when it admits at most the other's values in each respect,
so the more specific selection is the smaller, the selection admitting everything is `⊤`, and the
clauses admitted by `k ⊓ l` are those admitted by both. Two selections are *compatible* when some
clause is admitted by both.

## Main definitions

* `Clause.ComplementType`: the six complement types.
* `Clause.EmbeddedSubject`: the realization of a complement clause's own subject.
* `Clause.Selection`: the complement types, sentence types and subject realizations admitted.
* `Clause.Selection.admits`: the clauses a selection admits, as a map preserving `⊓` and `⊤`
  `Clause.Selection.admitsHom`.
* `Clause.Selection.Compatible`: some clause is admitted by two selections.

## Main results

* `Clause.Selection.le_iff_admits_subset`: for a selection admitting some clause, the order is
  inclusion of the clauses admitted.
* `Clause.Selection.Compatible.mono`: selections above compatible ones are compatible, so
  recording more of a predicate or a complementizer can only rule clauses out.
* `Clause.Selection.compatible_iff`: two selections are compatible exactly when they share a value
  in each respect.

## Implementation notes

* A complement type is reduced when it has fewer syntactic and inflectional possibilities than an
  indicative main clause. That is a fact about a language's complement types rather than about
  the six labels, since the subjunctive is typically reduced but need not be, so no predicate on
  `ComplementType` states it.
* A selection is a set of admissible values in each respect, not an optional value, and a respect
  on which nothing is recorded admits everything. Compatibility is therefore the absence of a
  recorded conflict. A complement that is no clause of the six types has no selection, and is not
  given the selection `⊤`, which is that of every clause.
* A selection is a product, so it records no dependence between the respects. English *whether*
  introduces finite clauses and infinitivals, and only the finite ones have a subject of their
  own; its selection admits an infinitival with a subject too. A predicate with several frames
  has several selections, which need not form a product.

## References

* [noonan-2007]
* [bondarenko-2022]
* [huddleston-pullum-2002]
-/

@[expose] public section

namespace Clause

/-! ### Complement types -/

/-- The six complement types of [noonan-2007]'s survey, in the order of its summary table. -/
inductive ComplementType where
  /-- A clause whose form is (nearly) that of a declarative main clause. -/
  | indicative
  /-- A sentence-like clause in a mood opposed to the indicative, whose inflectional range is
  typically reduced. -/
  | subjunctive
  /-- A fully inflected clause juxtaposed to the matrix as a separate assertion, neither
  subordinate nor introduced by a complementizer. -/
  | paratactic
  /-- A clause whose verb does not form a constituent with its subject or agree with it. -/
  | infinitive
  /-- A clause whose predicate is a noun, its subject related to it as a genitive. -/
  | nominalized
  /-- A clause whose predicate is an adjective or adverb modifying its subject. -/
  | participle
  deriving DecidableEq, Repr, Fintype

namespace ComplementType

/-- The finite complement types are the indicative, the subjunctive and the paratactic, whose verb
can agree with its subject as an infinitive's cannot. -/
def IsFinite : ComplementType → Prop
  | indicative | subjunctive | paratactic => True
  | infinitive | nominalized | participle => False

instance : DecidablePred IsFinite := fun c ↦ by cases c <;> unfold IsFinite <;> infer_instance

end ComplementType

/-! ### Subject -/

/-- The realization of a complement clause's subject: unpronounced, as under control or raising,
or overt in some case. Genitive marking on the subject is [noonan-2007]'s criterion for the
nominalized complement type, and the genitive subjects of Buryat nominalized clauses are a modern
instance ([bondarenko-2022]). -/
inductive EmbeddedSubject where
  | null
  | overt (subjCase : Case)
  deriving DecidableEq, Repr, Fintype

/-! ### Selections -/

instance : Repr (Finset ComplementType) :=
  ⟨fun s _ ↦ repr (ComplementType.enumList.filter (· ∈ s))⟩

instance : Repr (Finset EmbeddedSubject) :=
  ⟨fun s _ ↦ repr ((EmbeddedSubject.null :: Case.enumList.map .overt).filter (· ∈ s))⟩

/-- What a predicate selects of a complement clause, and what a complementizer types: the
complement types, the sentence types and the subject realizations admitted, each all of them
unless restricted. -/
@[ext]
structure Selection where
  /-- The [noonan-2007] complement types admitted. -/
  coding : Finset ComplementType := Finset.univ
  /-- The sentence types admitted. -/
  types : Finset SentenceType := Finset.univ
  /-- The realizations of the clause's own subject admitted. -/
  subject : Finset EmbeddedSubject := Finset.univ
  deriving DecidableEq, Repr

namespace Selection

variable {k k' l l' : Selection}

/-- The three sets of values of a selection, along which its order and its meet are lifted. -/
def toProd (k : Selection) :
    Finset ComplementType × Finset SentenceType × Finset EmbeddedSubject :=
  (k.coding, k.types, k.subject)

theorem toProd_injective : Function.Injective toProd := fun k l h ↦ by
  cases k; cases l; simp_all [toProd]

/-- A selection is at most another when it admits at most the other's values in each respect. -/
instance : PartialOrder Selection := PartialOrder.lift toProd toProd_injective

theorem le_def :
    k ≤ l ↔ k.coding ⊆ l.coding ∧ k.types ⊆ l.types ∧ k.subject ⊆ l.subject := Iff.rfl

instance : Min Selection :=
  ⟨fun k l ↦ ⟨k.coding ∩ l.coding, k.types ∩ l.types, k.subject ∩ l.subject⟩⟩

/-- The meet of two selections admits in each respect the values both admit. -/
instance : SemilatticeInf Selection :=
  toProd_injective.semilatticeInf _ .rfl .rfl fun _ _ ↦ rfl

@[simp] theorem coding_inf : (k ⊓ l).coding = k.coding ∩ l.coding := rfl

@[simp] theorem types_inf : (k ⊓ l).types = k.types ∩ l.types := rfl

@[simp] theorem subject_inf : (k ⊓ l).subject = k.subject ∩ l.subject := rfl

/-- The selection admitting everything. -/
instance : OrderTop Selection where
  top := {}
  le_top _ := ⟨Finset.subset_univ _, Finset.subset_univ _, Finset.subset_univ _⟩

@[simp] theorem coding_top : (⊤ : Selection).coding = Finset.univ := rfl

@[simp] theorem types_top : (⊤ : Selection).types = Finset.univ := rfl

@[simp] theorem subject_top : (⊤ : Selection).subject = Finset.univ := rfl

/-- The order, decided without enumerating a respect the larger selection leaves unrestricted. -/
instance : DecidableLE Selection := fun k l ↦
  decidable_of_iff
    ((l.coding.card = Fintype.card ComplementType ∨ k.coding ⊆ l.coding) ∧
      (l.types.card = Fintype.card SentenceType ∨ k.types ⊆ l.types) ∧
        (l.subject.card = Fintype.card EmbeddedSubject ∨ k.subject ⊆ l.subject)) <| by
    have h {α : Type} [Fintype α] (s t : Finset α) : t.card = Fintype.card α ∨ s ⊆ t ↔ s ⊆ t :=
      or_iff_right_of_imp fun h ↦ (Finset.card_eq_iff_eq_univ t).1 h ▸ Finset.subset_univ s
    rw [h, h, h, le_def]

/-! ### The clauses a selection admits -/

/-- The complement clauses a selection admits, each a complement type, a sentence type and a
subject realization. -/
def admits (k : Selection) : Finset (ComplementType × SentenceType × EmbeddedSubject) :=
  k.coding ×ˢ k.types ×ˢ k.subject

@[simp] theorem mem_admits {c : ComplementType} {t : SentenceType} {s : EmbeddedSubject} :
    (c, t, s) ∈ k.admits ↔ c ∈ k.coding ∧ t ∈ k.types ∧ s ∈ k.subject := by
  simp [admits]

theorem admits_nonempty :
    k.admits.Nonempty ↔ k.coding.Nonempty ∧ k.types.Nonempty ∧ k.subject.Nonempty := by
  simp [admits, Finset.nonempty_product]

theorem admits_mono : Monotone admits := fun _ _ h ↦
  Finset.product_subset_product h.1 (Finset.product_subset_product h.2.1 h.2.2)

/-- For a selection admitting some clause, the order is inclusion of the clauses admitted. -/
theorem le_iff_admits_subset (hk : k.admits.Nonempty) : k ≤ l ↔ k.admits ⊆ l.admits := by
  obtain ⟨⟨c, t, s⟩, h⟩ := hk
  rw [mem_admits] at h
  refine ⟨fun h' ↦ admits_mono h', fun h' ↦ ⟨fun c' hc ↦ ?_, fun t' ht ↦ ?_, fun s' hs ↦ ?_⟩⟩
  · exact (mem_admits.1 (h' (mem_admits.2 ⟨hc, h.2⟩))).1
  · exact (mem_admits.1 (h' (mem_admits.2 ⟨h.1, ht, h.2.2⟩))).2.1
  · exact (mem_admits.1 (h' (mem_admits.2 ⟨h.1, h.2.1, hs⟩))).2.2

@[simp] theorem admits_top : (⊤ : Selection).admits = Finset.univ := rfl

@[simp] theorem admits_inf : (k ⊓ l).admits = k.admits ∩ l.admits := by
  simp only [admits, Finset.product_inter_product, coding_inf, types_inf, subject_inf]

/-- `Selection.admits` as a map preserving finite meets. -/
def admitsHom : InfTopHom Selection (Finset (ComplementType × SentenceType × EmbeddedSubject)) where
  toFun := admits
  map_inf' _ _ := admits_inf
  map_top' := admits_top

@[simp] theorem coe_admitsHom : ⇑admitsHom = admits := rfl

/-! ### Compatibility -/

/-- Two selections are compatible when some clause is admitted by both. -/
def Compatible (k l : Selection) : Prop := ¬ Disjoint k.admits l.admits

theorem compatible_iff_admits_inf_nonempty : k.Compatible l ↔ (k ⊓ l).admits.Nonempty := by
  rw [Compatible, Finset.not_disjoint_iff_nonempty_inter, admits_inf]

/-- Two selections are compatible exactly when they share a value in each respect. -/
theorem compatible_iff :
    k.Compatible l ↔ (∃ c ∈ k.coding, c ∈ l.coding) ∧ (∃ t ∈ k.types, t ∈ l.types) ∧
      ∃ s ∈ k.subject, s ∈ l.subject := by
  rw [compatible_iff_admits_inf_nonempty, admits_nonempty]
  simp [Finset.Nonempty]

instance : Decidable (k.Compatible l) := decidable_of_iff' _ compatible_iff

theorem Compatible.symm (h : k.Compatible l) : l.Compatible k := fun hd ↦ h hd.symm

/-- Selections above compatible ones are compatible. -/
theorem Compatible.mono (hk : k ≤ k') (hl : l ≤ l') (h : k.Compatible l) : k'.Compatible l' :=
  fun hd ↦ h (hd.mono (admits_mono hk) (admits_mono hl))

theorem top_compatible_iff : (⊤ : Selection).Compatible l ↔ l.admits.Nonempty := by
  rw [compatible_iff_admits_inf_nonempty, top_inf_eq]

end Selection

end Clause
