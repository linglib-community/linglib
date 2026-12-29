module

public import Linglib.Data.Examples.Bresnan1982
public import Linglib.Languages.English.Verbs.Inventory
public import Linglib.Syntax.Command.RoseTree
public import Linglib.Core.Computability.PartialMoore.PathEquations
public import Linglib.Syntax.Tree.Basic
public import Linglib.Syntax.Tree.Cat
public import Linglib.Syntax.Voice.Apply
public import Mathlib.Tactic.FinCases

/-!
# Bresnan (1982): Control and complementation

In Lexical-Functional Grammar an open complement, as in *Mary persuaded Tom to leave* or *they
regard him as pompous*, has no subject of its own. Its verb's lexical entry carries a control
equation, which identifies the complement's subject with a function of the verb. The controller is
a subject, object, or second object, the functions that are semantically unrestricted. It is the
last of these that the verb has, unless the entry marks another: *promise* and *strike* mark the
subject across an object.

The control equation of *persuade* is `(↑ OBJ) = (↑ XCOMP SUBJ)`, a path equation on the functional
structure of the clause. The complement gets its subject from this equation alone, so it is certain
to have one exactly when it is functionally controlled.

A lexical rule such as the passive replaces functions throughout an entry, in the control equation
too. So it applies to a verb with an open complement only if it takes the controller to an
unrestricted function. The passive takes the subject to an oblique or to nothing, so a verb whose
subject controls has no passive, which is Visser's generalization. Omitting the object takes the
object to nothing, so a verb whose object controls cannot drop it, which is Bach's generalization.

A closed complement, a finite clause or the infinitive of *signal*, has a subject of its own and
no control equation, so neither rule is restricted. If it is understood, its antecedent must
f-command it, a relation defined on the functional structure as c-command is on the tree.

## Implementation notes

* A lexical form is a diathesis, and the unrestricted functions are the core slots of its frame.
  A lexical rule is a voice acting on the diathesis. The attributes of a functional structure are
  the slots of the frame, the external slot being the subject of the verb or of a complement, and
  a pair `(s, t)` of `Diathesis.control` is the equation of the paths `[s]` and `[t, .external]`.
  Features such as number and the values of `PRED` are left out.
* `Diathesis.control` is open as to whether a dependency is a control equation or the anaphoric
  control of a closed complement's subject. The entries of the English language file do not say
  which they have, so the rule for the unmarked controller is checked on all of them. The entries
  of the source's examples have control equations only.
* The condition on anaphoric control is not stated for all sentences. The structures of the two that
  separate f-command from c-command are given, and the relations are computed on them.
* The control of adjuncts, which phrase structure induces, is not formalized.

## References

* [bresnan-1982]
-/

@[expose] public section

namespace Bresnan1982

open ArgumentFrame (Slot Position)
open English.Verbs (verbs promise toInfinitive)
open PartialMoore (PathAtom)
open PhraseStructure

variable {n : ℕ} {d : Diathesis n} {t : Slot}

/-! ### The unmarked controller -/

/-- The controller that the Lexical Rule of Functional Control adds to an entry without a control
equation is the second object if there is one, else the object, else the subject. -/
def unmarkedController (fr : ArgumentFrame) : Option Slot := fr.coreSlots.getLast?

/-- The slot a complement's subject depends on, if there is one, is the unmarked controller. -/
def IsUnmarked (d : Diathesis n) : Prop :=
  ∀ s ∈ d.controllerSlot?, s ∈ unmarkedController d.toArgumentFrame

instance (d : Diathesis n) : Decidable (IsUnmarked d) :=
  inferInstanceAs (Decidable (∀ s ∈ d.controllerSlot?, _))

-- (24): *Tom will serve you the fish raw*
example : unmarkedController ⟨some .nominal, [.nominal, .nominal, .predicative]⟩ =
    some (.complement 1) := by
  decide

/-- Of the English verbs only *promise* has a marked controller. -/
theorem isUnmarked_or_eq_promise :
    (∀ v ∈ verbs, (∀ d ∈ v.valency.diatheses, IsUnmarked d) ∨ v.morphs = promise.morphs) ∧
      ¬ ∀ d ∈ promise.valency.diatheses, IsUnmarked d := by
  decide +kernel

/-- The slot a complement's subject depends on is a core slot in every entry of the English
verbs, under raising as under equi. -/
theorem controllerSlot_mem_coreSlots :
    ∀ v ∈ verbs, ∀ d ∈ v.valency.diatheses, ∀ s ∈ d.controllerSlot?, s ∈ d.coreSlots := by
  decide +kernel

/-! ### Control equations -/

/-- A functional structure, of which only the grammatical functions are represented. -/
abbrev FStructure (Q : Type*) := PartialMoore Q Slot Unit

/-- The control equation `(↑ s) = (↑ t SUBJ)`, which identifies the subject of the complement at
`t` with the function `s` of the verb. -/
def controlEquation (s t : Slot) : PathAtom Slot Unit := .eq [s] [t, .external]

/-- The control equations of a lexical form. -/
def equations (d : Diathesis n) : List (PathAtom Slot Unit) :=
  d.control.map fun p ↦ controlEquation p.1 p.2

@[simp] theorem controlEquation_mem_equations {s : Slot} :
    controlEquation s t ∈ equations d ↔ (s, t) ∈ d.control := by
  simp [equations, controlEquation]

/-- The complement at slot `t` is functionally controlled when a control equation identifies its
subject with a semantically unrestricted function. -/
def IsFunctionallyControlled (d : Diathesis n) (t : Slot) : Prop :=
  ∃ s ∈ d.coreSlots, controlEquation s t ∈ equations d

instance (d : Diathesis n) (t : Slot) : Decidable (IsFunctionallyControlled d t) :=
  inferInstanceAs (Decidable (∃ s ∈ _, _))

/-- A functional structure of three nodes in which the complement at `t` has no subject: the
clause, that complement, and a node that is every other function and its own subject. -/
private def subjectless (t : Slot) : FStructure (Fin 3) where
  step
    | 0, s => some (if s = t then 1 else 2)
    | 1, _ => none
    | 2, _ => some 2
  out _ := ()

/-- A complement has a subject in every functional structure that satisfies the verb's control
equations exactly when it is functionally controlled. -/
theorem isFunctionallyControlled_iff_forall_isSome (hd : ∀ p ∈ d.control, p.1 ∈ d.coreSlots)
    (ht : t ∉ d.coreSlots) : IsFunctionallyControlled d t ↔
      ∀ (Q : Type) (M : FStructure Q) (q : Q), (∀ e ∈ equations d, e.Holds M q) →
        (M.evalFrom q [t, .external]).isSome := by
  constructor
  · rintro ⟨s, -, hs⟩ Q M q h
    obtain ⟨r, -, hr⟩ := h _ hs
    exact Option.isSome_of_eq_some hr
  · intro h
    by_contra hc
    refine absurd (h _ (subjectless t) 0 fun e he ↦ ?_) (by simp [subjectless])
    obtain ⟨⟨s, t'⟩, hp, rfl⟩ := List.mem_map.1 he
    have hs : s ≠ t := fun h ↦ ht (h ▸ hd _ hp)
    have ht' : t' ≠ t := by
      rintro rfl
      exact hc ⟨s, hd _ hp, controlEquation_mem_equations.2 hp⟩
    exact ⟨2, by simp [subjectless, hs], by simp [subjectless, ht']⟩

/-- The functional structure of *Mary persuaded Tom to leave*, whose nodes are the clause, *Mary*,
*Tom*, and the complement. The object is the subject of the complement. -/
def persuadeTomToLeave : FStructure (Fin 4) where
  step
    | 0, .external => some 1
    | 0, .complement 0 => some 2
    | 0, .complement 1 => some 3
    | 3, .external => some 2
    | _, _ => none
  out _ := ()

-- it satisfies the equation of *persuade* and not that of *promise*
example : (∃ d ∈ English.Verbs.persuade.valency.diatheses, equations d ≠ [] ∧
      ∀ e ∈ equations d, e.Holds persuadeTomToLeave 0) ∧
    ¬ ∃ d ∈ promise.valency.diatheses, equations d ≠ [] ∧
      ∀ e ∈ equations d, e.Holds persuadeTomToLeave 0 := by
  decide +kernel

/-! ### Anaphoric control and f-command

The understood subject of a closed complement or a gerund takes its antecedent under a universal
condition, that the antecedent f-command it. In *Contradicting himself will discredit Mr. Jones*
the object of *discredit* can be the antecedent of the subject of *contradicting*, and in
*Contradicting himself will demonstrate that Mr. Jones is a liar* the subject of *is* cannot. The
subject of *will* is also the subject of its complement, so the object of *discredit* is contained
only in nodes that contain that subject. In neither tree does *Mr. Jones* c-command it. -/

/-- `a` f-commands `b` when it does not contain `b` and every node that contains `a` contains
`b`. -/
def FCommands {α : Type*} [Preorder α] (a b : α) : Prop := ¬ a < b ∧ ∀ x < a, x < b

instance {α : Type*} [Preorder α] [Fintype α] [DecidableLT α] (a b : α) :
    Decidable (FCommands a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- F-command is command under all the nodes of the containment order, as c-command is command
under the branching nodes of a tree. -/
theorem fCommands_iff_commands {α : Type*} [Preorder α] {a b : α}
    (h : ¬ AntisymmRel (· ≤ ·) a b) : FCommands a b ↔ Commands Set.univ a b := by
  rw [commands_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hab : ¬ a ≤ b := fun hab ↦ h₁ (hab.lt_of_not_ge fun hba ↦ h ⟨hab, hba⟩)
    exact ⟨fun x _ hx ↦ (h₂ x hx).le, hab, fun hba ↦ (h₂ b (hba.lt_of_not_ge hab)).false⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨fun hl ↦ h₂ hl.le,
      fun x hx ↦ (h₁ trivial hx).lt_of_not_ge fun hbx ↦ h₃ (hbx.trans hx.le)⟩

/-- The functional structure of *Contradicting himself will discredit Mr. Jones*: the clause, its
subject *contradicting himself*, that subject's own subject and object, the complement of *will*,
and *Mr. Jones*. -/
def willDiscredit : FStructure (Fin 6) where
  step
    | 0, .external => some 1
    | 0, .complement 0 => some 4
    | 1, .external => some 2
    | 1, .complement 0 => some 3
    | 4, .external => some 1
    | 4, .complement 0 => some 5
    | _, _ => none
  out _ := ()

/-- The functional structure of *Contradicting himself will demonstrate that Mr. Jones is a liar*:
the first five nodes as before, then the complement of *demonstrate*, *Mr. Jones* and *a liar*. -/
def willDemonstrate : FStructure (Fin 8) where
  step
    | 0, .external => some 1
    | 0, .complement 0 => some 4
    | 1, .external => some 2
    | 1, .complement 0 => some 3
    | 4, .external => some 1
    | 4, .complement 0 => some 5
    | 5, .external => some 6
    | 5, .complement 0 => some 7
    | 7, .external => some 6
    | _, _ => none
  out _ := ()

/-- The successors in a structure whose nodes have at most a subject and one complement. -/
abbrev decidableSucc {n : ℕ} (M : FStructure (Fin n))
    (h : ∀ q i, M.step q (.complement (i + 1)) = none) : DecidableRel M.Succ := fun q q' ↦
  decidable_of_iff (M.step q .external = some q' ∨ M.step q (.complement 0) = some q') <| by
    refine ⟨fun h ↦ h.elim (⟨_, ·⟩) (⟨_, ·⟩), ?_⟩
    rintro ⟨_ | _ | i, hs⟩
    · exact .inl hs
    · exact .inr hs
    · simp [h] at hs

instance : DecidableRel willDiscredit.Succ :=
  decidableSucc _ fun q i ↦ by fin_cases q <;> rfl

instance : DecidableRel willDemonstrate.Succ :=
  decidableSucc _ fun q i ↦ by fin_cases q <;> rfl

/-- The constituent structure of *Contradicting himself will discredit Mr. Jones*. -/
def discreditTree : Tree Cat String :=
  ltree% [S [N [V [V ⟨"contradicting"⟩] [N ⟨"himself"⟩]]]
    [V [Aux ⟨"will"⟩] [V [V ⟨"discredit"⟩] [N ⟨"Mr. Jones"⟩]]]]

/-- The constituent structure of *Contradicting himself will demonstrate that Mr. Jones is a
liar*. -/
def demonstrateTree : Tree Cat String :=
  ltree% [S [N [V [V ⟨"contradicting"⟩] [N ⟨"himself"⟩]]]
    [V [Aux ⟨"will"⟩] [V [V ⟨"demonstrate"⟩]
      [S [C ⟨"that"⟩] [S [N ⟨"Mr. Jones"⟩] [V [V ⟨"is"⟩] [N ⟨"a liar"⟩]]]]]]]

/-- *Mr. Jones* f-commands the subject of *contradicting* as the object of *discredit* and not as
the subject of *is*. -/
theorem fCommands_mrJones :
    FCommands (α := willDiscredit.Node) (5 : Fin 6) (2 : Fin 6) ∧
      ¬ FCommands (α := willDemonstrate.Node) (6 : Fin 8) (2 : Fin 8) := by
  decide +kernel

/-- *Mr. Jones* c-commands the phrase *contradicting himself* in neither tree, so c-command does
not tell the two sentences apart. -/
theorem not_cCommands_mrJones :
    ¬ discreditTree.CCommands ⟨[1, 1, 1]⟩ ⟨[0]⟩ ∧
      ¬ demonstrateTree.CCommands ⟨[1, 1, 1, 1, 0]⟩ ⟨[0]⟩ := by
  decide +kernel

-- the positions are those of *Mr. Jones* and of *contradicting himself*
example : discreditTree[(⟨[1, 1, 1]⟩ : GornAddress)]? =
      some (Tree.terminal .N "Mr. Jones") ∧
    demonstrateTree[(⟨[1, 1, 1, 1, 0]⟩ : GornAddress)]? =
      some (Tree.terminal .N "Mr. Jones") := by
  decide +kernel

/-! ### Lexical rules -/

/-- A lexical rule leaves a complement functionally controlled exactly when it takes a controller
of the complement to an unrestricted function. -/
theorem isFunctionallyControlled_apply {v : Voice} : IsFunctionallyControlled (v.apply d) t ↔
    ∃ p ∈ d.control, v.image p.2 = some t ∧ ∃ s ∈ v.derived.coreSlots, v.image p.1 = some s := by
  simp only [IsFunctionallyControlled, controlEquation_mem_equations, Voice.apply,
    Diathesis.mem_control_relink]
  exact ⟨fun ⟨s, hs, p, hp, h₁, h₂⟩ ↦ ⟨p, hp, h₂, s, hs, h₁⟩,
    fun ⟨p, hp, h₂, s, hs, h₁⟩ ↦ ⟨s, hs, p, hp, h₁, h₂⟩⟩

/-- **Visser's generalization**: the complement of a passive is functionally controlled exactly
when a function other than the subject controls it in the active. -/
theorem isFunctionallyControlled_passive_iff {a q : Position} {ps : List Position}
    (ha : a ≠ .nominal) (hf : d.toArgumentFrame = ⟨some q, .nominal :: ps⟩) {i : ℕ}
    (hi : i < ps.length) :
    IsFunctionallyControlled ((Voice.passive d.toArgumentFrame a).apply d) (.complement i) ↔
      ∃ s ∈ d.coreSlots, s ≠ .external ∧ (s, .complement (i + 1)) ∈ d.control := by
  obtain ⟨fr, links, control, form⟩ := d
  obtain rfl : fr = _ := hf
  simp only [isFunctionallyControlled_apply, Voice.image_passive_eq_some_iff,
    ArgumentFrame.mem_coreSlots, Prod.exists]
  constructor
  · rintro ⟨s, t, hp, ht, u, hu, hs⟩
    obtain rfl : t = .complement (i + 1) := by grind
    refine ⟨s, ?_, ?_, hp⟩ <;>
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ <;>
    simp_all [Voice.passive, Voice.of, ArgumentFrame.get?, List.getElem?_append_left]
  · rintro ⟨s, hs, hne, hp⟩
    refine ⟨s, _, hp, by grind, ?_⟩
    match s with
    | .external => exact absurd rfl hne
    | .complement 0 => exact ⟨.external, rfl, by simp⟩
    | .complement (j + 1) =>
      have hj : ps[j]? = some .nominal := hs
      have hj' := (List.getElem?_eq_some_iff.1 hj).1
      exact ⟨.complement j, (List.getElem?_append_left hj').trans hj, by simp [hj']⟩

/-- The unmarked controller of a verb with an object is not its subject. -/
theorem external_notMem_unmarkedController {q : Option Position} {ps : List Position} :
    .external ∉ unmarkedController ⟨q, .nominal :: ps⟩ := by
  intro h
  rw [unmarkedController, ArgumentFrame.coreSlots, ArgumentFrame.slots, List.filter_append,
    List.getLast?_append, Option.mem_def, Option.or_eq_some_iff] at h
  rcases h with h | ⟨h, -⟩
  · simpa using List.mem_of_getLast? h
  · simpa [ArgumentFrame.get?, Position.IsNominal, Position.kind] using
      List.filter_eq_nil_iff.1 (List.getLast?_eq_none_iff.1 h) (.complement 0) (by simp)

/-- A verb whose object is followed by an open complement has a passive when its controller is
unmarked. -/
theorem IsUnmarked.isFunctionallyControlled_passive {a q : Position} {ps : List Position}
    (h : IsUnmarked d) (ha : a ≠ .nominal) (hf : d.toArgumentFrame = ⟨some q, .nominal :: ps⟩)
    {i : ℕ} (hi : i < ps.length) {s : Slot} (hs : d.control = [(s, .complement (i + 1))]) :
    IsFunctionallyControlled ((Voice.passive d.toArgumentFrame a).apply d) (.complement i) := by
  have hu : s ∈ unmarkedController d.toArgumentFrame :=
    h s (by simp [Diathesis.controllerSlot?, hs])
  refine (isFunctionallyControlled_passive_iff ha hf hi).2
    ⟨s, List.mem_of_getLast? hu, ?_, by simp [hs]⟩
  rintro rfl
  exact external_notMem_unmarkedController (hf ▸ hu)

/-- **Bach's generalization**: the complement of a verb with its object left out is functionally
controlled exactly when a function other than the object controls it. -/
theorem isFunctionallyControlled_leaveImplicit_iff {q : Option Position} {ps : List Position}
    (hf : d.toArgumentFrame = ⟨q, .nominal :: ps⟩) (ht : t ∈ d.slots) :
    IsFunctionallyControlled ((Voice.leaveImplicit d.toArgumentFrame 0).apply d) t ↔
      ∃ s ∈ d.coreSlots, s ≠ .complement 0 ∧ (s, t) ∈ d.control := by
  obtain ⟨fr, links, control, form⟩ := d
  obtain rfl : fr = _ := hf
  simp only [isFunctionallyControlled_apply, Voice.image_leaveImplicit_eq_some_iff,
    ArgumentFrame.mem_coreSlots, Prod.exists]
  have key (s : Slot) : (Voice.leaveImplicit ⟨q, .nominal :: ps⟩ 0).derived.get? s =
      some .nominal ↔ ArgumentFrame.get? ⟨q, .nominal :: ps⟩ s = some .nominal ∧
        s ≠ .complement 0 := by
    rcases s with _ | _ | j <;>
      simp [Voice.leaveImplicit, Voice.of, ArgumentFrame.leaveImplicit, ArgumentFrame.get?]
  constructor
  · rintro ⟨s, _, hp, ⟨-, rfl⟩, _, hu, -, rfl⟩
    exact ⟨s, ((key s).1 hu).1, ((key s).1 hu).2, hp⟩
  · rintro ⟨s, hs, hne, hp⟩
    exact ⟨s, t, hp, ⟨ht, rfl⟩, s, (key s).2 ⟨hs, hne⟩,
      ArgumentFrame.mem_slots.2 (Option.isSome_of_eq_some hs), rfl⟩

/-! ### The examples -/

open Examples (Entry Construction)

namespace Examples.Entry

/-- The entry's complement is open. *Promise* of a benefit and *signal* have closed ones. -/
def IsOpen (e : Entry) : Prop := e ≠ .promiseThat ∧ e ≠ .signal

/-- The entry marks its subject as the controller. -/
def IsMarked (e : Entry) : Prop := e ∈ [.strikeAs, .makeFor, .failAs, .promiseTo]

instance : DecidablePred IsOpen := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance : DecidablePred IsMarked := fun _ ↦ inferInstanceAs (Decidable (_ ∈ _))

/-- The entry's frame. -/
def frame : Entry → ArgumentFrame
  | .persuade | .promiseTo | .teach | .signal => toInfinitive.withObject
  | .promiseThat => ⟨some .nominal, [.nominal, .clausal]⟩
  | _ => ArgumentFrame.predicative.withObject

/-- The entry's lexical form, with the marked control equation if it has one and the unmarked one
otherwise. -/
def lexicalForm (e : Entry) : Diathesis 3 :=
  { Diathesis.ofSlots e.frame [0, 1, 2] with
    control := if e.IsOpen then
        (if e.IsMarked then some .external else unmarkedController e.frame).toList.map
          (·, .complement 1)
      else [] }

/-- The entry can stand in a construction. An open complement has to be functionally controlled,
and only a closed one can be extraposed, be a subject, or have a subject expressed. -/
def Licenses (e : Entry) : Construction → Prop
  | .active => e.IsOpen → IsFunctionallyControlled e.lexicalForm (.complement 1)
  | .passive => e.IsOpen →
      IsFunctionallyControlled ((Voice.passive e.frame).apply e.lexicalForm) (.complement 0)
  | .omitted => e.IsOpen →
      IsFunctionallyControlled ((Voice.leaveImplicit e.frame 0).apply e.lexicalForm)
        (.complement 1)
  | .extraposed | .clausalSubject | .overtSubject => ¬ e.IsOpen

instance (e : Entry) : DecidablePred e.Licenses := fun c ↦ by
  cases c <;> unfold Licenses <;> infer_instance

/-- The frames and control equations of *persuade* and *promise* are those of the English language
file. -/
theorem lexicalForm_mem :
    (∃ d ∈ English.Verbs.persuade.valency.diatheses, d.toArgumentFrame = frame .persuade ∧
      d.control = (lexicalForm .persuade).control) ∧
    ∃ d ∈ English.Verbs.promise.valency.diatheses, d.toArgumentFrame = frame .promiseTo ∧
      d.control = (lexicalForm .promiseTo).control := by
  decide +kernel

end Examples.Entry

/-- An example is acceptable exactly when its entry can stand in its construction. -/
theorem acceptable_iff_licenses : ∀ x : Examples.Example, ∃ e ∈ x.entry, ∃ c ∈ x.construction,
    (x.datum.judgment = .acceptable ↔ e.Licenses c) := by
  decide +kernel

end Bresnan1982
