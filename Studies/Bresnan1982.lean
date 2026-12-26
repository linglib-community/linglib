module

public import Linglib.Data.Examples.Bresnan1982
public import Linglib.Languages.English.Verbs.Inventory
public import Linglib.Syntax.Voice.Apply

/-!
# Bresnan (1982): Control and complementation

In Lexical-Functional Grammar an open complement, as in *Mary persuaded Tom to leave* or *they
regard him as pompous*, has no subject of its own. Its verb's lexical entry carries a control
equation, which identifies the complement's subject with a function of the verb. The controller is
a subject, object or second object, the functions that are semantically unrestricted. It is the
last of these that the verb has, unless the entry marks another: *promise* and *strike* mark the
subject across an object.

A lexical rule such as the passive replaces functions throughout an entry, in the control equation
too. So it applies to a verb with an open complement only if it takes the controller to an
unrestricted function. The passive takes the subject to an oblique or to nothing, so a verb whose
subject controls has no passive, which is Visser's generalization. Omitting the object takes the
object to nothing, so a verb whose object controls cannot drop it, which is Bach's generalization.

A closed complement, a finite clause or the infinitive of *signal*, has a subject of its own and
no control equation, so neither rule is restricted.

## Implementation notes

* A lexical form is a diathesis, its control equations are the pairs of slots of
  `Diathesis.control`, and the unrestricted functions are the core slots of its frame. A lexical
  rule is a voice acting on the diathesis.
* `Diathesis.control` is open as to whether a dependency is a control equation or the anaphoric
  control of a closed complement's subject. The entries of the English language file do not say
  which they have, so the rule for the unmarked controller is checked on all of them. The entries
  of the source's examples have control equations only.
* The control of adjuncts, which phrase structure induces, is not formalized.

## References

* [bresnan-1982]
-/

@[expose] public section

namespace Bresnan1982

open ArgumentFrame (Slot Position)
open English.Verbs (verbs promise toInfinitive)

variable {n : ℕ} {d : Diathesis n} {t : Slot}

/-! ### The unmarked controller -/

/-- The controller that the Lexical Rule of Functional Control adds to an entry without a control
equation: the second object if there is one, else the object, else the subject. -/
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

/-! ### Lexical rules -/

/-- The complement at slot `t` is functionally controlled when a control equation identifies its
subject with a semantically unrestricted function. -/
def IsFunctionallyControlled (d : Diathesis n) (t : Slot) : Prop :=
  ∃ s ∈ d.coreSlots, (s, t) ∈ d.control

instance (d : Diathesis n) (t : Slot) : Decidable (IsFunctionallyControlled d t) :=
  inferInstanceAs (Decidable (∃ s ∈ _, _))

/-- A lexical rule leaves a complement functionally controlled exactly when it takes a controller
of the complement to an unrestricted function. -/
theorem isFunctionallyControlled_apply {v : Voice} : IsFunctionallyControlled (v.apply d) t ↔
    ∃ p ∈ d.control, v.image p.2 = some t ∧ ∃ s ∈ v.derived.coreSlots, v.image p.1 = some s := by
  simp only [IsFunctionallyControlled, Voice.apply, Diathesis.mem_control_relink]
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
