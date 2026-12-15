module

public import Linglib.Semantics.Modality.Actuality
public import Linglib.Semantics.Modality.Content
public import Linglib.Syntax.Cartography.Clause
public import Linglib.Data.Examples.Hacquard2010

/-!
# Hacquard (2010): On the event relativity of modal auxiliaries

The same modal words express epistemic and root modality, yet epistemic modals are interpreted
above tense and aspect and root modals below them. On this account a modal has a single meaning,
quantification over worlds that are given by an event and not by a world. Its event variable is
bound by the closest binder: aspect, which binds the event of the verb phrase, for a modal below
aspect, and the speech event, or the event of an attitude verb, for a modal above tense.

An epistemic modal quantifies over the worlds compatible with the content of its event. Speech and
attitude events have content and most events described by a verb phrase have none, so a low modal
is epistemic only if its verb phrase describes an attitude. An epistemic modal in the complement of
an attitude verb quantifies over the same worlds as the verb, and the verb's own quantification is
vacuous.

The two positions are also the two scopes of a modal and aspect. A low modal in the perfective has
an actuality entailment, as events keep their descriptions across worlds, and a high one has none.
The imperfective is itself modal, and places the event only in its own, generic worlds.

## Implementation notes

* The entries of the modals are necessity and possibility along a relation from events to worlds,
  without ordering sources. The circumstantial relation is left arbitrary.
* Tense is left out, and sentences are evaluated at a reference time.
* An event without content has no epistemic modal base. The content function is partial, and the
  possibility modal is then false.
* The hierarchy of Cinque places the volitional root modal head below habitual aspect and leaves the
  obligation and ability heads unplaced.

## References

* [hacquard-2010]
* [hacquard-2009]
* [bhatt-1999]
* [cinque-1999]
* [yalcin-2007]
-/

@[expose] public section

namespace Hacquard2010

open ModalLogic Aspect Content Actuality
open scoped SetRel

/-- The positions of a modal in the clause: above tense, and right above the verb phrase. -/
inductive Position
  | high
  | low
  deriving DecidableEq

variable {E W T : Type*}

/-! ### Two scopes -/

section Scope

variable [LinearOrder T] {O R : SetRel E W} {τ : E → NonemptyInterval T} {P : W → E → Prop}
  {G : SetRel W W} {e₀ : E} {w : W} {t : NonemptyInterval T}

/-- (15): the perfective sentence without a modal. -/
def Happens (O : SetRel E W) (τ : E → NonemptyInterval T) (P : W → E → Prop)
    (t : NonemptyInterval T) (w : W) : Prop :=
  perfective τ (fun e ↦ e ~[O] w ∧ P w e) t

/-- (18), (19): the perfective sentence with the modal `M`, relative to the outer event `e₀` in the
high position and to the event of the verb phrase in the low one. -/
def Sentence (M : (W → Prop) → E → Prop) (O : SetRel E W) (τ : E → NonemptyInterval T)
    (P : W → E → Prop) (e₀ : E) (t : NonemptyInterval T) : Position → W → Prop
  | .high, _ => M (Happens O τ P t) e₀
  | .low, w => perfective τ (fun e ↦ e ~[O] w ∧ M (fun v ↦ e ~[O] v ∧ P v e) e) t

/-- A low possibility modal in the perfective entails that the event described occurred. -/
theorem happens_of_low (hP : Preserved O P) (h : Sentence ◇[R] O τ P e₀ t .low w) :
    Happens O τ P t w := by
  simp only [Sentence, Happens, ← viewpoint_perfective] at h ⊢
  exact hP.viewpoint_diamond_le t h

/-- In the imperfective, whose generic worlds are given by `G`, the event described occurs in the
generic worlds. -/
theorem box_happens_of_box_low (hP : Preserved O P)
    (h : □[G] (Sentence ◇[R] O τ P e₀ t .low) w) : □[G] (Happens O τ P t) w :=
  fun v hv ↦ happens_of_low hP (h v hv)

end Scope

/-! ### A model without the event -/

namespace Model

/-- The second of the two events occurs only in the second of the two worlds. -/
def occursIn : SetRel Bool Bool := {(e, v) | e = true → v = true}

/-- The second event is a train-taking. -/
def takesTrain : Bool → Bool → Prop := fun _ e ↦ e = true

theorem preserved : Preserved occursIn takesTrain := fun _ _ _ _ _ h ↦ h

theorem happens_iff {v : Bool} :
    Happens occursIn (fun _ ↦ .pure 0) takesTrain (.pure 0) v ↔ v = true := by
  simp [Happens, perfective_iff, occursIn, takesTrain]

/-- A high modal in the perfective, and a low one in the imperfective, can be true where the event
described does not occur. -/
theorem not_happens :
    Sentence ◇[.univ] occursIn (fun _ ↦ .pure 0) takesTrain false (.pure 0) .high false ∧
      □[{(_, v) | v = true}]
        (Sentence ◇[.univ] occursIn (fun _ ↦ .pure 0) takesTrain false (.pure 0) .low) false ∧
      ¬ Happens occursIn (fun _ ↦ .pure 0) takesTrain (.pure 0) false := by
  refine ⟨⟨true, trivial, happens_iff.2 rfl⟩, ?_, by simp [happens_iff]⟩
  rintro _ rfl
  exact perfective_iff.2 ⟨true, le_rfl, fun _ ↦ rfl, true, trivial, fun _ ↦ rfl, rfl⟩

end Model

/-- A perfective possibility modal in the position `p` can be followed by the denial of the
complement. -/
def Deniable (p : Position) : Prop :=
  ∃ (O R : SetRel Bool Bool) (P : Bool → Bool → Prop) (τ : Bool → NonemptyInterval ℕ)
    (e₀ w : Bool) (t : NonemptyInterval ℕ),
    Preserved O P ∧ Sentence ◇[R] O τ P e₀ t p w ∧ ¬ Happens O τ P t w

theorem deniable_iff {p : Position} : Deniable p ↔ p = .high := by
  constructor
  · rintro ⟨O, R, P, τ, e₀, w, t, hP, h, hn⟩
    cases p
    · rfl
    · exact (hn (happens_of_low hP h)).elim
  · rintro rfl
    exact ⟨_, _, _, _, _, _, _, Model.preserved, Model.not_happens.1, Model.not_happens.2.2⟩

/-- The denial of the complement is a contradiction after a root modal and not after an epistemic
one. -/
theorem judgments :
    (Examples.ex16.judgment = .acceptable ↔ Deniable .low) ∧
      (Examples.ex17.readings.lookup "root" = some .acceptable ↔ Deniable .low) ∧
      (Examples.ex17.readings.lookup "epistemic" = some .acceptable ↔ Deniable .high) := by
  simp only [deniable_iff]
  decide

/-! ### Content -/

variable {con : E →. Set W} {e e₀ : E} {q : W → Prop}

/-- The event a modal is relative to, `e₀` being the speech event or the event of the attitude verb
above the clause and `e` the event of the verb phrase. -/
def Position.anchor (e₀ e : E) : Position → E
  | .high => e₀
  | .low => e

/-- Where the event of the verb phrase has no content, the epistemic modal base is defined in the
high position alone. -/
theorem anchor_mem_dom_iff (h₀ : e₀ ∈ con.Dom) (he : e ∉ con.Dom) {p : Position} :
    p.anchor e₀ e ∈ con.Dom ↔ p = .high := by
  cases p <;> simp [Position.anchor, h₀, he]

/-- A low possibility modal is not epistemic if no event described by the verb phrase has
content. -/
theorem not_low_compatible [LinearOrder T] {O : SetRel E W} {τ : E → NonemptyInterval T}
    {P : W → E → Prop} {t : NonemptyInterval T} {w : W} (h : ∀ v e, P v e → e ∉ con.Dom) :
    ¬ Sentence ◇[compatible con] O τ P e₀ t .low w := by
  intro hs
  obtain ⟨e, -, -, v, hv, hO, hp⟩ := perfective_iff.1 hs
  exact not_diamond_compatible (q := (P · e)) (h v e hp) ⟨v, hv, hp⟩

-- (59), (60)
theorem epistemic_low (he : e ∉ con.Dom) {e' : E} (he' : e' ∈ con.Dom) :
    (Examples.ex59.readings.lookup "epistemic" = some .acceptable ↔
        Position.low.anchor e₀ e ∈ con.Dom) ∧
      (Examples.ex60a.readings.lookup "epistemic" = some .acceptable ↔
        Position.low.anchor e₀ e' ∈ con.Dom) ∧
      (Examples.ex60b.readings.lookup "epistemic" = some .acceptable ↔
        Position.low.anchor e₀ e' ∈ con.Dom) :=
  ⟨iff_of_false (by decide) he, iff_of_true (by decide) he', iff_of_true (by decide) he'⟩

-- (53), (54), (57)
theorem box_diamond_compatible_iff (hC : e ∈ (compatible con).dom) :
    □[compatible con] (fun _ ↦ ◇[compatible con] q e) e ↔ ◇[compatible con] q e := by
  rw [box_const, forall_prop_of_true hC]

-- (55), (57)
theorem box_box_compatible_iff :
    □[compatible con] (fun _ ↦ □[compatible con] q e) e ↔ □[compatible con] q e :=
  box_const.trans ⟨fun h v hv ↦ h ⟨v, hv⟩ v hv, fun h _ ↦ h⟩

/-- It is incoherent to suppose that it is raining and that it might not be, since the modal
quantifies over the worlds of the supposition. -/
theorem not_box_and_diamond_not (hC : e ∈ (compatible con).dom) :
    ¬ □[compatible con] (fun v ↦ q v ∧ ◇[compatible con] (fun u ↦ ¬ q u) e) e := by
  obtain ⟨v, hv⟩ := hC
  intro h
  obtain ⟨u, hu, hn⟩ := (h v hv).2
  exact hn (h u hu).1

/-! ### The hierarchy of functional heads -/

/-- Of the modal heads of Cinque's hierarchy, the epistemic one alone is above tense. -/
theorem tPast_lt_iff_eq_modEpistemic {h : Cartography.Head} (hm : h.family = .modality) :
    .tPast < h ↔ h = .modEpistemic := by
  revert h
  decide

end Hacquard2010
