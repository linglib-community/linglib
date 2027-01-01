module

public import Linglib.Semantics.Aspect.Actuality
public import Linglib.Semantics.Modality.Content
public import Linglib.Semantics.Modality.ConversationalBackground.Basic
public import Studies.Cinque1999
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

A purpose clause, as in *Jane a pu prendre l'avion pour aller à Londres* 'Jane could take the plane
to go to London', restricts the modal base to the worlds where the goal is reached. The perfective
sentence entails that the plane was taken and not that the goal was reached. The same holds of
necessity, provided that the goal can be reached from the circumstances of the event.

## Implementation notes

* The entries of the modals are necessity and possibility along a relation from events to worlds,
  without ordering sources. The circumstantial relation is left arbitrary.
* The analysis of purpose clauses and their examples are from Hacquard's dissertation, where the
  modal base is a function of the world of evaluation. Here it is a function of the event.
* Tense is left out, and sentences are evaluated at a reference time.
* An event without content has no epistemic modal base. The content function is partial, and the
  possibility modal is then false.
* The hierarchy of Cinque places the volitional root modal head below habitual aspect and leaves the
  obligation and ability heads unplaced. His evidence does not order the volitional head and perfect
  aspect, so only the position of the modals relative to tense is compared with it.

## References

* [hacquard-2010]
* [hacquard-2009]
* [hacquard-2006]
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

/-! ### Purpose clauses -/

section Goal

variable [LinearOrder T] {O : SetRel E W} {τ : E → NonemptyInterval T} {P : W → E → Prop}
  {f : ConversationalBackground E W} {G : Set W} {e₀ : E} {w : W} {t : NonemptyInterval T}

/-- A low necessity modal with the goal `G` in the perfective entails that the event described
occurred, if the goal can be reached from the circumstances `f` of each event. The goal need not be
reached in the world of evaluation. -/
theorem happens_of_low_box_goal (hP : Preserved O P)
    (hG : ∀ e, e ~[O] w → (f.accessibleWorlds e ∩ G).Nonempty)
    (h : Sentence □[(f.restrict G).accessible] O τ P e₀ t .low w) : Happens O τ P t w := by
  simp only [Sentence, Happens, ← viewpoint_perfective] at h ⊢
  refine hP.viewpoint_box_le (fun e he ↦ ?_) t h
  obtain ⟨v, hv⟩ := hG e he
  exact ⟨v, ConversationalBackground.mem_accessibleWorlds_restrict.2 hv⟩

end Goal

namespace Journey

/-- The ways of travelling. An event is the taking of one of them. -/
inductive Vehicle
  | train
  | plane
  deriving DecidableEq

/-- What Jane takes, and whether she reaches London. -/
abbrev World := Vehicle × Prop

/-- The taking of a vehicle occurs in the worlds where Jane takes it. -/
def occursIn : SetRel Vehicle World := {(e, v) | v.1 = e}

/-- The worlds where Jane reaches London. -/
def london : Set World := {v | v.2}

/-- The circumstances where the plane is the one way to reach London. -/
def onlyPlane : ConversationalBackground Vehicle World := fun _ ↦ {{v | v.2 → v.1 = .plane}}

/-- Jane took `k`. -/
def Took (k : Vehicle) : World → Prop :=
  Happens occursIn (fun _ ↦ .pure 0) (fun _ e ↦ e = k) (.pure 0)

/-- *Jane a pu*, or *a dû*, *prendre `k` pour aller à Londres*, with the modal `M` and the
circumstances `f`. -/
def ToLondon (M : SetRel Vehicle World → (World → Prop) → Vehicle → Prop)
    (f : ConversationalBackground Vehicle World) (k : Vehicle) : World → Prop :=
  Sentence (M (f.restrict london).accessible) occursIn (fun _ ↦ .pure 0) (fun _ e ↦ e = k) .train
    (.pure 0) .low

variable {f : ConversationalBackground Vehicle World} {k : Vehicle} {w : World}

theorem preserved : Preserved occursIn fun _ e ↦ e = k := fun _ _ _ _ _ h ↦ h

theorem took_iff : Took k w ↔ w.1 = k := by
  simp [Took, Happens, perfective_iff, occursIn]

theorem took_of_could (h : ToLondon Diamond f k w) : Took k w := happens_of_low preserved h

theorem took_of_hadTo (hf : ∀ e, (f.accessibleWorlds e ∩ london).Nonempty)
    (h : ToLondon Box f k w) : Took k w :=
  happens_of_low_box_goal preserved (fun e _ ↦ hf e) h

/-- Jane could, and had to, take the plane to go to London, in a world where she took it and never
reached London. -/
theorem goal_not_entailed :
    ToLondon Diamond onlyPlane .plane (.plane, False) ∧
      ToLondon Box onlyPlane .plane (.plane, False) ∧
      Took .plane (.plane, False) ∧ (Vehicle.plane, False) ∉ london := by
  refine ⟨perfective_iff.2 ⟨.plane, le_rfl, rfl, (.plane, True), ?_, rfl, rfl⟩,
    perfective_iff.2 ⟨.plane, le_rfl, rfl, fun v hv ↦ ?_⟩, took_iff.2 rfl, id⟩
  · simp [onlyPlane, london]
  · simp only [ConversationalBackground.mem_accessible,
      ConversationalBackground.mem_accessibleWorlds_restrict] at hv
    exact ⟨hv.1 _ rfl hv.2, rfl⟩

/-- Where there are other ways to reach London, Jane could take the plane to go there and did not
have to. -/
theorem could_and_not_hadTo :
    ToLondon Diamond ⊥ .plane (.plane, True) ∧ ¬ ToLondon Box ⊥ .plane (.plane, True) := by
  refine ⟨perfective_iff.2 ⟨.plane, le_rfl, rfl, (.plane, True), ?_, rfl, rfl⟩, fun h ↦ ?_⟩
  · simp [london]
  · obtain ⟨e, -, -, h⟩ := perfective_iff.1 h
    have h' := h (.train, True) (by simp [london])
    exact Vehicle.noConfusion (h'.1.trans h'.2)

/-- It is a contradiction to continue that Jane took something else, after either modal, and not
that she never reached London. -/
theorem judgments :
    (Examples.ex38a.judgment = .acceptable ↔
        ∃ f w, ToLondon Diamond f .train w ∧ Took .plane w) ∧
      (Examples.ex39a.judgment = .acceptable ↔
        ∃ f w, (∀ e, (f.accessibleWorlds e ∩ london).Nonempty) ∧
          ToLondon Box f .train w ∧ Took .plane w) ∧
      (Examples.ex88.judgment = .acceptable ↔
        ∃ f w, ToLondon Diamond f .plane w ∧ w ∉ london) := by
  have hne {w : World} (h : Took .train w) (h' : Took .plane w) : False :=
    Vehicle.noConfusion ((took_iff.1 h).symm.trans (took_iff.1 h'))
  exact ⟨iff_of_false (by decide) fun ⟨_, _, h, h'⟩ ↦ hne (took_of_could h) h',
    iff_of_false (by decide) fun ⟨_, _, hf, h, h'⟩ ↦ hne (took_of_hadTo hf h) h',
    iff_of_true (by decide) ⟨_, _, goal_not_entailed.1, goal_not_entailed.2.2.2⟩⟩

end Journey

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

open Cinque1999 in
/-- In every linear order of Cinque's heads that fits his evidence, the epistemic modal alone is
above tense. -/
theorem tPast_rel_iff_eq_modEpistemic {s : Head → Head → Prop} [IsLinearOrder Head s]
    (hs : Attested ≤ s) {h : Head} (hm : h.family = .modality) :
    s .tPast h ↔ h = .modEpistemic := by
  have he : s .tPast .modEpistemic := hs _ _ ⟨.ch4_25a, by decide, by decide⟩
  have hn : s .modNecessity .tPast := hs _ _ ⟨.ch4_32c, by decide, by decide⟩
  have hp : s .modPossibility .modNecessity := hs _ _ ⟨.ch4_4a, by decide, by decide⟩
  have hv : s .modVolitional .modPossibility := hs _ _ ⟨.ch4_5a, by decide, by decide⟩
  have not_of {x} (hx : s x .tPast) (hne : x ≠ .tPast) : ¬ s .tPast x := fun h ↦
    hne (antisymm_of s hx h)
  cases h <;> cases hm
  · exact iff_of_false (not_of (trans_of s hv (trans_of s hp hn)) (by decide)) (by decide)
  · exact iff_of_false (not_of (trans_of s hp hn) (by decide)) (by decide)
  · exact iff_of_false (not_of hn (by decide)) (by decide)
  · exact iff_of_true he rfl

end Hacquard2010
