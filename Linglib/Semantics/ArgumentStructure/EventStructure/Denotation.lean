module

public import Linglib.Semantics.ArgumentStructure.EventStructure.Model
public import Linglib.Semantics.ArgumentStructure.EventStructure.Template
public import Linglib.Semantics.ArgumentStructure.ThematicRole

/-!
# Denotations of event structure templates

Given a model, a thematic relation between individuals and events and the state predicate and manner
of a root, a template *denotes* a relation between an actor, an undergoer, and an eventuality. A
state holds if the state predicate holds of the undergoer, and an action if its actor acts in the
manner. A change holds if it gives rise to a state of which the embedded template holds, and a
causation if the causing template holds of an event that causes an eventuality of which the caused
template holds.

A template is *realized* under a choice of model, thematic relation, state predicate, and manner
when it holds of some actor, undergoer, and eventuality. Each kind of entailment is a condition on
the same choice: that something is in the state, that something is done in the manner, that a change
comes about, or that something is caused. The kinds of a template are the thematic role of its
realization, the kinds of entailment it has.

## Main definitions

* `ArgumentStructure.EventStructure.Template.denote`: the denotation of a template in a model.
* `ArgumentStructure.EventStructure.Model.causeInto`: the causal relation of a model into a sort.
* `ArgumentStructure.EventStructure.Template.Realized`: a template holds of some actor, undergoer
 , and eventuality.
* `ArgumentStructure.EventStructure.Kind.Holds`: the condition a kind of entailment expresses.

## Main results

* `ArgumentStructure.EventStructure.Template.denote_mono`: the denotation is monotone in the model.
* `ArgumentStructure.EventStructure.Template.exists_denote_of_isSubterm`: if a template is realized
  then so is each subterm.
* `ArgumentStructure.EventStructure.Template.denote_cause_act`: giving the event of an individual
  causer a manner yields the template with an action in its place.
* `ArgumentStructure.EventStructure.Template.coe_kinds_eq_thematicRole`: the kinds of a template are
  the kinds of entailment it has in every model.

## Implementation notes

* The carriers of the two sorts share a universe, so that the type of a denotation can depend on the
  sort.
* A root has one manner, which every `act` of the template carries.

## References

* [rappaport-hovav-levin-1998]
* [beavers-koontz-garboden-2020]
-/

@[expose] public section

namespace ArgumentStructure.EventStructure

open scoped SetRel

universe u

/-- The type of eventualities of a sort: the states or the events. -/
abbrev Eventuality.Carrier (State Event : Type u) : Eventuality → Type u
  | .state => State
  | .event => Event

instance {State Event : Type u} [Nonempty State] [Nonempty Event] (σ : Eventuality) :
    Nonempty (σ.Carrier State Event) := by
  cases σ <;> assumption

/-- The causal relation into a sort: `cause` into events and `causeState` into states. -/
def Model.causeInto {State Event : Type u} (M : Model State Event) :
    (σ : Eventuality) → SetRel Event (σ.Carrier State Event)
  | .state => M.causeState
  | .event => M.cause

theorem Model.causeInto_mono {State Event : Type u} {M N : Model State Event}
    (h : M ≤ N) (σ : Eventuality) : M.causeInto σ ⊆ N.causeInto σ := by
  cases σ
  exacts [h.2.2, h.2.1]

namespace Template

variable {σ τ : Eventuality}

section Denotation

open ModalLogic

variable {Entity : Type*} {State Event : Type u} (M : Model State Event)
  (θ : Entity → Event → Prop) (P : Entity → State → Prop) (Q : Event → Prop)

/-- The denotation of a template in `M` is a relation between an actor, an undergoer, and an
eventuality of the template's sort, given a thematic relation `θ`, a state predicate `P`, and a
manner `Q`. -/
def denote : {σ : Eventuality} → Template σ → Entity → Entity → σ.Carrier State Event → Prop
  | _, state, _, x, s => P x s
  | _, act, y, _, v => θ y v ∧ Q v
  | _, effector, y, _, v => θ y v
  | _, become t, y, x, e => ◇[M.become] (denote t y x) e
  | _, cause (σ := τ) c t, y, x, v => denote c y x v ∧ ◇[M.causeInto τ] (denote t x x) v

variable {M θ P Q} {y x : Entity}

/-- The denotation of a template is monotone in the model. -/
theorem denote_mono {σ : Eventuality} (t : Template σ) (y x : Entity) :
    Monotone fun M : Model State Event ↦ t.denote M θ P Q y x := by
  intro M N h
  induction t generalizing y x with
  | state | act | effector => exact le_rfl
  | become t ih => exact fun _ ⟨s, hs, hp⟩ ↦ ⟨s, h.1 hs, ih y x s hp⟩
  | cause c t ihc iht =>
    exact fun _ ⟨hv, e, he, hp⟩ ↦
      ⟨ihc y x _ hv, e, Model.causeInto_mono h _ he, iht x x e hp⟩

/-- A causative with an individual causer holds of an event that has the causer as its actor and
causes the caused subevent. -/
theorem denote_cause_effector {t : Template .event} {v : Event} :
    (cause effector t).denote M θ P Q y x v ↔ θ y v ∧ ◇[M.cause] (t.denote M θ P Q x x) v :=
  Iff.rfl

/-- A causative whose causing subevent is an action is the causative with an individual causer
together with the manner. -/
theorem denote_cause_act {t : Template τ} {v : Event} :
    (cause act t).denote M θ P Q y x v ↔ (cause effector t).denote M θ P Q y x v ∧ Q v :=
  and_right_comm

/-- If a template is realized then so is each of its subterms, with the same undergoer. -/
theorem exists_denote_of_isSubterm {u : Template τ} {t : Template σ} (hu : u.IsSubterm t)
    {v : σ.Carrier State Event} (h : t.denote M θ P Q y x v) :
    ∃ y' w, u.denote M θ P Q y' x w := by
  induction hu generalizing y with
  | refl => exact ⟨y, v, h⟩
  | become _ ih => obtain ⟨_, _, hs⟩ := h; exact ih hs
  | causing _ ih => exact ih h.1
  | caused _ ih => obtain ⟨_, _, _, he⟩ := h; exact ih he

theorem exists_state_of_denote {t : Template σ} (ht : .state ∈ t.kinds)
    {v : σ.Carrier State Event} (h : t.denote M θ P Q y x v) : ∃ x s, P x s := by
  induction t generalizing y x with
  | state => exact ⟨x, v, h⟩
  | act | effector => simp at ht
  | become t ih => obtain ⟨_, _, hs⟩ := h; exact ih (by simpa using ht) hs
  | cause c e ihc ihe =>
    obtain ⟨hc, _, _, he⟩ := h
    exact (by simpa using ht : _ ∨ _).elim (ihc · hc) (ihe · he)

theorem exists_manner_of_denote {t : Template σ} (ht : .manner ∈ t.kinds)
    {v : σ.Carrier State Event} (h : t.denote M θ P Q y x v) : ∃ v, Q v := by
  induction t generalizing y x with
  | state | effector => simp at ht
  | act => exact ⟨v, h.2⟩
  | become t ih => obtain ⟨_, _, hs⟩ := h; exact ih (by simpa using ht) hs
  | cause c e ihc ihe =>
    obtain ⟨hc, _, _, he⟩ := h
    exact (by simpa using ht : _ ∨ _).elim (ihc · hc) (ihe · he)

theorem exists_become_of_denote {t : Template σ} (ht : .result ∈ t.kinds)
    {v : σ.Carrier State Event} (h : t.denote M θ P Q y x v) : ∃ e s, e ~[M.become] s := by
  induction t generalizing y x with
  | state | act | effector => simp at ht
  | become _ _ => obtain ⟨s, hb, _⟩ := h; exact ⟨_, s, hb⟩
  | cause c e ihc ihe =>
    simp only [kinds, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or] at ht
    obtain ⟨hc, _, _, he⟩ := h
    exact ht.elim (ihc · hc) (ihe · he)

theorem exists_cause_of_denote {t : Template σ} (ht : .cause ∈ t.kinds)
    {v : σ.Carrier State Event} (h : t.denote M θ P Q y x v) :
    ∃ (τ : Eventuality) (v : Event) (e : τ.Carrier State Event), v ~[M.causeInto τ] e := by
  induction t generalizing y x with
  | state | act | effector => simp at ht
  | become t ih =>
    simp only [kinds, Finset.mem_insert, reduceCtorEq, false_or] at ht
    obtain ⟨_, _, hs⟩ := h
    exact ih ht hs
  | cause _ _ _ _ => obtain ⟨_, _, hc, _⟩ := h; exact ⟨_, _, _, hc⟩

/-- If `θ` is total and whatever each kind of the template needs is available everywhere, then the
template holds everywhere. -/
theorem denote_of_forall (hθ : ∀ y v, θ y v) {t : Template σ}
    (hP : .state ∈ t.kinds → ∀ x s, P x s) (hQ : .manner ∈ t.kinds → ∀ v, Q v)
    (hb : .result ∈ t.kinds → ∀ e, ∃ s, e ~[M.become] s)
    (hc : .cause ∈ t.kinds → ∀ (τ : Eventuality) (v : Event),
      ∃ e : τ.Carrier State Event, v ~[M.causeInto τ] e) (y x : Entity)
    (v : σ.Carrier State Event) : t.denote M θ P Q y x v := by
  induction t generalizing y x with
  | state => exact hP (by simp) x v
  | effector => exact hθ y v
  | act => exact ⟨hθ y v, hQ (by simp) v⟩
  | become t ih =>
    obtain ⟨s, hs⟩ := hb (by simp) v
    exact ⟨s, hs, ih (fun h ↦ hP (by simp [h])) (fun h ↦ hQ (by simp [h]))
      (fun h ↦ hb (by simp [h])) (fun h ↦ hc (by simp [h])) y x s⟩
  | cause c e ihc ihe =>
    obtain ⟨e', he'⟩ := hc (by simp) _ v
    exact ⟨ihc (fun h ↦ hP (by simp [h])) (fun h ↦ hQ (by simp [h]))
      (fun h ↦ hb (by simp [h])) (fun h ↦ hc (by simp [h])) y x v, e', he',
      ihe (fun h ↦ hP (by simp [h])) (fun h ↦ hQ (by simp [h]))
        (fun h ↦ hb (by simp [h])) (fun h ↦ hc (by simp [h])) x x e'⟩

end Denotation

/-! ### The kinds of a template as its role -/

section Role

variable {Entity : Type*} {State Event : Type u}

/-- A template is realized, in a model under a thematic relation, a state predicate, and a manner,
when it holds of some actor, undergoer, and eventuality. -/
def Realized (t : Template σ) (M : Model State Event) (θ : Entity → Event → Prop)
    (P : Entity → State → Prop) (Q : Event → Prop) : Prop :=
  ∃ y x v, t.denote M θ P Q y x v

/-- The condition a kind of entailment expresses: something is in the state, something is done in
the manner, a change comes about, or something is caused. -/
def _root_.ArgumentStructure.EventStructure.Kind.Holds :
    Kind → Model State Event → (Entity → Event → Prop) → (Entity → State → Prop) →
      (Event → Prop) → Prop
  | .state, _, _, P, _ => ∃ x s, P x s
  | .manner, _, _, _, Q => ∃ v, Q v
  | .result, M, _, _, _ => ∃ e s, e ~[M.become] s
  | .cause, M, _, _, _ => ∃ (τ : Eventuality) (v : Event) (e : τ.Carrier State Event),
      v ~[M.causeInto τ] e

/-- The kinds of a template are exactly the kinds of entailment that its realization has in every
model. -/
theorem coe_kinds_eq_thematicRole [Nonempty Entity] [Nonempty State] [Nonempty Event]
    (t : Template σ) : (t.kinds : Set Kind) =
      thematicRole (Kind.Holds (Entity := Entity) (State := State) (Event := Event)) t.Realized := by
  ext k
  refine ⟨fun hk M θ P Q ⟨_, _, _, h⟩ ↦ ?_, fun h ↦ by_contra fun hk ↦ ?_⟩
  · cases k
    exacts [exists_state_of_denote hk h, exists_manner_of_denote hk h,
      exists_become_of_denote hk h, exists_cause_of_denote hk h]
  · -- everything but what `k` needs is available everywhere
    have key (M : Model State Event) (P : Entity → State → Prop) (Q : Event → Prop)
        (hP : .state ∈ t.kinds → ∀ x s, P x s) (hQ : .manner ∈ t.kinds → ∀ v, Q v)
        (hb : .result ∈ t.kinds → ∀ e, ∃ s, e ~[M.become] s)
        (hc : .cause ∈ t.kinds → ∀ (τ : Eventuality) (v : Event),
          ∃ e : τ.Carrier State Event, v ~[M.causeInto τ] e) : k.Holds M ⊤ P Q :=
      h M ⊤ P Q ⟨Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,
        denote_of_forall (fun _ _ ↦ trivial) hP hQ hb hc _ _ _⟩
    have hb : ∀ e : Event, ∃ s, e ~[(⊤ : SetRel Event State)] s :=
      fun _ ↦ ⟨Classical.arbitrary _, trivial⟩
    have hc (B : SetRel Event State) (τ : Eventuality) (v : Event) :
        ∃ e : τ.Carrier State Event, v ~[(⟨B, ⊤, ⊤⟩ : Model State Event).causeInto τ] e :=
      ⟨Classical.arbitrary _, by cases τ <;> trivial⟩
    cases k with
    | state =>
      obtain ⟨_, _, h⟩ := key ⟨⊤, ⊤, ⊤⟩ ⊥ ⊤ (absurd · hk) (fun _ _ ↦ trivial) (fun _ ↦ hb)
        fun _ ↦ hc _
      exact h
    | manner =>
      obtain ⟨_, h⟩ := key ⟨⊤, ⊤, ⊤⟩ ⊤ ⊥ (fun _ _ _ ↦ trivial) (absurd · hk) (fun _ ↦ hb)
        fun _ ↦ hc _
      exact h
    | result =>
      obtain ⟨_, _, h⟩ := key ⟨⊥, ⊤, ⊤⟩ ⊤ ⊤ (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
        (absurd · hk) fun _ ↦ hc _
      exact h
    | cause =>
      obtain ⟨τ, _, _, h⟩ := key ⟨⊤, ⊥, ⊥⟩ ⊤ ⊤ (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial)
        (fun _ ↦ hb) (absurd · hk)
      cases τ <;> exact h

end Role

end Template

end ArgumentStructure.EventStructure
