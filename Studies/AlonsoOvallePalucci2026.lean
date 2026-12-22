module

public import Linglib.Semantics.Modality.Actuality
public import Linglib.Semantics.Modality.Content
public import Linglib.Semantics.Modality.Counterpart
public import Linglib.Data.Examples.AlonsoOvallePalucci2026

/-!
# Alonso-Ovalle & Palucci (2026): *Have* causatives

In *Mary had Jo do the dishes* and *The rainstorm had Jo's basement flooding*, causative *have*
expresses circumstantial necessity. It takes an eventuality that its subject is part of, the
anchor, and says that the outcome its complement describes occurs in every world that contains a
counterpart of the anchor and where certain facts about the world of the anchor still hold. The
anchor may be a state of intending, but it is the existence of the intention that fixes the worlds
and not its content.

The facts retained are facts, so the world of the anchor is one of these worlds and the outcome
occurs there. Nothing else limits them. With a suitable choice the sentence claims no more than
that the outcome occurred, and the same sentence can be true on one choice and false on another:
whether the apprentice's spell had the victim turn to stone depends on whether the enabling spell of
the head sorcerer is kept. The anchor matters in the same way. The flip of a switch that turns a
light red or green at random did not have the light turn green, while the flip together with the
state of the circuit did. No anchor and no choice of facts make it true both that the outcome was
green and that red was possible, so the free choice reading of *red or green* needs the smaller
anchor.

*Let* differs from *have* in force: it says that the outcome occurs in some of these worlds. What
Mary had Jo do she let Jo do, but *Mary let Jo do the dishes* does not entail that Jo did them,
since the world where the outcome occurs need not be the world of the anchor.

The complement is an aspectual phrase that relates the outcome to the reference time, and the aspect
of the matrix clause relates the anchor to it. An outcome that lies after a reference time
containing the anchor cannot start before the anchor does. If instead the outcome surrounds the
reference time and the anchor is within it, then the two start together, when the reference time
does.

## Implementation notes

* The entry is the revised one, for complements with aspect. The aspects are elements of the
  interval algebra: the prospective is the converse of precedence, the perfective containment in the
  reference time and the imperfective its converse, which is not strict. The head that introduces
  them says only that some relation holds between the time and the event, and is left out.
* The matrix clause binds the anchor by the viewpoint operator. Tense is left out, and sentences are
  evaluated at a reference time.
* The projection function is given by the facts it retains. The source lets the counterparts of the
  anchor vary with the property of having the subject as a part. Here they are given with the model.
* In the scenarios an eventuality is a kind together with the world it is in. Every world has an
  anchor, at time zero, and the outcome, at time one, occurs in the worlds of a given proposition.
  The anchor is either the subject itself or a chain of events that has the subject as a part, whose
  counterparts may be required to agree on more.

## References

* [alonso-ovalle-palucci-2026]
* [kratzer-2013]
* [hacquard-2009]
* [hill-2024]
-/

@[expose] public section

namespace AlonsoOvallePalucci2026

open ModalLogic Aspect
open NonemptyInterval (relation)
open scoped SetRel Denotes

/-- Eventualities with the world each is part of, its run time, and its counterparts. -/
structure Model (E W T : Type*) [LinearOrder T] where
  /-- The world an eventuality is part of. -/
  world : E → W
  /-- The run time of an eventuality. -/
  τ : E → NonemptyInterval T
  /-- The counterpart relation. -/
  counterpart : SetRel E E
  /-- Everything is its own counterpart. -/
  isRefl : counterpart.IsRefl

namespace Model

variable {E W T : Type*} [LE E] [LinearOrder T] (M : Model E W T) {F : ConversationalBackground E W}
  {A : IntervalAlgebra} {P Q : E → Prop} {x e : E} {t : NonemptyInterval T} {v : W}

instance : M.counterpart.IsRefl := M.isRefl

/-- The worlds that contain a counterpart of an anchor and where the facts `F` retains hold. -/
abbrev domain (F : ConversationalBackground E W) : SetRel E W :=
  Counterpart.domain M.world M.counterpart F

/-- A projection is factive when the world of each anchor is in its domain. -/
def Factive (F : ConversationalBackground E W) : Prop := M.world.graph ⊆ M.domain F

omit [LE E] in
theorem factive_iff : M.Factive F ↔ F.IsRealistic M.world :=
  Counterpart.graph_subset_domain_iff

/-- In `v` some counterpart of `e` has an outcome that does not start before it, a `P`-event whose
run time is related to `t` by the aspect `A`. -/
def Outcome (A : IntervalAlgebra) (P : E → Prop) (t : NonemptyInterval T) (e : E) (v : W) : Prop :=
  ∃ e', e ~[M.counterpart] e' ∧ M.world e' = v ∧
    ∃ o, M.world o = v ∧ (M.τ e').fst ≤ (M.τ o).fst ∧ relation (M.τ o) t ∈ A ∧ P o

/-- (40): *`x` have `P`*, of an anchor `e` with `x` as a part. -/
def Have (F : ConversationalBackground E W) (A : IntervalAlgebra) (P : E → Prop) (x : E)
    (t : NonemptyInterval T) (e : E) : Prop :=
  x ≤ e ∧ □[M.domain F] (M.Outcome A P t e) e

/-- *`x` let `P`*, of an anchor `e` with `x` as a part: the possibility whose necessity is
*have*. -/
def Let (F : ConversationalBackground E W) (A : IntervalAlgebra) (P : E → Prop) (x : E)
    (t : NonemptyInterval T) (e : E) : Prop :=
  x ≤ e ∧ ◇[M.domain F] (M.Outcome A P t e) e

/-- *`x` had `P`* in `v` at the reference time `t`, with the aspect `B` in the matrix clause and `A`
in the complement. -/
def Sentence (F : ConversationalBackground E W) (B A : IntervalAlgebra) (P : E → Prop) (x : E)
    (v : W)
    (t : NonemptyInterval T) : Prop :=
  viewpoint B M.τ (fun e ↦ M.world e = v ∧ M.Have F A P x t e) t

variable {M}

/-! ### Actuality -/

theorem Have.outcome (hF : M.Factive F) (h : M.Have F A P x t e) :
    M.Outcome A P t e (M.world e) :=
  box_le_comp_iff.2 hF _ _ h.2

/-- The outcome occurs in the world where the sentence is true. -/
theorem Sentence.exists_outcome {B : IntervalAlgebra} (hF : M.Factive F)
    (h : M.Sentence F B A P x v t) : ∃ o, M.world o = v ∧ relation (M.τ o) t ∈ A ∧ P o := by
  obtain ⟨e, -, rfl, he⟩ := viewpoint_iff.1 h
  obtain ⟨_, -, -, o, ho, -, hA, hP⟩ := he.outcome hF
  exact ⟨o, ho, hA, hP⟩

variable (M) in
omit [LE E] in
theorem factive_singleton : M.Factive fun e ↦ {{M.world e}} :=
  M.factive_iff.2 fun _ _ hp ↦ hp ▸ rfl

/-- Some choice of facts makes *have* true of an anchor exactly when the outcome occurred. -/
theorem exists_factive_have_iff :
    (∃ F, M.Factive F ∧ M.Have F A P x t e) ↔ x ≤ e ∧ M.Outcome A P t e (M.world e) :=
  ⟨fun ⟨_, hF, h⟩ ↦ ⟨h.1, h.outcome hF⟩, fun ⟨hx, h⟩ ↦
    ⟨_, M.factive_singleton, hx, fun v hv ↦ (show v = M.world e from hv.2 _ rfl) ▸ h⟩⟩

/-! ### *Let* -/

/-- What an anchor had happen it let happen. -/
theorem Have.let (hF : M.Factive F) (h : M.Have F A P x t e) : M.Let F A P x t e :=
  ⟨h.1, M.world e, hF rfl, h.outcome hF⟩

/-- An outcome that occurred was let happen, on every choice of facts. -/
theorem let_of_outcome (hF : M.Factive F) (hx : x ≤ e) (h : M.Outcome A P t e (M.world e)) :
    M.Let F A P x t e :=
  ⟨hx, M.world e, hF rfl, h⟩

/-- What was let happen did happen if its description is preserved across the worlds that contain
counterparts of the anchor, as the description of an outcome need not be. -/
theorem Let.outcome
    (hP : Actuality.Preserved (M.counterpart ○ M.world.graph) fun v e ↦ M.Outcome A P t e v)
    (h : M.Let F A P x t e) : M.Outcome A P t e (M.world e) :=
  let ⟨v, hv, ho⟩ := h.2
  hP.of_diamond (R := M.domain F) ⟨e, M.counterpart.rfl, rfl⟩ ⟨v, hv, hv.1, ho⟩

/-! ### Scope -/

omit [LE E] in
theorem Outcome.mono (hPQ : P ≤ Q) (h : M.Outcome A P t e v) : M.Outcome A Q t e v :=
  let ⟨e', hc, hv, o, ho, hs, hA, hP⟩ := h
  ⟨e', hc, hv, o, ho, hs, hA, hPQ o hP⟩

theorem Have.mono (hPQ : P ≤ Q) (h : M.Have F A P x t e) : M.Have F A Q x t e :=
  ⟨h.1, fun v hv ↦ (h.2 v hv).mono hPQ⟩

/-- An indefinite with scope over *have* entails the one with scope below it. -/
theorem have_exists_of_exists_have {ι : Type*} {P : ι → E → Prop}
    (h : ∃ i, M.Have F A (P i) x t e) : M.Have F A (fun o ↦ ∃ i, P i o) x t e :=
  let ⟨i, hi⟩ := h
  hi.mono fun _ ho ↦ ⟨i, ho⟩

/-- Where two outcomes exclude each other, *have* is not true of the first if the second is
possible. -/
theorem Have.not_diamond (hPQ : ∀ v, ¬ (M.Outcome A P t e v ∧ M.Outcome A Q t e v))
    (h : M.Have F A P x t e) : ¬ ◇[M.domain F] (M.Outcome A Q t e) e :=
  fun ⟨v, hv, hQ⟩ ↦ hPQ v ⟨h.2 v hv, hQ⟩

/-! ### The aspect of the complement -/

omit [LE E] in
/-- With a prospective complement and an anchor within the reference time, the outcome could not
start before the anchor, if counterparts are simultaneous. -/
theorem outcome_prospective_iff (hτ : ∀ a b, a ~[M.counterpart] b → M.τ a = M.τ b)
    (he : M.τ e ≤ t) :
    M.Outcome ⟦ViewpointType.prospective⟧ P t e v ↔
      (∃ e', e ~[M.counterpart] e' ∧ M.world e' = v) ∧
        ∃ o, M.world o = v ∧ t.Precedes (M.τ o) ∧ P o := by
  constructor
  · rintro ⟨e', hc, hv, o, ho, -, hA, hP⟩
    exact ⟨⟨e', hc, hv⟩, o, ho, ViewpointType.relation_mem_prospective.1 hA, hP⟩
  · rintro ⟨⟨e', hc, hv⟩, o, ho, hA, hP⟩
    refine ⟨e', hc, hv, o, ho, ?_, ViewpointType.relation_mem_prospective.2 hA, hP⟩
    rw [← hτ e e' hc]
    exact (M.τ e).fst_le_snd.trans ((NonemptyInterval.le_def.1 he).2.trans hA.le)

/-- With the perfective in the matrix clause and the imperfective in the complement, the anchor and
the outcome start together with the reference time, if nothing has another counterpart in its own
world. -/
theorem Sentence.start_eq (hF : M.Factive F)
    (hC : ∀ a b, a ~[M.counterpart] b → M.world a = M.world b → a = b)
    (h : M.Sentence F .le IntervalAlgebra.le⁻¹ P x v t) :
    ∃ e o, M.world e = v ∧ M.world o = v ∧ P o ∧ t ≤ M.τ o ∧
      (M.τ e).fst = t.fst ∧ (M.τ o).fst = t.fst := by
  obtain ⟨e, he, rfl, hh⟩ := viewpoint_iff.1 h
  obtain ⟨e', hc, hv, o, ho, hs, hA, hP⟩ := hh.outcome hF
  obtain rfl := hC e e' hc hv.symm
  have het : M.τ e ≤ t := by simpa using he
  have hto : t ≤ M.τ o := by simpa using hA
  have h₁ := (NonemptyInterval.le_def.1 het).1
  have h₂ := (NonemptyInterval.le_def.1 hto).1
  exact ⟨e, o, rfl, ho, hP, hto, (hs.trans h₂).antisymm h₁, h₂.antisymm (h₁.trans hs)⟩

end Model

/-! ### Scenarios -/

/-- The kinds of eventuality in a scenario. -/
inductive Kind
  /-- The eventuality the subject names. -/
  | cause
  /-- A chain of events that the cause begins. -/
  | chain
  /-- The outcome. -/
  | effect

/-- An eventuality of a scenario. -/
structure Eventuality (W : Type*) where
  kind : Kind
  world : W

/-- The cause is part of the chain. -/
instance {W : Type*} : LE (Eventuality W) :=
  ⟨fun a b ↦ a.world = b.world ∧ (a.kind = b.kind ∨ a.kind = .cause ∧ b.kind = .chain)⟩

section Scenario

variable {W : Type*} {S : SetRel W W} {F : ConversationalBackground (Eventuality W) W}
    {φ ψ : Set W} {v : W}
  {k : Kind}

/-- The scenario where chains are counterparts when `S` relates their worlds. -/
def scenario (S : SetRel W W) [S.IsRefl] : Model (Eventuality W) W ℕ where
  world := Eventuality.world
  τ a := match a.kind with
    | .effect => .pure 1
    | _ => .pure 0
  counterpart := {(a, b) | a.kind = b.kind ∧ (a.kind = .chain → a.world ~[S] b.world)}
  isRefl := ⟨fun _ ↦ ⟨rfl, fun _ ↦ S.rfl⟩⟩

/-- The outcome, occurring in the worlds of `φ`. -/
def occurs (φ : Set W) (o : Eventuality W) : Prop := o.kind = .effect ∧ o.world ∈ φ

/-- *The cause had the outcome occur*, of the anchor of kind `k` in `v`, with a prospective
complement. -/
abbrev Had (S : SetRel W W) [S.IsRefl] (F : ConversationalBackground (Eventuality W) W)
    (φ : Set W) (k : Kind)
    (v : W) : Prop :=
  (scenario S).Have F ⟦ViewpointType.prospective⟧ (occurs φ) ⟨.cause, v⟩ (.pure 0) ⟨k, v⟩

variable [S.IsRefl]

theorem outcome_iff {u : W} (hk : k ≠ .effect) :
    (scenario S).Outcome ⟦ViewpointType.prospective⟧ (occurs φ) (.pure 0) ⟨k, v⟩ u ↔
      (k = .chain → v ~[S] u) ∧ u ∈ φ := by
  constructor
  · rintro ⟨⟨_, _⟩, ⟨rfl, hc⟩, rfl, o, ho, -, -, -, hφ⟩
    exact ⟨hc, ho ▸ hφ⟩
  · rintro ⟨hc, hφ⟩
    refine ⟨⟨k, u⟩, ⟨rfl, hc⟩, rfl, ⟨.effect, u⟩, rfl, ?_, ?_, rfl, hφ⟩
    · cases k <;> simp_all [scenario]
    · rw [ViewpointType.relation_mem_prospective]
      exact Nat.zero_lt_one

theorem mem_domain_iff {u : W} :
    (⟨k, v⟩, u) ∈ (scenario S).domain F ↔
      (k = .chain → v ~[S] u) ∧ ∀ p ∈ F ⟨k, v⟩, u ∈ p := by
  refine and_congr_left' ⟨?_, fun h ↦ ⟨⟨k, u⟩, ⟨rfl, h⟩, rfl⟩⟩
  rintro ⟨⟨_, _⟩, ⟨rfl, hc⟩, rfl⟩
  exact hc

/-- The sentence says that the outcome occurs wherever the retained facts hold, and for the larger
anchor wherever the chain has a counterpart as well. -/
theorem had_iff (hk : k ≠ .effect) :
    Had S F φ k v ↔ ∀ u, (k = .chain → v ~[S] u) → (∀ p ∈ F ⟨k, v⟩, u ∈ p) → u ∈ φ := by
  refine (and_iff_right ⟨rfl, ?_⟩).trans <| forall_congr' fun u ↦ ?_
  · rw [outcome_iff hk, mem_domain_iff]
    tauto
  · cases k <;> simp_all

theorem had_cause_iff : Had S F φ .cause v ↔ ∀ u, (∀ p ∈ F ⟨.cause, v⟩, u ∈ p) → u ∈ φ := by
  simp [had_iff (k := .cause) (by simp)]

/-- What holds of the anchor makes the sentence true at time zero, with the perfective in the matrix
clause. -/
theorem Had.sentence (h : Had S F φ .cause v) :
    (scenario S).Sentence F ⟦ViewpointType.perfective⟧ ⟦ViewpointType.prospective⟧ (occurs φ)
      ⟨.cause, v⟩ v (.pure 0) :=
  viewpoint_iff.2 ⟨_, ViewpointType.relation_mem_perfective.2 le_rfl, rfl, h⟩

theorem diamond_cause_iff :
    ◇[(scenario S).domain F]
        ((scenario S).Outcome ⟦ViewpointType.prospective⟧ (occurs φ) (.pure 0) ⟨.cause, v⟩)
        ⟨.cause, v⟩ ↔ ∃ u, (∀ p ∈ F ⟨.cause, v⟩, u ∈ p) ∧ u ∈ φ :=
  exists_congr fun u ↦ by rw [outcome_iff (by simp), mem_domain_iff]; simp

end Scenario

/-! #### The rumor -/

namespace Rumor

/-- Whether the CEO embezzled, and whether John cares about the reputation of the company. -/
abbrev World := Bool × Bool

/-- John quits where he cares about the reputation of the company. -/
def quits : Set World := {v | v.2 = true}

/-- The rumor says that the CEO embezzled. -/
def content : Eventuality World →. Set World := fun _ ↦ .some {v | v.1 = true}

/-- What John cares about is retained. -/
def facts : ConversationalBackground (Eventuality World) World := fun e ↦ {{v | v.2 = e.world.2}}

/-- The rumor is false, and had John quit: he does so in the worlds with a rumor like it, and not in
every world where what it says is true. -/
theorem rumor_had_john_quit :
    ((scenario .univ).Factive facts ∧ Had .univ facts quits .cause (false, true)) ∧
      ¬ □[Content.compatible content] (· ∈ quits) ⟨.cause, (false, true)⟩ := by
  refine ⟨⟨(scenario .univ).factive_iff.2 fun _ _ hp ↦ hp ▸ rfl, ?_⟩, fun h ↦ ?_⟩
  · simp [had_cause_iff, facts, quits]
  · simpa [quits] using h (true, false) ⟨_, Part.mem_some _, rfl⟩

-- (16b)
theorem verdict : Examples.ex_16b.verdict = some true ↔
    (scenario .univ).Sentence facts ⟦ViewpointType.perfective⟧ ⟦ViewpointType.prospective⟧
      (occurs quits) ⟨.cause, (false, true)⟩ (false, true) (.pure 0) :=
  iff_of_true rfl rumor_had_john_quit.1.2.sentence

end Rumor

/-! #### The hockey players -/

namespace Hockey

/-- A famous hockey player signs the hat, in the worlds where the signer is one. -/
def playerSigns : Set Bool := {v | v = true}

/-- Mary intends that a famous hockey player sign her hat. -/
def intention : Eventuality Bool →. Set Bool := fun _ ↦ .some playerSigns

/-- Where an accountant signed the hat, *Mary had a famous hockey player sign her hat* is false,
whatever facts are retained, although a player signs it wherever her intention is fulfilled. -/
theorem not_had_player_sign :
    (∀ F B, (scenario .univ).Factive F → ¬ (scenario .univ).Sentence F B
        ⟦ViewpointType.prospective⟧ (occurs playerSigns) ⟨.cause, false⟩ false (.pure 0)) ∧
      □[Content.compatible intention] (· ∈ playerSigns) ⟨.cause, false⟩ := by
  refine ⟨fun F B hF h ↦ ?_, Content.box_compatible_of_mem (Part.mem_some _)⟩
  obtain ⟨o, ho, -, -, hφ⟩ := h.exists_outcome hF
  exact Bool.false_ne_true (ho.symm.trans hφ)

-- (17b, c)
theorem judgments :
    (Examples.ex_17b.judgment = .acceptable ↔ ∃ F B, (scenario .univ).Factive F ∧
        (scenario .univ).Sentence F B ⟦ViewpointType.prospective⟧ (occurs playerSigns)
          ⟨.cause, false⟩ false (.pure 0)) ∧
      (Examples.ex_17c.judgment = .acceptable ↔
        □[Content.compatible intention] (· ∈ playerSigns) ⟨.cause, false⟩) :=
  ⟨iff_of_false (by decide) fun ⟨F, B, hF, h⟩ ↦ not_had_player_sign.1 F B hF h,
    iff_of_true rfl not_had_player_sign.2⟩

end Hockey

/-! #### Magicland -/

namespace Magicland

/-- The victim turns to stone where the head sorcerer casts the enabling spell. -/
def stone : Set Bool := {v | v = true}

/-- The apprentice's spell had the victim turn to stone if the facts retained include the spell of
the head sorcerer, and not if none are retained. Both choices are factive. -/
theorem spell_had_victim_turn_to_stone :
    ((scenario (.univ : SetRel Bool Bool)).Factive (fun e ↦ {{e.world}}) ∧
        Had .univ (fun e ↦ {{e.world}}) stone .cause true) ∧
      (scenario (.univ : SetRel Bool Bool)).Factive ⊥ ∧
        ¬ Had .univ ⊥ stone .cause true := by
  refine ⟨⟨(scenario .univ).factive_singleton, ?_⟩,
    (scenario .univ).factive_iff.2 ConversationalBackground.isRealistic_bot, ?_⟩ <;>
    simp [had_cause_iff, stone]

end Magicland

/-! #### The switch -/

namespace Switch

/-- The colors the light can turn. The state of the circuit determines the color. -/
inductive Color
  | red
  | green

instance : (.id : SetRel Color Color).IsRefl := ⟨fun _ ↦ rfl⟩

/-- The flip had the light turn green if the anchor includes the state of the circuit, and not if it
is the flip alone, which had the light turn red or green, either being possible. -/
theorem flip_had_light_turn :
    Had .id ⊥ {Color.green} .chain .green ∧
      ¬ Had .id ⊥ {Color.green} .cause .green ∧
      Had .id ⊥ {Color.red, .green} .cause .green ∧
      ∀ c : Color, ◇[(scenario .id).domain ⊥]
        ((scenario .id).Outcome ⟦ViewpointType.prospective⟧ (occurs {c}) (.pure 0)
          ⟨.cause, .green⟩) ⟨.cause, .green⟩ := by
  refine ⟨(had_iff (by simp)).2 fun u h _ ↦ (h rfl).symm, ?_, ?_, fun c ↦ ?_⟩
  · rw [had_cause_iff]
    exact fun h ↦ by simpa using h .red (by simp)
  · rw [had_cause_iff]
    rintro (_ | _) - <;> simp
  · exact diamond_cause_iff.2 ⟨c, by simp, rfl⟩

/-- No anchor and no choice of facts make it true that the light was had to turn green and possible
that it turn red. -/
theorem not_diamond_red {F : ConversationalBackground (Eventuality Color) Color} {k : Kind}
    {v : Color}
    (hk : k ≠ .effect) (h : Had .id F {Color.green} k v) :
    ¬ ◇[(scenario .id).domain F]
      ((scenario .id).Outcome ⟦ViewpointType.prospective⟧ (occurs {Color.red}) (.pure 0) ⟨k, v⟩)
      ⟨k, v⟩ :=
  h.not_diamond fun u ⟨hg, hr⟩ ↦ by
    have hg := ((outcome_iff hk).1 hg).2
    have hr := ((outcome_iff hk).1 hr).2
    simp_all

end Switch

/-! #### Any butler -/

namespace Butler

/-- Mary decided that a butler would make dinner, and not which of them, `b` being the one who does
in the world `b`. She had a butler make dinner, and had no particular butler make it. -/
theorem mary_had_butler_make_dinner (v : Bool) :
    Had .univ ⊥ (⋃ b : Bool, {b}) .cause v ∧
      ¬ ∃ b : Bool, Had .univ ⊥ {b} .cause v := by
  simp only [had_cause_iff]
  refine ⟨by simp, fun ⟨b, h⟩ ↦ ?_⟩
  simpa using h (!b) (by simp)

-- (31b)
theorem readings (v : Bool) :
    (Examples.reading Examples.ex_31b .nonspecific = some .acceptable ↔
        Had .univ ⊥ (⋃ b : Bool, {b}) .cause v) ∧
      (Examples.reading Examples.ex_31b .specific = some .acceptable ↔
        ∃ b : Bool, Had .univ ⊥ {b} .cause v) :=
  ⟨iff_of_true (by decide) (mary_had_butler_make_dinner v).1,
    iff_of_false (by decide) (mary_had_butler_make_dinner v).2⟩

end Butler

/-! #### The dishes -/

namespace Dishes

/-- Jo does the dishes. -/
def done : Set Bool := {v | v = true}

/-- *Mary let Jo do the dishes* can be true where Jo did not do them, as *Mary had Jo do the dishes*
cannot. -/
theorem let_without_outcome :
    (scenario (.univ : SetRel Bool Bool)).Factive ⊥ ∧
      (scenario .univ).Let ⊥ ⟦ViewpointType.prospective⟧ (occurs done) ⟨.cause, false⟩
        (.pure 0) ⟨.cause, false⟩ ∧
      (¬ ∃ o : Eventuality Bool, o.world = false ∧ occurs done o) ∧
      ∀ F, (scenario .univ).Factive F → ¬ Had .univ F done .cause false := by
  refine ⟨(scenario .univ).factive_iff.2 ConversationalBackground.isRealistic_bot,
    ⟨⟨rfl, .inl rfl⟩, diamond_cause_iff.2 ⟨true, by simp, rfl⟩⟩, ?_, fun F hF h ↦ ?_⟩
  · rintro ⟨o, ho, -, hd⟩
    exact Bool.false_ne_true (ho.symm.trans hd)
  · exact Bool.false_ne_true ((outcome_iff (by simp)).1 (h.outcome hF)).2

end Dishes

end AlonsoOvallePalucci2026
