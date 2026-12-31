module

public import Linglib.Discourse.CommonGround
public import Studies.Stalnaker1978

/-!
# Stalnaker (2002): Common ground

Stalnaker asks which propositional attitude a speaker has in presupposing something. On the simple
account the common ground is common belief, and a speaker presupposes what the speaker believes to
be common belief. The beliefs of each participant are transitive, Euclidean, and serial. Common
belief is then subject to positive but not to negative introspection, and so is presupposition. The
worlds compatible with the common belief are those compatible with what some participant
presupposes, and participants whose presuppositions differ do not all have true beliefs.

A speaker may use a sentence that requires a presupposition the addressee did not share. *I have to
pick up my sister at the airport* makes it common belief that Alice believes it to be common belief
that she has a sister. If Bob comes to believe that she has one, that is common belief too, and
Alice is right about the common ground. Such accommodation is an ordinary change of belief and
involves no pretense.

Other cases do separate the common ground from common belief. Alice speaks of the man drinking a
martini, and Bob, who knows that the man is drinking Perrier, lets it pass. What is common ground is
then what everyone accepts for the purpose of the conversation, provided it is commonly believed
that everyone accepts it. The context, defective before, is nondefective again, although Bob does
not believe what is presupposed.

## Implementation notes

Acceptance is assumed to have the same logic as belief. Common ground based on acceptance involves
both attitudes, so the logic of each does not settle how the two interact. Believers are assumed to
have access to their own beliefs. Part of the corresponding assumption for acceptance is that
participants accept whatever they believe they accept, which is an inclusion between relations here.
[stalnaker-2002] does not state this condition, and it is a hypothesis of the theorems that use it.
With it, what everyone believes to be common ground is common ground, and the two descriptions of a
nondefective context are equivalent. Without it, everyone may be wrong about the common ground in
the same way. Positive introspection does not follow even from full access to one's own acceptances,
since a participant may accept something false about what the others accept.

What a speaker presupposes in the general sense is written out as belief about the common ground.

## References

* [stalnaker-2002]
* [stalnaker-1978]
-/

@[expose] public section

namespace Stalnaker2002

open CommonGround ModalLogic
open scoped SetRel

/-! ### Common belief and presupposition -/

section Belief

variable {ι W : Type*} {R : ι → SetRel W W} {w : W}

/-- The worlds compatible with the common belief are those in the context set of some
participant. -/
theorem setOf_rel_eq_iUnion_contextSet [∀ a, IsK45Frame (R a)] :
    {v | w ~[rel R] v} = ⋃ a, Stalnaker1978.contextSet R a w := by
  ext v
  simp [← iUnion_presuppositionRel (R := R), Stalnaker1978.contextSet]

/-- If the context is defective, one of the participants has a false belief. -/
theorem exists_false_belief_of_not_isNondefective (h : ¬ IsNondefective R w) :
    ∃ a φ, □[R a] φ w ∧ ¬ φ w := by
  simp only [IsNondefective, not_forall] at h
  obtain ⟨a, φ, ha, hφ⟩ := h
  exact ⟨a, □[rel R] φ, box_presuppositionRel.1 ha, hφ⟩

end Belief

/-! ### Accommodation -/

/-- The parties to the conversation. -/
inductive Person where
  | alice
  | bob
  deriving Inhabited

section Accommodation

variable {W : Type*} {R : Person → SetRel W W} [∀ a, IsK45Frame (R a)] {φ : W → Prop} {w : W}

/-- If it is common belief that Alice believes `φ` to be common belief, and Bob believes `φ`, then
`φ` is common belief. -/
theorem box_rel_of_box_bob (h : □[rel R] (□[R .alice] (□[rel R] φ)) w) (hb : □[R .bob] φ w) :
    □[rel R] φ w := by
  -- a world reached by Bob's beliefs alone, or one where `φ` is common belief
  have key {v} (hv : Relation.TransGen (· ~[⋃ a, R a] ·) w v) :
      w ~[R .bob] v ∨ □[rel R] φ v := by
    induction hv with
    | single hv =>
      obtain ⟨_ | _, ha⟩ := Set.mem_iUnion.1 hv
      · exact .inr (h _ (subset_rel _ ha) _ (IsK45Frame.eucl ⟨w, ha, ha⟩))
      · exact .inl ha
    | @tail u v hu huv ih =>
      obtain ⟨_ | _, ha⟩ := Set.mem_iUnion.1 huv
      · exact .inr (h u hu v ha)
      · exact ih.imp ((R .bob).trans · ha) fun hφ ↦ box_four hφ v (subset_rel _ ha)
  exact fun v hv ↦ (key hv).elim (hb v) fun hφ ↦ hφ v (rel_self_of_rel hv)

/-- If it is common belief that Alice believes `φ` to be common belief, and Bob believes that Alice
is right about `φ`, then Bob believes `φ`. -/
theorem box_bob_of_box_rel (h : □[rel R] (□[R .alice] (□[rel R] φ)) w)
    (hb : □[R .bob] (fun v ↦ □[R .alice] φ v → φ v) w) : □[R .bob] φ w :=
  fun v hv ↦ hb v hv fun u hu ↦ h v (subset_rel _ hv) u hu u (rel_self_of_rel (subset_rel _ hu))

end Accommodation

/-! ### Common ground based on acceptance -/

section Acceptance

variable {ι W : Type*} {B A : ι → SetRel W W} {φ : W → Prop} {w : W}

/-- If participants accept whatever they believe they accept, a proposition is common ground if and
only if everyone presupposes it. -/
theorem box_acceptanceRel_iff_forall_box (h : ∀ a, A a ⊆ B a ○ A a) :
    □[acceptanceRel B A] φ w ↔ ∀ a, □[B a] (□[acceptanceRel B A] φ) w := by
  refine ⟨fun hφ a v hv x ⟨u, hu, hx⟩ ↦ hφ x ⟨u, hu.head (Set.mem_iUnion.2 ⟨a, hv⟩), hx⟩, ?_⟩
  rintro hφ x ⟨u, hu, hx⟩
  obtain rfl | ⟨v, hv, hvu⟩ := hu.cases_head
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
    obtain ⟨v, hv, hvx⟩ := h a ha
    exact hφ a v hv x ⟨v, .refl, Set.mem_iUnion.2 ⟨a, hvx⟩⟩
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hv
    exact hφ a v ha x ⟨u, hvu, hx⟩

/-- If participants accept whatever they believe they accept, everyone's beliefs about the common
ground are correct if and only if everyone presupposes the same things. -/
theorem forall_box_imp_iff (h : ∀ a, A a ⊆ B a ○ A a) :
    (∀ a φ, □[B a] (□[acceptanceRel B A] φ) w → □[acceptanceRel B A] φ w) ↔
      ∀ a b φ, □[B a] (□[acceptanceRel B A] φ) w → □[B b] (□[acceptanceRel B A] φ) w :=
  ⟨fun hw a b φ ha ↦ (box_acceptanceRel_iff_forall_box h).1 (hw a φ ha) b,
    fun hw a φ ha ↦ (box_acceptanceRel_iff_forall_box h).2 fun b ↦ hw a b φ ha⟩

end Acceptance

/-! ### Beliefs that single out a world -/

section Graph

variable {W : Type*} {f : W → W} {φ : W → Prop} {w : W}

private theorem isKD45Frame_graph (hf : ∀ w, f (f w) = f w) : IsKD45Frame f.graph where
  trans := by rintro w _ _ rfl rfl; exact (hf w).symm
  eucl := by rintro ⟨_, _⟩ ⟨w, h, h'⟩; exact (congrArg f h).symm.trans ((hf w).trans h')
  serial w := ⟨f w, rfl⟩

private theorem box_graph : □[f.graph] φ w ↔ φ (f w) :=
  ⟨fun h ↦ h _ rfl, by rintro h _ rfl; exact h⟩

end Graph

/-! ### The man drinking a martini -/

/-- What the man is drinking. -/
inductive Drink where
  | perrier
  | martini

/-- Alice believes that the man is drinking a martini, whatever he is drinking, and Bob knows what
he is drinking. -/
def belief : Person → SetRel Drink Drink
  | .alice => (Function.const Drink .martini).graph
  | .bob => (id : Drink → Drink).graph

/-- Both accept that the man is drinking a martini. -/
def acceptance (_ : Person) : SetRel Drink Drink := (Function.const Drink .martini).graph

/-- The man is drinking a martini. -/
abbrev IsMartini (w : Drink) : Prop := w = .martini

instance : ∀ a, IsKD45Frame (belief a)
  | .alice => isKD45Frame_graph (f := Function.const Drink Drink.martini) fun _ ↦ rfl
  | .bob => isKD45Frame_graph (f := id) fun _ ↦ rfl

instance (a : Person) : IsKD45Frame (acceptance a) :=
  isKD45Frame_graph (f := Function.const Drink Drink.martini) fun _ ↦ rfl

section Martini

variable {φ : Drink → Prop} {w : Drink}

@[simp] theorem box_belief_alice : □[belief .alice] φ w ↔ φ .martini :=
  box_graph (f := Function.const Drink Drink.martini)

@[simp] theorem box_belief_bob : □[belief .bob] φ w ↔ φ w := box_graph

@[simp] theorem box_acceptance {a : Person} : □[acceptance a] φ w ↔ φ .martini :=
  box_graph (f := Function.const Drink Drink.martini)

@[simp] theorem box_rel_belief : □[rel belief] φ w ↔ φ w ∧ φ .martini := by
  refine ⟨fun h ↦ ⟨h w (subset_rel Person.bob rfl), h _ (subset_rel Person.alice rfl)⟩,
    fun h v hv ↦ ?_⟩
  suffices v = w ∨ v = .martini by obtain rfl | rfl := this; exacts [h.1, h.2]
  have key {v} (hv : Relation.TransGen (· ~[⋃ a, belief a] ·) w v) : v = w ∨ v = .martini := by
    induction hv with
    | single hv => obtain ⟨_ | _, ha⟩ := Set.mem_iUnion.1 hv; exacts [.inr ha.symm, .inl ha.symm]
    | tail _ hv ih =>
      obtain ⟨_ | _, ha⟩ := Set.mem_iUnion.1 hv
      exacts [.inr ha.symm, (show _ = _ from ha) ▸ ih]
  exact key hv

@[simp] theorem box_acceptanceRel_belief : □[acceptanceRel belief acceptance] φ w ↔ φ .martini := by
  simp [box_acceptanceRel_iff]

/-- Bob believes that the context is defective. -/
theorem box_bob_not_isNondefective :
    □[belief .bob] (fun w ↦ ¬ IsNondefective belief w) .perrier := by
  simp only [box_belief_bob]
  exact fun h ↦ nomatch (box_rel_belief.1 (h .alice IsMartini (by simp [box_presuppositionRel]))).1

/-- Neither common belief nor presupposition is subject to negative introspection. It is not common
belief that the man is drinking a martini, but this is not itself common belief, since Alice is
wrong about it. Bob, who knows this, does not presuppose that he does not presuppose it. -/
theorem not_negative_introspection :
    (¬ □[rel belief] IsMartini .perrier ∧
      ¬ □[rel belief] (fun w ↦ ¬ □[rel belief] IsMartini w) .perrier) ∧
    ¬ □[presuppositionRel belief .bob] IsMartini .perrier ∧
      ¬ □[presuppositionRel belief .bob]
        (fun w ↦ ¬ □[presuppositionRel belief .bob] IsMartini w) .perrier := by
  simp [box_presuppositionRel]

-- n. 12: a speaker need not presuppose that everyone presupposes the same things
theorem exists_presuppositionRel_ne :
    ∃ x y, x ~[presuppositionRel belief .bob] y ∧
      ¬ ∀ z, y ~[presuppositionRel belief .bob] z ↔ y ~[presuppositionRel belief .alice] z := by
  refine ⟨.perrier, .perrier, ⟨_, rfl, subset_rel Person.bob rfl⟩, fun h ↦ ?_⟩
  have h' : □[presuppositionRel belief .alice] IsMartini .perrier := by
    simp [box_presuppositionRel]
  exact nomatch h' .perrier ((h _).1 ⟨_, rfl, subset_rel Person.bob rfl⟩)

/-- That it is common belief that Alice believes `φ` to be common belief does not make `φ` common
belief when Bob does not believe it. -/
theorem box_rel_box_alice_and_not_box_rel :
    □[rel belief] (□[belief .alice] (□[rel belief] IsMartini)) .perrier ∧
      ¬ □[rel belief] IsMartini .perrier := by
  simp

/-- When Bob accepts what Alice presupposes, that the man is drinking a martini is common ground,
although Bob does not believe it, and everyone is right about the common ground. -/
theorem accommodation :
    □[acceptanceRel belief acceptance] IsMartini .perrier ∧ ¬ □[belief .bob] IsMartini .perrier ∧
      ∀ a φ, □[belief a] (□[acceptanceRel belief acceptance] φ) .perrier →
        □[acceptanceRel belief acceptance] φ .perrier := by
  refine ⟨by simp, by simp, ?_⟩
  rintro (_ | _) φ <;> simp

/-- It may be common belief that the man is drinking Perrier and common ground that he is drinking a
martini. -/
theorem box_rel_and_box_acceptanceRel :
    □[rel fun _ : Person ↦ SetRel.id] (· = Drink.perrier) Drink.perrier ∧
      □[acceptanceRel (fun _ ↦ .id) acceptance] IsMartini .perrier := by
  constructor
  · refine box_rel_iff_forall_iterate.2 fun n ↦ ?_
    have h (φ : Drink → Prop) : □[⋃ _ : Person, SetRel.id] φ = φ := by
      ext; simp [Box]
    rw [(show Function.IsFixedPt _ _ from h _).iterate]
  · rintro _ ⟨_, _, h⟩
    obtain ⟨_, h⟩ := Set.mem_iUnion.1 h
    exact h.symm

end Martini

/-! ### Unnoticed defects -/

/-- The context may be defective although everyone believes that it is nondefective. -/
theorem exists_box_isNondefective_not_isNondefective :
    ∃ (W : Type) (R : Person → SetRel W W) (w : W), (∀ a, IsKD45Frame (R a)) ∧
      (∀ a, □[R a] (IsNondefective R) w) ∧ ¬ IsNondefective R w := by
  -- at `none` each believes in the world `some a` of their own, where all beliefs are true
  let R (a : Person) : SetRel (Option Person) (Option Person) :=
    (fun w ↦ some (w.getD a) : Option Person → Option Person).graph
  refine ⟨_, R, none, fun a ↦ isKD45Frame_graph fun _ ↦ rfl, fun a ↦ box_graph.2 ?_, fun h ↦ ?_⟩
  · by_contra h
    obtain ⟨b, φ, hb, hφ⟩ := exists_false_belief_of_not_isNondefective h
    exact hφ (hb _ rfl)
  · have key {v} (hv : Relation.TransGen (· ~[⋃ a, R a] ·) (some .alice) v) :
        v = some .alice := by
      induction hv with
      | single hv => obtain ⟨_, rfl⟩ := Set.mem_iUnion.1 hv; rfl
      | tail _ hv ih => subst ih; obtain ⟨_, rfl⟩ := Set.mem_iUnion.1 hv; rfl
    have := h .alice (· = some .alice)
      (box_presuppositionRel.2 (box_graph.2 fun _ hv ↦ key hv)) _ (subset_rel Person.bob rfl)
    exact nomatch this

/-! ### Beliefs about acceptance -/

/-- Everyone may believe that a proposition is common ground when it is not, if participants need
not accept what they believe they accept. -/
theorem exists_forall_box_not_box_acceptanceRel :
    ∃ (W : Type) (B A : Person → SetRel W W) (φ : W → Prop) (w : W),
      (∀ a, IsKD45Frame (B a)) ∧ (∀ a, IsKD45Frame (A a)) ∧
      (∀ a, □[B a] (□[acceptanceRel B A] φ) w) ∧ ¬ □[acceptanceRel B A] φ w := by
  refine ⟨Bool, fun _ ↦ (fun _ ↦ true : Bool → Bool).graph, fun _ ↦ (id : Bool → Bool).graph,
    (· = true), false, fun _ ↦ isKD45Frame_graph fun _ ↦ rfl, fun _ ↦ isKD45Frame_graph fun _ ↦ rfl,
    fun _ ↦ box_graph.2 ?_, fun h ↦ nomatch h false ⟨false, .refl, Set.mem_iUnion.2 ⟨.bob, rfl⟩⟩⟩
  rintro _ ⟨u, hu, hv⟩
  obtain ⟨_, rfl⟩ := Set.mem_iUnion.1 hv
  obtain h | ⟨_, _, h⟩ := hu.cases_tail
  · exact h
  · obtain ⟨_, h⟩ := Set.mem_iUnion.1 h
    exact h.symm

/-- What is common ground need not be accepted to be common ground, even if participants believe
that they accept exactly what they accept. -/
theorem exists_box_acceptanceRel_not_box_box :
    ∃ (W : Type) (B A : Person → SetRel W W) (φ : W → Prop) (w : W),
      (∀ a, IsKD45Frame (B a)) ∧ (∀ a, IsKD45Frame (A a)) ∧ (∀ a, B a ○ A a = A a) ∧
      □[acceptanceRel B A] φ w ∧ ¬ □[acceptanceRel B A] (□[acceptanceRel B A] φ) w := by
  -- both know every fact; Alice accepts at `0` that Bob accepts `2`
  let f : Person → Fin 3 → Fin 3
    | .alice => fun w ↦ if w = 0 then 1 else w
    | .bob => fun w ↦ if w = 1 then 2 else w
  have hB {x y : Fin 3}
      (h : Relation.ReflTransGen (· ~[⋃ _ : Person, (id : Fin 3 → Fin 3).graph] ·) x y) :
      x = y := by
    induction h with
    | refl => rfl
    | tail _ h ih => obtain ⟨_, h⟩ := Set.mem_iUnion.1 h; exact ih.trans h
  refine ⟨Fin 3, fun _ ↦ (id : Fin 3 → Fin 3).graph, fun a ↦ (f a).graph, (· ≠ 2), 0,
    fun _ ↦ isKD45Frame_graph fun _ ↦ rfl, fun a ↦ isKD45Frame_graph ?_, fun a ↦ ?_, ?_, fun h ↦ ?_⟩
  · cases a <;> decide
  · exact Set.ext fun _ ↦ ⟨fun ⟨_, h, h'⟩ ↦ by cases h; exact h', fun h ↦ ⟨_, rfl, h⟩⟩
  · rintro v ⟨u, hu, hv⟩
    obtain rfl : 0 = u := hB hu
    obtain ⟨a, h⟩ := Set.mem_iUnion.1 hv
    obtain rfl : f a 0 = v := h
    cases a <;> decide
  · exact h 1 ⟨0, .refl, Set.mem_iUnion.2 ⟨.alice, by simp [f]⟩⟩ 2
      ⟨1, .refl, Set.mem_iUnion.2 ⟨.bob, by simp [f]⟩⟩ rfl

end Stalnaker2002
