module

public import Linglib.Logic.Modal.Definability

/-!
# Common ground

The *common ground* of a conversation is the information its participants share and recognize that
they share. On the simplest account it is common belief. A proposition is commonly believed when
everyone believes it, everyone believes that everyone believes it, and so on.

Let each participant `a` have an accessibility relation `R a` on worlds, which leads from a world to
the worlds compatible with what `a` believes there. Common belief is necessity along the transitive
closure of the union of these relations. The construction does not depend on what the relations
represent. Applied to commitments in place of beliefs, it gives mutual commitment.

A participant may accept a proposition for the purposes of the conversation without believing it. On
the general account a proposition is common ground when everyone accepts it and it is commonly
believed that everyone accepts it. If acceptance is belief, this is common belief again.

What a speaker *presupposes* is what the speaker believes to be common ground. Participants may be
wrong about the common ground and so presuppose different things. If participants accept whatever
they believe they accept, a proposition is common ground exactly when everyone presupposes it. A
context is *nondefective* when no participant is wrong about the common ground, or equivalently when
all of them presuppose the same things. Transitive and Euclidean belief satisfies the condition.

## Main definitions

* `CommonGround.rel R`: the accessibility relation of common belief.
* `CommonGround.acceptanceRel B A`: the accessibility relation of common ground for beliefs `B` and
  acceptances `A`.
* `CommonGround.presuppositionRel B A a`: the accessibility relation of what `a` presupposes.
* `CommonGround.IsNondefective B A w`: at `w`, what each participant presupposes is common ground.

## Main results

* `CommonGround.box_rel_iff_forall_iterate`: common belief is iterated belief of everyone.
* `CommonGround.acceptanceRel_self`: common ground based on acceptance is common belief when
  acceptance is belief.
* `CommonGround.box_acceptanceRel_iff_forall_presuppositionRel`: a proposition is common ground if
  and only if everyone presupposes it.
* `CommonGround.isNondefective_iff`: a context is nondefective if and only if everyone presupposes
  the same things.

## Implementation notes

The relations are indexed by an arbitrary type, so the common ground of some of the participants is
that of the family restricted to them, and relations indexed by pairs of participants are covered.

That participants accept whatever they believe they accept is the inclusion `A a ⊆ B a ○ A a`, a
hypothesis of the results that need it.

Common belief is transitive but in general not Euclidean, even if the belief of each participant is,
so there is no instance of `IsK45Frame` for `CommonGround.rel`.

## References

* [stalnaker-2002]
* [geurts-2019]
-/

@[expose] public section

open ModalLogic
open scoped SetRel

namespace CommonGround

variable {ι W : Type*} (R : ι → SetRel W W) {a : ι} {φ : W → Prop} {w : W}

/-! ### Common belief -/

/-- The accessibility relation of common belief is the transitive closure of the union of the
participants' relations ([stalnaker-2002]). -/
def rel : SetRel W W := {x | Relation.TransGen (· ~[⋃ a, R a] ·) x.1 x.2}

variable {R}

theorem subset_rel (a : ι) : R a ⊆ rel R := fun _ h ↦ .single (Set.mem_iUnion.2 ⟨a, h⟩)

instance : (rel R).IsTrans := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩

/-- A world compatible with what is commonly believed at some world is compatible with what is
commonly believed there. -/
theorem rel_self_of_rel [∀ a, IsK45Frame (R a)] {v : W} (h : w ~[rel R] v) : v ~[rel R] v :=
  let ⟨u, _, huv⟩ := Relation.TransGen.tail'_iff.1 h
  let ⟨a, ha⟩ := Set.mem_iUnion.1 huv
  subset_rel a (IsK45Frame.eucl ⟨u, ha, ha⟩)

/-- It is commonly believed that whatever is commonly believed is true. -/
theorem box_rel_box_rel_imp [∀ a, IsK45Frame (R a)] :
    □[rel R] (fun v ↦ □[rel R] φ v → φ v) w :=
  fun v hv h ↦ h v (rel_self_of_rel hv)

/-- A proposition is commonly believed if and only if everyone believes it, everyone believes that
everyone believes it, and so on. -/
theorem box_rel_iff_forall_iterate : □[rel R] φ w ↔ ∀ n, (□[⋃ a, R a])^[n + 1] φ w :=
  box_transGen_iff _

/-- Common belief is a fixed point: a proposition is commonly believed if and only if everyone
believes it and believes that it is commonly believed. -/
theorem box_rel_iff : □[rel R] φ w ↔ ∀ a, □[R a] φ w ∧ □[R a] (□[rel R] φ) w := by
  refine ⟨fun h a ↦ ⟨fun v hv ↦ h v (subset_rel a hv),
    fun v hv u hu ↦ h u ((rel R).trans (subset_rel a hv) hu)⟩, fun h v hv ↦ ?_⟩
  obtain ⟨u, hu, huv⟩ := Relation.TransGen.head'_iff.1 hv
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hu
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 huv with rfl | huv
  exacts [(h a).1 _ ha, (h a).2 _ ha _ huv]

theorem rel_subtype_pair (a b : ι) :
    rel (fun i : ({a, b} : Set ι) ↦ R i) =
      {x | Relation.TransGen (· ~[R a ∪ R b] ·) x.1 x.2} := by
  have : ⋃ i : ({a, b} : Set ι), R i = R a ∪ R b := by
    rw [Set.iUnion_subtype, Set.biUnion_pair]
  rw [rel, this]

/-! ### Acceptance -/

/-- The accessibility relation of common ground for beliefs `B` and acceptances `A` leads first
along any number of beliefs and then along one acceptance ([stalnaker-2002]). -/
def acceptanceRel (B A : ι → SetRel W W) : SetRel W W :=
  {x | ∃ u, Relation.ReflTransGen (· ~[⋃ a, B a] ·) x.1 u ∧ u ~[⋃ a, A a] x.2}

/-- A proposition is common ground if and only if everyone accepts it and it is commonly believed
that everyone accepts it. -/
theorem box_acceptanceRel_iff {B A : ι → SetRel W W} :
    □[acceptanceRel B A] φ w ↔
      (∀ a, □[A a] φ w) ∧ □[rel B] (fun v ↦ ∀ a, □[A a] φ v) w := by
  simp only [← box_iUnion]
  refine ⟨fun h ↦ ⟨fun v hv ↦ h v ⟨w, .refl, hv⟩,
    fun u hu v hv ↦ h v ⟨u, Relation.TransGen.to_reflTransGen hu, hv⟩⟩, ?_⟩
  rintro ⟨h, h'⟩ v ⟨u, hu, hv⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hu with rfl | hu
  exacts [h v hv, h' u hu v hv]

/-- If the participants accept exactly what they believe, common ground is common belief. -/
@[simp] theorem acceptanceRel_self : acceptanceRel R R = rel R :=
  Set.ext fun _ ↦ Relation.TransGen.tail'_iff.symm

/-! ### Speaker presupposition -/

section Presupposition

variable (B A : ι → SetRel W W)

/-- A participant presupposes what they believe to be common ground ([stalnaker-2002]). -/
def presuppositionRel (a : ι) : SetRel W W := B a ○ acceptanceRel B A

/-- A context is nondefective when whatever a participant presupposes is common ground
([stalnaker-2002]). -/
def IsNondefective (w : W) : Prop :=
  ∀ a φ, □[presuppositionRel B A a] φ w → □[acceptanceRel B A] φ w

variable {B A}

theorem box_presuppositionRel :
    □[presuppositionRel B A a] φ w ↔ □[B a] (□[acceptanceRel B A] φ) w := by
  rw [presuppositionRel, box_comp]

/-- Whatever is common ground is presupposed by everyone. -/
theorem presuppositionRel_subset (a : ι) : presuppositionRel B A a ⊆ acceptanceRel B A :=
  fun _ ⟨_, h, u, hu, h'⟩ ↦ ⟨u, hu.head (Set.mem_iUnion.2 ⟨a, h⟩), h'⟩

/-- If participants accept whatever they believe they accept, the worlds compatible with the common
ground are those compatible with what some participant presupposes. -/
theorem iUnion_presuppositionRel (h : ∀ a, A a ⊆ B a ○ A a) :
    ⋃ a, presuppositionRel B A a = acceptanceRel B A := by
  refine (Set.iUnion_subset presuppositionRel_subset).antisymm fun ⟨w, v⟩ ⟨u, hu, hv⟩ ↦ ?_
  obtain rfl | ⟨x, hx, hxu⟩ := hu.cases_head
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hv
    obtain ⟨x, hx, hxv⟩ := h a ha
    exact Set.mem_iUnion.2 ⟨a, x, hx, x, .refl, Set.mem_iUnion.2 ⟨a, hxv⟩⟩
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨a, x, ha, u, hxu, hv⟩

/-- If participants accept whatever they believe they accept, a proposition is common ground if and
only if everyone presupposes it. -/
theorem box_acceptanceRel_iff_forall_presuppositionRel (h : ∀ a, A a ⊆ B a ○ A a) :
    □[acceptanceRel B A] φ w ↔ ∀ a, □[presuppositionRel B A a] φ w := by
  rw [← iUnion_presuppositionRel h, box_iUnion]

/-- If participants accept whatever they believe they accept, a context is nondefective if and only
if everyone presupposes the same things. -/
theorem isNondefective_iff (h : ∀ a, A a ⊆ B a ○ A a) :
    IsNondefective B A w ↔
      ∀ a b φ, □[presuppositionRel B A a] φ w → □[presuppositionRel B A b] φ w :=
  ⟨fun hw a b φ ha ↦ (box_acceptanceRel_iff_forall_presuppositionRel h).1 (hw a φ ha) b,
    fun hw a φ ha ↦ (box_acceptanceRel_iff_forall_presuppositionRel h).2 fun b ↦ hw a b φ ha⟩

end Presupposition

end CommonGround
