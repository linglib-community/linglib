module

public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.SetNotation
import Linglib.Core.Data.Set.Lattice.Order

/-!
# Clausal distributivity

A clause-embedding predicate relates an entity at a world to a set of propositions, which are the
answers of a question or the proposition of a declarative. It is *Q-to-P entailing* on a class of
questions if relating an entity to a question relates it to some answer, and *P-to-Q entailing* if
relating it to an answer relates it to the question. It is *clausally distributive* if it is both,
as *know* is and *wonder* is not.

Each entailment carries veridicality between declaratives and questions, in opposite directions. A
Q-to-P entailing predicate that is veridical with declaratives, so that whatever proposition it
relates an entity to is true, is veridical with questions whose answers do not overlap: it relates
the entity to the true answer. A P-to-Q entailing predicate that is veridical with polar questions
is veridical with declaratives, if it never relates an entity to a proposition and its negation.

## Main definitions

* `IsQToPEntailing`, `IsPToQEntailing`: the two entailments.
* `IsClausallyDistributive`: clausally distributive predicates.

## Main results

* `isClausallyDistributive_univ_iff_exists`: on all sets of propositions, a predicate is clausally
  distributive if and only if it quantifies existentially over answers.
* `isClausallyDistributive_univ_iff_sUnion`: equivalently, it distributes over unions of questions.
* `IsQToPEntailing.singleton_of_mem`: veridicality with declaratives gives veridicality with
  questions.
* `IsPToQEntailing.mem_of_singleton`: veridicality with questions gives veridicality with
  declaratives.
* `isClausallyDistributive_singleton_iff_pairwiseDisjoint`: false-answer-sensitive *know* is
  clausally distributive on a question if and only if the answers do not overlap.

## Implementation notes

The class of questions is an argument because the definitions in the literature differ in it, and
the difference matters for false-answer-sensitive *know*. That predicate is stated for consistent
belief states, with knowledge as true belief.

## TODO

* Strawson clausal distributivity, on which *care* is distributive, needs presuppositions.

## References

* [belnap-1982]
* [spector-egre-2015]
* [theiler-etal-2018]
* [uegaki-2022]
* [qing-uegaki-2025]
-/

@[expose] public section

variable {W E : Type*}

/-- `V` is Q-to-P entailing on `𝒬` when relating an entity to a question of `𝒬` relates it to one
of the question's answers, [uegaki-2022]'s Q-to-P entailment, (3) of chapter 4. -/
def IsQToPEntailing (𝒬 : Set (Set (Set W))) (V : E → Set (Set W) → W → Prop) : Prop :=
  ∀ Q ∈ 𝒬, ∀ x w, V x Q w → ∃ p ∈ Q, V x {p} w

/-- `V` is P-to-Q entailing on `𝒬` when relating an entity to an answer of a question of `𝒬` relates
it to the question, [uegaki-2022]'s P-to-Q entailment, (27) of chapter 8. -/
def IsPToQEntailing (𝒬 : Set (Set (Set W))) (V : E → Set (Set W) → W → Prop) : Prop :=
  ∀ Q ∈ 𝒬, ∀ x w, ∀ p ∈ Q, V x {p} w → V x Q w

/-- `V` is clausally distributive on `𝒬` when it relates an entity to a question of `𝒬` exactly when
it relates it to some answer, [belnap-1982]'s distributivity principle. [qing-uegaki-2025]'s (8)
takes `𝒬` to be the exhaustivity-neutral questions, polar and singular *which* questions among
them, and [theiler-etal-2018]'s Definition 8 those without overlapping answers. -/
def IsClausallyDistributive (𝒬 : Set (Set (Set W))) (V : E → Set (Set W) → W → Prop) : Prop :=
  ∀ Q ∈ 𝒬, ∀ x w, V x Q w ↔ ∃ p ∈ Q, V x {p} w

variable {𝒬 : Set (Set (Set W))} {V : E → Set (Set W) → W → Prop}

theorem IsClausallyDistributive.isQToPEntailing (h : IsClausallyDistributive 𝒬 V) :
    IsQToPEntailing 𝒬 V :=
  fun Q hQ x w ↦ (h Q hQ x w).1

theorem IsClausallyDistributive.isPToQEntailing (h : IsClausallyDistributive 𝒬 V) :
    IsPToQEntailing 𝒬 V :=
  fun Q hQ x w p hp hV ↦ (h Q hQ x w).2 ⟨p, hp, hV⟩

theorem isClausallyDistributive_iff :
    IsClausallyDistributive 𝒬 V ↔ IsQToPEntailing 𝒬 V ∧ IsPToQEntailing 𝒬 V :=
  ⟨fun h ↦ ⟨h.isQToPEntailing, h.isPToQEntailing⟩,
    fun ⟨h₁, h₂⟩ Q hQ x w ↦ ⟨h₁ Q hQ x w, fun ⟨p, hp, hV⟩ ↦ h₂ Q hQ x w p hp hV⟩⟩

/-- A predicate quantifying existentially over answers is clausally distributive. -/
theorem IsClausallyDistributive.of_forall_iff_exists (R : E → Set W → W → Prop)
    (h : ∀ x Q w, V x Q w ↔ ∃ p ∈ Q, R x p w) : IsClausallyDistributive 𝒬 V :=
  fun Q _ x w ↦ by simp [h]

/-- A predicate is clausally distributive on all sets of propositions exactly when it is existential
quantification over answers of a relation to propositions, as proposition-oriented theories have
it. -/
theorem isClausallyDistributive_univ_iff_exists :
    IsClausallyDistributive Set.univ V ↔
      ∃ R : E → Set W → W → Prop, ∀ x Q w, V x Q w ↔ ∃ p ∈ Q, R x p w :=
  ⟨fun h ↦ ⟨fun x p w ↦ V x {p} w, fun x Q w ↦ h Q trivial x w⟩,
    fun ⟨R, h⟩ ↦ .of_forall_iff_exists R h⟩

/-- A predicate is clausally distributive on all sets of propositions exactly when it distributes
over unions of questions: as a map into `Prop` it preserves suprema, like a distributive context
change potential, `DynamicSemantics.ContextChange.isDistributive_iff_map_sSup`. -/
theorem isClausallyDistributive_univ_iff_sUnion :
    IsClausallyDistributive Set.univ V ↔
      ∀ x w (𝒯 : Set (Set (Set W))), V x (⋃₀ 𝒯) w ↔ ∃ Q ∈ 𝒯, V x Q w := by
  have h := fun x w ↦ Set.forall_map_sSup_iff (f := fun Q ↦ V x Q w)
  simp only [Set.sSup_eq_sUnion, iSup_Prop_eq, eq_iff_iff, exists_prop] at h
  exact ⟨fun hV x w ↦ (h x w).2 fun Q ↦ hV Q trivial x w,
    fun hV Q _ x w ↦ (h x w).1 (hV x w) Q⟩

/-! ### Veridicality -/

/-- A Q-to-P entailing predicate that is veridical with declaratives is veridical with questions
whose answers do not overlap, [theiler-etal-2018]'s Fact 5 and [spector-egre-2015]'s
generalization. -/
theorem IsQToPEntailing.singleton_of_mem (h : IsQToPEntailing 𝒬 V)
    (h𝒬 : ∀ Q ∈ 𝒬, Q.PairwiseDisjoint id) (hV : ∀ x p w, V x {p} w → w ∈ p)
    {Q : Set (Set W)} (hQ : Q ∈ 𝒬) {x : E} {w : W} (hx : V x Q w) {p : Set W} (hp : p ∈ Q)
    (hw : w ∈ p) : V x {p} w := by
  obtain ⟨q, hq, hxq⟩ := h Q hQ x w hx
  obtain rfl : q = p := (h𝒬 Q hQ).elim_set hq hp w (hV x q w hxq) hw
  exact hxq

/-- A P-to-Q entailing predicate that is veridical with polar questions is veridical with
declaratives, if it never relates an entity to a proposition and its negation. This is
[theiler-etal-2018]'s Fact 6, whose choice property excludes any two inconsistent propositions. -/
theorem IsPToQEntailing.mem_of_singleton (h : IsPToQEntailing 𝒬 V)
    (h𝒬 : ∀ p : Set W, {p, pᶜ} ∈ 𝒬) (hc : ∀ x p w, V x {p} w → ¬ V x {pᶜ} w)
    (hV : ∀ Q ∈ 𝒬, ∀ x w, V x Q w → ∀ p ∈ Q, w ∈ p → V x {p} w)
    {x : E} {p : Set W} {w : W} (hx : V x {p} w) : w ∈ p := by
  by_contra hw
  exact hc x p w hx <|
    hV _ (h𝒬 p) x w (h _ (h𝒬 p) x w p (.inl rfl) hx) pᶜ (.inr rfl) hw

/-! ### False-answer sensitivity -/

/-- False-answer-sensitive *know*, which requires believing a true answer and no false one, is
clausally distributive on a question exactly when the answers do not overlap. [uegaki-2022] argues
in chapter 8 that it is P-to-Q entailing when they do not, and [theiler-etal-2018] note that it is
not clausally distributive in general when they do. -/
theorem isClausallyDistributive_singleton_iff_pairwiseDisjoint {Q : Set (Set W)} :
    IsClausallyDistributive {Q} (fun (s : {s : Set W // s.Nonempty}) Q w ↦
      (∃ p ∈ Q, w ∈ p ∧ s.1 ⊆ p) ∧ ∀ p ∈ Q, w ∉ p → ¬ s.1 ⊆ p) ↔ Q.PairwiseDisjoint id := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have key : ∀ p ∈ Q, ∀ q ∈ Q, (p ∩ q).Nonempty → p ⊆ q := fun p hp q hq hne w hw ↦ by
      by_contra hwq
      exact ((h Q rfl ⟨p ∩ q, hne⟩ w).2 ⟨p, hp, ⟨p, rfl, hw, Set.inter_subset_left⟩,
        fun _ hr hwr ↦ absurd (hr ▸ hw) hwr⟩).2 q hq hwq Set.inter_subset_right
    exact fun p hp q hq hne ↦ by_contra fun hd ↦
      have hpq := Set.not_disjoint_iff_nonempty_inter.1 hd
      hne <| (key p hp q hq hpq).antisymm (key q hq p hp (Set.inter_comm p q ▸ hpq))
  · rintro h _ rfl ⟨s, v, hv⟩ w
    constructor
    · rintro ⟨⟨p, hp, hw, hs⟩, -⟩
      exact ⟨p, hp, ⟨p, rfl, hw, hs⟩, fun _ hr hwr ↦ absurd (hr ▸ hw) hwr⟩
    · rintro ⟨p, hp, ⟨p', hp', hw, hs⟩, -⟩
      rw [Set.mem_singleton_iff.1 hp'] at hw hs
      exact ⟨⟨p, hp, hw, hs⟩, fun q hq hwq hsq ↦ hwq (h.elim_set hp hq v (hs hv) (hsq hv) ▸ hw)⟩
