module

public import Mathlib.Basic.Rel
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Order.Minimal
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Use

/-!
# Updates

An *update* is a relation between states that pairs each input with its possible outputs. Dynamic
predicate logic gives a formula such a relation between assignments, and ∃x relates an assignment
to every assignment that differs from it at most in the value of x. An update is true at a state
where it has an output.

A *condition* is a set of states. Its *test* is the update that lets a state through unchanged if
the state satisfies the condition, and has no output otherwise.

## Main definitions

* `Update`, `Condition`: relations on states and sets of states.
* `Update.test`: the test of a condition.
* `Update.IsTest`: updates that never change the state.
* `Update.Fixes`: updates that never change the value of a function of the state.
* `Update.maxBy`: the outputs of an update at which a valuation is locally maximal.

## Main results

* `Update.IsTest.eq_test_dom`: a test is the test of its truth condition.

## Implementation notes

An update is a mathlib relation on states. Sequencing is composition of relations, truth at a state
is membership in the domain, and the strongest postcondition, the weakest precondition, and its dual
are the image, the preimage, and the core (`SetRel.image`, `SetRel.preimage`, `SetRel.core`).

The monoid instance is scoped, since an update abbreviates a set of pairs. Sequencing distributes
over arbitrary unions by mathlib's `SetRel.comp_sUnion` and `SetRel.sUnion_comp`, and the image is
left adjoint to the core by `SetRel.image_core_gc`.

## References

* [J. Groenendijk and M. Stokhof, *Dynamic Predicate Logic*][groenendijk-stokhof-1991]
* [H. Kamp and U. Reyle, *From Discourse to Logic*][kamp-reyle-1993]
* [R. Muskens, *Combining Montague Semantics and Discourse Representation*][muskens-1996]
-/

@[expose] public section

namespace DynamicSemantics

open SetRel

/-!
## Updates as relations

A relation between states says, of each input, which outputs the sentence can lead to. It may offer
several, as an existential quantifier does when it resets a variable, or none, where the sentence
fails. The sentence is true at a state when it has an output there.
-/

/-- An **update** is a relation between states, which relates each input state to its possible
outputs. -/
abbrev Update (S : Type*) := SetRel S S

/-- A **condition** is a set of states. -/
abbrev Condition (S : Type*) := Set S

namespace Update

variable {S : Type*} {C C₁ C₂ t : Condition S} {D D₁ D₂ : Update S} {i j : S}

/-!
### The connectives

A condition is a property of states. Its test is the update that lets a state through unchanged when
the condition holds and has no output otherwise. Static meanings enter the dynamic system as tests.
-/

/-- The **test** of a condition lets a state through unchanged if the state satisfies the condition,
and has no output otherwise. -/
def test (C : Condition S) : Update S := {(a, b) | a = b ∧ b ∈ C}

@[simp] theorem mem_test : i ~[test C] j ↔ i = j ∧ j ∈ C := Iff.rfl

theorem mem_comp_test : i ~[D ○ test C] j ↔ i ~[D] j ∧ j ∈ C :=
  ⟨fun ⟨_, h, rfl, hC⟩ ↦ ⟨h, hC⟩, fun ⟨h, hC⟩ ↦ ⟨j, h, rfl, hC⟩⟩

theorem mem_test_comp : i ~[test C ○ D] j ↔ i ∈ C ∧ i ~[D] j :=
  ⟨fun ⟨_, ⟨rfl, hC⟩, h⟩ ↦ ⟨hC, h⟩, fun ⟨hC, h⟩ ↦ ⟨i, ⟨rfl, hC⟩, h⟩⟩

theorem mem_test_iff_left : i ~[test C] j ↔ i = j ∧ i ∈ C :=
  ⟨by rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩, by rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩⟩

/-!
### The update monoid

Updates are sequenced by composition: the second starts from an output of the first. The update that
changes nothing is the unit, and the update with no outputs absorbs whatever it is sequenced with.
-/

/-- Updates form a monoid under sequencing, with the update that changes nothing as unit and the
update with no outputs as zero. -/
scoped instance : MonoidWithZero (Update S) where
  mul := comp
  one := .id
  zero := ∅
  mul_assoc := comp_assoc
  one_mul := id_comp
  mul_one := comp_id
  zero_mul := empty_comp
  mul_zero := comp_empty

theorem mul_def (D₁ D₂ : Update S) : D₁ * D₂ = D₁ ○ D₂ := rfl

theorem one_def : (1 : Update S) = .id := rfl

theorem zero_def : (0 : Update S) = ∅ := rfl

/-!
### Tests

An update that never changes the state is a test, in Groenendijk and Stokhof's sense. A test carries
no more than a condition, the set of states it lets through, and testing two conditions in turn
tests both at once.
-/

@[simp] theorem dom_test (C : Condition S) : (test C).dom = C := by ext; simp

@[simp] theorem cod_test (C : Condition S) : (test C).cod = C := by ext; simp

theorem test_injective : Function.Injective (test : Condition S → Update S) :=
  Function.LeftInverse.injective dom_test

@[simp] theorem test_inj : test C₁ = test C₂ ↔ C₁ = C₂ := test_injective.eq_iff

@[simp] theorem test_univ : test (Set.univ : Condition S) = .id := by ext ⟨i, j⟩; simp

@[simp] theorem test_comp_test (C₁ C₂ : Condition S) : test C₁ ○ test C₂ = test (C₁ ∩ C₂) := by
  ext ⟨i, j⟩; simp only [mem_comp, mem_test]; grind

theorem prod_map_test {α : Type*} (C : α → Condition S) (l : List α) :
    (l.map fun a ↦ test (C a)).prod = test (⋂ a ∈ l, C a) := by
  induction l with
  | nil => simp [one_def]
  | cons a l ih => simp [ih, mul_def, Set.iInter_or, Set.iInter_inter_distrib]

@[simp] theorem test_empty : test (∅ : Condition S) = ∅ := by ext ⟨i, j⟩; simp

theorem test_union (C₁ C₂ : Condition S) : test (C₁ ∪ C₂) = test C₁ ∪ test C₂ := by
  ext ⟨i, j⟩; simp only [mem_test, Set.mem_union]; grind

@[simp] theorem test_dom_comp (D : Update S) : test D.dom ○ D = D := by
  ext ⟨i, j⟩
  exact ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ ↦ h, fun h ↦ ⟨i, ⟨rfl, j, h⟩, h⟩⟩

@[simp] theorem image_test (C σ : Set S) : (test C).image σ = σ ∩ C := by
  ext; simp only [mem_image, mem_test]; grind

@[simp] theorem preimage_test (C t : Condition S) : (test C).preimage t = C ∩ t := by
  ext; simp only [mem_preimage, mem_test]; grind

@[simp] theorem core_test (C t : Condition S) : (test C).core t = Cᶜ ∪ t := by
  ext; simp only [mem_core, mem_test]; grind

/-- An update is a **test** if each of its outputs is the input itself ([groenendijk-stokhof-1991],
Definition 11). -/
def IsTest (D : Update S) : Prop := D ⊆ .id

theorem IsTest.eq (h : IsTest D) (hij : i ~[D] j) : i = j := h hij

theorem isTest_test (C : Condition S) : IsTest (test C) := fun _ h ↦ h.1

theorem IsTest.comp (h₁ : IsTest D₁) (h₂ : IsTest D₂) : IsTest (D₁ ○ D₂) := by
  rintro ⟨_, _⟩ ⟨_, a, b⟩
  exact (h₁ a).trans (h₂ b)

/-- An update that never changes the state is the test of the condition that it has an output. -/
theorem IsTest.eq_test_dom (h : IsTest D) : D = test D.dom := by
  ext ⟨i, j⟩
  constructor
  · intro hij
    obtain rfl := h.eq hij
    exact ⟨rfl, i, hij⟩
  · rintro ⟨rfl, k, hk⟩
    obtain rfl := h.eq hk
    exact hk

theorem IsTest.cod_eq_dom (h : IsTest D) : D.cod = D.dom := by
  rw [h.eq_test_dom, cod_test, dom_test]

theorem dom_comp (D₁ D₂ : Update S) : (D₁ ○ D₂).dom = D₁.preimage D₂.dom := by
  rw [← preimage_univ_right, preimage_comp, preimage_univ_right]

theorem dom_comp_test (D : Update S) (C : Condition S) : (D ○ test C).dom = D.preimage C := by
  rw [dom_comp, dom_test]

/-! ### Frame conditions -/

/-- An update **fixes** a function of the state if no transition changes the value of the
function. -/
def Fixes {α : Type*} (f : S → α) (D : Update S) : Prop :=
  ∀ ⦃i j⦄, i ~[D] j → f i = f j

theorem Fixes.comp {α : Type*} {f : S → α} (h₁ : Fixes f D₁) (h₂ : Fixes f D₂) :
    Fixes f (D₁ ○ D₂) :=
  fun _ _ ⟨_, hk, hj⟩ ↦ (h₁ hk).trans (h₂ hj)

theorem fixes_id {α : Type*} (f : S → α) : Fixes f (SetRel.id : Update S) :=
  fun _ _ h ↦ SetRel.mem_id.mp h ▸ rfl

theorem fixes_test {α : Type*} (f : S → α) (C : Condition S) : Fixes f (test C) :=
  fun _ _ h ↦ h.1 ▸ rfl

theorem fixes_pi_iff {ι α : Type*} {f : ι → S → α} :
    Fixes (fun i k ↦ f k i) D ↔ ∀ k, Fixes (f k) D :=
  ⟨fun h k _ _ hij ↦ congrFun (h hij) k, fun h _ _ hij ↦ funext fun k ↦ h k hij⟩

/-! ### Maximization -/

/-- **Maximization** under a valuation keeps the outputs of an update at which the valuation is
maximal among the outputs from the same input. -/
def maxBy {α : Type*} [LE α] (f : S → α) (D : Update S) : Update S :=
  {(i, j) | MaximalFor (i ~[D] ·) f j}

theorem mem_maxBy {α : Type*} [LE α] {f : S → α} :
    i ~[maxBy f D] j ↔ MaximalFor (i ~[D] ·) f j :=
  Iff.rfl

theorem mem_maxBy_iff_forall_gt {α : Type*} [Preorder α] {f : S → α} :
    i ~[maxBy f D] j ↔ i ~[D] j ∧ ∀ ⦃k⦄, f j < f k → ¬i ~[D] k :=
  and_congr_right fun _ ↦ ⟨fun h _ hlt hk ↦ hlt.not_ge (h hk hlt.le),
    fun h _ hk hle ↦ not_lt_iff_le_imp_ge.1 (fun hlt ↦ h hlt hk) hle⟩

theorem maxBy_subset {α : Type*} [LE α] (f : S → α) (D : Update S) : maxBy f D ⊆ D :=
  fun _ h ↦ h.1

theorem Fixes.maxBy {α β : Type*} [LE β] {f : S → α} {g : S → β} (h : Fixes f D) :
    Fixes f (maxBy g D) :=
  fun _ _ hD ↦ h hD.1

theorem maxBy_eq_self {α : Type*} [Preorder α] {f : S → α} (h : Fixes f D) : maxBy f D = D := by
  ext ⟨i, j⟩
  refine ⟨And.left, fun hD ↦ ⟨hD, fun k hk _ ↦ ?_⟩⟩
  rw [← h hD, ← h hk]

/-- If an update fixes `f`, then testing a condition on the value of `f` after it commutes with
maximization. -/
theorem maxBy_comp_test_preimage {α β : Type*} [LE β] {f : S → α} {g : S → β} (h : Fixes f D)
    (T : Set α) : maxBy g (D ○ test (f ⁻¹' T)) = maxBy g D ○ test (f ⁻¹' T) := by
  ext ⟨i, j⟩
  simp only [mem_comp_test, mem_maxBy]
  constructor
  · rintro ⟨⟨hD, hT⟩, hmax⟩
    refine ⟨⟨hD, fun k hk hle ↦ hmax ⟨hk, ?_⟩ hle⟩, hT⟩
    rwa [Set.mem_preimage, ← h hk, h hD]
  · rintro ⟨⟨hD, hmax⟩, hT⟩
    exact ⟨⟨hD, hT⟩, fun k hk hle ↦ hmax hk.1 hle⟩

end Update

end DynamicSemantics
