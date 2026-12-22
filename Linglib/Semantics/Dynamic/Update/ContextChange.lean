module

public import Linglib.Semantics.Dynamic.Update.Additive
public import Linglib.Semantics.Dynamic.Update.Basic
import Linglib.Core.Data.Set.Lattice.Order
import Linglib.Semantics.Modification.Basic

/-!
# Context change potentials

A **context change potential** is a function on whole information states, as in Veltman's update
semantics. A relation acts on a state point by point, so every relation gives a context change
potential, and the ones that arise this way are those that treat each point separately. One that
inspects the state as a whole, as *might* does, need not be among them.

## Main definitions

* `ContextChange.guard`, `ContextChange.might`, `ContextChange.must`, `ContextChange.negTest`:
  whole-state tests.
* `ContextChange.IsTest`, `ContextChange.IsDistributive`, `ContextChange.IsClassical`: the
  classification of transformers.
* `ContextChange.up`, `ContextChange.down`: the content–update coercions.
* `ContextChange.lower`: the inverse of `SetRel.image` on distributive transformers.

## Main results

* `ContextChange.IsTest.eq_guard`: a test is a guard of its acceptance condition.
* `Update.lower_image`, `ContextChange.image_lower`: the image and `lower` are mutually inverse on
  distributive transformers.
* `ContextChange.isClassical_iff_up_down_eq`, `ContextChange.exists_eq_image_test_iff`: the
  classical transformers are exactly the static ones, `up` of their own content and the
  images of tests; `ContextChange.might_not_isDistributive` separates.
* `ContextChange.isClassical_iff_le_id_and_map_union`: an eliminative transformer is classical once
  it preserves binary unions.
* `ContextChange.isAdditive_iff_isClassical`: the classical transformers are the additive updates
  of sets.
* `Update.image_le_id_iff_isTest`: the image of an update is eliminative exactly when the update is
  a test.

## Implementation notes

An update is eliminative when it lies below the identity, `u ≤ id` in the pointwise order, as in the
theory of updates of an arbitrary ordered type. The whole-state test of failure
(`ContextChange.negTest`) is
not negation by set difference, which returns `s \ u s`; the repairs and comparisons particular to a
framework are in the studies.

## References

* [I. Heim, *The Semantics of Definite and Indefinite Noun Phrases*][heim-1982]
* [I. Heim, *On the Projection Problem for Presuppositions*][heim-1983]
* [J. Groenendijk and M. Stokhof, *Two Theories of Dynamic Semantics*][groenendijk-stokhof-1990]
* [F. Veltman, *Defaults in Update Semantics*][veltman-1996]
* [R. Muskens, J. van Benthem, and A. Visser, *Dynamics*][muskens-van-benthem-visser-2011]
* [J. van Benthem, *Essays in Logical Semantics*][van-benthem-1986]
* [D. Rothschild and S. Yalcin, *Three Notions of Dynamicness in Language*][rothschild-yalcin-2016]
* [A. Gillies, *On Groenendijk and Stokhof's "Dynamic Predicate Logic"*][gillies-2022]
-/

@[expose] public section

namespace DynamicSemantics

open SetRel

/-!
## Updates as functions on states

A context change potential takes a whole information state and returns one. It can look at the state
as a whole, which a relation on points cannot: whether a possibility survives may depend on which
others are present.
-/

/-- A **context change potential** is a function from information states to information states. -/
abbrev ContextChange (S : Type*) := Set S → Set S

namespace ContextChange

variable {S : Type*} {u v : ContextChange S}

/-- The **sequence** of two context change potentials applies the second to the result of the
first. -/
def seq (u v : ContextChange S) : ContextChange S := fun s ↦ v (u s)

/-- Context change potentials form a monoid under sequencing. -/
scoped instance : Monoid (ContextChange S) where
  mul := seq
  one := id
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

/-!
### Whole-state tests

A guard checks a property of the whole state, and returns either the state unchanged or the empty
state. Veltman's *might* and *must* are guards: *might* asks that an update leave something of the
state, *must* that it change nothing.
-/

/-- The **guard** of a property of whole states returns a state unchanged if it has the property,
and the empty state otherwise. -/
def guard (C : Set S → Prop) : ContextChange S := fun s ↦ { p ∈ s | C s }

@[simp] theorem guard_pos {C : Set S → Prop} {s} (h : C s) : guard C s = s :=
  Set.ext fun _ ↦ and_iff_left h

@[simp] theorem guard_neg {C : Set S → Prop} {s} (h : ¬C s) : guard C s = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hp ↦ h hp.2

@[simp] theorem mem_guard {C : Set S → Prop} {s : Set S} {p : S} :
    p ∈ guard C s ↔ p ∈ s ∧ C s := Iff.rfl

/-- The **negative test** of an update returns a state unchanged if the update leaves nothing of it,
and the empty state otherwise. It tests the state as a whole, and so differs from negation by set
difference. -/
def negTest (φ : ContextChange S) : ContextChange S := guard (fun s ↦ ¬ (φ s).Nonempty)

/-- **Might**, applied to an update, returns a state unchanged if the update leaves something of it,
and the empty state otherwise ([veltman-1996]). -/
def might (φ : ContextChange S) : ContextChange S := guard (fun s ↦ (φ s).Nonempty)

/-- **Must**, applied to an update, returns a state unchanged if the update does not change it, and
the empty state otherwise ([veltman-1996]). -/
def must (φ : ContextChange S) : ContextChange S := guard (fun s ↦ φ s = s)

/-!
### Classification

Three properties sort context change potentials. An eliminative one, which lies below the identity,
never adds possibilities. A test returns its input or the empty state, and a distributive one treats
each possibility separately.
-/

/-- A context change potential is a **test** if it returns either its input or the empty state, as
Veltman's tests do ([veltman-1996]). -/
def IsTest (u : ContextChange S) : Prop := ∀ s, u s = s ∨ u s = ∅

theorem IsTest.le_id (h : IsTest u) : u ≤ id :=
  fun s p hp ↦ (h s).elim (· ▸ hp) (fun hemp ↦ (Set.notMem_empty p (hemp ▸ hp)).elim)

theorem guard_isTest (C : Set S → Prop) : IsTest (guard C) :=
  fun s ↦ (Classical.em (C s)).elim (fun h ↦ .inl (guard_pos h)) (fun h ↦ .inr (guard_neg h))

/-- A test is the guard of the property that a state has when the test returns it unchanged. -/
theorem IsTest.eq_guard (h : IsTest u) : u = guard fun s ↦ u s = s :=
  funext fun s ↦ Set.ext fun p ↦
    ⟨fun hp ↦ (h s).elim (fun hs ↦ ⟨hs ▸ hp, hs⟩)
      (fun h₀ ↦ absurd (h₀ ▸ hp) (Set.notMem_empty p)),
     fun ⟨hp, hs⟩ ↦ hs.symm ▸ hp⟩

theorem isTest_iff_exists_guard : IsTest u ↔ ∃ C, u = guard C :=
  ⟨fun h ↦ ⟨_, h.eq_guard⟩, fun ⟨C, hC⟩ ↦ hC ▸ guard_isTest C⟩

/-- A context change potential is **distributive** if its result on a state is the union of its
results on the points of the state, each taken alone. -/
def IsDistributive (φ : ContextChange S) : Prop :=
  ∀ s, φ s = {p | ∃ i ∈ s, p ∈ φ {i}}

/-- A context change potential is distributive exactly when it preserves arbitrary unions of
states. -/
theorem isDistributive_iff_map_sSup (φ : ContextChange S) :
    ContextChange.IsDistributive φ ↔ ∀ T : Set (Set S), φ (sSup T) = sSup (φ '' T) := by
  have h : ∀ s : Set S, {p | ∃ i ∈ s, p ∈ φ {i}} = ⨆ i ∈ s, φ {i} := fun s ↦ by ext; simp
  simp only [ContextChange.IsDistributive, h, sSup_image]
  exact Set.forall_map_sSup_iff.symm

/-!
### The classical fragment

A content, a set of points, updates a state by intersection. In the other direction an update has a
content, the points it does not reject when each is taken as a state on its own. An update is
classical when it is eliminative and distributive.
-/

/-- The **update of a content**, a set of points, intersects a state with the content. -/
def up (c : Set S) : ContextChange S := fun s ↦ s ∩ c

/-- The **content** of a context change potential is the set of points it does not reject when each
is taken as a state on its own. -/
def down (u : ContextChange S) : Set S := {i | (u {i}).Nonempty}

@[simp] theorem down_up (c : Set S) : down (up c) = c :=
  Set.ext fun _ ↦ Set.singleton_inter_nonempty

theorem down_eq_of_le_id (he : u ≤ id) : down u = {i | u {i} = {i}} :=
  Set.ext fun i ↦ show (u {i}).Nonempty ↔ u {i} = {i} from
    ⟨fun h ↦ h.subset_singleton_iff.mp (he {i}), fun h ↦ (Set.singleton_nonempty i).mono h.ge⟩

/-- A context change potential is **classical** if it is eliminative and distributive. -/
def IsClassical (u : ContextChange S) : Prop := u ≤ id ∧ IsDistributive u

theorem monotone_up (c : Set S) : Monotone (up c) :=
  fun _ _ h ↦ Set.inter_subset_inter_left _ h

theorem isClassical_up (c : Set S) : IsClassical (up c) :=
  ⟨fun _ ↦ Set.inter_subset_left,
   fun _ ↦ Set.ext fun p ↦
     ⟨fun ⟨hp, hc⟩ ↦ ⟨p, hp, rfl, hc⟩, fun ⟨_, hi, hpi, hc⟩ ↦ ⟨hpi ▸ hi, hc⟩⟩⟩

/-- *Might* is not distributive in general. A point can pass as part of a larger state and yet be
rejected when it is taken alone. -/
theorem might_not_isDistributive :
    ∃ (S : Type) (φ : ContextChange S), ¬IsDistributive (might φ) := by
  refine ⟨Bool, (fun s ↦ {p ∈ s | p = true}), fun hD ↦ ?_⟩
  have hfalse :
      false ∈ might (fun s : Set Bool ↦ {p ∈ s | p = true}) {true, false} :=
    ⟨Or.inr rfl, true, Or.inl rfl, rfl⟩
  rw [hD] at hfalse
  obtain ⟨i, hi, hmem⟩ := hfalse
  rcases hi with rfl | rfl
  · exact Bool.false_ne_true hmem.1
  · obtain ⟨x, hx, hx'⟩ := hmem.2
    exact Bool.false_ne_true (hx ▸ hx')

end ContextChange

/-!
## From one to the other

A relation acts on a state through its image, the outputs of the points of the state, and a context
change potential gives a relation from each point to its outputs on that point alone. Going from a
relation to its image and back loses nothing. Starting from a context change potential, the round
trip returns it exactly when it is distributive.
-/

section RelationalBridge

variable {S : Type*} {R R' : Update S} {C : Condition S} {σ : Set S} {i j : S}

open Update SetRel

/-- The **lowering** of a context change potential is the relation that holds between a point and
each output of the potential on that point taken alone. In the other direction a relation gives a
context change potential by taking images, the strongest postcondition of
[muskens-van-benthem-visser-2011]. -/
def ContextChange.lower (φ : ContextChange S) : Update S := {p | p.2 ∈ φ {p.1}}

@[simp] theorem ContextChange.mem_lower {φ : ContextChange S} :
    i ~[ContextChange.lower φ] j ↔ j ∈ φ {i} := Iff.rfl

theorem Update.image_isDistributive (R : Update S) : ContextChange.IsDistributive R.image :=
  fun _ ↦ by ext; simp only [mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]; grind

/-- A relation is recovered by lowering its image, so nothing is lost in passing from relations to
functions on states. -/
theorem Update.lower_image (R : Update S) : ContextChange.lower R.image = R := by
  ext ⟨i, j⟩; simp

/-- Lowering a distributive context change potential and then taking the image gives it back. -/
theorem ContextChange.image_lower (φ : ContextChange S) (hd : ContextChange.IsDistributive φ) :
    (lower φ).image = φ :=
  funext fun σ ↦ (hd σ).symm

/-!
### The static fragment

The classical context change potentials are exactly the images of tests, which is van Benthem's
additivity ([van-benthem-1986]; [rothschild-yalcin-2016]; [gillies-2022]). Update semantics keeps
eliminativity, but its whole-state tests break distributivity; the random reassignment of dynamic
predicate logic does the reverse ([groenendijk-stokhof-1990], §4).
-/

theorem ContextChange.up_eq_image_test (C : Condition S) : ContextChange.up C = (test C).image :=
  funext fun σ ↦ (image_test C σ).symm

/-- The image of an update is eliminative exactly when the update is a test. -/
theorem Update.image_le_id_iff_isTest : R.image ≤ id ↔ IsTest R :=
  ⟨fun h ⟨i, _⟩ hij ↦ (h {i} ⟨i, rfl, hij⟩).symm, fun h _ _ ⟨_, hi, hij⟩ ↦ h hij ▸ hi⟩

theorem Update.image_test_le_id (C : Condition S) : (test C).image ≤ id :=
  image_le_id_iff_isTest.2 (isTest_test C)

/-- A context change potential is the image of a test exactly when it is classical. -/
theorem ContextChange.exists_eq_image_test_iff {φ : ContextChange S} :
    (∃ C : Condition S, φ = (test C).image) ↔ ContextChange.IsClassical φ := by
  refine ⟨fun ⟨C, hC⟩ ↦ hC ▸ ⟨image_test_le_id C, image_isDistributive _⟩,
    fun ⟨he, hd⟩ ↦ ⟨{i | i ∈ φ {i}}, funext fun s ↦ ?_⟩⟩
  rw [hd s, image_test]
  ext p
  exact ⟨fun ⟨i, hi, hpi⟩ ↦ have h : p = i := he {i} hpi; ⟨h ▸ hi, h ▸ hpi⟩,
    fun ⟨hp, hC⟩ ↦ ⟨p, hp, hC⟩⟩

/-- A context change potential is classical exactly when it is intersection with its own content. -/
theorem ContextChange.isClassical_iff_up_down_eq {φ : ContextChange S} :
    ContextChange.IsClassical φ ↔ ContextChange.up (ContextChange.down φ) = φ :=
  ⟨fun h ↦ by
      obtain ⟨C, rfl⟩ := exists_eq_image_test_iff.mpr h
      rw [← up_eq_image_test, down_up],
    fun h ↦ h ▸ ContextChange.isClassical_up _⟩

/-- A context change potential is classical exactly when it is eliminative and preserves binary
unions, so that among eliminative potentials finite additivity already gives distributivity. -/
theorem ContextChange.isClassical_iff_le_id_and_map_union {φ : ContextChange S} :
    ContextChange.IsClassical φ ↔ φ ≤ id ∧ ∀ s t, φ (s ∪ t) = φ s ∪ φ t := by
  refine ⟨fun h ↦ ⟨h.1, fun s t ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [← isClassical_iff_up_down_eq.1 h]
    exact Set.union_inter_distrib_right s t _
  · have key : φ = ContextChange.up (φ Set.univ) :=
      funext fun s ↦ (Modifier.isIntersective_iff_forall_eq_map_top_inf.1
        (Modifier.isIntersective_iff_isSubsective_and_map_sup.2 h) s).trans (Set.inter_comm _ _)
    exact key ▸ ContextChange.isClassical_up _

end RelationalBridge

/-! ### Additive updates of sets -/

section Additive

open Function

variable {S : Type*} {u : ContextChange S} {c s : Set S}

theorem ContextChange.isAdditive_up (c : Set S) : IsAdditive (ContextChange.up c) :=
  isAdditive_inf_right c

theorem ContextChange.isFixedPt_up_iff : IsFixedPt (ContextChange.up c) s ↔ s ⊆ c :=
  Set.inter_eq_left

/-- On sets of possibilities the additive updates are the classical ones, eliminative and
distributive. -/
theorem ContextChange.isAdditive_iff_isClassical : IsAdditive u ↔ u.IsClassical := by
  rw [ContextChange.isClassical_iff_up_down_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ContextChange.isAdditive_up _⟩
  rw [show u = ContextChange.up (u ⊤) from funext h, ContextChange.down_up]

end Additive

end DynamicSemantics
