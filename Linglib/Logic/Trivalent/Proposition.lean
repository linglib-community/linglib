/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.Connectives
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.SetNotation

/-!
# Trivalent propositions

A **trivalent proposition** is true, false or undefined at each world. It divides the worlds three
ways: its **positive extension**, where it is true, its **negative extension**, where it is false,
and its **gap**, where it is neither. Its **domain** is the complement of the gap, where it is
defined. On Strawson's view *The King of France is bald* has in its gap
the worlds with no king of France. A proposition is fixed by its two extensions, and any two
disjoint sets of worlds are the extensions of one. Negation swaps them.

Presupposing more widens the gap: the **restriction** of a proposition to a condition keeps its
value where the condition holds and is undefined elsewhere. A restricted two-valued proposition is a
**conditional event** in de Finetti's sense, and every trivalent proposition is one, its truth on
the condition that it is defined.

A proposition **presupposes** a condition when it is undefined wherever the condition fails.
An operation on truth values that keeps defined values defined, applied at each world, leaves the
gap or empties it, while conjoining a two-valued condition can leave any subset of the gap.

## Main results

* `Trivalent.gapExt_comp_eq_or_eq_empty`: an operation applied at each world that keeps defined
  values defined leaves the gap unchanged or empties it.
* `Trivalent.range_gapExt_ofProp_inf`: the gaps that conjoining a two-valued condition can leave
  are the subsets of the gap.
* `Trivalent.forall_kLE_ofProp_inf_iff`: the conjunction lies above the proposition in the
  knowledge order exactly when the condition holds wherever the proposition is true.
* `Trivalent.gapExt_restrict_forall`: the gap of a restriction to several conditions.

## Implementation notes

The pair of extensions as a value of Fitting's product of the sets of worlds with itself is in
`Logic/Trivalent/Four.lean`. Bochvar's assertion operator, applied at each world, moves the
gap into the negative extension. In the knowledge order a restriction lies below the proposition it
restricts, and the propositions below a two-valued one are the conditional events that assert it.

## References

* [beaver-krahmer-2001]
* [de-finetti-1936]
* [fitting-1994]
* [beaver-geurts-denlinger-2021]
-/

@[expose] public section

namespace Trivalent

open Bilattice

variable {W : Type*}

/-!
### Extensions

The worlds where a proposition is true, where it is false and where it is undefined cover all the
worlds and do not overlap. The first two sets determine the proposition, and they turn the Strong
Kleene connectives into operations on pairs of sets.
-/

/-- The **positive extension** of a proposition is the set of worlds where it is true. -/
def posExt (p : W → Trivalent) : Set W := {w | p w = .true}

/-- The **negative extension** of a proposition is the set of worlds where it is false. -/
def negExt (p : W → Trivalent) : Set W := {w | p w = .false}

/-- The **gap** of a proposition is the set of worlds where it is undefined. -/
def gapExt (p : W → Trivalent) : Set W := {w | p w = .undefined}

/-- The **domain** of a proposition is the set of worlds where it is defined. -/
def dom (p : W → Trivalent) : Set W := {w | p w ≠ .undefined}

section Extensions

variable {p q : W → Trivalent} {w : W}

@[simp] theorem mem_posExt : w ∈ posExt p ↔ p w = .true := Iff.rfl
@[simp] theorem mem_negExt : w ∈ negExt p ↔ p w = .false := Iff.rfl
@[simp] theorem mem_gapExt : w ∈ gapExt p ↔ p w = .undefined := Iff.rfl
@[simp] theorem mem_dom : w ∈ dom p ↔ p w ≠ .undefined := Iff.rfl

theorem compl_gapExt (p : W → Trivalent) : (gapExt p)ᶜ = dom p := rfl

theorem compl_dom (p : W → Trivalent) : (dom p)ᶜ = gapExt p := compl_compl (gapExt p)

instance (p : W → Trivalent) : DecidablePred (· ∈ posExt p) :=
  fun w ↦ inferInstanceAs (Decidable (p w = .true))

instance (p : W → Trivalent) : DecidablePred (· ∈ negExt p) :=
  fun w ↦ inferInstanceAs (Decidable (p w = .false))

instance (p : W → Trivalent) : DecidablePred (· ∈ gapExt p) :=
  fun w ↦ inferInstanceAs (Decidable (p w = .undefined))

instance (p : W → Trivalent) : DecidablePred (· ∈ dom p) :=
  fun w ↦ inferInstanceAs (Decidable (p w ≠ .undefined))

/-- The positive extension, the negative extension and the gap of a proposition cover all the
worlds. -/
theorem posExt_union_negExt_union_gapExt (p : W → Trivalent) :
    posExt p ∪ negExt p ∪ gapExt p = Set.univ := by
  ext w
  simp only [Set.mem_union, mem_posExt, mem_negExt, mem_gapExt, Set.mem_univ, iff_true]
  cases p w <;> simp

theorem posExt_union_negExt (p : W → Trivalent) : posExt p ∪ negExt p = dom p := by
  ext w; cases h : p w <;> simp [h]

/-- No world is in both the positive and the negative extension of a proposition. -/
theorem disjoint_posExt_negExt (p : W → Trivalent) : Disjoint (posExt p) (negExt p) :=
  Set.disjoint_left.2 fun w h₁ h₂ ↦ absurd ((mem_posExt.1 h₁).symm.trans h₂) (by decide)

theorem posExt_subset_dom (p : W → Trivalent) : posExt p ⊆ dom p :=
  (posExt_union_negExt p) ▸ Set.subset_union_left

theorem negExt_subset_dom (p : W → Trivalent) : negExt p ⊆ dom p :=
  (posExt_union_negExt p) ▸ Set.subset_union_right

@[simp] theorem gapExt_ofProp (A : W → Prop) [DecidablePred A] :
    gapExt (fun w ↦ ofProp (A w)) = ∅ := by
  ext w; simp

@[simp] theorem gapExt_undefined : gapExt (fun _ ↦ .undefined : W → Trivalent) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ rfl

@[simp] theorem dom_compl (p : W → Trivalent) : dom pᶜ = dom p := by
  ext w; simp

@[simp] theorem dom_ofProp (A : W → Prop) [DecidablePred A] :
    dom (fun w ↦ ofProp (A w)) = Set.univ := by
  ext w; simp

end Extensions

/-! ### Bivalent propositions -/

/-- A proposition is **bivalent** when it is true or false at every world. -/
def IsBivalent (p : W → Trivalent) : Prop :=
  ∀ w, p w = .true ∨ p w = .false

theorem isBivalent_iff_gapExt_eq_empty (p : W → Trivalent) :
    IsBivalent p ↔ gapExt p = ∅ := by
  simp only [IsBivalent, Set.eq_empty_iff_forall_notMem, mem_gapExt]
  exact forall_congr' fun w => by cases p w <;> simp

theorem isBivalent_iff_forall_ne_undefined (p : W → Trivalent) :
    IsBivalent p ↔ ∀ w, p w ≠ .undefined :=
  forall_congr' fun w => by cases p w <;> simp

theorem IsBivalent.ne_undefined {p : W → Trivalent} (h : IsBivalent p) (w : W) :
    p w ≠ .undefined :=
  (isBivalent_iff_forall_ne_undefined p).1 h w

/-!
### Extensions under assertion

Asserting a proposition, world by world, makes it two-valued: its positive extension stays and its
gap joins its negative extension. Conjoining a proposition with a two-valued condition keeps its gap
only where the condition holds.
-/

@[simp] theorem posExt_ofProp_eq_true (p : W → Trivalent) :
    posExt (fun w ↦ ofProp (p w = .true)) = posExt p := by
  ext w; simp

@[simp] theorem negExt_ofProp_eq_true (p : W → Trivalent) :
    negExt (fun w ↦ ofProp (p w = .true)) = negExt p ∪ gapExt p := by
  ext w; cases h : p w <;> simp [h]

@[simp] theorem posExt_ofProp_inf (R : W → Prop) [DecidablePred R] (p : W → Trivalent) :
    posExt (fun w ↦ ofProp (R w) ⊓ p w) = {w | R w} ∩ posExt p := by
  ext w; by_cases h : R w <;> simp [h]

@[simp] theorem negExt_ofProp_inf (R : W → Prop) [DecidablePred R] (p : W → Trivalent) :
    negExt (fun w ↦ ofProp (R w) ⊓ p w) = {w | R w}ᶜ ∪ negExt p := by
  ext w; by_cases h : R w <;> simp [h]

@[simp] theorem gapExt_ofProp_inf (R : W → Prop) [DecidablePred R] (p : W → Trivalent) :
    gapExt (fun w ↦ ofProp (R w) ⊓ p w) = {w | R w} ∩ gapExt p := by
  ext w; simp [and_comm]

/-- Applying to a proposition, world by world, an operation on truth values that returns undefined
exactly when it is given undefined leaves the gap unchanged. -/
theorem gapExt_comp {f : Trivalent → Trivalent} (hf : ∀ a, f a = .undefined ↔ a = .undefined)
    (p : W → Trivalent) :
    gapExt (f ∘ p) = gapExt p := by
  ext w; simp [hf]

/-- Applying to a proposition, world by world, an operation on truth values that never returns
undefined gives a bivalent proposition. -/
theorem isBivalent_comp {f : Trivalent → Trivalent} (hf : ∀ a, f a ≠ .undefined)
    (p : W → Trivalent) :
    IsBivalent (f ∘ p) :=
  (isBivalent_iff_forall_ne_undefined _).2 fun _ ↦ hf _

theorem isBivalent_ofProp_eq_true (p : W → Trivalent) : IsBivalent fun w ↦ ofProp (p w = .true) :=
  fun w ↦ by by_cases h : p w = .true <;> simp [h]

/-- Applying to a proposition, world by world, an operation on truth values that keeps defined
values defined leaves the gap unchanged or empties it. -/
theorem gapExt_comp_eq_or_eq_empty {f : Trivalent → Trivalent}
    (hf : ∀ a, a ≠ .undefined → f a ≠ .undefined) (p : W → Trivalent) :
    gapExt (f ∘ p) = gapExt p ∨ gapExt (f ∘ p) = ∅ := by
  rcases eq_or_ne (f .undefined) .undefined with h | h
  · exact .inl (gapExt_comp (fun a ↦ ⟨fun hfa ↦ by_contra fun ha ↦ hf a ha hfa, fun ha ↦ ha ▸ h⟩) p)
  · refine .inr ((isBivalent_iff_gapExt_eq_empty _).1 (isBivalent_comp (fun a ↦ ?_) p))
    rcases eq_or_ne a .undefined with rfl | ha
    · exact h
    · exact hf a ha

open Classical in
/-- The gaps that conjoining a two-valued condition can leave are the subsets of the gap: the
conjunction removes any part of the gap and adds none. -/
theorem range_gapExt_ofProp_inf (p : W → Trivalent) :
    Set.range (fun R : Set W ↦ gapExt fun w ↦ ofProp (w ∈ R) ⊓ p w) = 𝒫 (gapExt p) := by
  ext G
  simp only [Set.mem_range, Set.mem_powerset_iff, gapExt_ofProp_inf (fun w ↦ w ∈ _)]
  exact ⟨fun ⟨R, h⟩ ↦ h ▸ Set.inter_subset_right, fun h ↦ ⟨G, Set.inter_eq_left.2 h⟩⟩

/-- Conjoining a two-valued condition gives a proposition above the original in the knowledge
order exactly when the condition holds wherever the original is true: the conjunction then fills
part of the gap with falsity and changes no value. -/
theorem kLE_ofProp_inf_iff (R : W → Prop) [DecidablePred R] (p : W → Trivalent) :
    p ≤ₖ (fun w ↦ ofProp (R w)) ⊓ p ↔ posExt p ⊆ {w | R w} := by
  refine ⟨fun h w hw ↦ by_contra fun hR ↦ ?_, fun h w ↦ ?_⟩
  · have : p w ≤ₖ ofProp (R w) ⊓ p w := h w
    rw [mem_posExt.1 hw] at this
    simp [show ¬ R w from hR, kLE_iff] at this
  · change p w ≤ₖ ofProp (R w) ⊓ p w
    by_cases ht : p w = .true
    · rw [ht, show ofProp (R w) = .true by simpa using h (mem_posExt.2 ht)]
      exact kLE_iff.2 (.inr rfl)
    · by_cases hR : R w
      · rw [show ofProp (R w) ⊓ p w = p w by simp [hR]]
      · cases hp : p w <;> simp_all [kLE_iff]

/-!
### Presupposing

A proposition presupposes a condition when it is undefined wherever the condition fails.
-/

/-- A proposition **presupposes** a set of worlds when it is undefined outside it. -/
def Presupposes (p : W → Trivalent) (A : Set W) : Prop := Aᶜ ⊆ gapExt p

theorem presupposes_iff {p : W → Trivalent} {A : Set W} :
    Presupposes p A ↔ ∀ w, p w ≠ .undefined → w ∈ A :=
  ⟨fun h _ hw ↦ by_contra fun hA ↦ hw (h hA), fun h w hA ↦ by_contra fun hw ↦ hA (h w hw)⟩

theorem Presupposes.mono {p : W → Trivalent} {A B : Set W} (h : Presupposes p A) (hAB : A ⊆ B) :
    Presupposes p B :=
  (Set.compl_subset_compl.2 hAB).trans h

/-!
### Restriction

A proposition that presupposes something more is undefined wherever the added presupposition fails.
This is its **restriction**, Blamey's transplication taken world by world.
-/

section Restrict

/-- The **restriction** of a proposition to a condition has the proposition's value at the worlds
where the condition holds and is undefined at the others. It is the proposition with the condition
added as a presupposition. -/
protected def restrict (A : W → Prop) [DecidablePred A] (p : W → Trivalent) : W → Trivalent :=
  fun w ↦ transplication (ofProp (A w)) (p w)

variable {A B : W → Prop} [DecidablePred A] [DecidablePred B] {p : W → Trivalent} {w : W}

theorem restrict_apply : Trivalent.restrict A p w = transplication (ofProp (A w)) (p w) := rfl

@[simp] theorem restrict_eq_true_iff :
    Trivalent.restrict A p w = .true ↔ A w ∧ p w = .true := by
  simp [Trivalent.restrict]

@[simp] theorem restrict_eq_false_iff :
    Trivalent.restrict A p w = .false ↔ A w ∧ p w = .false := by
  simp [Trivalent.restrict]

@[simp] theorem restrict_eq_undefined_iff :
    Trivalent.restrict A p w = .undefined ↔ ¬ A w ∨ p w = .undefined := by
  simp [Trivalent.restrict]

@[simp] theorem posExt_restrict : posExt (Trivalent.restrict A p) = {w | A w} ∩ posExt p := by
  ext w; simp

@[simp] theorem negExt_restrict : negExt (Trivalent.restrict A p) = {w | A w} ∩ negExt p := by
  ext w; simp

@[simp] theorem gapExt_restrict : gapExt (Trivalent.restrict A p) = {w | A w}ᶜ ∪ gapExt p := by
  ext w; simp

@[simp] theorem dom_restrict : dom (Trivalent.restrict A p) = {w | A w} ∩ dom p := by
  ext w; simp

/-- A restriction presupposes its condition. -/
theorem presupposes_restrict (A : W → Prop) [DecidablePred A] (p : W → Trivalent) :
    Presupposes (Trivalent.restrict A p) {w | A w} := by
  rw [Presupposes, gapExt_restrict]; exact Set.subset_union_left

/-- The gap of a restriction to several conditions at once has the worlds where one of them
fails. -/
theorem gapExt_restrict_forall {ι : Type*} (c : ι → W → Prop)
    [DecidablePred fun w ↦ ∀ i, c i w] (p : W → Trivalent) :
    gapExt (Trivalent.restrict (fun w ↦ ∀ i, c i w) p) = (⋃ i, {w | c i w}ᶜ) ∪ gapExt p := by
  rw [gapExt_restrict]; congr 1; ext w; simp

/-- Negating a restriction negates the proposition and keeps the condition. -/
theorem compl_restrict : (Trivalent.restrict A p)ᶜ = Trivalent.restrict A pᶜ :=
  funext fun _ ↦ eq_of_eq_undefined_iff_of_eq_true_iff (by simp) (by simp)

/-- Restricting twice restricts to the conjunction of the conditions. -/
theorem restrict_restrict :
    Trivalent.restrict A (Trivalent.restrict B p) = Trivalent.restrict (fun w ↦ A w ∧ B w) p :=
  funext fun _ ↦ eq_of_eq_undefined_iff_of_eq_true_iff
    (by simp only [restrict_eq_undefined_iff]; tauto) (by simp [and_assoc])

/-- At every world a restriction is either undefined or has the value of the proposition it
restricts, so it never carries more information. -/
theorem restrict_kLE : Trivalent.restrict A p w ≤ₖ p w := transplication_kLE _ _

end Restrict

/-!
### Conditional events

A **conditional event**, written *B | A*, asserts *B* on the condition *A*: it is true where both
hold, false where *A* holds and *B* does not, and undefined where *A* fails. The notion is de
Finetti's. Every trivalent proposition is a conditional event, and two conditional events are the
same when they have the same condition and agree where it holds.
-/

section ConditionalEvent

/-- The **conditional event** *B | A* has the classical value of *B* at the worlds where *A* holds
and is undefined at the others. The notion is de Finetti's. -/
def condEvent (A B : W → Prop) [DecidablePred A] [DecidablePred B] : W → Trivalent :=
  fun w ↦ transplication (ofProp (A w)) (ofProp (B w))

section

variable {A B : W → Prop} [DecidablePred A] [DecidablePred B] {w : W}

theorem condEvent_apply : condEvent A B w = transplication (ofProp (A w)) (ofProp (B w)) := rfl

/-- A conditional event is the restriction of a two-valued proposition. -/
theorem condEvent_eq_restrict : condEvent A B = Trivalent.restrict A fun w ↦ ofProp (B w) := rfl

@[simp] theorem condEvent_eq_true_iff : condEvent A B w = .true ↔ A w ∧ B w := by
  simp [condEvent]

@[simp] theorem condEvent_eq_false_iff : condEvent A B w = .false ↔ A w ∧ ¬ B w := by
  simp [condEvent]

@[simp] theorem condEvent_eq_undefined_iff : condEvent A B w = .undefined ↔ ¬ A w := by
  simp [condEvent]

@[simp] theorem posExt_condEvent : posExt (condEvent A B) = {w | A w ∧ B w} := by
  ext w; simp

@[simp] theorem negExt_condEvent : negExt (condEvent A B) = {w | A w ∧ ¬ B w} := by
  ext w; simp

@[simp] theorem gapExt_condEvent : gapExt (condEvent A B) = {w | ¬ A w} := by
  ext w; simp

/-- Negating a conditional event negates its content and keeps its condition. -/
theorem compl_condEvent : (condEvent A B)ᶜ = condEvent A (fun w ↦ ¬ B w) :=
  funext fun _ ↦ eq_of_eq_undefined_iff_of_eq_true_iff (by simp) (by simp)

theorem isBivalent_condEvent_iff : IsBivalent (condEvent A B) ↔ ∀ w, A w := by
  simp [isBivalent_iff_forall_ne_undefined]

/-- At every world a conditional event *B | A* is either undefined or has the classical value of
*B*, so it never carries more information than *B*. -/
theorem condEvent_kLE : condEvent A B w ≤ₖ ofProp (B w) := transplication_kLE _ _

/-- A proposition is at most as informative as a two-valued proposition *B* exactly when it is the
conditional event of *B* on the condition that it is defined. -/
theorem kLE_ofProp_iff_eq_condEvent {p : W → Trivalent} :
    p ≤ₖ (fun w ↦ ofProp (B w)) ↔ p = condEvent (p · ≠ .undefined) B := by
  refine ⟨fun h ↦ funext fun w ↦ ?_, fun h w ↦ ?_⟩
  · have := kLE_ofProp_iff.1 (h w)
    cases hp : p w <;> simp_all [condEvent]
  · rw [h]; exact condEvent_kLE

end

/-- Every trivalent proposition is the conditional event *B | A* in which *A* is the condition that
it is defined and *B* the condition that it is true. -/
theorem condEvent_ne_undefined_eq_true (p : W → Trivalent) :
    condEvent (p · ≠ .undefined) (p · = .true) = p := by
  funext w; cases h : p w <;> simp [condEvent, h]

/-- Two conditional events coincide exactly when they have the same condition and agree on it. -/
theorem condEvent_eq_condEvent_iff {A A' B B' : W → Prop} [DecidablePred A]
    [DecidablePred A'] [DecidablePred B] [DecidablePred B'] :
    condEvent A B = condEvent A' B' ↔
      {w | A w} = {w | A' w} ∧ {w | A w} ∩ {w | B w} = {w | A' w} ∩ {w | B' w} := by
  constructor
  · intro h
    have hgap := congrArg gapExt h
    have hpos := congrArg posExt h
    simp only [gapExt_condEvent, posExt_condEvent, Set.ext_iff, Set.mem_ofPred_eq] at hgap hpos
    exact ⟨Set.ext fun w ↦ not_iff_not.1 (hgap w), Set.ext fun w ↦ hpos w⟩
  · rintro ⟨hA, hAB⟩
    funext w
    have h₁ : A w ↔ A' w := Set.ext_iff.1 hA w
    have h₂ : A w ∧ B w ↔ A' w ∧ B' w := Set.ext_iff.1 hAB w
    exact eq_of_eq_undefined_iff_of_eq_true_iff (by simp [h₁]) (by simp [h₂])

end ConditionalEvent

end Trivalent
