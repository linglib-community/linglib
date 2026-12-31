module

public import Linglib.Semantics.Polarity.Strawson
public import Mathlib.Order.Interval.Set.Basic

/-!
# The *since*-construction

The *since*-construction is illustrated by *it has been five years since Ann smoked*. With von
Fintel's meaning it presupposes that Ann smoked at the time five years before the evaluation time,
and asserts that Ann has not smoked since.

## Main definitions

* `Tense.since`: the *since*-construction over a measure phrase and a clause.

## Main results

* `Tense.since_eq_true_iff_isGreatest`: the construction is true if the time five years ago is the
  last one at which the clause held.
* `Tense.strawsonAntiAdditive_since`: the construction is Strawson anti-additive in its clause.
* `Tense.not_antitone_posExt_since`: it is not classically downward entailing.

## Implementation notes

The measure phrase is a function `ago` on times, sending the evaluation time to the time the measure
before it. Nothing requires `ago t ≤ t`, and the results that need it say so. Iatridou, who names
the construction, has the clause describe an event presupposed to exist and to be unique, and the
sentence assert the size of the span back to it.

## References

* [von-fintel-1999]
* [iatridou-2014]
-/

@[expose] public section

namespace Tense

open Presupposition Trivalent

section Since

variable {T : Type*} [LinearOrder T] {ago : T → T} {p : Set T} {t : T}

open Classical in
/-- *It has been five years **since** p* presupposes that `p` held at the time `ago t` five years
before the evaluation time `t` and asserts that it has not held since ([von-fintel-1999]). -/
noncomputable def since (ago : T → T) (p : Set T) : T → Trivalent :=
  Trivalent.condEvent (fun t ↦ ago t ∈ p) (fun t ↦ Disjoint (Set.Ioc (ago t) t) p)

@[simp] theorem since_eq_undefined_iff : since ago p t = .undefined ↔ ago t ∉ p := by
  simp [since]

@[simp] theorem since_eq_true_iff :
    since ago p t = .true ↔ ago t ∈ p ∧ Disjoint (Set.Ioc (ago t) t) p := by
  simp [since]

@[simp] theorem since_eq_false_iff :
    since ago p t = .false ↔ ago t ∈ p ∧ ¬ Disjoint (Set.Ioc (ago t) t) p := by
  simp [since]

/-- *It has been five years since p* is true if and only if the time five years ago is the last time
up to now at which `p` held. -/
theorem since_eq_true_iff_isGreatest (h : ago t ≤ t) :
    since ago p t = .true ↔ IsGreatest (p ∩ Set.Iic t) (ago t) := by
  rw [since_eq_true_iff]
  refine and_congr ⟨fun hp ↦ ⟨hp, h⟩, fun hp ↦ hp.1⟩ ⟨fun H u hu ↦ ?_, fun H ↦ ?_⟩
  · exact not_lt.1 fun hlt ↦ Set.disjoint_left.1 H ⟨hlt, hu.2⟩ hu.1
  · exact Set.disjoint_left.2 fun u hu hup ↦ (H ⟨hup, hu.2⟩).not_gt hu.1

variable (ago)

open Classical in
/-- The *since*-construction is Strawson anti-additive in its clause. -/
theorem strawsonAntiAdditive_since : StrawsonAntiAdditive (since ago) :=
  .condEvent (a := fun p t ↦ Disjoint (Set.Ioc (ago t) t) p)
    fun _ _ ↦ funext fun _ ↦ propext Set.disjoint_union_right

theorem not_antitone_posExt_since [Nonempty T] :
    ¬ Antitone fun p : Set T ↦ Trivalent.posExt (since ago p) :=
  let ⟨t⟩ := ‹Nonempty T›
  not_antitone_posExt (p := ∅) (q := {ago t}) (w := t) (Set.empty_subset _) (by simp) (by simp)

variable {ago}

theorem not_strawsonMonotone_since (h : ago t < t) : ¬ StrawsonMonotone (since ago) :=
  not_strawsonMonotone (p := {ago t}) (q := .univ) (w := t) (Set.subset_univ _) (by simp)
    (by simp [Set.Ioc_eq_empty_iff, h])

/-- The *since*-construction is Strawson upward entailing only when the span it speaks of is
always empty. *It's been five years since I saw an eagle* does not Strawson-entail *it's been five
years since I saw a bird*, defined and false when a sparrow was seen since. -/
theorem strawsonMonotone_since_iff : StrawsonMonotone (since ago) ↔ ∀ t, t ≤ ago t :=
  ⟨fun h _ ↦ not_lt.1 fun hlt ↦ not_strawsonMonotone_since hlt h, fun h ↦
    strawsonMonotone_iff_strawsonEntails.2 fun _ _ hpq t hp _ ↦ by
    rw [since_eq_true_iff] at hp ⊢
    exact ⟨hpq hp.1, by simp [Set.Ioc_eq_empty (h t).not_gt]⟩⟩

end Since

/-! ### Strength of negation -/

open Negation

/-- A time line and the shift back to the reference time of *since*. -/
structure Ago where
  /-- The times. -/
  T : Type
  /-- The times are linearly ordered. -/
  [ord : LinearOrder T]
  /-- The shift back. -/
  ago : T → T

attribute [instance] Ago.ord

/-- Temporal *since*, as a function of its clause. -/
noncomputable abbrev sinceTemporal (p : Ago) : Set p.T → p.T → Trivalent := since p.ago

theorem not_strawsonMonotone_sinceTemporal : ¬ ∀ p, StrawsonMonotone (sinceTemporal p) :=
  not_forall.2 ⟨⟨ℤ, (· - 5)⟩, not_strawsonMonotone_since (t := 0) (by simp)⟩

/-- Temporal *since* is anti-additive if its presupposition is granted. -/
theorem strawsonAntiAdditive_sinceTemporal : ∀ p, StrawsonAntiAdditive (sinceTemporal p) :=
  fun p ↦ strawsonAntiAdditive_since p.ago

theorem strawsonAntitone_sinceTemporal : ∀ p, StrawsonAntitone (sinceTemporal p) :=
  fun p ↦ (strawsonAntiAdditive_sinceTemporal p).strawsonAntitone

/-- Temporal *since* is not monotone decreasing if its presupposition is counted. -/
theorem not_hasStrength_sinceTemporal :
    ¬ ∀ p, HasStrength (fun x ↦ Trivalent.posExt (sinceTemporal p x)) .monotoneDecreasing := fun h ↦
  not_antitone_posExt_since _ (h ⟨ℤ, (· - 5)⟩)

end Tense
