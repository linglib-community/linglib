/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Order.Comparable
public import Mathlib.SetTheory.Cardinal.Finite
public import Linglib.Core.Order.Setoid.Basic

/-!
# Gender

The genders of a language are classes of nouns that take the same agreements. Agreement is a map
`agr : N → T → F` giving the form each target in `T` shows with each noun, and two nouns are in one
agreement class when every target shows the same form with both. There is no universal inventory of
genders as there is of person and number values, so a language file declares its own type of
genders. The agreement classes of the nouns are the genders assigned to them when agreement
depends on the gender alone and distinguishes every two genders.

One target may distinguish fewer genders than all targets together. The adjectives of Romanian
distinguish two genders in the singular and two in the plural, and three in the two numbers
together. The partitions of the genders by the forms of two numbers may be equal, as in French,
the singular's may be strictly finer, as in German, or neither may refine the other, as in
Romanian and Lak. A strictly finer plural would distinguish more genders than the singular, which
Greenberg's thirty-seventh universal excludes.

## Main definitions

* `Gender.agreementClasses`: the partition of the nouns by their agreements.
* `Gender.Parallel`, `Gender.Convergent`, `Gender.Crossed`: the partitions of the genders by the
  forms of two numbers are equal, the first is strictly finer, or they are incomparable.

## Main results

* `Gender.agreementClasses_comp`: the agreement classes are the genders assigned to the nouns
  when agreement distinguishes every two genders.
* `Gender.Convergent.card_range_lt`: a convergent second number distinguishes strictly fewer
  genders.

## Implementation notes

The index `T` is a target category, a morphosyntactic form, or a pair of the two. That agreement
distinguishes every two genders is `Function.Injective agr`, and the forms a target `t` shows are
`Set.range (agr · t)`, which Corbett calls its target genders.

## TODO

Subgenders, inquorate genders, and overdifferentiated targets, which separate the genders of a
language from its agreement classes, are not defined.

## References

* [corbett-1991]
* [greenberg-1963]
* [hockett-1958]
* [zaliznjak-1964]
-/

@[expose] public section

namespace Gender

variable {N T F : Type*}

/-- Two nouns are in one agreement class when every target shows the same form with both. -/
abbrev agreementClasses (agr : N → T → F) : Setoid N := Setoid.ker agr

/-- The agreement classes are the coarsest partition finer than the partition of the nouns by each
target. -/
theorem agreementClasses_eq_iInf (agr : N → T → F) :
    agreementClasses agr = ⨅ t, Setoid.ker (agr · t) :=
  Setoid.ext fun _ _ ↦ by rw [iInf, Setoid.sInf_iff, Set.forall_mem_range]; exact funext_iff

/-- When agreement distinguishes every two genders, the agreement classes are the genders assigned
to the nouns. -/
theorem agreementClasses_comp {G : Type*} {agr : G → T → F} (h : Function.Injective agr)
    (assign : N → G) : agreementClasses (agr ∘ assign) = Setoid.ker assign :=
  Setoid.ext fun _ _ ↦ h.eq_iff

section NumberMap

variable {G F' : Type*} {sg : G → F} {pl : G → F'}

/-- Two numbers are parallel when their forms partition the genders alike. -/
def Parallel (sg : G → F) (pl : G → F') : Prop := Setoid.ker sg = Setoid.ker pl

/-- Two numbers are convergent when the forms of the first partition the genders strictly more
finely. -/
def Convergent (sg : G → F) (pl : G → F') : Prop := Setoid.ker sg < Setoid.ker pl

/-- Two numbers are crossed when neither partition of the genders refines the other. -/
def Crossed (sg : G → F) (pl : G → F') : Prop :=
  IncompRel (· ≤ ·) (Setoid.ker sg) (Setoid.ker pl)

theorem convergent_or_parallel_or_convergent_or_crossed (sg : G → F) (pl : G → F') :
    Convergent sg pl ∨ Parallel sg pl ∨ Convergent pl sg ∨ Crossed sg pl :=
  lt_or_eq_or_gt_or_incompRel _ _

/-- A convergent second number distinguishes strictly fewer genders. -/
theorem Convergent.card_range_lt [Finite G] (h : Convergent sg pl) :
    Nat.card (Set.range pl) < Nat.card (Set.range sg) := by
  rw [← Nat.card_congr (Setoid.quotientKerEquivRange pl),
    ← Nat.card_congr (Setoid.quotientKerEquivRange sg)]
  exact Setoid.card_quotient_strictAnti h

variable [Fintype G] [DecidableEq F] [DecidableEq F']

instance : Decidable (Parallel sg pl) := inferInstanceAs (Decidable (Setoid.ker sg = Setoid.ker pl))

instance : Decidable (Convergent sg pl) := decidable_of_iff _ lt_iff_le_not_ge.symm

instance : Decidable (Crossed sg pl) :=
  inferInstanceAs (Decidable (¬ Setoid.ker sg ≤ Setoid.ker pl ∧ ¬ Setoid.ker pl ≤ Setoid.ker sg))

end NumberMap

end Gender
