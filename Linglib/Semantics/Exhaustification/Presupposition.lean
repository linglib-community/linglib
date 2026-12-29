/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Semantics.Exhaustification.Basic
public import Linglib.Semantics.Presupposition.Strengthening

/-!
# Exhaustification and Maximize Presupposition

Bobaljik and Sauerland derive the persons with an exhaustivity operator in place of Maximize
Presupposition, and observe that against a single strictly stronger alternative the two have the
same effect. We prove this for the strengthening of a presupposition, which consists of the worlds
`w` such that Maximize Presupposition holds in the context `{w}`.

## Main results

* `Presupposition.strengthen_eq_exh_inter_Iio`: strengthening is exhaustification against the
  strictly stronger alternatives.
* `Presupposition.strengthen_eq_exh`: strengthening is exhaustification if every alternative
  presupposition is comparable with that of the sentence.

## References

* [heim-1991]
* [bobaljik-sauerland-2023]
-/

@[expose] public section

namespace Presupposition

open Exhaustification

variable {S W : Type*} {alts : S → Set S} {content : S → Set W} {φ : S}

/-- The strengthening of a presupposition is its exhaustification against the strictly stronger
presuppositions of the alternatives. -/
theorem strengthen_eq_exh_inter_Iio :
    strengthen alts content φ = exh (content '' alts φ ∩ Set.Iio (content φ)) (content φ) := by
  ext w
  rw [mem_strengthen_iff, mem_exh_inter_Iio, Set.forall_mem_image]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ imp_not_comm

/-- If the presupposition of every alternative is comparable with that of `φ`, then strengthening is
exhaustification. -/
theorem strengthen_eq_exh (h : ∀ ψ ∈ alts φ, content ψ ⊆ content φ ∨ content φ ⊆ content ψ) :
    strengthen alts content φ = exh (content '' alts φ) (content φ) :=
  strengthen_eq_exh_inter_Iio.trans (exh_inter_Iio_eq_exh (Set.forall_mem_image.2 h))

end Presupposition
