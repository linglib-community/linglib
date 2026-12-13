/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Absolute continuity on a countable type

On a countable type every set is a countable union of singletons, so `μ ≪ ν` is checked on
singletons: the `≪` counterpart of `MeasureTheory.Measure.ext_iff_singleton`.
`[UPSTREAM]` candidate for `Mathlib/MeasureTheory/Measure/AbsolutelyContinuous.lean`.

## Main results

* `MeasureTheory.Measure.absolutelyContinuous_iff_singleton`: on a countable type, `μ ≪ ν` exactly
  when every singleton that is `ν`-null is `μ`-null.
-/

public section

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [Countable α] {μ ν : Measure α}

/-- A measure on a countable space is absolutely continuous with respect to another if every
singleton that is null for the second is null for the first. -/
theorem absolutelyContinuous_of_singleton (h : ∀ a, ν {a} = 0 → μ {a} = 0) : μ ≪ ν := fun s hs ↦
  (measure_null_iff_singleton s.to_countable).2 fun a ha ↦
    h a ((measure_null_iff_singleton s.to_countable).1 hs a ha)

/-- A measure on a countable space is absolutely continuous with respect to another if and only
if every singleton that is null for the second is null for the first. -/
theorem absolutelyContinuous_iff_singleton : μ ≪ ν ↔ ∀ a, ν {a} = 0 → μ {a} = 0 :=
  ⟨fun h _ ha ↦ h ha, absolutelyContinuous_of_singleton⟩

end MeasureTheory.Measure
