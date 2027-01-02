/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.WithOne.Defs

/-!
# Adjoining a unit to a commutative magma

The multiplication of `WithOne M` is commutative when that of `M` is, whether or not it is
associative.

[UPSTREAM] candidate for `Mathlib/Algebra/Group/WithOne/Defs.lean`.
-/

@[expose] public section

namespace WithOne

variable {M : Type*}

instance instCommMagma [CommMagma M] : CommMagma (WithOne M) where
  mul_comm a b := by
    induction a using WithOne.cases_on <;> induction b using WithOne.cases_on <;>
      simp [← WithOne.coe_mul, mul_comm]

end WithOne
