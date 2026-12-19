/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins

[UPSTREAM] candidate: `Mathlib.GroupTheory.Congruence.Basic`, beside `Con.prod`.
-/
module

public import Linglib.Core.GroupTheory.Congruence.Hom
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Basic.Finite.Prod
public import Mathlib.GroupTheory.Congruence.Hom

/-!
# The quotient by a meet of congruences

The kernel of the pairing `x ↦ (f x, g x)` of two homomorphisms is the meet of their kernels. For
the quotient maps of two congruences `c` and `d` this says that the homomorphism from the quotient
by `c ⊓ d` to the product of the quotients by `c` and by `d`, sending the class of `x` to the pair
of its classes, is injective. In particular `c ⊓ d` has finite index when `c` and `d` do.

## Main definitions

* `Con.quotientInfToProdMulHom c d`, `Con.quotientInfToProd c d`: the homomorphism from the
  quotient by `c ⊓ d` to the product of the quotients by `c` and by `d`, for magmas and for
  monoids.

## Main results

* `Con.ker_prodMulHom`, `Con.ker_prod`: the kernel of a paired homomorphism is the meet of the
  kernels.
* `Con.quotientInfToProdMulHom_injective`, `Con.quotientInfToProd_injective`: the homomorphism
  from the quotient by a meet to the product of the quotients is injective.
-/

@[expose] public section

open Function

namespace Con

section Mul

variable {M N N' : Type*} [Mul M] [Mul N] [Mul N']

/-- The kernel of a paired homomorphism is the meet of the kernels. -/
@[to_additive ker_prodAddHom /-- The kernel of a paired homomorphism is the meet of the
kernels. -/]
theorem ker_prodMulHom (f : M →ₙ* N) (g : M →ₙ* N') : ker (f.prod g) = ker f ⊓ ker g :=
  ext fun _ _ ↦ Prod.ext_iff

variable (c d : Con M)

@[to_additive ker_mkAddHom_prod]
theorem ker_mkMulHom_prod : ker (c.mkMulHom.prod d.mkMulHom) = c ⊓ d := by
  rw [ker_prodMulHom, ker_mkMulHom_eq, ker_mkMulHom_eq]

/-- The homomorphism from the quotient of a magma by `c ⊓ d` to the product of its quotients by
`c` and by `d`. -/
@[to_additive quotientInfToProdAddHom /-- The homomorphism from the quotient of an additive magma
by `c ⊓ d` to the product of its quotients by `c` and by `d`. -/]
def quotientInfToProdMulHom : (c ⊓ d).Quotient →ₙ* c.Quotient × d.Quotient :=
  (c ⊓ d).liftMulHom (c.mkMulHom.prod d.mkMulHom) (ker_mkMulHom_prod c d).ge

@[to_additive (attr := simp) quotientInfToProdAddHom_coe]
theorem quotientInfToProdMulHom_coe (x : M) :
    quotientInfToProdMulHom c d x = ((x : c.Quotient), (x : d.Quotient)) :=
  rfl

/-- The quotient by a meet of two congruences embeds in the product of the two quotients. -/
@[to_additive quotientInfToProdAddHom_injective /-- The quotient by a meet of two additive
congruences embeds in the product of the two quotients. -/]
theorem quotientInfToProdMulHom_injective : Injective (quotientInfToProdMulHom c d) :=
  liftMulHom_injective_iff.2 (ker_mkMulHom_prod c d).symm

/-- The meet of two congruences of finite index has finite index. -/
@[to_additive /-- The meet of two additive congruences of finite index has finite index. -/]
instance finite_quotient_inf [Finite c.Quotient] [Finite d.Quotient] : Finite (c ⊓ d).Quotient :=
  .of_injective _ (quotientInfToProdMulHom_injective c d)

end Mul

section MulOneClass

variable {M N N' : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass N']

/-- The kernel of a paired monoid homomorphism is the meet of the kernels. -/
@[to_additive ker_prod /-- The kernel of a paired additive monoid homomorphism is the meet of
the kernels. -/]
theorem ker_prod (f : M →* N) (g : M →* N') : ker (f.prod g) = ker f ⊓ ker g :=
  ext fun _ _ ↦ Prod.ext_iff

variable (c d : Con M)

@[to_additive ker_mk'_prod]
theorem ker_mk'_prod : ker (c.mk'.prod d.mk') = c ⊓ d := by
  rw [ker_prod, mk'_ker, mk'_ker]

/-- The homomorphism from the quotient of a monoid by `c ⊓ d` to the product of its quotients by
`c` and by `d`. -/
@[to_additive quotientInfToProd /-- The homomorphism from the quotient of an additive monoid by
`c ⊓ d` to the product of its quotients by `c` and by `d`. -/]
def quotientInfToProd : (c ⊓ d).Quotient →* c.Quotient × d.Quotient :=
  (c ⊓ d).lift (c.mk'.prod d.mk') (ker_mk'_prod c d).ge

@[to_additive (attr := simp) quotientInfToProd_coe]
theorem quotientInfToProd_coe (x : M) :
    quotientInfToProd c d x = ((x : c.Quotient), (x : d.Quotient)) :=
  rfl

@[to_additive quotientInfToProd_injective]
theorem quotientInfToProd_injective : Injective (quotientInfToProd c d) :=
  quotientInfToProdMulHom_injective c d

end MulOneClass

end Con
