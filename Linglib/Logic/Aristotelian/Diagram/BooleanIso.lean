module

public import Linglib.Core.Order.BooleanSubalgebra
public import Linglib.Logic.Aristotelian.Diagram.Basic

/-!
# Boolean isomorphisms of Aristotelian diagrams

A bijection between the corners of two Aristotelian diagrams is a *Boolean isomorphism* if it
extends to an order isomorphism of the Boolean closures. Every Boolean isomorphism is an
Aristotelian isomorphism, and the converse fails. A diagram is Boolean isomorphic to its image
under an injective homomorphism, and to the diagram of bitstrings that its minterms give.

## Main definitions

* `Aristotelian.BooleanIso`: Boolean isomorphisms.
* `Aristotelian.BooleanIso.toAristotelianIso`: a Boolean isomorphism is an Aristotelian one.
* `Aristotelian.BooleanIso.ofInjective`: a diagram is Boolean isomorphic to its image under an
  injective homomorphism.
* `Aristotelian.BooleanIso.ofMintermEqBot`: a bijection under which the same minterms vanish is a
  Boolean isomorphism.
* `Aristotelian.BooleanIso.toSetOfMinterms`: a diagram is Boolean isomorphic to a diagram of
  bitstrings.

## Implementation notes

The bitstring semantics is Boolean-algebra theory and lives in `Core/Order`. Demey and Smessaert's
partition induced by a fragment (2018, Definition 5; 2024, Definition 3) is `Finpartition.minterms`,
with anchor formulas `minterm`; their Lemma 3 is `disjoint_minterm` and `sup_minterm`, Lemma 4
`Finpartition.minterms_sumElim`, Lemma 6 `BooleanSubalgebra.minterm_le_or_le_compl`, Lemma 7
`BooleanSubalgebra.le_iff_forall_mem_minterms`, Lemma 9 `BooleanSubalgebra.isAtom_iff_mem_minterms`,
and the bitstring semantics of Theorem 1 `BooleanSubalgebra.toSetOfMinterms`, with
`BooleanSubalgebra.card_closure`. They number the minterms and write a set of them as a string of
bits; `toSetOfMinterms` keeps the set. Their Theorem 2 is `BooleanIso.toSetOfMinterms` coerced to an
Aristotelian isomorphism, the route of their proof.

## References

* [demey-smessaert-2018]
* [demey-smessaert-2024]
-/

@[expose] public section

namespace Aristotelian

variable {ι ι' ι'' α α' α'' : Type*} [BooleanAlgebra α] [BooleanAlgebra α'] [BooleanAlgebra α'']
  {φ : ι → α} {φ' : ι' → α'} {φ'' : ι'' → α''}

open BooleanSubalgebra

/-! ### Boolean isomorphisms -/

/-- The `i`-th corner of a diagram, viewed inside its Boolean closure. -/
def corner (φ : ι → α) (i : ι) : closure (Set.range φ) :=
  ⟨φ i, subset_closure (Set.mem_range_self i)⟩

@[simp, norm_cast]
theorem coe_corner (φ : ι → α) (i : ι) : (corner φ i : α) = φ i := rfl

/-- A **Boolean isomorphism** is a corner bijection that extends to an order isomorphism of the
Boolean closures. -/
structure BooleanIso (φ : ι → α) (φ' : ι' → α') extends ι ≃ ι' where
  /-- The order isomorphism of Boolean closures extending the bijection. -/
  closureIso : closure (Set.range φ) ≃o closure (Set.range φ')
  /-- `closureIso` carries each corner to its image. -/
  closureIso_corner' (i : ι) : closureIso (corner φ i) = corner φ' (toEquiv i)

namespace BooleanIso

/-- A Boolean isomorphism is determined by its corner bijection: the corners generate the
closure, so the extension is unique. -/
theorem toEquiv_injective : Function.Injective (toEquiv : BooleanIso φ φ' → ι ≃ ι') := by
  rintro ⟨e, f, hf⟩ ⟨_, g, hg⟩ rfl
  obtain rfl : f = g := closure_hom_ext <| by
    rintro _ ⟨i, rfl⟩
    exact (hf i).trans (hg i).symm
  rfl

instance : EquivLike (BooleanIso φ φ') ι ι' where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toEquiv_injective (Equiv.coe_fn_injective h)

@[simp] theorem coe_fn_toEquiv (e : BooleanIso φ φ') : (e.toEquiv : ι → ι') = e := rfl

@[ext]
theorem ext {e e' : BooleanIso φ φ'} (h : ∀ i, e i = e' i) : e = e' := DFunLike.ext _ _ h

@[simp] theorem closureIso_corner (e : BooleanIso φ φ') (i : ι) :
    e.closureIso (corner φ i) = corner φ' (e i) :=
  e.closureIso_corner' i

@[simp] theorem coe_closureIso_corner (e : BooleanIso φ φ') (i : ι) :
    (e.closureIso (corner φ i) : α') = φ' (e i) :=
  congrArg Subtype.val (e.closureIso_corner i)

/-- The identity Boolean isomorphism. -/
@[refl] protected def refl (φ : ι → α) : BooleanIso φ φ where
  toEquiv := .refl ι
  closureIso := .refl _
  closureIso_corner' _ := rfl

/-- The inverse Boolean isomorphism. -/
@[symm] protected def symm (e : BooleanIso φ φ') : BooleanIso φ' φ where
  toEquiv := e.toEquiv.symm
  closureIso := e.closureIso.symm
  closureIso_corner' i := by
    rw [OrderIso.symm_apply_eq, e.closureIso_corner', Equiv.apply_symm_apply]

/-- Composition of Boolean isomorphisms. -/
@[trans] protected def trans (e : BooleanIso φ φ') (e' : BooleanIso φ' φ'') : BooleanIso φ φ'' where
  toEquiv := e.toEquiv.trans e'.toEquiv
  closureIso := e.closureIso.trans e'.closureIso
  closureIso_corner' i := by
    rw [OrderIso.trans_apply, e.closureIso_corner', e'.closureIso_corner']
    rfl

/-- A diagram is Boolean isomorphic to its image along an injective homomorphism. -/
noncomputable def ofInjective (g : BoundedLatticeHom α α') (hg : Function.Injective g) :
    BooleanIso φ (g ∘ φ) where
  toEquiv := .refl ι
  closureIso := (orderIsoMapOfInjective _ hg).trans <|
    Set.orderIsoOfEq _ _ (by rw [map_closure, ← Set.range_comp])
  closureIso_corner' _ := rfl

/-- A diagram of sets of types is Boolean isomorphic to its preimage along a surjection onto the
types, such as the map sending each model of a logic to its type. -/
noncomputable def ofSurjective {X T : Type*} [Fintype T] [DecidableEq T] {φ : ι → Finset T}
    (t : X → T) (ht : Function.Surjective t) : BooleanIso φ fun i ↦ t ⁻¹' ↑(φ i) :=
  ofInjective (φ := φ) ((CompleteLatticeHom.setPreimage t).toBoundedLatticeHom.comp
    (Fintype.finsetOrderIsoSet (α := T)).toBoundedLatticeHom)
    ((Set.preimage_injective.2 ht).comp Finset.coe_injective)

/-- A corner bijection is a Boolean isomorphism when the minterms of the two diagrams, matched
along it, vanish together. -/
noncomputable def ofMintermEqBot [Fintype ι] [DecidableEq ι] [DecidableEq α] [DecidableEq α']
    (e : ι ≃ ι') (h : ∀ σ, minterm φ σ = ⊥ ↔ minterm (φ' ∘ e) σ = ⊥) : BooleanIso φ φ' where
  toEquiv := e
  closureIso := (closureOrderIsoOfMintermEqBot h).trans <|
    Set.orderIsoOfEq _ _ (by rw [e.surjective.range_comp])
  closureIso_corner' i :=
    Subtype.ext (congrArg Subtype.val (closureOrderIsoOfMintermEqBot_apply h i) :)

/-- Every Boolean isomorphism is an Aristotelian isomorphism ([demey-smessaert-2018] Lemma 1). -/
def toAristotelianIso (e : BooleanIso φ φ') : AristotelianIso φ φ' where
  toEquiv := e.toEquiv
  map_disjoint' {i j} := by
    change Disjoint (φ' (e i)) (φ' (e j)) ↔ _
    rw [← e.coe_closureIso_corner i, ← e.coe_closureIso_corner j, disjoint_coe,
      disjoint_map_orderIso_iff]
    exact disjoint_coe.symm
  map_codisjoint' {i j} := by
    change Codisjoint (φ' (e i)) (φ' (e j)) ↔ _
    rw [← e.coe_closureIso_corner i, ← e.coe_closureIso_corner j, codisjoint_coe,
      codisjoint_map_orderIso_iff]
    exact codisjoint_coe.symm
  map_le' {i j} := by
    change φ' (e i) ≤ φ' (e j) ↔ _
    rw [← e.coe_closureIso_corner i, ← e.coe_closureIso_corner j, Subtype.coe_le_coe,
      e.closureIso.le_iff_le]
    exact Subtype.coe_le_coe.symm

/-- Forget a Boolean isomorphism down to its underlying Aristotelian isomorphism. -/
instance : CoeOut (BooleanIso φ φ') (AristotelianIso φ φ') := ⟨toAristotelianIso⟩

variable [Fintype ι] [DecidableEq ι] [DecidableEq α] in
variable (φ) in
/-- The bitstring semantics carries a diagram to a Boolean isomorphic diagram of bitstrings, the
sets of minterms below its corners ([demey-smessaert-2018] Theorem 1). -/
noncomputable def toSetOfMinterms :
    BooleanIso φ fun i ↦ BooleanSubalgebra.toSetOfMinterms φ (corner φ i) :=
  (ofInjective (φ := corner φ) (closure (Set.range φ)).subtype
    (closure (Set.range φ)).subtype_injective).symm.trans <|
    ofInjective (φ := corner φ) (BooleanSubalgebra.toSetOfMinterms φ).toBoundedLatticeHom
      (BooleanSubalgebra.toSetOfMinterms φ).injective

end BooleanIso

end Aristotelian
