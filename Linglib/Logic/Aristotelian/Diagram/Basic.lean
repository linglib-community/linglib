module

public import Linglib.Logic.Aristotelian.Basic

/-!
# Aristotelian diagrams and their isomorphisms

An *Aristotelian diagram*, such as the square of opposition, is an indexed family `φ : ι → α` in a
Boolean algebra. A bijection of corners is an *Aristotelian isomorphism* if it preserves and
reflects the Aristotelian relations.

The relations are binary, and they are determined by which pairs of *literals* are disjoint, a
literal being a corner or its complement. An Aristotelian isomorphism is therefore a bijection
that preserves and reflects disjointness of literals.

## Main definitions

* `Aristotelian.AristotelianIso`: Aristotelian isomorphisms.
* `Aristotelian.literal`: an element or its complement, according to a polarity.
* `Aristotelian.AristotelianIso.ofDisjointLiteral`: the Aristotelian isomorphism of a bijection
  that preserves and reflects disjointness of literals.

## Main results

* `Aristotelian.AristotelianIso.disjoint_literal_iff`: an Aristotelian isomorphism preserves and
  reflects disjointness of literals.

## Implementation notes

The family `φ : ι → α` stands in for the papers' set `F ⊆ α`, and a corner bijection is a bijection
of index types. `AristotelianIso` asks for `Disjoint`, `Codisjoint`, and `≤` to be preserved and
reflected, which is to say disjointness of any two literals. On injective families this is the
papers' definition by the four relations (`AristotelianIso.mk'`). Asking for `<` in place of `≤`
would let an isomorphism send two copies of one corner to two unconnected corners, and the
consistency of a polarity assignment would not be preserved.

## References

* [demey-smessaert-2018]
* [demey-smessaert-2024]
* [deklerck-vignero-demey-2024]
-/

@[expose] public section

namespace Aristotelian

variable {ι ι' ι'' α α' α'' : Type*} [BooleanAlgebra α] [BooleanAlgebra α'] [BooleanAlgebra α'']
  {φ : ι → α} {φ' : ι' → α'} {φ'' : ι'' → α''}

/-- An **Aristotelian isomorphism** is a corner bijection preserving and reflecting `Disjoint`,
`Codisjoint`, and `≤`, and hence the four Aristotelian relations (`map_isCompl` and
siblings). -/
structure AristotelianIso (φ : ι → α) (φ' : ι' → α') extends ι ≃ ι' where
  /-- Joint inconsistency (`⊓ = ⊥`) is preserved and reflected. -/
  map_disjoint' {i j : ι} : Disjoint (φ' (toEquiv i)) (φ' (toEquiv j)) ↔ Disjoint (φ i) (φ j)
  /-- Joint exhaustiveness (`⊔ = ⊤`) is preserved and reflected. -/
  map_codisjoint' {i j : ι} :
    Codisjoint (φ' (toEquiv i)) (φ' (toEquiv j)) ↔ Codisjoint (φ i) (φ j)
  /-- Entailment is preserved and reflected. -/
  map_le' {i j : ι} : φ' (toEquiv i) ≤ φ' (toEquiv j) ↔ φ i ≤ φ j

namespace AristotelianIso

theorem toEquiv_injective : Function.Injective (toEquiv : AristotelianIso φ φ' → ι ≃ ι')
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

instance : EquivLike (AristotelianIso φ φ') ι ι' where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := toEquiv_injective (Equiv.coe_fn_injective h)

@[simp] theorem coe_fn_toEquiv (e : AristotelianIso φ φ') : (e.toEquiv : ι → ι') = e := rfl

@[ext]
theorem ext {e e' : AristotelianIso φ φ'} (h : ∀ i, e i = e' i) : e = e' := DFunLike.ext _ _ h

variable (e : AristotelianIso φ φ') {i j : ι}

@[simp] theorem map_disjoint : Disjoint (φ' (e i)) (φ' (e j)) ↔ Disjoint (φ i) (φ j) :=
  e.map_disjoint'

@[simp] theorem map_codisjoint : Codisjoint (φ' (e i)) (φ' (e j)) ↔ Codisjoint (φ i) (φ j) :=
  e.map_codisjoint'

@[simp] theorem map_le : φ' (e i) ≤ φ' (e j) ↔ φ i ≤ φ j := e.map_le'

@[simp] theorem map_lt : φ' (e i) < φ' (e j) ↔ φ i < φ j := by
  simp only [lt_iff_le_not_ge, map_le]

@[simp] theorem map_isCompl : IsCompl (φ' (e i)) (φ' (e j)) ↔ IsCompl (φ i) (φ j) := by
  simp only [isCompl_iff, map_disjoint, map_codisjoint]

@[simp] theorem map_isContrary : IsContrary (φ' (e i)) (φ' (e j)) ↔ IsContrary (φ i) (φ j) := by
  simp only [isContrary_iff, map_disjoint, map_codisjoint]

@[simp] theorem map_isSubcontrary :
    IsSubcontrary (φ' (e i)) (φ' (e j)) ↔ IsSubcontrary (φ i) (φ j) := by
  simp only [isSubcontrary_iff, map_disjoint, map_codisjoint]

/-- An Aristotelian isomorphism of injective families from a bijection preserving and reflecting
the four Aristotelian relations, as [demey-smessaert-2018] and [demey-smessaert-2024] define
it. -/
def mk' (hφ : Function.Injective φ) (hφ' : Function.Injective φ') (e : ι ≃ ι')
    (hc : ∀ {i j}, IsCompl (φ' (e i)) (φ' (e j)) ↔ IsCompl (φ i) (φ j))
    (hC : ∀ {i j}, IsContrary (φ' (e i)) (φ' (e j)) ↔ IsContrary (φ i) (φ j))
    (hS : ∀ {i j}, IsSubcontrary (φ' (e i)) (φ' (e j)) ↔ IsSubcontrary (φ i) (φ j))
    (hL : ∀ {i j}, φ' (e i) < φ' (e j) ↔ φ i < φ j) : AristotelianIso φ φ' where
  toEquiv := e
  map_disjoint' := by
    simp only [disjoint_iff_isCompl_or_isContrary]
    exact or_congr hc hC
  map_codisjoint' := by
    simp only [codisjoint_iff_isCompl_or_isSubcontrary]
    exact or_congr hc hS
  map_le' := by
    simp only [le_iff_lt_or_eq]
    exact or_congr hL ((hφ'.eq_iff.trans e.injective.eq_iff).trans hφ.eq_iff.symm)

/-- The identity Aristotelian isomorphism. -/
@[refl] protected def refl (φ : ι → α) : AristotelianIso φ φ where
  toEquiv := .refl ι
  map_disjoint' := .rfl
  map_codisjoint' := .rfl
  map_le' := .rfl

/-- The inverse Aristotelian isomorphism. -/
@[symm] protected def symm : AristotelianIso φ' φ where
  toEquiv := e.toEquiv.symm
  map_disjoint' {i j} := by
    rw [← e.map_disjoint', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_codisjoint' {i j} := by
    rw [← e.map_codisjoint', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_le' {i j} := by rw [← e.map_le', Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Composition of Aristotelian isomorphisms. -/
@[trans] protected def trans (e' : AristotelianIso φ' φ'') : AristotelianIso φ φ'' where
  toEquiv := e.toEquiv.trans e'.toEquiv
  map_disjoint' := e'.map_disjoint'.trans e.map_disjoint'
  map_codisjoint' := e'.map_codisjoint'.trans e.map_codisjoint'
  map_le' := e'.map_le'.trans e.map_le'

@[simp] theorem refl_apply (i : ι) : AristotelianIso.refl φ i = i := rfl

@[simp] theorem trans_apply (e' : AristotelianIso φ' φ'') (i : ι) : e.trans e' i = e' (e i) := rfl

@[simp] theorem symm_apply_apply (i : ι) : e.symm (e i) = i := e.toEquiv.symm_apply_apply i

@[simp] theorem apply_symm_apply (i : ι') : e (e.symm i) = i := e.toEquiv.apply_symm_apply i

end AristotelianIso

/-! ### Literals -/

section Literal

/-- The literal of `x` at a polarity: `x` itself where the polarity is true, its complement where
it is false. -/
def literal (x : α) (b : Bool) : α := if b then x else xᶜ

@[simp] theorem literal_true (x : α) : literal x true = x := rfl

@[simp] theorem literal_false (x : α) : literal x false = xᶜ := rfl

theorem disjoint_literal_of_ne {x : α} {a b : Bool} (h : a ≠ b) :
    Disjoint (literal x a) (literal x b) := by
  cases a <;> cases b <;> simp_all [disjoint_compl_left, disjoint_compl_right]

/-- A literal lies below another iff it is disjoint from the opposite one. -/
theorem literal_le_literal_iff_disjoint {x y : α} {a b : Bool} :
    literal x a ≤ literal y b ↔ Disjoint (literal x a) (literal y !b) := by
  cases b <;> simp only [literal_true, literal_false, Bool.not_true, Bool.not_false,
    le_compl_iff_disjoint_right, disjoint_compl_right_iff]

namespace AristotelianIso

/-- An Aristotelian isomorphism from a corner bijection preserving and reflecting disjointness of
literals, which is what preserving `Disjoint`, `Codisjoint`, and `≤` amounts to
(`disjoint_literal_iff`). -/
def ofDisjointLiteral (e : ι ≃ ι')
    (h : ∀ a b i j, Disjoint (literal (φ' (e i)) a) (literal (φ' (e j)) b) ↔
      Disjoint (literal (φ i) a) (literal (φ j) b)) : AristotelianIso φ φ' where
  toEquiv := e
  map_disjoint' {i j} := by simpa only [literal_true] using h true true i j
  map_codisjoint' {i j} := by
    simpa only [literal_false, disjoint_compl_left_iff, ← codisjoint_iff_compl_le_left] using
      h false false i j
  map_le' {i j} := by
    simpa only [literal_true, literal_false, disjoint_compl_right_iff] using h true false i j

/-- An Aristotelian isomorphism preserves and reflects disjointness of literals. -/
theorem disjoint_literal_iff (e : AristotelianIso φ φ') (a b : Bool) (i j : ι) :
    Disjoint (literal (φ' (e i)) a) (literal (φ' (e j)) b) ↔
      Disjoint (literal (φ i) a) (literal (φ j) b) := by
  cases a <;> cases b <;>
    simp only [literal_true, literal_false, disjoint_compl_left_iff, disjoint_compl_right_iff,
      ← codisjoint_iff_compl_le_left, e.map_disjoint, e.map_codisjoint, e.map_le]

/-- An Aristotelian isomorphism preserves and reflects entailment between literals. -/
theorem literal_le_literal_iff (e : AristotelianIso φ φ') (a b : Bool) (i j : ι) :
    literal (φ' (e i)) a ≤ literal (φ' (e j)) b ↔ literal (φ i) a ≤ literal (φ j) b := by
  rw [literal_le_literal_iff_disjoint, literal_le_literal_iff_disjoint, e.disjoint_literal_iff]

end AristotelianIso

end Literal

end Aristotelian
