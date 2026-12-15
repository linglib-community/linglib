module

public import Linglib.Core.Order.Concept
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.ModelTheory.Basic
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Factors of relational structures

The Gaifman graph of a structure joins two distinct elements that some tuple of a relation
mentions together. A `k`-factor is a structure on `Fin n` for some `n ≤ k` whose Gaifman graph is
connected. It occurs in a structure `M` when it maps homomorphically into `M`. Homomorphisms are
the weak ones of mathlib, so a factor may leave a relation unsaid, and a factor occurring in a
structure occurs in every structure it maps into. One factor is a subfactor of another when it
occurs in it; this preorder is the subfactor order of Chandlee, Eyraud, Heinz, Jardine and Rawski,
and the factors of a structure form a lower set in it.

A member of a family of structures avoids a factor that does not occur in it. The extents of
avoidance are the sets of members cut out by a set of forbidden factors, or equally by a set of
permitted ones, and they grow with `k`.

A structure is contained in another when an injective homomorphism maps it in, as for the copies of
a graph in a graph. A homomorphism may merge the elements of a factor that no tuple tells apart,
so a factor may occur where it is not contained. It occurs exactly where a factor above it is
contained, and a set cut out by factors that must not occur is cut out by factors that must not be
contained.

## Main definitions

* `FirstOrder.Language.gaifman`: the Gaifman graph of a structure.
* `FirstOrder.Language.Factor`: connected structures on at most `k` elements, preordered by the
  subfactor relation.
* `FirstOrder.Language.Factor.Occurs`, `FirstOrder.Language.factors`: occurrence, and the
  `k`-factors of a structure.
* `FirstOrder.Language.Avoids`: a member of a family of structures avoids a factor that does not
  occur in it.
* `FirstOrder.Language.IsContained`, `FirstOrder.Language.Omits`: containment, and a member of a
  family that does not contain a factor.
* `FirstOrder.Language.Factor.castLE`, `FirstOrder.Language.Factor.castLEOrderEmb`: a `k`-factor
  as a `k'`-factor for `k ≤ k'`, an embedding of the subfactor orders.

## Main results

* `FirstOrder.Language.Factor.le_iff_forall_occurs`: one factor is a subfactor of another exactly
  when it occurs in every structure the other occurs in.
* `FirstOrder.Language.Hom.factors_subset_factors`: a homomorphism carries the factors of its
  domain to factors of its codomain.
* `FirstOrder.Language.Factor.occurs_iff_exists_isContained`: a factor occurs in a structure
  exactly when the structure contains a factor above it.
* `FirstOrder.Language.IsExtent.omits`: an extent of avoidance is an extent of omission.
* `FirstOrder.Language.isExtent_avoids_iff`: a set of members of a family is an extent of
  avoidance exactly when it contains every member whose factors all occur in its members.
* `FirstOrder.Language.isLowerSet_factors`: the factors of a structure are closed under
  subfactors.

## Implementation notes

* A factor carries its structure on `Fin n` as an instance field, so that a homomorphism out of
  it is a homomorphism of mathlib. Mathlib's `FirstOrder.Language.age` takes bundled structures
  on arbitrary types in one universe; the carrier `Fin n` keeps the factors of a language a type
  in the universes of the language, and a set of them a grammar.

## References

* [libkin-2004]
* [rogers-lambert-2019]
* [chandlee-eyraud-heinz-jardine-rawski-2019]
-/

@[expose] public section

universe u v w x y

namespace FirstOrder.Language

open Structure

variable {L : Language.{u, v}}

variable (L) in
/-- The Gaifman graph of a structure joins two distinct elements that some tuple of a relation
mentions together. -/
def gaifman (M : Type w) [L.Structure M] : SimpleGraph M :=
  .fromRel fun x y ↦ ∃ (n : ℕ) (R : L.Relations n) (xs : Fin n → M),
    RelMap R xs ∧ x ∈ Set.range xs ∧ y ∈ Set.range xs

variable (L) in
/-- A `k`-factor is a connected structure on at most `k` elements. -/
structure Factor (k : ℕ) where
  /-- The number of elements. -/
  {n : ℕ}
  n_le : n ≤ k
  /-- The structure on the elements. -/
  [str : L.Structure (Fin n)]
  preconnected : (L.gaifman (Fin n)).Preconnected

attribute [instance] Factor.str

namespace Factor

variable {k : ℕ} {M : Type w} {N : Type x} [L.Structure M] [L.Structure N] {f g : L.Factor k}

variable (M) in
/-- A factor occurs in a structure when it maps homomorphically into it. -/
def Occurs (f : L.Factor k) : Prop :=
  Nonempty (Fin f.n →[L] M)

theorem Occurs.hom (φ : M →[L] N) : f.Occurs M → f.Occurs N :=
  fun ⟨ψ⟩ ↦ ⟨φ.comp ψ⟩

/-! ### The subfactor order -/

/-- One factor is a subfactor of another when it occurs in it. -/
instance : Preorder (L.Factor k) where
  le f g := f.Occurs (Fin g.n)
  le_refl _ := ⟨Hom.id L _⟩
  le_trans _ _ _ := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨ψ.comp φ⟩

theorem le_iff_occurs : f ≤ g ↔ f.Occurs (Fin g.n) :=
  .rfl

/-- A subfactor of a factor occurring in a structure occurs in it. -/
theorem Occurs.of_le (h : f ≤ g) (hg : g.Occurs M) : f.Occurs M :=
  let ⟨φ⟩ := h
  let ⟨ψ⟩ := hg
  ⟨ψ.comp φ⟩

/-- One factor is a subfactor of another exactly when it occurs in every structure the other
occurs in. -/
theorem le_iff_forall_occurs :
    f ≤ g ↔ ∀ (M : Type) [L.Structure M], g.Occurs M → f.Occurs M :=
  ⟨fun h _ _ ↦ .of_le h, fun h ↦ h _ ⟨Hom.id L _⟩⟩

/-- Over finitely many relation symbols there are finitely many `k`-factors. -/
instance [L.IsRelational] [Finite (Σ n, L.Relations n)] : Finite (L.Factor k) :=
  .of_injective (β := Σ n : Fin (k + 1), Set (Σ R : Σ m, L.Relations m, Fin R.1 → Fin n))
    (fun f ↦ ⟨⟨f.n, Nat.lt_succ_of_le f.n_le⟩, {p | RelMap p.1.2 p.2}⟩) <| by
      rintro @⟨_, _, s, _⟩ @⟨_, _, t, _⟩ h
      simp only [Sigma.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain rfl : s = t := by
        ext m r xs
        exacts [isEmptyElim r, Set.ext_iff.1 (eq_of_heq h) ⟨⟨m, r⟩, xs⟩]
      rfl

/-! ### Widening the bound -/

section CastLE

variable {k' : ℕ}

/-- A `k`-factor is a `k'`-factor for `k ≤ k'`. -/
def castLE (h : k ≤ k') (f : L.Factor k) : L.Factor k' where
  n_le := f.n_le.trans h
  str := f.str
  preconnected := f.preconnected

@[simp] theorem occurs_castLE (h : k ≤ k') : (f.castLE h).Occurs M ↔ f.Occurs M := .rfl

theorem castLE_injective (h : k ≤ k') : Function.Injective (castLE (L := L) h) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ e
  simp only [castLE, mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  cases e
  rfl

/-- Widening the bound on the number of elements embeds the subfactor orders. -/
@[simps! apply]
def castLEOrderEmb (h : k ≤ k') : L.Factor k ↪o L.Factor k' where
  toFun := castLE h
  inj' := castLE_injective h
  map_rel_iff' := .rfl

end CastLE

end Factor

variable (L) in
/-- The `k`-factors of a structure are the factors occurring in it. -/
def factors (k : ℕ) (M : Type w) [L.Structure M] : Set (L.Factor k) :=
  {f | f.Occurs M}

@[simp] theorem mem_factors {k : ℕ} {M : Type w} [L.Structure M] {f : L.Factor k} :
    f ∈ L.factors k M ↔ f.Occurs M :=
  .rfl

/-- The factor on no elements occurs in every structure. -/
theorem factors_nonempty [L.IsRelational] (k : ℕ) (M : Type w) [L.Structure M] :
    (L.factors k M).Nonempty :=
  letI : L.Structure (Fin 0) := ⟨fun f ↦ isEmptyElim f, fun _ _ ↦ False⟩
  ⟨⟨Nat.zero_le k, fun a ↦ a.elim0⟩,
    (⟨⟨fun i ↦ i.elim0, fun f ↦ isEmptyElim f, fun _ _ h ↦ h.elim⟩⟩ : Nonempty (Fin 0 →[L] M))⟩

/-- A homomorphism carries the factors of its domain to factors of its codomain. -/
theorem Hom.factors_subset_factors {k : ℕ} {M : Type w} {N : Type x} [L.Structure M]
    [L.Structure N] (φ : M →[L] N) : L.factors k M ⊆ L.factors k N :=
  fun _ ↦ Factor.Occurs.hom φ

/-- The `k`-factors of a structure are those of its `k'`-factors on at most `k` elements. -/
@[simp] theorem preimage_castLE_factors {k k' : ℕ} (h : k ≤ k') (M : Type w) [L.Structure M] :
    Factor.castLE h ⁻¹' L.factors k' M = L.factors k M :=
  rfl

/-- The factors of a structure are closed under subfactors. -/
theorem isLowerSet_factors {k : ℕ} {M : Type w} [L.Structure M] : IsLowerSet (L.factors k M) :=
  fun _ _ h ↦ Factor.Occurs.of_le h

/-! ### Containment -/

section IsContained

open Function

variable {M : Type w} {N : Type x} {P : Type y} [L.Structure M] [L.Structure N] [L.Structure P]

variable (L M N) in
/-- A structure is contained in another when an injective homomorphism maps it in, so that the
second has a copy of the first, possibly with more relations. -/
def IsContained : Prop :=
  ∃ φ : M →[L] N, Injective φ

variable (L M) in
@[refl] theorem IsContained.refl : L.IsContained M M := ⟨.id L M, injective_id⟩

theorem IsContained.trans : L.IsContained M N → L.IsContained N P → L.IsContained M P :=
  fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ ⟨ψ.comp φ, hψ.comp hφ⟩

theorem Hom.reachable_gaifman (φ : M →[L] N) {a b : M} (h : (L.gaifman M).Reachable a b) :
    (L.gaifman N).Reachable (φ a) (φ b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b _ h _ ih =>
    refine .trans ?_ ih
    by_cases hab : φ a = φ b
    · rw [hab]
    have key {a b : M} : (∃ (n : ℕ) (R : L.Relations n) (xs : Fin n → M),
        RelMap R xs ∧ a ∈ Set.range xs ∧ b ∈ Set.range xs) → ∃ (n : ℕ) (R : L.Relations n)
        (xs : Fin n → N), RelMap R xs ∧ φ a ∈ Set.range xs ∧ φ b ∈ Set.range xs := by
      rintro ⟨n, R, xs, hR, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
      exact ⟨n, R, φ ∘ xs, φ.map_rel R xs hR, ⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact SimpleGraph.Adj.reachable ⟨hab, h.2.imp key key⟩

/-- A factor occurs in a structure exactly when the structure contains a factor above it, its
image. -/
theorem Factor.occurs_iff_exists_isContained [L.IsRelational] {k : ℕ} {f : L.Factor k} :
    f.Occurs N ↔ ∃ g, f ≤ g ∧ L.IsContained (Fin g.n) N := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨_, hfg, ψ, _⟩ ↦ .of_le hfg ⟨ψ⟩⟩
  let e := Finite.equivFin (Set.range φ)
  let _ : L.Structure (Fin (Nat.card (Set.range φ))) :=
    ⟨fun f ↦ isEmptyElim f, fun R xs ↦ RelMap R fun i ↦ (e.symm (xs i) : N)⟩
  let ψ : Fin f.n →[L] Fin (Nat.card (Set.range φ)) :=
    { toFun a := e (Set.rangeFactorization φ a)
      map_fun' f := isEmptyElim f
      map_rel' R xs h := by
        have he : (fun i ↦ (e.symm (e (Set.rangeFactorization φ (xs i))) : N)) = φ ∘ xs :=
          funext fun i ↦ congrArg Subtype.val (e.symm_apply_apply _)
        change RelMap R fun i ↦ (e.symm (e (Set.rangeFactorization φ (xs i))) : N)
        rw [he]
        exact φ.map_rel R xs h }
  refine ⟨⟨(Finite.card_range_le φ).trans (by simpa using f.n_le), fun a b ↦ ?_⟩, ⟨ψ⟩,
    ⟨fun a ↦ e.symm a, fun f ↦ isEmptyElim f, fun _ _ ↦ id⟩,
    Subtype.val_injective.comp e.symm.injective⟩
  obtain ⟨⟨_, a, rfl⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨_, b, rfl⟩, rfl⟩ := e.surjective b
  exact ψ.reachable_gaifman (f.preconnected a b)

end IsContained

/-! ### Avoidance -/

section Avoids

open Order Set

variable {ι : Type*} (M : ι → Type w) [∀ i, L.Structure (M i)] (k : ℕ) {S : Set ι} {i : ι}

variable (L) in
/-- A member of a family of structures avoids a factor that does not occur in it. -/
def Avoids (i : ι) (f : L.Factor k) : Prop :=
  ¬ f.Occurs (M i)

variable (L) in
/-- The members avoiding every factor of a set are those whose factors are disjoint from it. -/
theorem lowerPolar_avoids (F : Set (L.Factor k)) :
    lowerPolar (L.Avoids M k) F = {i | Disjoint (L.factors k (M i)) F} :=
  lowerPolar_not _ F

variable (L) in
/-- The factors every member of a set avoids are those occurring in none of them. -/
theorem upperPolar_avoids (S : Set ι) :
    upperPolar (L.Avoids M k) S = (⋃ j ∈ S, L.factors k (M j))ᶜ :=
  upperPolar_not _ S

variable {M k}

/-- The least extent of avoidance containing a set consists of the members all of whose factors
occur in its members. -/
theorem mem_extentClosure_avoids :
    i ∈ extentClosure (L.Avoids M k) S ↔ L.factors k (M i) ⊆ ⋃ j ∈ S, L.factors k (M j) :=
  mem_extentClosure_not _

/-- The extents of avoidance are the sets a set of permitted factors cuts out. -/
theorem isExtent_avoids_iff_exists_subset :
    IsExtent (L.Avoids M k) S ↔ ∃ G : Set (L.Factor k), S = {i | L.factors k (M i) ⊆ G} :=
  isExtent_not_iff_exists_subset _

/-- A set is an extent of avoidance exactly when it contains every member whose factors all occur
in its members. -/
theorem isExtent_avoids_iff :
    IsExtent (L.Avoids M k) S ↔ ∀ i, L.factors k (M i) ⊆ ⋃ j ∈ S, L.factors k (M j) → i ∈ S :=
  isExtent_not_iff _

/-- An extent of avoidance of `k`-factors is one of `k'`-factors for `k ≤ k'`. -/
theorem IsExtent.avoids_mono {k' : ℕ} (hS : IsExtent (L.Avoids M k) S) (h : k ≤ k') :
    IsExtent (L.Avoids M k') S := by
  obtain ⟨F, rfl⟩ := hS
  exact ⟨Factor.castLE h '' F, by
    simp only [lowerPolar_avoids, disjoint_image_right, preimage_castLE_factors]⟩

end Avoids

/-! ### Omission -/

section Omits

open Order Set

variable {ι : Type*} (M : ι → Type w) [∀ i, L.Structure (M i)] (k : ℕ) {S : Set ι}

variable (L) in
/-- A member of a family of structures omits a factor that it does not contain. -/
def Omits (i : ι) (f : L.Factor k) : Prop :=
  ¬ L.IsContained (Fin f.n) (M i)

variable {M k}

/-- The members avoiding a set of factors are those omitting every factor above one of them. -/
theorem lowerPolar_avoids_eq_lowerPolar_omits [L.IsRelational] (F : Set (L.Factor k)) :
    lowerPolar (L.Avoids M k) F = lowerPolar (L.Omits M k) (upperClosure F) := by
  ext i
  simp only [mem_lowerPolar_iff, Avoids, Omits, Factor.occurs_iff_exists_isContained,
    SetLike.mem_coe, mem_upperClosure]
  exact ⟨fun h g ⟨f, hf, hfg⟩ hg ↦ h hf ⟨g, hfg, hg⟩,
    fun h f hf ⟨g, hfg, hg⟩ ↦ h ⟨f, hf, hfg⟩ hg⟩

/-- An extent of avoidance is an extent of omission. -/
theorem IsExtent.omits [L.IsRelational] (hS : IsExtent (L.Avoids M k) S) :
    IsExtent (L.Omits M k) S := by
  obtain ⟨F, rfl⟩ := hS
  exact ⟨_, (lowerPolar_avoids_eq_lowerPolar_omits F).symm⟩

end Omits

end FirstOrder.Language
