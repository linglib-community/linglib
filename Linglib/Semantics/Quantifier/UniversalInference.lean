/-
Copyright (c) 2026 Patrick Elliott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Elliott, Robert Hawkins
-/
module

public import Linglib.Logic.Trivalent.UniversalInference
public import Linglib.Semantics.Quantifier.Basic
public import Linglib.Semantics.Quantifier.NumberTree.Det

import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Universal inferences of deployed quantifiers

The Peters-Kleene deployment of a quantifier `Q` has a *universal entailment* over a set `R` of
individuals if `Q` never holds of both a set and the set with one more element of `R`, and a
*universal anti-entailment* if it never fails of both.

A deployed increasing quantifier has a universal entailment over `R` when it entails `every R`, and
a universal anti-entailment when `some R` entails it. For a decreasing quantifier the bounds are
`no R` and *not every `R`*. The quantifier of a tree of numbers has a universal entailment over a
finite `R` when the tree does not hold at two neighbouring points `(m + 1, n)` and `(m, n + 1)` of
the row of `R`. Over a finite `R` that the quantifier lives on, it has a universal presupposition
when it depends on the parity of the number of members of `R` in its argument. For a determiner that
is invariant under permutations, a universal presupposition over `R` already makes `R` finite.

The *universal projection* of a quantifier over `R` has the quantifier's value where the argument is
defined throughout `R` and is undefined elsewhere. If the quantifier lives on `R`, this is its
deployment presupposing `R`.

## Main definitions

* `Quantifier.universalProjection`, `Quantifier.Det.universalProjection`: the universal projection
  of a quantifier over a domain, and of a determiner over its restrictor.

## Main results

* `Quantifier.isRegular_universalProjection_iff`: universal projection over `R` is regular exactly
  when the quantifier lives on `R`.
* `Quantifier.universalProjection_eq_deployQuantifierPresupposing`: the universal projection of a
  quantifier that lives on `R` is its deployment presupposing `R`.
* `Trivalent.deployDeterminer_of_conservative`: a conservative determiner is deployed on a scope
  defined throughout its restrictor with its classical value.
* `Trivalent.universalEntailment_deployQuantifier_iff_le_every`,
  `Trivalent.universalAntiEntailment_deployQuantifier_iff_some_le`: the universal inferences of a
  deployed monotone quantifier.
* `Trivalent.universalEntailment_deployQuantifier_iff_le_no`,
  `Trivalent.universalAntiEntailment_deployQuantifier_iff_compl_every_le`: the universal inferences
  of a deployed antitone quantifier.
* `Trivalent.universalEntailment_deployQuantifier_toDet_iff`: the universal entailments of a
  deployed tree of numbers.
* `Trivalent.universalPresupposition_deployQuantifier_iff_even`: the universal presuppositions of a
  deployed quantifier over a finite domain that it lives on.
* `Trivalent.UniversalPresupposition.finite`: a set over which a deployed permutation-invariant
  determiner has a universal presupposition is finite.

## References

* [george-2014]
-/

@[expose] public section

/-! ### Universal projection -/

namespace Quantifier

open Trivalent Bilattice

variable {α : Type*} {R : Set α} {Q : Quantifier α} {A : α → Trivalent}

open Classical in
/-- The **universal projection** of a quantifier over a domain has the quantifier's value at the
positive extension of its argument where the argument is defined throughout the domain, and is
undefined elsewhere. -/
noncomputable def universalProjection (Q : Quantifier α) (R : Set α) (A : α → Trivalent) :
    Trivalent :=
  transplication (ofProp (∀ u ∈ R, A u ≠ .undefined)) (ofProp (Q (posExt A)))

/-- The **universal projection** of a determiner reads the restrictor at its positive extension
and is defined where the scope is defined throughout it. -/
noncomputable def Det.universalProjection (D : Det α) (B A : α → Trivalent) : Trivalent :=
  (D (posExt B)).universalProjection (posExt B) A

open Classical in
theorem universalProjection_of_forall_ne_undefined (h : ∀ u ∈ R, A u ≠ .undefined) :
    Q.universalProjection R A = ofProp (Q (posExt A)) := by
  rw [universalProjection, ofProp_eq_true_iff.2 h, transplication_true_left]

@[simp]
theorem universalProjection_eq_undefined_iff :
    Q.universalProjection R A = .undefined ↔ ¬ ∀ u ∈ R, A u ≠ .undefined := by
  simp [universalProjection]

@[simp]
theorem universalProjection_eq_true_iff :
    Q.universalProjection R A = .true ↔ (∀ u ∈ R, A u ≠ .undefined) ∧ Q (posExt A) := by
  simp [universalProjection]

@[simp]
theorem universalProjection_eq_false_iff :
    Q.universalProjection R A = .false ↔ (∀ u ∈ R, A u ≠ .undefined) ∧ ¬ Q (posExt A) := by
  simp [universalProjection]

@[simp]
theorem Det.universalProjection_eq_undefined_iff {D : Det α} {B : α → Trivalent} :
    D.universalProjection B A = .undefined ↔ ¬ ∀ u, B u = .true → A u ≠ .undefined :=
  Quantifier.universalProjection_eq_undefined_iff

@[simp]
theorem Det.universalProjection_eq_true_iff {D : Det α} {B : α → Trivalent} :
    D.universalProjection B A = .true ↔
      (∀ u, B u = .true → A u ≠ .undefined) ∧ D (posExt B) (posExt A) :=
  Quantifier.universalProjection_eq_true_iff

/-- The universal projection of a quantifier presupposes that the predicate is defined throughout
the domain. -/
theorem universalPresupposition_universalProjection (Q : Quantifier α) (R : Set α) :
    UniversalPresupposition R (Q.universalProjection R) :=
  ⟨fun _ h ↦ (universalProjection_eq_true_iff.1 h).1,
    fun _ h ↦ (universalProjection_eq_false_iff.1 h).1⟩

/-- The universal projection of a quantifier agrees with the quantifier on two-valued predicates. -/
theorem isExtensionOf_universalProjection (Q : Quantifier α) (R : Set α) :
    IsExtensionOf Q (Q.universalProjection R) := fun S ↦ by
  classical
  rw [universalProjection_of_forall_ne_undefined fun _ _ ↦ ofProp_ne_undefined,
    show posExt (fun u ↦ ofProp (u ∈ S)) = S from Set.ext fun _ ↦ ofProp_eq_true_iff]

/-! ### Regularity -/

/-- The universal projection of a quantifier that lives on `R` is its deployment presupposing
`R`. -/
theorem universalProjection_eq_deployQuantifierPresupposing (hQ : Set.DependsOn Q R) :
    Q.universalProjection R = deployQuantifierPresupposing Q R := funext fun A ↦ by
  classical
  by_cases h : ∀ u ∈ R, A u ≠ .undefined
  · rw [universalProjection_of_forall_ne_undefined h,
      deployQuantifierPresupposing_of_forall_ne_undefined h, deployQuantifier_of_dependsOn hQ h]
  · rw [universalProjection_eq_undefined_iff.2 h,
      deployQuantifierPresupposing_of_not_forall_ne_undefined h]

/-- Universal projection of a quantifier that lives on `R` is regular. -/
theorem isRegular_universalProjection (hQ : Set.DependsOn Q R) :
    IsRegular (Q.universalProjection R) :=
  universalProjection_eq_deployQuantifierPresupposing hQ ▸
    isRegular_deployQuantifierPresupposing Q R

/-- Universal projection over `R` is regular exactly when the quantifier lives on `R`. -/
theorem isRegular_universalProjection_iff :
    IsRegular (Q.universalProjection R) ↔ Set.DependsOn Q R := by
  classical
  refine ⟨fun h ↦ Set.dependsOn_iff.2 fun X ↦ ?_, isRegular_universalProjection⟩
  have hA : ∀ u ∈ R, ofIcc (R ∩ X) X u ≠ .undefined := fun u hu ↦ by
    by_cases hX : u ∈ X <;> simp [ofIcc, hu, hX]
  have hle := h (A := ofIcc (R ∩ X) X) (A' := fun u ↦ ofProp (u ∈ X)) (interval_le_interval.1 (by
    rw [interval_ofProp, interval_ofIcc Set.inter_subset_right]
    exact NonemptyInterval.le_def.2 ⟨Set.inter_subset_right, le_rfl⟩))
  rw [universalProjection_of_forall_ne_undefined hA, isExtensionOf_universalProjection Q R X,
    show posExt (ofIcc (R ∩ X) X) = R ∩ X from Set.ext fun _ ↦ ofIcc_eq_true_iff,
    kLE_ofProp_iff] at hle
  exact propext (by simpa using hle)

/-! ### Universal projection and deployment -/

/-- For a quantifier that lives on `R`, universal projection has the deployed value wherever it
is defined. -/
theorem universalProjection_kLE_deployQuantifier (hQ : Set.DependsOn Q R) :
    Q.universalProjection R A ≤ₖ deployQuantifier Q A :=
  universalProjection_eq_deployQuantifierPresupposing hQ ▸
    deployQuantifierPresupposing_kLE_deployQuantifier

/-- The deployment of a quantifier that lives on `R` is its universal projection over `R` exactly
when it has a universal presupposition over `R`. -/
theorem deployQuantifier_eq_universalProjection_iff (hQ : Set.DependsOn Q R) :
    deployQuantifier Q = Q.universalProjection R ↔
      UniversalPresupposition R (deployQuantifier Q) := by
  rw [universalProjection_eq_deployQuantifierPresupposing hQ, eq_comm,
    deployQuantifierPresupposing_eq_deployQuantifier_iff]

/-- A deployed quantifier that lives on `R` and has a universal entailment over `R` is true of the
predicates its universal projection over `R` is true of. -/
theorem _root_.Trivalent.UniversalEntailment.deployQuantifier_eq_true_iff
    (h : UniversalEntailment R (deployQuantifier Q)) (hQ : Set.DependsOn Q R) :
    deployQuantifier Q A = .true ↔ Q.universalProjection R A = .true := by
  have hle := universalProjection_kLE_deployQuantifier (A := A) hQ
  refine ⟨fun hA ↦ ?_, (kLE_iff_eq_true_imp_eq_false_imp.1 hle).1⟩
  rcases kLE_iff.1 hle with hu | he
  · exact absurd (h A hA) (universalProjection_eq_undefined_iff.1 hu)
  · exact he.trans hA

end Quantifier

namespace Trivalent

open Quantifier Quantifier.Det

variable {α : Type*} {R : Set α} {Q : Quantifier α}

/-! ### Conservative determiners -/

open Classical in
/-- A conservative determiner with a classical restrictor, deployed on a scope defined throughout
the restrictor, has its classical value: the restrictor filters the gaps of the scope. -/
theorem deployDeterminer_of_conservative {D : Det α} (hD : D.Conservative) {A : α → Trivalent}
    (h : ∀ u ∈ R, A u ≠ .undefined) :
    deployDeterminer D (fun u ↦ ofProp (u ∈ R)) A = ofProp (D R (posExt A)) := by
  rw [deployDeterminer_ofProp_left]
  exact deployQuantifier_of_dependsOn (hD.dependsOn R) h

/-! ### Monotone quantifiers -/

/-- A deployed monotone quantifier has a universal entailment over `R` when it entails
`every R`. -/
theorem universalEntailment_deployQuantifier_iff_le_every (hQ : Monotone Q) :
    UniversalEntailment R (deployQuantifier Q) ↔ Q ≤ every R := by
  rw [universalEntailment_deployQuantifier_iff]
  refine ⟨fun h B hB a ha ↦ by_contra fun haB ↦
    h B a ha haB ⟨hB, hQ (Set.subset_insert a B) hB⟩, fun h B a ha haB hB ↦ haB (h B hB.1 ha)⟩

theorem universalEntailment_deployQuantifier_iff_le_no (hQ : Antitone Q) :
    UniversalEntailment R (deployQuantifier Q) ↔ Q ≤ no R := by
  rw [universalEntailment_deployQuantifier_iff]
  refine ⟨fun h B hB a ha haB ↦ h (B \ {a}) a ha (by simp) ⟨hQ Set.sdiff_subset hB, ?_⟩,
    fun h B a ha _ hB ↦ h _ hB.2 ha (Set.mem_insert a B)⟩
  rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem haB]

/-- A deployed monotone quantifier has a universal anti-entailment over `R` when `some R` entails
it. -/
theorem universalAntiEntailment_deployQuantifier_iff_some_le (hQ : Monotone Q) :
    UniversalAntiEntailment R (deployQuantifier Q) ↔ Det.some R ≤ Q := by
  rw [universalAntiEntailment_deployQuantifier_iff_compl,
    universalEntailment_deployQuantifier_iff_le_no (antitone_compl_iff.2 hQ), ← compl_some,
    Pi.compl_apply, compl_le_compl_iff_le]

theorem universalAntiEntailment_deployQuantifier_iff_compl_every_le (hQ : Antitone Q) :
    UniversalAntiEntailment R (deployQuantifier Q) ↔ (every R)ᶜ ≤ Q := by
  rw [universalAntiEntailment_deployQuantifier_iff_compl,
    universalEntailment_deployQuantifier_iff_le_every (monotone_compl_iff.2 hQ),
    compl_le_iff_compl_le]

/-! ### Trees of numbers and parity -/

/-- The deployment of a tree of numbers has a universal entailment over a finite `R` when the tree
holds at no two neighbouring points of the row of `R`. -/
theorem universalEntailment_deployQuantifier_toDet_iff (hR : R.Finite) (t : NumberTree) :
    UniversalEntailment R (deployQuantifier (t.toDet R)) ↔
      ∀ m n, m + n + 1 = R.ncard → ¬ (t (m + 1) n ∧ t m (n + 1)) := by
  rw [universalEntailment_deployQuantifier_iff]
  have key {B : Set α} {a : α} (ha : a ∈ R) (haB : a ∉ B) :
      (R \ B).ncard = (R \ insert a B).ncard + 1 ∧ (R ∩ insert a B).ncard = (R ∩ B).ncard + 1 := by
    rw [Set.inter_insert_of_mem ha,
      Set.ncard_insert_of_notMem (fun h : a ∈ R ∩ B ↦ haB h.2) (hR.inter_of_left B), Set.insert_eq,
      Set.union_comm, ← Set.sdiff_sdiff,
      Set.ncard_sdiff_singleton_add_one (show a ∈ R \ B from ⟨ha, haB⟩) hR.sdiff]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro h m n hmn ⟨h₁, h₂⟩
    obtain ⟨B, hBR, rfl⟩ := Set.exists_subset_card_eq (s := R) (n := n) (by omega)
    have hB := Set.ncard_sdiff_add_ncard_of_subset hBR hR
    obtain ⟨a, ha, haB⟩ := Set.nonempty_of_ncard_ne_zero (s := R \ B) (by omega)
    obtain ⟨e₁, e₂⟩ := key ha haB
    rw [Set.inter_eq_right.2 hBR] at e₂
    refine h B a ha haB ⟨?_, ?_⟩
    · rwa [NumberTree.toDet_apply, Set.inter_eq_right.2 hBR, show (R \ B).ncard = m + 1 by omega]
    · rwa [NumberTree.toDet_apply, e₂, show (R \ insert a B).ncard = m by omega]
  · rintro h B a ha haB ⟨h₁, h₂⟩
    obtain ⟨e₁, e₂⟩ := key ha haB
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard R B hR
    rw [NumberTree.toDet_apply] at h₁ h₂
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact h _ _ (by omega) ⟨h₁, h₂⟩

theorem universalAntiEntailment_deployQuantifier_toDet_iff (hR : R.Finite) (t : NumberTree) :
    UniversalAntiEntailment R (deployQuantifier (t.toDet R)) ↔
      ∀ m n, m + n + 1 = R.ncard → ¬ (¬ t (m + 1) n ∧ ¬ t m (n + 1)) :=
  universalAntiEntailment_deployQuantifier_iff_compl.trans
    (universalEntailment_deployQuantifier_toDet_iff hR tᶜ)

/-- Over a finite domain that the quantifier lives on, a deployed quantifier has a universal
presupposition when the quantifier depends on the parity of the part of its argument in the
domain. -/
theorem universalPresupposition_deployQuantifier_iff_even (hR : R.Finite)
    (hQ : Set.DependsOn Q R) :
    UniversalPresupposition R (deployQuantifier Q) ↔
      ∀ B, Q B ↔ (Q ∅ ↔ Even (R ∩ B).ncard) := by
  rw [universalPresupposition_deployQuantifier_iff]
  constructor
  · intro h B
    have key : ∀ C ⊆ R, (Q C ↔ (Q ∅ ↔ Even C.ncard)) := fun C hC ↦ by
      induction C, hR.subset hC using Set.Finite.induction_on with
      | empty => simp
      | @insert a C ha hCf ih =>
        rw [h C a (hC (Set.mem_insert a C)) ha, ih ((Set.subset_insert a C).trans hC),
          Set.ncard_insert_of_notMem ha hCf, Nat.even_add_one]
        tauto
    rw [← Set.dependsOn_iff.1 hQ B, key _ Set.inter_subset_left]
  · intro h B a ha haB
    rw [h (insert a B), h B, Set.inter_insert_of_mem ha,
      Set.ncard_insert_of_notMem (fun h : a ∈ R ∩ B ↦ haB h.2) (hR.inter_of_left B),
      Nat.even_add_one]
    tauto

/-- A set over which a deployed permutation-invariant determiner has a universal presupposition is
finite. -/
theorem UniversalPresupposition.finite {d : Det α}
    (h : UniversalPresupposition R (deployQuantifier (d R))) (hd : d.QuantityInvariant) :
    R.Finite := by
  by_contra hR
  have := Set.infinite_coe_iff.2 hR
  let ι : ℤ ↪ α :=
    (Equiv.intEquivNat.toEmbedding.trans (Infinite.natEmbedding R)).trans (.subtype _)
  have hι (n : ℤ) : ι n ∈ R := Subtype.property _
  let σ : Equiv.Perm α := (Equiv.addRight (1 : ℤ)).viaEmbedding ι
  have hσ (n : ℤ) : σ (ι n) = ι (n + 1) := Equiv.Perm.viaEmbedding_apply _ ι n
  have hσ' {x : α} (hx : x ∉ Set.range ι) : σ x = x :=
    Equiv.Perm.viaEmbedding_apply_of_notMem _ ι x hx
  have hσR : σ ⁻¹' R = R := Set.ext fun x ↦ by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨n, rfl⟩ := hx
      simp only [Set.mem_preimage, hσ, hι]
    · rw [Set.mem_preimage, hσ' hx]
  have hσB : σ ⁻¹' (ι '' Set.Ici 1) = insert (ι 0) (ι '' Set.Ici 1) := Set.ext fun x ↦ by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨n, rfl⟩ := hx
      simp only [Set.mem_preimage, hσ, Set.mem_insert_iff, ι.injective.mem_set_image,
        ι.injective.eq_iff, Set.mem_Ici]
      omega
    · rw [Set.mem_preimage, hσ' hx, Set.mem_insert_iff, or_iff_right]
      rintro rfl
      exact hx ⟨0, rfl⟩
  have hstep := universalPresupposition_deployQuantifier_iff.1 h (ι '' Set.Ici 1) (ι 0) (hι 0)
    (by simp)
  have hinv := hd σ R (ι '' Set.Ici 1)
  rw [hσR, hσB] at hinv
  tauto

end Trivalent
