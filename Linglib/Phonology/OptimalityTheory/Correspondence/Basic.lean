/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Phonology.OptimalityTheory.Correspondence.Defs
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Logic.Relator

/-!
# MAX, DEP, INTEGRITY, and UNIFORMITY

A faithfulness constraint is a condition on a correspondence $ℜ$. MAX requires every position of
the first structure to have a correspondent, and DEP every position of the second. INTEGRITY and
UNIFORMITY forbid a position of the first or of the second structure from having several
correspondents. Each constraint counts the positions that violate it. A larger correspondence
violates MAX and DEP no more often.

MAX satisfies the faithfulness triangle inequality when the first correspondence has no
coalescence: a composite deletes no more positions than its two factors together. If the second
correspondence satisfies a constraint, the composite violates it no more than the first does. For
MAX and INTEGRITY this holds of any two correspondences, and for DEP and UNIFORMITY when the second
does not break a position.

## Main definitions

* `Correspondence.maxViol`, `Correspondence.depViol`: the positions without a correspondent.
* `Correspondence.integrityViol`, `Correspondence.uniformityViol`: the positions with several.
* `Correspondence.maxViolOn`, `Correspondence.depViolOn`: MAX and DEP restricted to some positions.

## Main results

* `Correspondence.maxViol_eq_zero_iff`, `Correspondence.depViol_eq_zero_iff`: MAX and DEP are
  satisfied when the domain and the range of $ℜ$ are everything.
* `Correspondence.integrityViol_eq_zero_iff`, `Correspondence.uniformityViol_eq_zero_iff`:
  INTEGRITY and UNIFORMITY are satisfied when $ℜ$ is right-unique and left-unique.
* `Correspondence.exists_rel_eq_graph`: a correspondence that satisfies MAX and INTEGRITY is the
  graph of a map.
* `Correspondence.maxViol_ofRel_get`, `Correspondence.depViol_ofRel_get`: MAX and DEP on the
  correspondence of a relation between two lists are counts over the lists.
* `Correspondence.maxViol_comp_le`: the triangle inequality for MAX.
* `Correspondence.maxViol_comp_eq`, `Correspondence.integrityViol_comp_le`,
  `Correspondence.depViol_comp_le`, `Correspondence.uniformityViol_comp_le`: a composite violates a
  constraint no more than its first correspondence if its second satisfies it.

## Implementation notes

Each constraint on the range is the constraint on the domain of the converse: DEP is MAX of
`Correspondence.inv`, and UNIFORMITY is INTEGRITY.

## References

* [J. J. McCarthy and A. Prince, *Faithfulness and Reduplicative Identity*
  (1995)][mccarthy-prince-1995]
* [G. Magri, *Idempotency in Optimality Theory* (2018)][magri-2018]
* [A. Payne, M. H. Vu and J. Heinz, *A Formal Analysis of Correspondence Theory*
  (2017)][payne-vu-heinz-2017]
-/

@[expose] public section

namespace OptimalityTheory.Correspondence

open scoped SetRel

variable {ι κ μ : Type*}

/-! ### MAX and INTEGRITY

The constraints on the domain: MAX vanishes iff the domain is everything, and INTEGRITY iff the
relation is right-unique. -/

section Domain

variable [Fintype ι] [DecidableEq ι]

/-- MAX restricted to the positions satisfying `P` counts those without a correspondent, as in
MAX-V, MAX-C, and the positional faithfulness constraints. -/
def maxViolOn (P : ι → Prop) [DecidablePred P] (R : Correspondence ι κ) : ℕ :=
  (Finset.univ.filter P \ R.image Prod.fst).card

/-- MAX counts the positions of the first string without a correspondent in the second. -/
def maxViol (R : Correspondence ι κ) : ℕ :=
  (Finset.univ \ R.image Prod.fst).card

/-- INTEGRITY counts the positions of the first string with more than one correspondent. -/
def integrityViol (R : Correspondence ι κ) : ℕ :=
  (Finset.univ.filter fun i ↦ 1 < (R.filter fun x ↦ x.1 = i).card).card

@[simp] theorem maxViolOn_true (R : Correspondence ι κ) :
    R.maxViolOn (fun _ ↦ True) = R.maxViol := by
  simp [maxViolOn, maxViol]

theorem maxViolOn_le_maxViol (P : ι → Prop) [DecidablePred P] (R : Correspondence ι κ) :
    R.maxViolOn P ≤ R.maxViol :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl)

theorem maxViol_eq_zero_iff (R : Correspondence ι κ) : R.maxViol = 0 ↔ R.rel.dom = Set.univ := by
  rw [maxViol, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff,
    dom_rel, Finset.coe_eq_univ]

theorem integrityViol_eq_zero_iff (R : Correspondence ι κ) :
    R.integrityViol = 0 ↔ Relator.RightUnique (· ~[R.rel] ·) := by
  simp only [integrityViol, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    forall_const, not_lt, Finset.card_le_one, Finset.mem_filter, and_imp, Prod.forall,
    Prod.mk.injEq]
  exact ⟨fun h i j j' hj hj' ↦ (h i j hj rfl i j' hj' rfl).2,
    fun h i a j hj ha a' j' hj' ha' ↦ by subst ha ha'; exact ⟨rfl, h hj hj'⟩⟩

variable {R : Correspondence ι κ} {f : ι → κ}

theorem maxViol_eq_zero_of_graph (hf : R.rel = Function.graph f) : R.maxViol = 0 :=
  R.maxViol_eq_zero_iff.2 <| hf ▸ Set.eq_univ_of_forall fun i ↦ ⟨f i, rfl⟩

theorem integrityViol_eq_zero_of_graph (hf : R.rel = Function.graph f) : R.integrityViol = 0 :=
  R.integrityViol_eq_zero_iff.2 <| hf ▸ fun _ _ _ h h' ↦ h.symm.trans h'

/-- A relation with no MAX or INTEGRITY violation is the graph of a map of positions. -/
theorem exists_rel_eq_graph (hmax : R.maxViol = 0) (hint : R.integrityViol = 0) :
    ∃ f : ι → κ, R.rel = Function.graph f := by
  rw [maxViol_eq_zero_iff] at hmax
  rw [integrityViol_eq_zero_iff] at hint
  choose f hf using Set.eq_univ_iff_forall.1 hmax
  exact ⟨f, Set.ext fun ⟨i, j⟩ ↦ ⟨fun h ↦ hint (hf i) h, fun (h : f i = j) ↦ h ▸ hf i⟩⟩

/-- A larger correspondence leaves fewer positions without a correspondent. -/
theorem maxViol_anti {S : Correspondence ι κ} (h : R ⊆ S) : S.maxViol ≤ R.maxViol :=
  Finset.card_le_card (Finset.sdiff_subset_sdiff subset_rfl (Finset.image_subset_image h))

end Domain

/-! ### DEP and UNIFORMITY

Each constraint on the range is the constraint on the domain of the converse. -/

section Range

variable [Fintype κ] [DecidableEq κ]

/-- DEP restricted to the positions of the second string satisfying `P`. -/
def depViolOn (P : κ → Prop) [DecidablePred P] (R : Correspondence ι κ) : ℕ :=
  R.inv.maxViolOn P

/-- DEP counts the positions of the second string without a correspondent in the first. -/
def depViol (R : Correspondence ι κ) : ℕ :=
  R.inv.maxViol

/-- UNIFORMITY counts the positions of the second string with more than one correspondent. -/
def uniformityViol (R : Correspondence ι κ) : ℕ :=
  R.inv.integrityViol

variable (R : Correspondence ι κ) (S : Correspondence κ ι)

@[simp] theorem maxViol_inv : R.inv.maxViol = R.depViol := rfl

@[simp] theorem depViol_inv : S.inv.depViol = S.maxViol := by rw [depViol, inv_inv]

@[simp] theorem maxViolOn_inv (P : κ → Prop) [DecidablePred P] :
    R.inv.maxViolOn P = R.depViolOn P := rfl

@[simp] theorem depViolOn_inv (P : κ → Prop) [DecidablePred P] :
    S.inv.depViolOn P = S.maxViolOn P := by rw [depViolOn, inv_inv]

@[simp] theorem integrityViol_inv : R.inv.integrityViol = R.uniformityViol := rfl

@[simp] theorem uniformityViol_inv : S.inv.uniformityViol = S.integrityViol := by
  rw [uniformityViol, inv_inv]

theorem depViolOn_eq (P : κ → Prop) [DecidablePred P] :
    R.depViolOn P = (Finset.univ.filter P \ R.image Prod.snd).card := by
  rw [depViolOn, maxViolOn, image_fst_inv]

theorem depViol_eq : R.depViol = (Finset.univ \ R.image Prod.snd).card := by
  rw [depViol, maxViol, image_fst_inv]

@[simp] theorem depViolOn_true : R.depViolOn (fun _ ↦ True) = R.depViol :=
  maxViolOn_true R.inv

theorem depViol_eq_zero_iff : R.depViol = 0 ↔ R.rel.cod = Set.univ := by
  rw [depViol, maxViol_eq_zero_iff, rel_inv, SetRel.dom_inv]

theorem uniformityViol_eq_zero_iff :
    R.uniformityViol = 0 ↔ Relator.LeftUnique (· ~[R.rel] ·) := by
  rw [uniformityViol, integrityViol_eq_zero_iff, rel_inv]
  exact ⟨fun h _ _ _ h₁ h₂ ↦ h h₁ h₂, fun h _ _ _ h₁ h₂ ↦ h h₁ h₂⟩

variable {R} {f : ι → κ}

theorem depViol_anti {T : Correspondence ι κ} (h : R ⊆ T) : T.depViol ≤ R.depViol :=
  maxViol_anti fun ⟨_, _⟩ hji ↦ mem_inv.2 (h (mem_inv.1 hji))

theorem depViol_eq_zero_of_graph (hf : R.rel = Function.graph f) (hsurj : Function.Surjective f) :
    R.depViol = 0 :=
  R.depViol_eq_zero_iff.2 <| hf ▸ Set.eq_univ_of_forall hsurj

theorem depViolOn_of_graph [Fintype ι] (hf : R.rel = Function.graph f) (P : κ → Prop)
    [DecidablePred P] : R.depViolOn P = (Finset.univ.filter P \ Finset.univ.image f).card := by
  rw [depViolOn_eq]
  congr 2
  ext j
  simp [mem_iff_of_graph hf]

theorem uniformityViol_eq_zero_of_graph (hf : R.rel = Function.graph f)
    (hinj : Function.Injective f) : R.uniformityViol = 0 :=
  R.uniformityViol_eq_zero_iff.2 <| hf ▸ fun _ _ _ h h' ↦ hinj (h.trans h'.symm)

end Range

/-! ### The correspondence of a relation between two families -/

section OfRel

variable {β γ : Type*} {R : β → γ → Prop} [DecidableRel R]

/-- MAX is satisfied on the correspondence of `R` exactly when every member of the first family
bears `R` to some member of the second. -/
theorem maxViol_ofRel_eq_zero_iff [Fintype ι] [DecidableEq ι] [Fintype κ] {a : ι → β}
    {b : κ → γ} :
    (ofRel R a b).maxViol = 0 ↔ ∀ i, ∃ j, R (a i) (b j) := by
  rw [maxViol_eq_zero_iff, Set.eq_univ_iff_forall]
  exact forall_congr' fun i ↦
    ⟨fun ⟨j, h⟩ ↦ ⟨j, mem_ofRel.1 h⟩, fun ⟨j, h⟩ ↦ ⟨j, mem_ofRel.2 h⟩⟩

variable (R) (l : List β) (m : List γ)

/-- MAX on the correspondence of `R` between the positions of two lists counts the members of the
first bearing `R` to no member of the second. -/
theorem maxViol_ofRel_get :
    (ofRel R l.get m.get).maxViol = l.countP fun a ↦ ∀ b ∈ m, ¬R a b := by
  have hset : Finset.univ \ (ofRel R l.get m.get).image Prod.fst =
      Finset.univ.filter fun i : Fin l.length ↦ ∀ b ∈ m, ¬R (l.get i) b := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, mem_ofRel,
      Prod.exists, exists_and_right, exists_eq_right, not_exists, Finset.mem_filter]
    exact ⟨fun h b hb ↦ by obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hb; exact h j,
      fun h j ↦ h _ (List.get_mem ..)⟩
  have hcount : l.countP (fun a ↦ ∀ b ∈ m, ¬R a b) =
      ((List.finRange l.length).filter fun i ↦ ∀ b ∈ m, ¬R (l.get i) b).length := by
    calc l.countP (fun a ↦ ∀ b ∈ m, ¬R a b)
        = ((List.finRange l.length).map l.get).countP fun a ↦ ∀ b ∈ m, ¬R a b := by
          rw [List.map_get_finRange]
      _ = _ := by rw [List.countP_map, List.countP_eq_length_filter]; rfl
  rw [maxViol, hset, hcount, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext i
  simp

/-- DEP on the correspondence of `R` between the positions of two lists counts the members of the
second to which no member of the first bears `R`. -/
theorem depViol_ofRel_get :
    (ofRel R l.get m.get).depViol = m.countP fun b ↦ ∀ a ∈ l, ¬R a b := by
  rw [depViol, inv_ofRel, maxViol_ofRel_get]

variable {R l m}

theorem maxViol_ofRel_get_eq_zero_iff :
    (ofRel R l.get m.get).maxViol = 0 ↔ ∀ a ∈ l, ∃ b ∈ m, R a b := by
  simp [maxViol_ofRel_get, List.countP_eq_zero]

end OfRel

/-! ### Composition -/

section Comp

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {R : Correspondence ι κ}

/-- MAX satisfies the faithfulness triangle inequality, provided the first correspondence does not
coalesce: a position the composite deletes is deleted by the first factor, or its one correspondent
is deleted by the second. -/
theorem maxViol_comp_le [DecidableEq μ] {S : Correspondence κ μ}
    (hR : R.uniformityViol = 0) : (R.comp S).maxViol ≤ R.maxViol + S.maxViol := by
  rw [uniformityViol_eq_zero_iff] at hR
  have hsub : Finset.univ \ (R.comp S).image Prod.fst ⊆
      (Finset.univ \ R.image Prod.fst) ∪
        ((R.image Prod.fst) \ (R.comp S).image Prod.fst) := fun i hi ↦ by
    by_cases h : i ∈ R.image Prod.fst
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, (Finset.mem_sdiff.1 hi).2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ?_ _))
  refine Finset.card_le_card_of_forall_subsingleton (fun i j ↦ (i, j) ∈ R) (fun i hi ↦ ?_)
    fun j _ i hi i' hi' ↦ hR hi.2 hi'.2
  obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.1 hi
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hi
  refine ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hj ↦ hi' ?_⟩, hij⟩
  obtain ⟨⟨j, k⟩, hjk, rfl⟩ := Finset.mem_image.1 hj
  exact Finset.mem_image.2 ⟨(i, k), mem_comp.2 ⟨j, hij, hjk⟩, rfl⟩

variable [DecidableEq μ] {S : Correspondence κ μ}

/-- A composite whose second correspondence deletes nothing deletes what its first does. -/
theorem maxViol_comp_eq (hS : S.maxViol = 0) : (R.comp S).maxViol = R.maxViol := by
  rw [maxViol_eq_zero_iff, Set.eq_univ_iff_forall] at hS
  unfold maxViol
  congr 2
  ext i
  simp only [Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_comp]
  exact ⟨fun ⟨_, j, h, _⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ (hS j).imp fun k hk ↦ ⟨j, h, hk⟩⟩

/-- A composite whose second correspondence breaks nothing breaks no more than its first. -/
theorem integrityViol_comp_le (hS : S.integrityViol = 0) :
    (R.comp S).integrityViol ≤ R.integrityViol := by
  rw [integrityViol_eq_zero_iff] at hS
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.one_lt_card_iff, Prod.exists]
    at hi ⊢
  obtain ⟨_, k, _, k', ⟨h, rfl⟩, ⟨h', rfl⟩, hne⟩ := hi
  obtain ⟨j, hj, hk⟩ := mem_comp.1 h
  obtain ⟨j', hj', hk'⟩ := mem_comp.1 h'
  exact ⟨_, j, _, j', ⟨hj, rfl⟩, ⟨hj', rfl⟩, fun e ↦ hne <| by
    obtain rfl := (Prod.ext_iff.1 e).2
    exact Prod.ext rfl (hS hk hk')⟩

omit [Fintype ι] in
/-- A composite inserts no more than its first correspondence, provided the second neither inserts
nor breaks. -/
theorem depViol_comp_le [Fintype μ] (hS : S.depViol = 0) (hb : S.integrityViol = 0) :
    (R.comp S).depViol ≤ R.depViol := by
  rw [depViol_eq_zero_iff, Set.eq_univ_iff_forall] at hS
  rw [integrityViol_eq_zero_iff] at hb
  rw [depViol_eq, depViol_eq]
  choose g hg using hS
  refine Finset.card_le_card_of_injOn g (fun k hk ↦ ?_) fun k _ k' _ h ↦ hb (hg k) (h ▸ hg k')
  simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
    Finset.mem_coe, Finset.mem_image, Prod.exists, exists_eq_right] at hk ⊢
  exact fun ⟨i, hi⟩ ↦ hk ⟨i, mem_comp.2 ⟨_, hi, hg k⟩⟩

/-- A composite coalesces no more than its first correspondence, provided the second neither
coalesces nor breaks. -/
theorem uniformityViol_comp_le [Fintype μ] (hS : S.uniformityViol = 0) (hb : S.integrityViol = 0) :
    (R.comp S).uniformityViol ≤ R.uniformityViol := by
  rw [uniformityViol_eq_zero_iff] at hS
  rw [integrityViol_eq_zero_iff] at hb
  refine Finset.card_le_card_of_forall_subsingleton (fun k j ↦ (j, k) ∈ S) (fun k hk ↦ ?_)
    fun j _ k hk k' hk' ↦ hb hk.2 hk'.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.one_lt_card_iff, Prod.exists]
    at hk ⊢
  obtain ⟨_, i, _, i', ⟨h, rfl⟩, ⟨h', rfl⟩, hne⟩ := hk
  obtain ⟨j, hj, hk⟩ := mem_comp.1 (mem_inv.1 h)
  obtain ⟨j', hj', hk'⟩ := mem_comp.1 (mem_inv.1 h')
  obtain rfl := hS hk hk'
  exact ⟨j, ⟨_, i, _, i', ⟨mem_inv.2 hj, rfl⟩, ⟨mem_inv.2 hj', rfl⟩,
    fun e ↦ hne (Prod.ext rfl (Prod.ext_iff.1 e).2)⟩, hk⟩

omit [Fintype ι] in
/-- When the second correspondence breaks nothing, the pairs of a composite that satisfy a
condition are no more than the pairs of the first correspondence that satisfy another, if the
second condition holds of the first correspondence whenever the first holds of the composite. The
conditions are on two pairs at a time, as in LINEARITY. -/
theorem card_filter_product_comp_le (hb : S.integrityViol = 0)
    {p : (ι × μ) × ι × μ → Prop} {q : (ι × κ) × ι × κ → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ ⦃i j k i' j' k'⦄, (j, k) ∈ S → (j', k') ∈ S → p ((i, k), i', k') → q ((i, j), i', j')) :
    ((R.comp S ×ˢ R.comp S).filter p).card ≤ ((R ×ˢ R).filter q).card := by
  rw [integrityViol_eq_zero_iff] at hb
  refine Finset.card_le_card_of_forall_subsingleton (fun x y ↦
    (x.1.1 = y.1.1 ∧ (y.1.2, x.1.2) ∈ S) ∧ x.2.1 = y.2.1 ∧ (y.2.2, x.2.2) ∈ S) ?_ ?_
  · rintro ⟨⟨i, k⟩, i', k'⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, mem_comp] at hx
    obtain ⟨⟨⟨j, hj, hk⟩, j', hj', hk'⟩, hp⟩ := hx
    exact ⟨((i, j), i', j'), Finset.mem_filter.2 ⟨Finset.mk_mem_product hj hj', h hk hk' hp⟩,
      ⟨rfl, hk⟩, rfl, hk'⟩
  · rintro ⟨⟨i, j⟩, i', j'⟩ - ⟨⟨a, k⟩, a', k'⟩ ⟨-, ⟨rfl, h₁⟩, rfl, h₂⟩
      ⟨⟨b, l⟩, b', l'⟩ ⟨-, ⟨rfl, h₁'⟩, rfl, h₂'⟩
    exact Prod.ext (Prod.ext rfl (hb h₁ h₁')) (Prod.ext rfl (hb h₂ h₂'))

end Comp

end OptimalityTheory.Correspondence
