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

Four faithfulness constraints read the number of correspondents of a position, its degree in a
correspondence $ℜ$. MAX counts the positions of the first structure of degree $0$, and INTEGRITY
those of degree more than $1$. DEP and UNIFORMITY are the same two counts for the second structure.
A larger correspondence violates MAX and DEP no more often.

MAX satisfies the faithfulness triangle inequality when the first correspondence has no
coalescence: a composite deletes no more positions than its two factors together. If the second
correspondence satisfies a constraint, the composite violates it no more than the first does. For
MAX and INTEGRITY this holds of any two correspondences, and for DEP and UNIFORMITY when the second
does not break a position.

## Main definitions

* `Correspondence.degree R i`: the number of correspondents of the position `i`.
* `Correspondence.unmatched R`: the positions without a correspondent.
* `Correspondence.maxViol`, `Correspondence.depViol`: the number of positions without a
  correspondent.
* `Correspondence.integrityViol`, `Correspondence.uniformityViol`: the positions with several.
* `Correspondence.ofPairs l`, `Correspondence.ofMap f`: the correspondences between the positions of
  two strings given by a list of pairs and by a map.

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
`Correspondence.inv`, and UNIFORMITY is INTEGRITY. MAX restricted to some positions, as in MAX-V,
MAX-C, and the positional faithfulness constraints, is the cardinality of a filter of
`Correspondence.unmatched`.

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

section Degree

variable [DecidableEq ι]

/-- The *degree* of a position is the number of its correspondents. -/
def degree (R : Correspondence ι κ) (i : ι) : ℕ := (R.filter fun x ↦ x.1 = i).card

theorem degree_eq_zero_iff {R : Correspondence ι κ} {i : ι} :
    R.degree i = 0 ↔ ∀ j, (i, j) ∉ R := by
  simp only [degree, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Prod.forall]
  exact ⟨fun h j hj ↦ h i j hj rfl, fun h _ j hj e ↦ h j (e ▸ hj)⟩

theorem one_lt_degree_iff {R : Correspondence ι κ} {i : ι} :
    1 < R.degree i ↔ ∃ j j', (i, j) ∈ R ∧ (i, j') ∈ R ∧ j ≠ j' := by
  simp only [degree, Finset.one_lt_card_iff, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, j, _, j', ⟨h, e⟩, ⟨h', e'⟩, hne⟩ ↦
    ⟨j, j', e ▸ h, e' ▸ h', fun hj ↦ hne (Prod.ext (e.trans e'.symm) hj)⟩,
    fun ⟨j, j', h, h', hne⟩ ↦ ⟨i, j, i, j', ⟨h, rfl⟩, ⟨h', rfl⟩, fun e ↦ hne (congrArg Prod.snd e)⟩⟩

end Degree

section Domain

variable [Fintype ι] [DecidableEq ι]

/-- The positions of the first string without a correspondent in the second. -/
def unmatched (R : Correspondence ι κ) : Finset ι := Finset.univ.filter fun i ↦ R.degree i = 0

@[simp] theorem mem_unmatched {R : Correspondence ι κ} {i : ι} :
    i ∈ R.unmatched ↔ ∀ j, (i, j) ∉ R := by
  simp [unmatched, degree_eq_zero_iff]

/-- MAX counts the positions of the first string without a correspondent in the second. -/
def maxViol (R : Correspondence ι κ) : ℕ := R.unmatched.card

/-- INTEGRITY counts the positions of the first string with more than one correspondent. -/
def integrityViol (R : Correspondence ι κ) : ℕ := (Finset.univ.filter fun i ↦ 1 < R.degree i).card

theorem maxViol_eq_zero_iff (R : Correspondence ι κ) : R.maxViol = 0 ↔ R.rel.dom = Set.univ := by
  simp [maxViol, Finset.eq_empty_iff_forall_notMem, Set.eq_univ_iff_forall]

theorem integrityViol_eq_zero_iff (R : Correspondence ι κ) :
    R.integrityViol = 0 ↔ Relator.RightUnique (· ~[R.rel] ·) := by
  simp only [integrityViol, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    forall_const, one_lt_degree_iff, not_exists, not_and, not_not]
  exact forall_congr' fun _ ↦ forall₂_congr fun _ _ ↦ Iff.rfl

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
  Finset.card_le_card fun _ hi ↦ mem_unmatched.2 fun j hj ↦ mem_unmatched.1 hi j (h hj)

end Domain

/-! ### DEP and UNIFORMITY

Each constraint on the range is the constraint on the domain of the converse. -/

section Range

variable [Fintype κ] [DecidableEq κ]

/-- DEP counts the positions of the second string without a correspondent in the first. -/
def depViol (R : Correspondence ι κ) : ℕ :=
  R.inv.maxViol

/-- UNIFORMITY counts the positions of the second string with more than one correspondent. -/
def uniformityViol (R : Correspondence ι κ) : ℕ :=
  R.inv.integrityViol

variable (R : Correspondence ι κ) (S : Correspondence κ ι)

@[simp] theorem maxViol_inv : R.inv.maxViol = R.depViol := rfl

@[simp] theorem depViol_inv : S.inv.depViol = S.maxViol := by rw [depViol, inv_inv]

@[simp] theorem integrityViol_inv : R.inv.integrityViol = R.uniformityViol := rfl

@[simp] theorem uniformityViol_inv : S.inv.uniformityViol = S.integrityViol := by
  rw [uniformityViol, inv_inv]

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
  have hset : (ofRel R l.get m.get).unmatched =
      Finset.univ.filter fun i : Fin l.length ↦ ∀ b ∈ m, ¬R (l.get i) b := by
    ext i
    simp only [mem_unmatched, mem_ofRel, Finset.mem_filter, Finset.mem_univ, true_and]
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

/-! ### Correspondences between the positions of two strings -/

section Fin

variable {m n : ℕ}

/-- The correspondence that relates the positions paired in `l`. -/
def ofPairs (l : List (ℕ × ℕ)) : Correspondence (Fin m) (Fin n) :=
  Finset.univ.filter fun x ↦ ((x.1 : ℕ), (x.2 : ℕ)) ∈ l

@[simp] theorem mem_ofPairs {l : List (ℕ × ℕ)} {k : Fin m} {j : Fin n} :
    (k, j) ∈ ofPairs l ↔ ((k : ℕ), (j : ℕ)) ∈ l := by simp [ofPairs]

/-- The index pairs `(0, 0), …, (k - 1, k - 1)` of two strings paired position by position. -/
def diagonalPairs (k : ℕ) : List (ℕ × ℕ) := (List.range k).map fun i ↦ (i, i)

/-- The correspondence of a map `f` of positions, which relates `k` to `f k` when `f k` is a
position of the second string. -/
def ofMap (f : ℕ → ℕ) : Correspondence (Fin m) (Fin n) := Finset.univ.filter fun x ↦ f x.1 = x.2

variable {f : ℕ → ℕ}

@[simp] theorem mem_ofMap {k : Fin m} {j : Fin n} : (k, j) ∈ ofMap f ↔ f k = j := by simp [ofMap]

theorem maxViol_ofMap (hf : ∀ k < m, f k < n) :
    (ofMap f : Correspondence (Fin m) (Fin n)).maxViol = 0 :=
  (maxViol_eq_zero_iff _).2 <| Set.eq_univ_of_forall fun k ↦ ⟨⟨f k, hf k k.2⟩, mem_ofMap.2 rfl⟩

theorem integrityViol_ofMap : (ofMap f : Correspondence (Fin m) (Fin n)).integrityViol = 0 :=
  (integrityViol_eq_zero_iff _).2 fun _ _ _ h h' ↦
    Fin.ext ((mem_ofMap.1 h).symm.trans (mem_ofMap.1 h'))

theorem uniformityViol_ofMap (hf : f.Injective) :
    (ofMap f : Correspondence (Fin m) (Fin n)).uniformityViol = 0 :=
  (uniformityViol_eq_zero_iff _).2 fun _ _ _ h h' ↦
    Fin.ext (hf ((mem_ofMap.1 h).trans (mem_ofMap.1 h').symm))

end Fin

/-! ### Composition -/

section Comp

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {R : Correspondence ι κ}

/-- MAX satisfies the faithfulness triangle inequality, provided the first correspondence does not
coalesce: a position the composite deletes is deleted by the first factor, or its one correspondent
is deleted by the second. -/
theorem maxViol_comp_le [DecidableEq μ] {S : Correspondence κ μ}
    (hR : R.uniformityViol = 0) : (R.comp S).maxViol ≤ R.maxViol + S.maxViol := by
  rw [uniformityViol_eq_zero_iff] at hR
  rw [Nat.add_comm, ← Nat.sub_le_iff_le_add]
  refine (Finset.le_card_sdiff _ _).trans ?_
  refine Finset.card_le_card_of_forall_subsingleton (fun i j ↦ (i, j) ∈ R) (fun i hi ↦ ?_)
    fun j _ i hi i' hi' ↦ hR hi.2 hi'.2
  simp only [Finset.mem_sdiff, mem_unmatched, mem_comp, not_exists, not_and, not_forall,
    not_not] at hi
  obtain ⟨hi, j, hij⟩ := hi
  exact ⟨j, mem_unmatched.2 fun k ↦ hi k j hij, hij⟩

variable [DecidableEq μ] {S : Correspondence κ μ}

/-- A composite whose second correspondence deletes nothing deletes what its first does. -/
theorem maxViol_comp_eq (hS : S.maxViol = 0) : (R.comp S).maxViol = R.maxViol := by
  rw [maxViol_eq_zero_iff, Set.eq_univ_iff_forall] at hS
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [mem_unmatched, mem_comp, not_exists, not_and]
  exact ⟨fun h j hj ↦ (hS j).elim fun k hk ↦ h k j hj hk, fun h _ j hj ↦ absurd hj (h j)⟩

/-- A composite whose second correspondence breaks nothing breaks no more than its first. -/
theorem integrityViol_comp_le (hS : S.integrityViol = 0) :
    (R.comp S).integrityViol ≤ R.integrityViol := by
  rw [integrityViol_eq_zero_iff] at hS
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_lt_degree_iff, mem_comp] at hi ⊢
  obtain ⟨k, k', ⟨j, hj, hk⟩, ⟨j', hj', hk'⟩, hne⟩ := hi
  exact ⟨j, j', hj, hj', fun e ↦ hne (hS hk (e ▸ hk'))⟩

omit [Fintype ι] in
/-- A composite inserts no more than its first correspondence, provided the second neither inserts
nor breaks. -/
theorem depViol_comp_le [Fintype μ] (hS : S.depViol = 0) (hb : S.integrityViol = 0) :
    (R.comp S).depViol ≤ R.depViol := by
  rw [depViol_eq_zero_iff, Set.eq_univ_iff_forall] at hS
  rw [integrityViol_eq_zero_iff] at hb
  choose g hg using hS
  refine Finset.card_le_card_of_injOn g (fun k hk ↦ ?_) fun k _ k' _ h ↦ hb (hg k) (h ▸ hg k')
  simp only [Finset.mem_coe, mem_unmatched, mem_inv, mem_comp, not_exists, not_and] at hk ⊢
  exact fun i hi ↦ hk i _ hi (hg k)

/-- A composite coalesces no more than its first correspondence, provided the second neither
coalesces nor breaks. -/
theorem uniformityViol_comp_le [Fintype μ] (hS : S.uniformityViol = 0) (hb : S.integrityViol = 0) :
    (R.comp S).uniformityViol ≤ R.uniformityViol := by
  rw [uniformityViol_eq_zero_iff] at hS
  rw [integrityViol_eq_zero_iff] at hb
  refine Finset.card_le_card_of_forall_subsingleton (fun k j ↦ (j, k) ∈ S) (fun k hk ↦ ?_)
    fun j _ k hk k' hk' ↦ hb hk.2 hk'.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_lt_degree_iff, mem_inv, mem_comp]
    at hk ⊢
  obtain ⟨i, i', ⟨j, hj, hk⟩, ⟨j', hj', hk'⟩, hne⟩ := hk
  exact ⟨j, ⟨i, i', hj, hS hk hk' ▸ hj', hne⟩, hk⟩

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
