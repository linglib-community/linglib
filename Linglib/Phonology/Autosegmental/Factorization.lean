/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.Irreducible.Lemmas
public import Mathlib.Algebra.Group.Submonoid.Saturation
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Linglib.Phonology.Autosegmental.Basic

/-!
# Factorization of autosegmental representations

A *cut* of a representation is a position on each tier that no line crosses: a line starts before
the cut on one tier exactly when it ends before the cut on the other. The factorizations `X = Y * Z`
are the cuts of `X`, with `Y` the part before the cut and `Z` the part after it. So concatenation
is cancellative, the empty representation is the only unit, and every representation on finitely
many tiers is a product of irreducible ones.

The irreducible factors are not in a unique order, since representations on disjoint sets of tiers
commute, but this is the only freedom: two sequences of irreducible representations have the same
product exactly when one becomes the other by exchanging neighbours on disjoint sets of tiers.

## Main definitions

* `AR.IsCut X c`: no line of `X` crosses the positions `c`.
* `AR.take c X`, `AR.drop c X`: the parts of `X` before and from the positions `c`.
* `AR.ofIrreducibles`: the product of a sequence of irreducible representations.

## Main results

* `AR.take_mul_drop`: a representation is the product of its parts at a cut.
* `AR.eq_and_eq_of_mul_eq_mul`: a factorization is determined by the lengths of the words of its
  left factor.
* `AR.irreducible_iff_isCut`: a nonempty representation is irreducible exactly when it has only the
  two trivial cuts.
* `AR.eq_or_disjoint_support_of_mul_eq_mul`: two irreducible representations that begin the same
  representation are equal or are on disjoint sets of tiers.
* `AR.irreduciblesEquiv`: on finitely many tiers, the representations are the sequences of
  irreducible ones, taken up to changing the places of neighbours on disjoint sets of tiers.

## References

* [jardine-heinz-2015]
-/

@[expose] public section

namespace Autosegmental.AR

variable {ι : Type*} {τ : ι → Type*} {X Y X' Y' : AR τ} {c : ι → ℕ}

/-! ### Cuts -/

variable (X c) in
/-- No line of `X` joins a position before `c` to a position at or after `c`. -/
def IsCut : Prop := ∀ ⦃i j p q⦄, X.Link i j p q → (p < c i ↔ q < c j)

variable (X Y) in
theorem isCut_mul : (X * Y).IsCut fun i ↦ (X.word i).length := fun i j p q h ↦ by
  rcases (link_mul i j p q).1 h with h | ⟨hp, hq, -⟩
  · exact iff_of_true h.lt_left h.lt_right
  · exact iff_of_false hp.not_gt hq.not_gt

variable (c X) in
/-- The part of `X` before the positions `c`. -/
def take : AR τ where
  word i := (X.word i).take (c i)
  lines i j := (X.lines i j).filter fun x ↦ x.1 < c i ∧ x.2 < c j
  lines_self i := by simp [X.lines_self]
  swap_mem_lines i j p q h := by
    simp only [Finset.mem_filter] at h ⊢
    exact ⟨X.swap_mem_lines h.1, h.2.symm⟩
  fst_lt_of_mem_lines i j p q h := by
    simp only [Finset.mem_filter] at h
    exact List.length_take ▸ lt_min h.2.1 (X.fst_lt_of_mem_lines h.1)

variable (c X) in
/-- The part of `X` from the positions `c` on. -/
def drop : AR τ where
  word i := (X.word i).drop (c i)
  lines i j := (Finset.range (X.word i).length ×ˢ Finset.range (X.word j).length).filter
    fun x ↦ X.Link i j (c i + x.1) (c j + x.2)
  lines_self i := by simp [Link, X.lines_self]
  swap_mem_lines i j p q h := by
    simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨h.1.symm, h.2.symm⟩
  fst_lt_of_mem_lines i j p q h := by
    simp only [Finset.mem_filter] at h
    have := h.2.lt_left
    simp only [List.length_drop]
    omega

@[simp] theorem word_take (i : ι) : (X.take c).word i = (X.word i).take (c i) := rfl

@[simp] theorem word_drop (i : ι) : (X.drop c).word i = (X.word i).drop (c i) := rfl

@[simp] theorem link_take {i j : ι} {p q : ℕ} :
    (X.take c).Link i j p q ↔ X.Link i j p q ∧ p < c i ∧ q < c j :=
  Finset.mem_filter

@[simp] theorem link_drop {i j : ι} {p q : ℕ} :
    (X.drop c).Link i j p q ↔ X.Link i j (c i + p) (c j + q) := by
  refine Finset.mem_filter.trans (and_iff_right_of_imp fun h ↦ ?_)
  have := Link.lt_left h
  have := Link.lt_right h
  simp only [Finset.mem_product, Finset.mem_range]
  omega

/-- A representation is the product of its parts at a cut. -/
theorem take_mul_drop (h : X.IsCut c) : X.take c * X.drop c = X := by
  refine ext (funext fun i ↦ List.take_append_drop ..) fun i j p q ↦ ?_
  simp only [link_mul, link_take, link_drop, word_take, List.length_take]
  constructor
  · rintro (⟨hl, -⟩ | ⟨hp, hq, hl⟩)
    · exact hl
    · have := hl.lt_left
      have := hl.lt_right
      rwa [min_eq_left (by omega), min_eq_left (by omega), Nat.add_sub_cancel' (by omega),
        Nat.add_sub_cancel' (by omega)] at hl
  · intro hl
    have := hl.lt_left
    have := hl.lt_right
    by_cases hp : p < c i
    · exact .inl ⟨hl, hp, (h hl).1 hp⟩
    · have hq : ¬ q < c j := fun hq ↦ hp ((h hl).2 hq)
      exact .inr ⟨by omega, by omega, by
        rwa [min_eq_left (by omega), min_eq_left (by omega), Nat.add_sub_cancel' (by omega),
          Nat.add_sub_cancel' (by omega)]⟩

/-! ### Cancellation -/

/-- A factorization is determined by the lengths of the words of its left factor. -/
theorem eq_and_eq_of_mul_eq_mul (h : X * Y = X' * Y')
    (hl : ∀ i, (X.word i).length = (X'.word i).length) : X = X' ∧ Y = Y' := by
  have hw (i : ι) := List.append_inj (congrFun (congrArg word h) i) (hl i)
  have hL (i j : ι) (p q : ℕ) := link_mul (X := X) (Y := Y) i j p q
  simp only [h, link_mul, ← hl] at hL
  refine ⟨ext (funext fun i ↦ (hw i).1) fun i j p q ↦ ?_,
    ext (funext fun i ↦ (hw i).2) fun i j p q ↦ ?_⟩
  · have := hL i j p q
    constructor <;> intro hpq
    · have h₁ := hpq.lt_left
      exact (this.2 (.inl hpq)).resolve_right fun h ↦ by omega
    · have h₁ := hpq.lt_left
      rw [← hl] at h₁
      exact (this.1 (.inl hpq)).resolve_right fun h ↦ by omega
  · have := hL i j ((X.word i).length + p) ((X.word j).length + q)
    simp only [Nat.le_add_right, Nat.add_sub_cancel_left, true_and] at this
    constructor <;> intro hpq
    · exact (this.2 (.inr hpq)).resolve_left fun h ↦ by have := h.lt_left; rw [← hl] at this; omega
    · exact (this.1 (.inr hpq)).resolve_left fun h ↦ by have := h.lt_left; omega

instance : IsCancelMul (AR τ) where
  mul_left_cancel _ _ _ h := (eq_and_eq_of_mul_eq_mul h fun _ ↦ rfl).2
  mul_right_cancel X Y Z h := (eq_and_eq_of_mul_eq_mul h fun i ↦ by
    have := congrArg (fun W ↦ (W.word i).length) h
    simpa using this).1

theorem eq_one_iff : X = 1 ↔ ∀ i, X.word i = [] := by
  refine ⟨fun h i ↦ by simp [h], fun h ↦ ext (funext h) fun i j p q ↦
    iff_of_false (fun hl ↦ ?_) (not_link_one i j p q)⟩
  simpa [h] using hl.lt_left

instance : Subsingleton (AR τ)ˣ := ⟨fun u v ↦ by
  have (u : (AR τ)ˣ) : (u : AR τ) = 1 := eq_one_iff.2 fun i ↦
    (List.append_eq_nil_iff.1 (congrFun (congrArg word u.mul_inv) i)).1
  exact Units.ext ((this u).trans (this v).symm)⟩

/-! ### Irreducible representations -/

/-- A nonempty representation is irreducible exactly when it has only the two trivial cuts. -/
theorem irreducible_iff_isCut : Irreducible X ↔ X ≠ 1 ∧ ∀ c, X.IsCut c →
    (∀ i, c i ≤ (X.word i).length) → (∀ i, c i = 0) ∨ ∀ i, c i = (X.word i).length := by
  rw [irreducible_iff, isUnit_iff_eq_one]
  refine and_congr_right fun _ ↦ ⟨fun h c hc hle ↦ ?_, fun h Y Z hX ↦ ?_⟩
  · refine (h (take_mul_drop hc).symm).imp (fun h i ↦ ?_) fun h i ↦ ?_ <;>
      rw [isUnit_iff_eq_one, eq_one_iff] at h
    · have := congrArg List.length (h i)
      rw [word_take, List.length_take, List.length_nil, min_eq_left (hle i)] at this
      exact this
    · exact (hle i).antisymm (List.drop_eq_nil_iff.1 (h i))
  · subst hX
    simp only [isUnit_iff_eq_one, eq_one_iff, ← List.length_eq_zero_iff]
    exact (h _ (isCut_mul Y Z) (by simp)).imp id fun h i ↦ by simpa using h i

theorem NoCrossing.drop (h : X.NoCrossing) : (X.drop c).NoCrossing := fun i j ↦
  isChain_lines_iff.2 fun p q p' q' h₁ h₂ hlt ↦ by
    have := isChain_lines_iff.1 (h i j) (link_drop.1 h₁) (link_drop.1 h₂) (by omega)
    omega

theorem NoCrossing.of_mul_left (h : (X * Y).NoCrossing) : X.NoCrossing := fun i j ↦
  (h i j).mono fun _ hx ↦ by
    simp only [lines_mul, Finset.coe_union]
    exact .inl hx

theorem NoCrossing.of_mul_right (h : (X * Y).NoCrossing) : Y.NoCrossing := fun i j ↦
  isChain_lines_iff.2 fun p q p' q' h₁ h₂ hlt ↦ by
    have := isChain_lines_iff.1 (h i j) (p := (X.word i).length + p) (q := (X.word j).length + q)
      (p' := (X.word i).length + p') (q' := (X.word j).length + q')
      ((link_mul ..).2 (.inr (by simpa using h₁))) ((link_mul ..).2 (.inr (by simpa using h₂)))
      (by omega)
    omega

theorem noCrossing_mul_iff : (X * Y).NoCrossing ↔ X.NoCrossing ∧ Y.NoCrossing :=
  ⟨fun h ↦ ⟨h.of_mul_left, h.of_mul_right⟩, fun h ↦ h.1.mul h.2⟩

variable (X) in
/-- A representation on finitely many tiers is a product of irreducible representations. -/
theorem exists_list_prod_eq [Finite ι] :
    ∃ l : List (AR τ), (∀ Y ∈ l, Irreducible Y) ∧ l.prod = X := by
  cases nonempty_fintype ι
  induction hn : ∑ i, (X.word i).length using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  by_cases h1 : X = 1
  · exact ⟨[], by simp, h1.symm⟩
  by_cases hirr : Irreducible X
  · exact ⟨[X], by simpa using hirr, by simp⟩
  obtain ⟨Y, Z, hY, hZ, rfl⟩ :=
    (irreducible_or_factor (isUnit_iff_eq_one.not.2 h1)).resolve_left hirr
  have hpos {W : AR τ} (hW : ¬ IsUnit W) : 0 < ∑ i, (W.word i).length := by
    rw [isUnit_iff_eq_one, eq_one_iff, not_forall] at hW
    obtain ⟨i, hi⟩ := hW
    exact (List.length_pos_iff.2 hi).trans_le
      (Finset.single_le_sum (f := fun i ↦ (W.word i).length) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
  have := hpos hY
  have := hpos hZ
  simp only [word_mul, List.length_append, Finset.sum_add_distrib] at hn
  obtain ⟨l, hl, rfl⟩ := ih _ (by omega) Y rfl
  obtain ⟨m, hm, rfl⟩ := ih _ (by omega) Z rfl
  exact ⟨l ++ m, fun Y h ↦ (List.mem_append.1 h).elim (hl Y) (hm Y), List.prod_append⟩

theorem NoCrossing.mulSaturated_submonoid : (submonoid τ).MulSaturated :=
  fun _ _ ↦ noCrossing_mul_iff.1

theorem noCrossing_prod_iff {l : List (AR τ)} : l.prod.NoCrossing ↔ ∀ X ∈ l, X.NoCrossing := by
  induction l with
  | nil => simp
  | cons X l ih => simp [noCrossing_mul_iff, ih]

/-! ### Uniqueness -/

theorem IsCut.inf {d : ι → ℕ} (hc : X.IsCut c) (hd : X.IsCut d) :
    X.IsCut fun i ↦ min (c i) (d i) := fun i j p q h ↦ by
  simp only [lt_min_iff, hc h, hd h]

theorem IsCut.of_mul_left (h : (X * Y).IsCut c) : X.IsCut c := fun i j p q hl ↦
  h ((link_mul i j p q).2 (.inl hl))

/-- Two irreducible representations that begin the same representation are equal or are on
disjoint sets of tiers. -/
theorem eq_or_disjoint_support_of_mul_eq_mul (hX : Irreducible X) (hX' : Irreducible X')
    (h : X * Y = X' * Y') : X = X' ∨ Disjoint X.support X'.support := by
  have hc := (isCut_mul X Y).inf (h ▸ isCut_mul X' Y')
  rcases (irreducible_iff_isCut.1 hX).2 _ hc.of_mul_left fun i ↦ min_le_left .. with h₁ | h₁
  · refine .inr (Set.disjoint_left.2 fun i hi hi' ↦ ?_)
    have := h₁ i
    have := List.length_pos_iff.2 hi
    have := List.length_pos_iff.2 hi'
    omega
  rcases (irreducible_iff_isCut.1 hX').2 _ (h ▸ hc).of_mul_left fun i ↦ min_le_right .. with
    h₂ | h₂
  · refine .inr (Set.disjoint_left.2 fun i hi hi' ↦ ?_)
    have := h₂ i
    have := List.length_pos_iff.2 hi
    have := List.length_pos_iff.2 hi'
    omega
  · exact .inl (eq_and_eq_of_mul_eq_mul h fun i ↦ (h₁ i).symm.trans (h₂ i)).1

/-- If `X` and `X'` begin the same representation and are on disjoint sets of tiers, then `X` begins
what follows `X'`. -/
theorem exists_eq_mul_of_disjoint_support (hd : Disjoint X.support X'.support)
    (h : X * Y = X' * Y') : ∃ Z, Y' = X * Z := by
  have h0 (i : ι) : X.word i = [] ∨ X'.word i = [] := by
    by_contra! hi
    exact Set.disjoint_left.1 hd hi.1 hi.2
  have hL (i j : ι) (p q : ℕ) := link_mul (X := X) (Y := Y) i j p q
  simp only [h, link_mul] at hL
  have hc : Y'.IsCut fun i ↦ (X.word i).length := fun i j p q hl ↦ by
    have hcut := (h ▸ isCut_mul X Y) ((link_mul i j _ _).2 (.inr
      ⟨Nat.le_add_right .., Nat.le_add_right .., by simpa using hl⟩) : (X' * Y').Link i j
        ((X'.word i).length + p) ((X'.word j).length + q))
    rcases h0 i with hi | hi <;> rcases h0 j with hj | hj <;> simp [hi, hj] at hcut ⊢ <;> omega
  refine ⟨Y'.drop fun i ↦ (X.word i).length, ?_⟩
  conv_lhs => rw [← take_mul_drop hc]
  congr 1
  have hw (i : ι) (hi : X'.word i = []) : X.word i ++ Y.word i = Y'.word i := by
    simpa [hi] using congrFun (congrArg word h) i
  refine ext (funext fun i ↦ ?_) fun i j p q ↦ ?_
  · rcases h0 i with hi | hi
    · simp [hi]
    · simp [← hw i hi]
  · have := hL i j p q
    rw [link_take]
    constructor
    · rintro ⟨hl, hp, hq⟩
      have hi := (h0 i).resolve_left (List.length_pos_iff.1 (by omega))
      have hj := (h0 j).resolve_left (List.length_pos_iff.1 (by omega))
      exact (this.1 (.inr (by simpa [hi, hj] using hl))).resolve_right (by omega)
    · intro hl
      have hp := hl.lt_left
      have hq := hl.lt_right
      have hi := (h0 i).resolve_left (List.length_pos_iff.1 (by omega))
      have hj := (h0 j).resolve_left (List.length_pos_iff.1 (by omega))
      refine ⟨?_, hp, hq⟩
      simpa [hi, hj] using (this.2 (.inl hl)).resolve_left fun h ↦ by
        simpa [hi] using h.lt_left

variable (τ) in
/-- The relations that let two irreducible representations on disjoint sets of tiers change
places. -/
inductive SwapRel : FreeMonoid {X : AR τ // Irreducible X} →
    FreeMonoid {X : AR τ // Irreducible X} → Prop
  | swap (X Y : {X : AR τ // Irreducible X}) (h : Disjoint X.1.support Y.1.support) :
    SwapRel (.of X * .of Y) (.of Y * .of X)

variable (τ) in
/-- The product of a sequence of irreducible representations, taken up to changing places. -/
def ofIrreducibles : PresentedMonoid (SwapRel τ) →* AR τ :=
  PresentedMonoid.lift (Subtype.val : {X : AR τ // Irreducible X} → AR τ) fun _ _ h ↦ by
    obtain ⟨X, Y, h⟩ := h
    simpa using (commute_of_disjoint_support h).eq

@[simp] theorem ofIrreducibles_of (X : {X : AR τ // Irreducible X}) :
    ofIrreducibles τ (.of _ X) = X := rfl

theorem ofIrreducibles_mk (l : List {X : AR τ // Irreducible X}) :
    ofIrreducibles τ (.mk _ (.ofList l)) = (l.map Subtype.val).prod :=
  FreeMonoid.lift_ofList ..

/-- An irreducible representation that begins a product can be moved to the front. -/
theorem exists_mk_eq_of_mul (X : {X : AR τ // Irreducible X}) (l : List {X : AR τ // Irreducible X})
    (h : X.1 * Y = (l.map Subtype.val).prod) : ∃ m : List {X : AR τ // Irreducible X},
      PresentedMonoid.mk (SwapRel τ) (.ofList l) = .of _ X * .mk _ (.ofList m) := by
  induction l generalizing Y with
  | nil => exact absurd (IsUnit.of_mul_eq_one _ h) X.2.not_isUnit
  | cons X' l ih =>
    rw [List.map_cons, List.prod_cons] at h
    rcases eq_or_disjoint_support_of_mul_eq_mul X.2 X'.2 h with he | hd
    · exact ⟨l, by rw [Subtype.ext he]; rfl⟩
    · obtain ⟨Z, hZ⟩ := exists_eq_mul_of_disjoint_support hd h
      obtain ⟨m, hm⟩ := ih hZ.symm
      refine ⟨X' :: m, ?_⟩
      have hs := PresentedMonoid.mk_eq_mk_of_rel (SwapRel.swap X' X hd.symm)
      calc PresentedMonoid.mk (SwapRel τ) (.ofList (X' :: l))
          = .of _ X' * PresentedMonoid.mk _ (.ofList l) := rfl
        _ = PresentedMonoid.mk _ (.of X' * .of X) * .mk _ (.ofList m) := by
          rw [hm, map_mul, mul_assoc]; rfl
        _ = _ := by rw [hs, map_mul, mul_assoc]; rfl

/-- The factorization into irreducible representations is unique up to changing the places of
neighbouring factors on disjoint sets of tiers. -/
theorem ofIrreducibles_injective : Function.Injective (ofIrreducibles τ) := by
  intro a b hab
  induction a using PresentedMonoid.inductionOn with | _ a
  induction b using PresentedMonoid.inductionOn with | _ b
  change ofIrreducibles τ (.mk _ (.ofList a.toList)) =
    ofIrreducibles τ (.mk _ (.ofList b.toList)) at hab
  change PresentedMonoid.mk _ (.ofList a.toList) = PresentedMonoid.mk _ (.ofList b.toList)
  generalize a.toList = l at *
  generalize b.toList = l' at *
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons X' l' =>
      rw [ofIrreducibles_mk, ofIrreducibles_mk, List.map_cons, List.prod_cons] at hab
      exact absurd (IsUnit.of_mul_eq_one _ hab.symm) X'.2.not_isUnit
  | cons X l ih =>
    obtain ⟨m, hm⟩ := exists_mk_eq_of_mul X l' (Y := (l.map Subtype.val).prod)
      (by rw [ofIrreducibles_mk, ofIrreducibles_mk] at hab; simpa using hab)
    have hX : PresentedMonoid.mk (SwapRel τ) (.ofList (X :: l)) =
      .of _ X * .mk _ (.ofList l) := rfl
    rw [hm, hX, map_mul, map_mul] at hab
    rw [hm, hX, ih m (mul_left_cancel hab)]

variable (τ) in
/-- On finitely many tiers, the representations are the sequences of irreducible ones, taken up to
changing the places of neighbours on disjoint sets of tiers. -/
noncomputable def irreduciblesEquiv [Finite ι] : PresentedMonoid (SwapRel τ) ≃* AR τ :=
  .ofBijective (ofIrreducibles τ) ⟨ofIrreducibles_injective, fun X ↦ by
    obtain ⟨l, hl, rfl⟩ := exists_list_prod_eq X
    lift l to List {X : AR τ // Irreducible X} using hl
    exact ⟨_, ofIrreducibles_mk l⟩⟩

end Autosegmental.AR
