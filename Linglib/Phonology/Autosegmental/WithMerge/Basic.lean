/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Linglib.Phonology.Autosegmental.Collapse

/-!
# Merging concatenation of autosegmental representations

Jardine and Heinz concatenate two representations by bridging them and merging the seam: on every
tier but the timing tier, the last node of the first factor and the first node of the second become
one node when they bear the same label, and that node keeps the lines of both. `AR.WithMerge M τ` is
`AR τ` with the concatenation that merges the seam on the tiers in `M` as its multiplication. When
`M` is empty it is the bridging concatenation, and when `M` is the one melody tier of a
representation on two tiers it is the concatenation of the examples of Jardine and Heinz. A string
realizes as the product of its symbols' primitives.

The merge happens at the seam only, so a primitive that itself violates the OCP keeps its
violation. Collapsing every run after concatenating would merge it away. The two realizations
agree when the primitives are OCP-clean, because the collapse is a monoid hom from bridging to
merging concatenation. It is also one from merging on some tiers to merging on more.

## Main definitions

* `AR.WithMerge M τ`: representations under merging concatenation at the tiers in `M`, a monoid.
* `AR.WithMerge.noCrossing`, `AR.WithMerge.clean`: the representations that obey the NCC, and the
  OCP-clean ones, as submonoids.
* `AR.WithMerge.collapseHom`: the collapse, as a monoid hom from bridging concatenation.
* `AR.WithMerge.collapseHomOfSubset`: the collapse, as a monoid hom to merging on more tiers.
* `AR.WithMerge.realize M g w`: the merging concatenation of the primitives of a string of symbols.

## Main results

* `AR.WithMerge.link_ofMerge_mul`: a line of a merging concatenation is a line of the first
  factor, or a shifted line of the second.
* `AR.WithMerge.noCrossing_ofMerge_mul`, `AR.WithMerge.isCleanAt_ofMerge_mul`: merging
  concatenation preserves the NCC, and the OCP of OCP-clean factors.
* `AR.WithMerge.prod_map_toMerge`: over OCP-clean primitives, the realization by merging
  concatenation is the collapsed realization.
* `AR.WithMerge.collapseHomOfSubset_comp_collapseHom`: collapsing some tiers and then more is
  collapsing them all.

## Implementation notes

`AR.WithMerge` is a one-field structure and not a definitional synonym of `AR τ`, as mathlib's
`WithConv` is, so that the bridging and the merging product are never confused by unfolding.

Jardine and Heinz single out the timing tier `t`, and merge on all the others; that is the case
`M = {t}ᶜ`. They prove associativity for the graphs generated from primitives, whose tiers are
strings; here the tiers are words, so it holds for all representations.

## References

* [jardine-heinz-2015]
* [jardine-2019]
-/

@[expose] public section

namespace Autosegmental.AR

/-- Representations under merging concatenation at the tiers in `M`: a copy of `AR τ` whose
multiplication merges the seam of those tiers. -/
@[ext]
structure WithMerge {ι : Type*} (M : Set ι) (τ : ι → Type*) where
  /-- A representation as an element of the merging monoid. -/ toMerge ::
  /-- An element of the merging monoid as a representation. -/ ofMerge : AR τ

namespace WithMerge

variable {ι : Type*} {τ : ι → Type*} {M N : Set ι}

@[simp] theorem ofMerge_toMerge (X : AR τ) : ofMerge (toMerge X : WithMerge M τ) = X := rfl

@[simp] theorem toMerge_ofMerge (X : WithMerge M τ) : toMerge (ofMerge X) = X := rfl

theorem ofMerge_injective : Function.Injective (ofMerge : WithMerge M τ → AR τ) :=
  fun _ _ ↦ WithMerge.ext

variable (M τ) in
/-- `ofMerge` and `toMerge` as an equivalence. -/
protected def equiv : WithMerge M τ ≃ AR τ where
  toFun := ofMerge
  invFun := toMerge
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype ι] [∀ i, DecidableEq (τ i)] : DecidableEq (WithMerge M τ) :=
  ofMerge_injective.decidableEq

/-- The empty representation. -/
instance : One (WithMerge M τ) := ⟨toMerge 1⟩

@[simp] theorem ofMerge_one : ofMerge (1 : WithMerge M τ) = 1 := rfl

variable [DecidablePred (· ∈ M)] [DecidablePred (· ∈ N)] [∀ i, DecidableEq (τ i)]

section Mul

variable (X Y : WithMerge M τ)

/-- Where tier `i` of the second factor starts in a merging concatenation. -/
def offset (i : ι) : ℕ :=
  if i ∈ M then List.mergeOffset ((ofMerge X).word i) ((ofMerge Y).word i)
  else ((ofMerge X).word i).length

/-- The position in a merging concatenation of a position of the bridging one. -/
def mergeIdx (i : ι) (p : ℕ) : ℕ :=
  if i ∈ M then List.mergeIdx ((ofMerge X).word i) ((ofMerge Y).word i) p else p

variable {X Y} {i : ι} {p : ℕ}

@[simp] theorem offset_of_mem (h : i ∈ M) :
    offset X Y i = List.mergeOffset ((ofMerge X).word i) ((ofMerge Y).word i) := ite_eq_left h

@[simp] theorem offset_of_notMem (h : i ∉ M) : offset X Y i = ((ofMerge X).word i).length :=
  ite_eq_right h

private theorem mergeIdx_of_lt (hp : p < ((ofMerge X).word i).length) :
    mergeIdx X Y i p = p := by
  unfold mergeIdx
  split_ifs
  exacts [List.mergeIdx_of_lt hp, rfl]

private theorem mergeIdx_add (i : ι) (p : ℕ) :
    mergeIdx X Y i (((ofMerge X).word i).length + p) = offset X Y i + p := by
  by_cases hi : i ∈ M <;> simp [mergeIdx, offset, hi]

private theorem mergeIdx_monotone (i : ι) : Monotone (mergeIdx X Y i) := by
  unfold mergeIdx
  split_ifs
  exacts [List.mergeIdx_monotone, monotone_id]

theorem mergeIdx_lt (i : ι) (p : ℕ) (hp : p < ((ofMerge X * ofMerge Y).word i).length) :
    mergeIdx X Y i p < (if i ∈ M then List.mergeAppend ((ofMerge X).word i) ((ofMerge Y).word i)
      else (ofMerge X).word i ++ (ofMerge Y).word i).length := by
  rw [word_mul, List.length_append] at hp
  by_cases hi : i ∈ M
  · simpa [mergeIdx, hi] using List.mergeIdx_lt hp
  · simpa [mergeIdx, hi] using hp

/-- **Merging concatenation**: the bridging concatenation with the seams of the tiers in `M`
merged, the last node of `X` and the first node of `Y` on a tier becoming one node when they bear
the same label. -/
instance : Mul (WithMerge M τ) where
  mul X Y := toMerge <| (ofMerge X * ofMerge Y).map
    (fun i ↦ if i ∈ M then List.mergeAppend ((ofMerge X).word i) ((ofMerge Y).word i)
      else (ofMerge X).word i ++ (ofMerge Y).word i) (mergeIdx X Y) mergeIdx_lt

@[simp] theorem word_ofMerge_mul_of_mem (h : i ∈ M) : (ofMerge (X * Y)).word i =
    List.mergeAppend ((ofMerge X).word i) ((ofMerge Y).word i) := ite_eq_left h

@[simp] theorem word_ofMerge_mul_of_notMem (h : i ∉ M) :
    (ofMerge (X * Y)).word i = (ofMerge X).word i ++ (ofMerge Y).word i := ite_eq_right h

private theorem link_ofMerge_mul_iff_exists {i j : ι} {r s : ℕ} :
    (ofMerge (X * Y)).Link i j r s ↔ ∃ p q, (ofMerge X * ofMerge Y).Link i j p q ∧
      mergeIdx X Y i p = r ∧ mergeIdx X Y j q = s :=
  link_map (hf := mergeIdx_lt)

/-- A line of a merging concatenation is a line of the first factor, or a line of the second
shifted to where that factor starts. -/
theorem link_ofMerge_mul {i j : ι} {r s : ℕ} :
    (ofMerge (X * Y)).Link i j r s ↔ (ofMerge X).Link i j r s ∨
      ∃ p q, (ofMerge Y).Link i j p q ∧ offset X Y i + p = r ∧ offset X Y j + q = s := by
  rw [link_ofMerge_mul_iff_exists]
  constructor
  · rintro ⟨p, q, hl, rfl, rfl⟩
    rcases (AR.link_mul i j p q).mp hl with hX | ⟨hp, hq, hY⟩
    · left
      rwa [mergeIdx_of_lt hX.lt_left, mergeIdx_of_lt hX.lt_right]
    · refine .inr ⟨_, _, hY, ?_, ?_⟩
      · rw [← mergeIdx_add, Nat.add_sub_cancel' hp]
      · rw [← mergeIdx_add, Nat.add_sub_cancel' hq]
  · rintro (hX | ⟨p, q, hY, rfl, rfl⟩)
    · exact ⟨r, s, (AR.link_mul i j r s).mpr (.inl hX), mergeIdx_of_lt hX.lt_left,
        mergeIdx_of_lt hX.lt_right⟩
    · exact ⟨((ofMerge X).word i).length + p, ((ofMerge X).word j).length + q,
        (AR.link_mul i j _ _).mpr (.inr ⟨by omega, by omega, by simpa using hY⟩),
        mergeIdx_add i p, mergeIdx_add j q⟩

/-! ### The theorems of Jardine and Heinz -/

variable {Z : WithMerge M τ}

private theorem offset_mul_left (i : ι) :
    offset (X * Y) Z i = offset X (Y * Z) i + offset Y Z i := by
  by_cases hi : i ∈ M <;> simp [hi, List.mergeOffset_mergeAppend_left]

private theorem offset_mul_right (h : 0 < ((ofMerge Y).word i).length) :
    offset X (Y * Z) i = offset X Y i := by
  by_cases hi : i ∈ M <;> simp [hi, List.mergeOffset_mergeAppend_right (List.length_pos_iff.mp h)]

end Mul

/-- Merging concatenation is a monoid with the empty representation as unit
([jardine-heinz-2015] Theorems 1 and 3). -/
instance : Monoid (WithMerge M τ) where
  one_mul X := ofMerge_injective <| AR.ext (funext fun i ↦ by by_cases hi : i ∈ M <;> simp [hi])
    fun i j r s ↦ by
      have h (i : ι) : offset 1 X i = 0 := by by_cases hi : i ∈ M <;> simp [hi]
      simp [link_ofMerge_mul, h]
  mul_one X := ofMerge_injective <| AR.ext (funext fun i ↦ by by_cases hi : i ∈ M <;> simp [hi])
    fun i j r s ↦ by simp [link_ofMerge_mul]
  mul_assoc X Y Z := by
    refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
    · by_cases hi : i ∈ M <;> simp [hi, List.mergeAppend_assoc]
    simp only [link_ofMerge_mul]
    constructor
    · rintro ((hX | ⟨p, q, hY, rfl, rfl⟩) | ⟨p, q, hZ, rfl, rfl⟩)
      · exact .inl hX
      · have hp := hY.lt_left
        have hq := hY.lt_right
        exact .inr ⟨p, q, .inl hY, by rw [offset_mul_right (by omega)],
          by rw [offset_mul_right (by omega)]⟩
      · exact .inr ⟨_, _, .inr ⟨p, q, hZ, rfl, rfl⟩, by rw [offset_mul_left]; omega,
          by rw [offset_mul_left]; omega⟩
    · rintro (hX | ⟨_, _, hY | ⟨p, q, hZ, rfl, rfl⟩, rfl, rfl⟩)
      · exact .inl (.inl hX)
      · have hp := hY.lt_left
        have hq := hY.lt_right
        exact .inl (.inr ⟨_, _, hY, by rw [offset_mul_right (by omega)],
          by rw [offset_mul_right (by omega)]⟩)
      · exact .inr ⟨p, q, hZ, by rw [offset_mul_left]; omega, by rw [offset_mul_left]; omega⟩

variable {X Y : WithMerge M τ}

/-- Merging concatenation preserves the NCC, the inductive step of [jardine-heinz-2015]
Theorem 4. -/
theorem noCrossing_ofMerge_mul (hX : (ofMerge X).NoCrossing) (hY : (ofMerge Y).NoCrossing) :
    (ofMerge (X * Y)).NoCrossing :=
  NoCrossing.map _ _ mergeIdx_lt (fun i ↦ (mergeIdx_monotone i).monotoneOn _) (hX.mul hY)

/-- Merging concatenation of factors that are OCP-clean at a merging tier is OCP-clean there, the
inductive step of [jardine-heinz-2015] Theorem 5. -/
theorem isCleanAt_ofMerge_mul {m : ι} (hm : m ∈ M) (hX : (ofMerge X).IsCleanAt m)
    (hY : (ofMerge Y).IsCleanAt m) : (ofMerge (X * Y)).IsCleanAt m := by
  simpa [AR.IsCleanAt, hm] using hX.mergeAppend hY

variable (M τ) in
/-- The representations that obey the No-Crossing Constraint, as a submonoid under merging
concatenation ([jardine-heinz-2015] Theorem 4). -/
def noCrossing : Submonoid (WithMerge M τ) where
  carrier := {X | (ofMerge X).NoCrossing}
  mul_mem' := noCrossing_ofMerge_mul
  one_mem' := AR.NoCrossing.one

@[simp] theorem mem_noCrossing : X ∈ noCrossing τ M ↔ (ofMerge X).NoCrossing := .rfl

variable (M τ) in
/-- The representations that are OCP-clean at the merging tiers, as a submonoid under merging
concatenation ([jardine-heinz-2015] Theorem 5). -/
def clean : Submonoid (WithMerge M τ) where
  carrier := {X | ∀ m ∈ M, (ofMerge X).IsCleanAt m}
  mul_mem' hX hY m hm := isCleanAt_ofMerge_mul hm (hX m hm) (hY m hm)
  one_mem' := by simp [AR.IsCleanAt]

@[simp] theorem mem_clean : X ∈ clean τ M ↔ ∀ m ∈ M, (ofMerge X).IsCleanAt m := .rfl

/-! ### Collapse as a homomorphism -/

section Collapse

variable {X Y : AR τ}

private theorem collapseIdx_mul_of_lt {i : ι} {p : ℕ} (hp : p < (X.word i).length) :
    (X * Y).collapseIdx M i p = X.collapseIdx M i p := by
  by_cases hi : i ∈ M <;> simp [hi, List.runIdx_append_left hp]

private theorem collapseIdx_mul_add {i : ι} {p : ℕ} (hp : p < (Y.word i).length) :
    (X * Y).collapseIdx M i ((X.word i).length + p) =
      offset (toMerge (X.collapse M) : WithMerge M τ) (toMerge (Y.collapse M)) i +
        Y.collapseIdx M i p := by
  by_cases hi : i ∈ M <;> simp [hi, List.runIdx_append_right hp]

variable (X Y) in
theorem collapse_mul :
    toMerge ((X * Y).collapse M) =
      (toMerge (X.collapse M) * toMerge (Y.collapse M) : WithMerge M τ) := by
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · by_cases hi : i ∈ M <;> simp [hi, List.destutter_ne_append]
  simp only [AR.link_collapse, link_ofMerge_mul]
  constructor
  · rintro ⟨p, q, hl, rfl, rfl⟩
    rcases (AR.link_mul i j p q).mp hl with hX | ⟨hp, hq, hY⟩
    · exact .inl ⟨p, q, hX, (collapseIdx_mul_of_lt hX.lt_left).symm,
        (collapseIdx_mul_of_lt hX.lt_right).symm⟩
    · refine .inr ⟨_, _, ⟨_, _, hY, rfl, rfl⟩, ?_, ?_⟩
      · rw [← collapseIdx_mul_add hY.lt_left, Nat.add_sub_cancel' hp]
      · rw [← collapseIdx_mul_add hY.lt_right, Nat.add_sub_cancel' hq]
  · rintro (⟨p, q, hX, rfl, rfl⟩ | ⟨_, _, ⟨p, q, hY, rfl, rfl⟩, rfl, rfl⟩)
    · exact ⟨p, q, (AR.link_mul i j p q).mpr (.inl hX), collapseIdx_mul_of_lt hX.lt_left,
        collapseIdx_mul_of_lt hX.lt_right⟩
    · exact ⟨(X.word i).length + p, (X.word j).length + q,
        (AR.link_mul i j _ _).mpr (.inr ⟨by omega, by omega, by simpa using hY⟩),
        collapseIdx_mul_add hY.lt_left, collapseIdx_mul_add hY.lt_right⟩

end Collapse

variable (M) in
/-- The collapse at the tiers in `M`, a monoid hom from bridging to merging concatenation. -/
def collapseHom : AR τ →* WithMerge M τ where
  toFun X := toMerge (X.collapse M)
  map_one' := congrArg toMerge (AR.collapse_eq fun _ _ ↦ by simp [AR.IsCleanAt])
  map_mul' := collapse_mul

@[simp] theorem ofMerge_collapseHom (X : AR τ) : ofMerge (collapseHom M X) = X.collapse M := rfl

theorem collapseHom_of_isCleanAt {X : AR τ} (h : ∀ m ∈ M, X.IsCleanAt m) :
    collapseHom M X = (toMerge X : WithMerge M τ) :=
  congrArg toMerge (collapse_eq h)

/-- The OCP-clean representations are the collapses. -/
theorem mrange_collapseHom : MonoidHom.mrange (collapseHom M (τ := τ)) = clean τ M := by
  ext X
  exact ⟨by rintro ⟨Y, rfl⟩ m hm; exact isCleanAt_collapse hm,
    fun h ↦ ⟨_, collapseHom_of_isCleanAt h⟩⟩

/-- Collapsing forgets whether the seam was merged. -/
theorem collapse_ofMerge_mul (h : M ⊆ N) :
    (ofMerge (X * Y)).collapse N = (ofMerge X * ofMerge Y).collapse N := by
  have key {i : ι} {p : ℕ} (hp : p < ((ofMerge X * ofMerge Y).word i).length) :
      (ofMerge (X * Y)).collapseIdx N i (mergeIdx X Y i p) =
        (ofMerge X * ofMerge Y).collapseIdx N i p := by
    rw [word_mul, List.length_append] at hp
    by_cases hi : i ∈ M
    · simp [mergeIdx, hi, h hi, List.runIdx_mergeAppend_mergeIdx hp]
    · by_cases hN : i ∈ N <;> simp [mergeIdx, hi, hN]
  refine AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · by_cases hi : i ∈ M
    · simp [hi, h hi, List.destutter_mergeAppend]
    · by_cases hN : i ∈ N <;> simp [hi, hN]
  · simp only [link_collapse, link_ofMerge_mul_iff_exists]
    constructor
    · rintro ⟨_, _, ⟨p, q, hl, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨p, q, hl, (key hl.lt_left).symm, (key hl.lt_right).symm⟩
    · rintro ⟨p, q, hl, rfl, rfl⟩
      exact ⟨_, _, ⟨p, q, hl, rfl, rfl⟩, key hl.lt_left, key hl.lt_right⟩

/-- The collapse at the tiers in `N`, a monoid hom from merging on some of them to merging on all
of them. -/
def collapseHomOfSubset (h : M ⊆ N) : WithMerge M τ →* WithMerge N τ where
  toFun X := collapseHom N (ofMerge X)
  map_one' := map_one (collapseHom N)
  map_mul' _ _ := (congrArg toMerge (collapse_ofMerge_mul h)).trans (map_mul (collapseHom N) ..)

@[simp] theorem ofMerge_collapseHomOfSubset (h : M ⊆ N) (X : WithMerge M τ) :
    ofMerge (collapseHomOfSubset h X) = (ofMerge X).collapse N := rfl

/-- Collapsing some tiers and then more is collapsing them all. -/
theorem collapseHomOfSubset_comp_collapseHom (h : M ⊆ N) :
    (collapseHomOfSubset h).comp (collapseHom M (τ := τ)) = collapseHom N := by
  refine MonoidHom.ext fun X ↦ ofMerge_injective ?_
  change (X.collapse M).collapse N = X.collapse N
  rw [collapse_collapse]
  simp only [Set.union_eq_self_of_subset_left h]

/-- Where no labels match at the seams, the merging concatenation is the bridging one. -/
theorem toMerge_mul_toMerge {X Y : AR τ}
    (h : ∀ m ∈ M, ∀ a ∈ (X.word m).getLast?, a ∉ (Y.word m).head?) :
    (toMerge X * toMerge Y : WithMerge M τ) = toMerge (X * Y) := by
  have ho (i : ι) : offset (toMerge X : WithMerge M τ) (toMerge Y) i = (X.word i).length := by
    by_cases hi : i ∈ M
    · simp [hi, List.mergeOffset_of_forall (h i hi)]
    · simp [hi]
  refine ofMerge_injective <| AR.ext (funext fun i ↦ ?_) fun i j r s ↦ ?_
  · by_cases hi : i ∈ M
    · simp [hi, List.mergeAppend_of_forall (h i hi)]
    · simp [hi]
  · simp only [link_ofMerge_mul, ho, AR.link_mul]
    refine or_congr_right ⟨?_, fun ⟨hp, hq, hl⟩ ↦ ⟨_, _, hl, by omega, by omega⟩⟩
    rintro ⟨p, q, hl, rfl, rfl⟩
    exact ⟨by omega, by omega, by simpa using hl⟩

/-- Over OCP-clean primitives, the realization by merging concatenation is the collapsed
realization. -/
theorem prod_map_toMerge {S : Type*} {g₀ : S → AR τ} (hg : ∀ s, ∀ m ∈ M, (g₀ s).IsCleanAt m)
    (w : List S) :
    (w.map fun s ↦ (toMerge (g₀ s) : WithMerge M τ)).prod =
      toMerge ((w.map g₀).prod.collapse M) := by
  rw [← ofMerge_collapseHom, toMerge_ofMerge, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun s _ ↦ (collapseHom_of_isCleanAt (hg s)).symm)

/-! ### Realization -/

section Realize

variable {S : Type*} (g : S → AR τ)

variable (M) in
/-- The realization of a string of symbols is the merging concatenation of their primitives. -/
def realize (w : List S) : AR τ :=
  (w.map fun s ↦ (toMerge (g s) : WithMerge M τ)).prod.ofMerge

variable {g}

/-- A concatenation of primitives whose seams are clean is their realization. -/
theorem realize_eq_prod_map (hg : ∀ s, ∀ m ∈ M, (g s).IsCleanAt m) {w : List S}
    (hw : ∀ m ∈ M, (w.map g).prod.IsCleanAt m) : realize M g w = (w.map g).prod := by
  rw [realize, prod_map_toMerge hg, ofMerge_toMerge, collapse_eq hw]

end Realize

end WithMerge

end Autosegmental.AR
