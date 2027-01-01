module

public import Linglib.Core.Data.Set.Sups
public import Linglib.Semantics.Quantifier.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Closure

/-!
# Witness sets

A witness set for a quantifier `Q` that lives on `A` is a subset of `A` that `Q` holds of, a notion
of Barwise and Cooper. Such a quantifier holds of `X` if and only if `A ∩ X` is a witness set. An
increasing quantifier holds of `X` if and only if `X` contains a witness set, and a decreasing one
if and only if `X ∩ A` is contained in a witness set. The minimal witness sets of a quantifier
living on `A` are its minimal sets: those of *some* `A` are the singletons of the members of `A`,
and that of *every* `A` is `A`.

The minimal sets of the meet `Q ⊓ Q'` of two quantifiers are formed from those of each. When the
quantifiers live on disjoint sets they are the unions of a minimal set of `Q` and one of `Q'`, and
when the quantifiers are increasing and the domain is finite they are the minimal ones among those
unions. Conjoining two noun phrases intersectively and then taking minimal sets thus gives the
collective conjunction of their minimal sets.

## Main results

* `Set.DependsOn.apply_iff_witness`: a quantifier living on `A` holds of `X` if and only if
  `A ∩ X` is a witness set.
* `Set.DependsOn.monotone_apply_iff`: an increasing quantifier living on `A` holds of `X` if
  and only if `X` contains a witness set.
* `Set.DependsOn.minimal_witness_iff`: the minimal witness sets of a quantifier living on `A`
  are its minimal sets.
* `Quantifier.setOf_minimal_inf_of_disjoint`: the minimal sets of the meet of two quantifiers
  living on disjoint sets are the unions of a minimal set of each.
* `Quantifier.minimal_inf_iff`: the minimal sets of the meet of two increasing quantifiers on a
  finite domain are the minimal unions of a minimal set of each.

## Implementation notes

Champollion observes that taking minimal sets of the intersective conjunction of two raised nouns
gives the collective conjunction of Heycock and Zamparelli when the nouns are disjoint. The
statements here for the meet of arbitrary quantifiers generalize that observation and are not in
the sources.

## References

* [barwise-cooper-1981]
* [champollion-2016b]
* [heycock-zamparelli-2005]
-/

@[expose] public section

namespace Quantifier

variable {α : Type*} {Q Q' : Quantifier α} {A B P X w : Set α}

/-- A witness set for a quantifier living on `A` is a subset of `A` in the quantifier
([barwise-cooper-1981] §4.9). -/
@[mk_iff]
structure Witness (Q : Quantifier α) (A w : Set α) : Prop where
  /-- A witness set is a subset of the set the quantifier lives on. -/
  subset : w ⊆ A
  /-- The quantifier holds of a witness set. -/
  apply : Q w

/-- A quantifier living on `A` holds of `X` if and only if `A ∩ X` is a witness set. -/
theorem _root_.Set.DependsOn.apply_iff_witness (h : Set.DependsOn Q A) :
    Q X ↔ Q.Witness A (A ∩ X) :=
  ⟨fun hX ↦ ⟨Set.inter_subset_left, (h.apply_inter X).mpr hX⟩,
    fun hw ↦ (h.apply_inter X).mp hw.apply⟩

/-- An increasing quantifier living on `A` holds of `X` if and only if `X` contains a witness set
([barwise-cooper-1981], C11). -/
theorem _root_.Set.DependsOn.monotone_apply_iff (h : Set.DependsOn Q A) (hm : Monotone Q) :
    Q X ↔ ∃ w, Q.Witness A w ∧ w ⊆ X :=
  ⟨fun hX ↦ ⟨_, h.apply_iff_witness.1 hX, Set.inter_subset_right⟩,
    fun ⟨_, hw, hwX⟩ ↦ hm hwX hw.apply⟩

/-- A decreasing quantifier living on `A` holds of `X` if and only if `X ∩ A` is contained in a
witness set ([barwise-cooper-1981], C11). -/
theorem _root_.Set.DependsOn.antitone_apply_iff (h : Set.DependsOn Q A) (hm : Antitone Q) :
    Q X ↔ ∃ w, Q.Witness A w ∧ X ∩ A ⊆ w :=
  ⟨fun hX ↦ ⟨_, h.apply_iff_witness.1 hX, (Set.inter_comm X A).le⟩,
    fun ⟨_, hw, hXw⟩ ↦ (h.apply_inter X).mp (hm ((Set.inter_comm A X).le.trans hXw) hw.apply)⟩

/-- The minimal witness sets of a quantifier living on `A` are its minimal sets. -/
theorem _root_.Set.DependsOn.minimal_witness_iff (h : Set.DependsOn Q A) :
    Minimal (Q.Witness A) w ↔ Minimal Q w :=
  ⟨fun hm ↦ ⟨hm.prop.apply, fun _ hy hyw ↦ hm.le_of_le ⟨hyw.trans hm.prop.subset, hy⟩ hyw⟩,
    fun hm ↦
      have hle : w ⊆ A ∩ w := hm.le_of_le ((h.apply_inter w).mpr hm.prop) Set.inter_subset_right
      ⟨⟨hle.trans Set.inter_subset_left, hm.prop⟩, fun _ hy hyw ↦ hm.le_of_le hy.apply hyw⟩⟩

/-! ### The meet of two quantifiers -/

section Inf

open Set SetFamily

/-- The minimal sets of the meet of two quantifiers that live on disjoint sets are the unions of a
minimal set of each, the collective conjunction of their minimal sets. -/
theorem setOf_minimal_inf_of_disjoint (hQ : Set.DependsOn Q A) (hQ' : Set.DependsOn Q' B)
    (h : Disjoint A B) :
    {P | Minimal (Q ⊓ Q') P} = {P | Minimal Q P} ⊻ {P | Minimal Q' P} := by
  have hl {M W : Set α} (hM : M ⊆ A) (hW : W ⊆ B) : A ∩ (M ∪ W) = M := by
    rw [inter_union_distrib_left, inter_eq_right.2 hM, (h.mono_right hW).inter_eq, union_empty]
  have hr {M W : Set α} (hM : M ⊆ A) (hW : W ⊆ B) : B ∩ (M ∪ W) = W := by
    rw [inter_union_distrib_left, inter_eq_right.2 hW, (h.symm.mono_right hM).inter_eq, empty_union]
  have key {M W : Set α} (hM : M ⊆ A) (hW : W ⊆ B) : (Q ⊓ Q') (M ∪ W) ↔ Q M ∧ Q' W := by
    change Q _ ∧ Q' _ ↔ _
    rw [← hQ.apply_inter (M ∪ W), ← hQ'.apply_inter (M ∪ W), hl hM hW, hr hM hW]
  have hsub {C M : Set α} {R : Quantifier α} (hR : Set.DependsOn R C) (hM : Minimal R M) : M ⊆ C :=
    (hM.le_of_le ((hR.apply_inter M).mpr hM.prop) inter_subset_right).trans inter_subset_left
  ext P
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hQP : Q (A ∩ P) := (hQ.apply_inter P).mpr hP.prop.1
    have hQP' : Q' (B ∩ P) := (hQ'.apply_inter P).mpr hP.prop.2
    have hle {M W : Set α} (hM : M ⊆ A ∩ P) (hW : W ⊆ B ∩ P) (hQM : Q M) (hQW : Q' W) :
        P ⊆ M ∪ W :=
      hP.le_of_le ((key (hM.trans inter_subset_left) (hW.trans inter_subset_left)).2 ⟨hQM, hQW⟩)
        (union_subset (hM.trans inter_subset_right) (hW.trans inter_subset_right))
    refine ⟨A ∩ P, ⟨hQP, fun M hM hMA ↦ ?_⟩, B ∩ P, ⟨hQP', fun W hW hWB ↦ ?_⟩,
      (union_subset inter_subset_right inter_subset_right).antisymm (hle le_rfl le_rfl hQP hQP')⟩
    · exact (inter_subset_inter_right A (hle hMA le_rfl hM hQP')).trans
        (hl (hMA.trans inter_subset_left) inter_subset_left).le
    · exact (inter_subset_inter_right B (hle le_rfl hWB hQP hW)).trans
        (hr inter_subset_left (hWB.trans inter_subset_left)).le
  · rintro ⟨M, hM, W, hW, rfl⟩
    refine ⟨(key (hsub hQ hM) (hsub hQ' hW)).2 ⟨hM.prop, hW.prop⟩,
      fun X hX hXP ↦ union_subset ?_ ?_⟩
    · exact (hM.le_of_le ((hQ.apply_inter X).mpr hX.1) ((inter_subset_inter_right A hXP).trans
        (hl (hsub hQ hM) (hsub hQ' hW)).le)).trans inter_subset_right
    · exact (hW.le_of_le ((hQ'.apply_inter X).mpr hX.2) ((inter_subset_inter_right B hXP).trans
        (hr (hsub hQ hM) (hsub hQ' hW)).le)).trans inter_subset_right

/-- On a finite domain, the minimal sets of the meet of two increasing quantifiers are the minimal
members of the collective conjunction of their minimal sets. -/
theorem minimal_inf_iff [Finite α] (hQ : Monotone Q) (hQ' : Monotone Q') :
    Minimal (Q ⊓ Q') P ↔ Minimal (· ∈ {M | Minimal Q M} ⊻ {W | Minimal Q' W}) P :=
  IsUpperSet.minimal_mem_inter_iff (s := {P | Q P}) (t := {P | Q' P})
    (fun _ _ h ↦ hQ h) (fun _ _ h ↦ hQ' h)

end Inf

/-! ### *Some* and *every* -/

/-- *Some* `A` holds of the upper closure of the singletons of `A`. -/
theorem Det.setOf_some_eq_upperClosure (A : Set α) :
    {B | Det.some A B} = upperClosure ((fun x ↦ ({x} : Set α)) '' A) := by
  ext B; simp [Det.some, Set.Nonempty]

/-- The minimal sets in *some* `A` are the singletons of its members. -/
theorem Det.minimal_some_iff : Minimal (Det.some A) w ↔ ∃ x ∈ A, w = {x} := by
  refine ⟨fun ⟨⟨x, hxA, hxw⟩, hmin⟩ ↦ ⟨x, hxA, ?_⟩, ?_⟩
  · exact (hmin (y := {x}) ⟨x, hxA, rfl⟩ (Set.singleton_subset_iff.2 hxw)).antisymm
      (Set.singleton_subset_iff.2 hxw)
  · rintro ⟨x, hxA, rfl⟩
    refine ⟨⟨x, hxA, rfl⟩, fun v ⟨y, _, hyv⟩ hvx ↦ ?_⟩
    obtain rfl : y = x := hvx hyv
    exact Set.singleton_subset_iff.2 hyv

/-- The minimal set in *every* `A` is `A`. -/
theorem Det.minimal_every_iff : Minimal (Det.every A) w ↔ w = A :=
  minimal_ge_iff

end Quantifier
