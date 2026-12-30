/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Order.Archimedean.Class
public import Linglib.Core.Algebra.Group.ReflTransGen
public import Linglib.Semantics.Vagueness.Order

/-!
# Similarity and soritical arguments in ordered groups

In a linearly ordered group, two elements may count as similar when they differ by at most a margin
`ε`. This relation is reflexive and symmetric, and in general it is not transitive. What is strictly
at least `θ` is then at least `θ + ε`, and what is tolerantly at least `θ` is at least `θ - ε`, so
the borderline cases lie less than a margin above the standard or at most a margin below it.

The steps of a soritical argument in a linearly ordered group may each add a fixed amount `d > 0`.
The premises are then satisfiable by a downward closed predicate exactly when `a < b` and `d` is
negligible against `b - a`, the archimedean class of `d` lying above that of `b - a`. This never
happens in an archimedean group.

## Main results

* `core_abs_sub_le_Ici`, `preimage_abs_sub_le_Ici`: the strict and the tolerant cases of being at
  least `θ` for a margin `ε`.
* `sorites_exists_le_add_nsmul`: when `d` is negligible against `b - a`, being at most `a` plus a
  multiple of `d` satisfies the premises.
* `exists_isLowerSet_sorites_add_iff`, `exists_isUpperSet_sorites_sub_iff`: along steps of `d`, a
  monotone predicate satisfies the premises exactly when `d` is negligible against the distance from
  `a` to `b`.
* `not_sorites_add_of_archimedean`: no downward closed predicate does in an archimedean group.

## References

* [itzhaki-2021]
* [williamson-1994]
-/

public section

open ArchimedeanClass Relation

variable {M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] {a b d : M}

/-! ### Similarity within a margin -/

/-- When similarity is differing by at most `ε`, the strict cases of being at least `θ` are what is
at least `θ + ε`. -/
theorem core_abs_sub_le_Ici {ε : M} (hε : 0 ≤ ε) (θ : M) :
    SetRel.core {(x, y) | |x - y| ≤ ε} (Set.Ici θ) = Set.Ici (θ + ε) := by
  ext x
  refine ⟨fun h ↦ le_sub_iff_add_le.1 (h (b := x - ε) ?_), fun h y hxy ↦ ?_⟩
  · simp [abs_of_nonneg hε]
  · exact (le_sub_iff_add_le.2 h).trans (sub_le_comm.1 ((le_abs_self _).trans hxy))

/-- When similarity is differing by at most `ε`, the tolerant cases of being at least `θ` are what
is at least `θ - ε`. -/
theorem preimage_abs_sub_le_Ici {ε : M} (hε : 0 ≤ ε) (θ : M) :
    SetRel.preimage {(x, y) | |x - y| ≤ ε} (Set.Ici θ) = Set.Ici (θ - ε) := by
  ext x
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun h ↦ ⟨x + ε, sub_le_iff_le_add.1 h, ?_⟩⟩
  · exact sub_le_comm.1 ((sub_le_sub_right hy x).trans ((neg_sub x y).symm.trans_le
      ((neg_le_abs _).trans hxy)))
  · simp [abs_of_nonneg hε]

/-! ### Steps of a fixed amount -/

/-- When `d > 0` is negligible against `b - a`, being at most `a` plus a multiple of `d` satisfies
the premises of a soritical argument from `a` to `b` along steps of `d`. -/
theorem sorites_exists_le_add_nsmul (hd : 0 < d) (hab : a < b) (h : mk (b - a) < mk d) :
    Sorites (fun x ↦ ∃ n : ℕ, x ≤ a + n • d) (fun x y ↦ y = x + d) a b where
  base := ⟨0, by simp⟩
  tolerance := by
    rintro x _ ⟨n, hn⟩ rfl
    exact ⟨n + 1, by rw [succ_nsmul, ← add_assoc]; gcongr⟩
  counter := fun ⟨n, hn⟩ ↦ by
    have := mk_lt_mk.1 h n
    rw [abs_of_pos hd, abs_of_pos (sub_pos.2 hab)] at this
    exact (lt_sub_iff_add_lt'.1 this).not_ge hn

/-- Along steps of `d > 0`, a downward closed predicate satisfies the premises of a soritical
argument from `a` to `b` exactly when `a < b` and `d` is negligible against `b - a`. -/
theorem exists_isLowerSet_sorites_add_iff (hd : 0 < d) :
    (∃ P : M → Prop, IsLowerSet {x | P x} ∧ Sorites P (fun x y ↦ y = x + d) a b) ↔
      a < b ∧ mk (b - a) < mk d := by
  refine ⟨fun ⟨P, hP, h⟩ ↦ ⟨lt_of_not_ge fun hba ↦ h.counter (hP hba h.base),
    lt_of_not_ge fun hle ↦ ?_⟩, fun ⟨hab, h⟩ ↦ ⟨fun x ↦ ∃ n : ℕ, x ≤ a + n • d,
      fun _ _ hyx ⟨n, hn⟩ ↦ ⟨n, hyx.trans hn⟩, sorites_exists_le_add_nsmul hd hab h⟩⟩
  obtain ⟨n, hn⟩ := mk_le_mk.1 hle
  rw [abs_of_pos hd] at hn
  exact h.counter (hP (sub_le_iff_le_add'.1 ((le_abs_self _).trans hn))
    (h.of_reflTransGen (reflTransGen_add_iff.2 ⟨n, rfl⟩)))

/-- Along steps of `-d < 0`, an upward closed predicate satisfies the premises of a soritical
argument from `a` to `b` exactly when `b < a` and `d` is negligible against `a - b`. -/
theorem exists_isUpperSet_sorites_sub_iff (hd : 0 < d) :
    (∃ P : M → Prop, IsUpperSet {x | P x} ∧ Sorites P (fun x y ↦ y = x - d) a b) ↔
      b < a ∧ mk (a - b) < mk d := by
  have hsw : Function.swap (fun x y : M ↦ y = x - d) = fun x y ↦ y = x + d := by
    ext x y
    exact eq_sub_iff_add_eq.trans eq_comm
  rw [← exists_isLowerSet_sorites_add_iff hd]
  refine ⟨fun ⟨P, hP, h⟩ ↦ ⟨(¬ P ·), fun x y hyx hx hy ↦ hx (hP hyx hy), hsw ▸ h.swap⟩,
    fun ⟨P, hP, h⟩ ↦ ⟨(¬ P ·), fun x y hxy hx hy ↦ hx (hP hxy hy), ?_⟩⟩
  rw [← hsw] at h
  convert h.swap using 1

/-- In an archimedean group no downward closed predicate satisfies the premises of a soritical
argument along steps of a positive amount. -/
theorem not_sorites_add_of_archimedean [Archimedean M] {P : M → Prop} (hd : 0 < d)
    (hP : IsLowerSet {x | P x}) : ¬ Sorites P (fun x y ↦ y = x + d) a b := fun h ↦
  have ⟨hab, hlt⟩ := (exists_isLowerSet_sorites_add_iff hd).1 ⟨P, hP, h⟩
  hlt.ne (mk_eq_mk_of_archimedean (sub_pos.2 hab).ne' hd.ne')
