module

public import Linglib.Core.Order.Interval.Basic
public import Linglib.Logic.Temporal.IntervalAlgebra.Composition
public import Linglib.Semantics.Tense.Defs
public import Linglib.Semantics.Tense.Pronoun

/-!
# Perspectival tense

Tenses and temporal deictic adverbs are temporal pronouns: each denotes a time, an interval of a
linear order, and presupposes that it stands to a temporal perspective `π`, itself an interval, in
one of the Allen relations of a cell. A comparison cell `C` of `Semantics/Tense/Defs.lean` gives the
cell `IntervalAlgebra.ofPosition C` of the intervals that precede, overlap, or follow `π` as `C`
allows; a present that presupposes containment in `π` instead has the cell `IntervalAlgebra.le`. An
adverb restricts the tense of its clause, whose reference lies within the adverb's, so the
presuppositions of a clause hold together for some perspective exactly when the adverb's cell meets
the composite of containment with the tense's cell. On positions the composite is simple: a time
containing the reference stands where the reference does, or overlaps `π`.

## Main definitions

* `Tense.DeicticAdverb`: the lexical entry of a temporal deictic adverb, a surface form with the
  positions its reference may occupy relative to its anchor.
* `Tense.DeicticAdverb.IsDistal`: the cell excludes overlap, as for English *then*.
* `Tense.Perspective.Restricted`: an adverb restricting a tense, the reference of each standing to
  the perspective in its cell's relation `IntervalAlgebra.toSetRel` and the tense's reference lying
  within the adverb's.

## Main results

* `Tense.Perspective.exists_restricted_iff`: on dense time, an adverb can restrict a tense exactly
  when its cell meets the composite of containment with the tense's cell, and
  `Tense.Perspective.exists_restricted_ofPosition_iff` the same for cells of positions.
* `Tense.Perspective.not_ofPosition_of_overlaps`: a distal adverb cannot restrict a reference
  that overlaps the perspective.

## References

* [tsilia-zhao-2026]
* [anand-toosarvandani-2019]
* [zhao-2025]
* [allen-1983]
-/

@[expose] public section

namespace Tense

open scoped Denotes
open scoped SetRel

/-- A temporal deictic adverb is a pro-form for a time located relative to an anchor, such as
English *then* and *now*, Greek *tóte*, and Russian *togda* and *sejčas*. The entry records the
positions the adverb's reference may occupy relative to the anchor, whose cell on intervals is
`IntervalAlgebra.ofPosition`; what the anchor is, the utterance time or a shiftable perspective, is
a matter of analysis and is left to studies. -/
structure DeicticAdverb where
  /-- The surface form. -/
  form : String
  /-- The positions relative to the anchor that the adverb's reference may occupy. -/
  cell : PointAlgebra
  deriving DecidableEq

/-- A distal adverb refers to a time away from its anchor, so its cell excludes overlap. -/
def DeicticAdverb.IsDistal (a : DeicticAdverb) : Prop := .eq ∉ a.cell

instance : DecidablePred DeicticAdverb.IsDistal :=
  fun a ↦ inferInstanceAs (Decidable (.eq ∉ a.cell))

namespace Perspective

variable {T : Type*} [LinearOrder T] {A B : IntervalAlgebra} {C : PointAlgebra}
  {π r th : NonemptyInterval T}

/-- An adverb with cell `B` and reference `th` restricts a tense with cell `A` and reference `r`
relative to the perspective `π`: both presuppositions hold and the tense's reference lies within
the adverb's. -/
def Restricted (A B : IntervalAlgebra) (π r th : NonemptyInterval T) : Prop :=
  π ~[IntervalAlgebra.toSetRel A] r ∧ r ≤ th ∧ π ~[IntervalAlgebra.toSetRel B] th

theorem Restricted.mono {A' B' : IntervalAlgebra} (hA : A ≤ A') (hB : B ≤ B')
    (h : Restricted A B π r th) : Restricted A' B' π r th :=
  ⟨IntervalAlgebra.toSetRel_mono hA h.1, h.2.1, IntervalAlgebra.toSetRel_mono hB h.2.2⟩

/-- The tense of a restriction is the pronominal tense of its cell: with the perspective and
the reference the times of two indices, its presupposition is that the pronoun denotes. -/
theorem restricted_iff_pronoun_dom {W : Type*} {g : ℕ → NonemptyInterval T} {k j : ℕ} {w : W} :
    Restricted A B (g j) (g k) th ↔
      (pronoun (W := W) (IntervalAlgebra.toSetRel A) k j g w).Dom ∧ g k ≤ th ∧
        g j ~[IntervalAlgebra.toSetRel B] th :=
  .rfl

/-- On dense time, an adverb with cell `B` can restrict a reference with cell `A` for some
perspective exactly when `B` meets the composite of containment with `A`. -/
theorem exists_restricted_iff [DenselyOrdered T] [Nontrivial T] :
    (∃ π r th : NonemptyInterval T, Restricted A B π r th) ↔
      ¬ Disjoint (A * IntervalAlgebra.le⁻¹) B := by
  rw [IntervalAlgebra.not_disjoint_iff]
  refine ⟨fun ⟨π, r, th, hr, hle, hth⟩ ↦ ⟨_, IntervalAlgebra.toSetRel_comp_subset _ _
    (show (π, th) ∈ IntervalAlgebra.toSetRel A ○ IntervalAlgebra.toSetRel IntervalAlgebra.le⁻¹ from
      ⟨r, hr, by simpa using hle⟩), hth⟩, fun ⟨_, htA, htB⟩ ↦ ?_⟩
  obtain ⟨i, j, k, hle, hA, rfl⟩ := IntervalAlgebra.mem_mul.1 htA
  obtain ⟨f⟩ := Order.embedding_from_countable_to_dense (α := Fin 6) (β := T)
  have hji : j.relation i ∈ IntervalAlgebra.le := by simpa using hle
  refine ⟨k.map f.toOrderHom, j.map f.toOrderHom, i.map f.toOrderHom, ?_, ?_, ?_⟩
  · rwa [IntervalAlgebra.mem_toSetRel, NonemptyInterval.relation_map]
  · rw [← IntervalAlgebra.relation_mem_le, NonemptyInterval.relation_map]
    exact hji
  · rwa [IntervalAlgebra.mem_toSetRel, NonemptyInterval.relation_map]

/-- A time containing a reference that overlaps the perspective cannot stand to it in positions
that exclude overlap, the ⌜then⌝-present clash. -/
theorem not_ofPosition_of_incompRel (hC : .eq ∉ C) (hr : IncompRel NonemptyInterval.Precedes r π)
    (hle : r ≤ th) : ¬ π ~[IntervalAlgebra.toSetRel (.ofPosition C)] th := by
  rwa [IntervalAlgebra.mem_toSetRel_ofPosition,
    (cmpUsing_eq_eq th π).2 (NonemptyInterval.incompRel_precedes_mono_left hle hr)]

/-- An adverb with positions `D` can restrict a reference with positions `C` for some
perspective exactly when `D` admits a position of `C`, or overlap. -/
theorem exists_restricted_ofPosition_iff [Nontrivial T] {D : PointAlgebra} :
    (∃ π r th : NonemptyInterval T,
      Restricted (IntervalAlgebra.ofPosition C) (IntervalAlgebra.ofPosition D) π r th) ↔
        ∃ o ∈ C, o ∈ D ∨ .eq ∈ D := by
  simp only [Restricted, IntervalAlgebra.mem_toSetRel_ofPosition]
  refine ⟨fun ⟨π, r, th, hr, hle, hth⟩ ↦ ⟨_, hr, ?_⟩, fun ⟨o, ho, h⟩ ↦ ?_⟩
  · rcases NonemptyInterval.cmpUsing_precedes_eq_or_eq_eq_of_le (j := π) hle with h | h <;>
      rw [h] at hth
    exacts [.inl hth, .inr hth]
  obtain ⟨a, b, hab⟩ := exists_pair_lt T
  obtain ⟨x, y, hxy⟩ : ∃ x y : T, compare x y = o := by
    cases o
    exacts [⟨a, b, compare_lt_iff_lt.2 hab⟩, ⟨a, a, compare_eq_iff_eq.2 rfl⟩,
      ⟨b, a, compare_gt_iff_gt.2 hab⟩]
  have hr : cmpUsing NonemptyInterval.Precedes (.pure x) (.pure y) ∈ C := by
    rwa [NonemptyInterval.cmpUsing_precedes_pure, hxy]
  rcases h with h | h
  · exact ⟨_, _, _, hr, le_rfl, by rwa [NonemptyInterval.cmpUsing_precedes_pure, hxy]⟩
  refine ⟨.pure y, .pure x, .pure x ⊔ .pure y, hr, le_sup_left, ?_⟩
  rwa [(cmpUsing_eq_eq _ _).2 (NonemptyInterval.incompRel_precedes_of_le le_sup_right).symm]

end Perspective

end Tense
