/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Computability.MyhillNerode
public import Mathlib.Order.WellFoundedSet
public import Linglib.Core.Computability.PiecewiseTestable
public import Linglib.Core.Order.BooleanSubalgebra

/-!
# Shuffle ideals and sublist-closed languages

The **shuffle ideal** of a word `w` is the language `{v | w <+ v}` of words containing `w` as a
subsequence, and a language is **sublist-closed** when it is downward closed under the sublist
order. Over a finite alphabet the shuffle ideals of short words generate the piecewise testable
languages as a Boolean algebra, and by Higman's lemma the sublist-closed languages are the finite
intersections of complements of shuffle ideals. Sublist-closed languages are therefore piecewise
testable, hence regular (Haines' theorem).

## Main definitions

* `Language.shuffleIdeal w`: the words containing `w` as a subsequence.
* `Language.IsSublistClosed L`: `L` is downward closed under `<+`.

## Main results

* `Language.shuffleIdeal_append`: the shuffle ideal of a concatenation is the product of the
  shuffle ideals.
* `Language.isRegular_shuffleIdeal`: shuffle ideals are regular, over any alphabet.
* `Language.isPiecewiseTestable_iff_mem_closure_shuffleIdeal`: the piecewise `k`-testable
  languages are the Boolean combinations of shuffle ideals of words of length at most `k`.
* `Language.isSublistClosed_iff_exists_finset`: a language is sublist-closed exactly when it is
  the avoidance of finitely many subsequences.
* `Language.IsSublistClosed.isRegular`, `Language.isRegular_setOf_exists_sublist`,
  `Language.isRegular_biSup_shuffleIdeal`: Haines' theorem, for a sublist-closed language and for
  the subsequences and the supersequences of the words of any language.

## Implementation notes

The order `≤` on lists is the lexicographic one, so mathlib states facts about subsequences for
the relation `<+`. `Language.IsSublistClosed` is `IsLowerSet` for that relation.

## References

* [higman-1952]
* [haines-1969]
-/

@[expose] public section

open List

/-- **Higman's lemma**: over a finite alphabet every sequence of words has an earlier word that is a
subsequence of a later one. -/
theorem List.wellQuasiOrdered_sublist {α : Type*} [Finite α] :
    WellQuasiOrdered (List.Sublist : List α → List α → Prop) := fun f ↦ by
  obtain ⟨m, n, hmn, h⟩ := Set.PartiallyWellOrderedOn.exists_lt
    (Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (Eq : α → α → Prop)
      Set.finite_univ.partiallyWellOrderedOn) (f := f) fun _ _ _ ↦ Set.mem_univ _
  exact ⟨m, n, hmn, by simpa [sublistForall₂_iff, forall₂_eq_eq_eq] using h⟩

namespace Language

variable {α : Type*} {L : Language α} {w : List α} {k : ℕ}

/-! ### Shuffle ideals -/

/-- The **shuffle ideal** of `w`: the words admitting `w` as a subsequence, the language
`Σ*a₁Σ* ⋯ aₙΣ*` over `w = a₁ ⋯ aₙ`. -/
def shuffleIdeal (w : List α) : Language α := {v | w <+ v}

@[simp] theorem mem_shuffleIdeal {v : List α} : v ∈ shuffleIdeal w ↔ w <+ v := Iff.rfl

@[simp] theorem shuffleIdeal_nil : shuffleIdeal ([] : List α) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ nil_sublist x

/-- The shuffle ideal of a concatenation is the product of the shuffle ideals. -/
theorem shuffleIdeal_append (u v : List α) :
    shuffleIdeal (u ++ v) = shuffleIdeal u * shuffleIdeal v := by
  ext w
  simp only [mem_shuffleIdeal, mem_mul, append_sublist_iff]
  exact ⟨fun ⟨a, b, e, ha, hb⟩ ↦ ⟨a, ha, b, hb, e.symm⟩,
    fun ⟨a, ha, b, hb, e⟩ ↦ ⟨a, b, e.symm, ha, hb⟩⟩

/-- A shuffle ideal is **regular**. A left quotient of the shuffle ideal of `a :: w` is that ideal
itself until the letter `a` is read, and is a left quotient of the shuffle ideal of `w` afterwards,
so there are finitely many. -/
theorem isRegular_shuffleIdeal (w : List α) : (shuffleIdeal w).IsRegular := by
  refine .of_finite_range_leftQuotient ?_
  induction w with
  | nil =>
    exact (Set.finite_singleton (shuffleIdeal [])).subset <| Set.range_subset_iff.2 fun _ ↦
      Set.ext fun _ ↦ iff_of_true (nil_sublist _) (nil_sublist _)
  | cons a w ih =>
    refine (ih.insert (shuffleIdeal (a :: w))).subset <| Set.range_subset_iff.2 fun x ↦ ?_
    induction x with
    | nil => exact .inl rfl
    | cons b x ihx =>
      by_cases hb : b = a
      · exact .inr ⟨x, Set.ext fun v ↦ by subst hb; exact cons_sublist_cons.symm⟩
      · convert ihx using 1
        exact Set.ext fun v ↦ sublist_cons_iff.trans (or_iff_left (by simp [Ne.symm hb]))

/-! ### Piecewise testable languages -/

/-- Containing a pattern that fits in the window is piecewise testable. -/
theorem isPiecewiseTestable_shuffleIdeal (hw : w.length ≤ k) :
    (shuffleIdeal w).IsPiecewiseTestable k :=
  fun _ _ e ↦ subseqSet_eq_iff e hw

/-- Over a finite alphabet the piecewise `k`-testable languages are the Boolean combinations of the
shuffle ideals of words of length at most `k`. -/
theorem isPiecewiseTestable_iff_mem_closure_shuffleIdeal [Finite α] :
    L.IsPiecewiseTestable k ↔
      L ∈ BooleanSubalgebra.closure (shuffleIdeal '' {w : List α | w.length ≤ k}) := by
  rw [← generateCompleteBoolean_iff_mem_closure ((List.finite_length_le α k).image _),
    generateCompleteBoolean_iff_forall_mem_iff (B := Language α) (OrderIso.refl (Set (List α)))]
  refine forall₂_congr fun a b ↦ imp_congr_left ?_
  rw [Set.forall_mem_image, Set.ext_iff]
  exact forall_congr' fun s ↦ and_congr_left_iff

/-! ### Sublist-closed languages -/

/-- A language is **sublist-closed** when deleting symbols never leaves it. -/
def IsSublistClosed (L : Language α) : Prop := ∀ ⦃v w : List α⦄, v <+ w → w ∈ L → v ∈ L

theorem isSublistClosed_compl_shuffleIdeal (w : List α) : (shuffleIdeal w)ᶜ.IsSublistClosed :=
  fun _ _ hvw hw hm ↦ hw (hm.trans hvw)

theorem IsSublistClosed.iInf {ι : Sort*} {f : ι → Language α} (h : ∀ i, (f i).IsSublistClosed) :
    (⨅ i, f i).IsSublistClosed :=
  fun _ _ hvw hw ↦ mem_iInf.2 fun i ↦ h i hvw (mem_iInf.1 hw i)

/-- Over a finite alphabet a language is sublist-closed exactly when it is the avoidance of
finitely many forbidden subsequences. The forbidden words are the minimal words outside the
language, which are pairwise incomparable and so finite in number by Higman's lemma. -/
theorem isSublistClosed_iff_exists_finset [Finite α] :
    L.IsSublistClosed ↔ ∃ F : Finset (List α), L = ⨅ w ∈ F, (shuffleIdeal w)ᶜ := by
  refine ⟨fun hL ↦ ?_, ?_⟩
  · let : PartialOrder (List α) :=
      { le := (· <+ ·), le_refl := .refl, le_trans := fun _ _ _ ↦ .trans
        le_antisymm := fun _ _ ↦ Sublist.antisymm }
    have : WellQuasiOrderedLE (List α) := ⟨List.wellQuasiOrdered_sublist⟩
    have hfin : {m | Minimal (· ∉ L) m}.Finite :=
      WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
    refine ⟨hfin.toFinset, Set.ext fun w ↦ ?_⟩
    change w ∈ L ↔ w ∈ ⨅ m ∈ hfin.toFinset, (shuffleIdeal m)ᶜ
    simp only [mem_iInf, hfin.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun hw m hm hmw ↦ hm.prop (hL hmw hw), fun h ↦ by_contra fun hw ↦ ?_⟩
    obtain ⟨m, hmw, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∉ L) w hw
    exact h m hm hmw
  · rintro ⟨F, rfl⟩
    exact .iInf fun w ↦ .iInf fun _ ↦ isSublistClosed_compl_shuffleIdeal w

/-- Over a finite alphabet a sublist-closed language is piecewise testable, at the length of its
longest forbidden word. -/
theorem IsSublistClosed.exists_isPiecewiseTestable [Finite α] (hL : L.IsSublistClosed) :
    ∃ k, L.IsPiecewiseTestable k := by
  obtain ⟨F, rfl⟩ := isSublistClosed_iff_exists_finset.1 hL
  exact ⟨F.sup length, .iInf fun w ↦ .iInf fun hw ↦
    (isPiecewiseTestable_shuffleIdeal (F.le_sup (f := length) hw)).compl⟩

/-- **Haines' theorem**: over a finite alphabet every sublist-closed language is regular. -/
theorem IsSublistClosed.isRegular [Finite α] (hL : L.IsSublistClosed) : L.IsRegular :=
  have ⟨_, h⟩ := hL.exists_isPiecewiseTestable
  h.isRegular

/-- Over a finite alphabet the subsequences of the words of any language form a regular
language. -/
theorem isRegular_setOf_exists_sublist [Finite α] (L : Language α) :
    IsRegular {v | ∃ w ∈ L, v <+ w} :=
  IsSublistClosed.isRegular fun _ _ hvw ⟨w, hw, h⟩ ↦ ⟨w, hw, hvw.trans h⟩

/-- Over a finite alphabet any union of shuffle ideals is regular: the supersequences of the words
of any language form a regular language. -/
theorem isRegular_biSup_shuffleIdeal [Finite α] (L : Language α) :
    (⨆ w ∈ L, shuffleIdeal w).IsRegular := by
  refine .of_compl (IsSublistClosed.isRegular ?_)
  simp only [compl_iSup]
  exact .iInf fun w ↦ .iInf fun _ ↦ isSublistClosed_compl_shuffleIdeal w

end Language
