/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.List.TakeDrop
public import Linglib.Core.Order.OrdConnected
public import Linglib.Phonology.Autosegmental.Hull
public import Linglib.Phonology.Subregular.Function.Dependence
public import Linglib.Phonology.Subregular.Stringset.StrictlyPiecewise
public import Linglib.Phonology.Tone.AssociationState

/-!
# Unbounded tonal plateauing

In unbounded tonal plateauing every tone-bearing unit between two H-toned units surfaces H,
however far apart the two are: `HØØH` becomes `HHHH`, and `ØØHØ` stays as it is. Over any alphabet
with a letter `a` for the H-toned unit, `plateau a w` writes `a` at the positions in the
order-connected hull of the positions of `a` in `w`, and keeps the other letters.

A word is an output of plateauing exactly when plateauing fixes it, that is, when `a` occupies an
interval of positions, or again when no other letter stands between two `a`s. The outputs are
therefore a strictly 3-piecewise language. The map itself is subsequential in neither direction,
since the fate of a unit depends on material unboundedly far away on both sides.

On representations, plateauing fuses the H tones of a word into one and closes the set of units
associated with it to an interval. Without fusion the closure does nothing, since each H is
associated with a single unit.

## Main definitions

* `Tone.plateau`: the plateauing map.

## Main results

* `Tone.plateau_eq_self_iff`: plateauing fixes the words in which `a` occupies an interval.
* `Tone.isStrictlyPiecewise_range_plateau`: the outputs form a strictly 3-piecewise language.
* `Tone.isUnboundedCircumambient_plateau`, `Tone.not_isSubsequential_plateau`: plateauing is
  unbounded circumambient, and so subsequential in neither direction.
* `Tone.hull_collapse_prod_map_toAR`: plateauing is fusion followed by the hull.

## References

* [hyman-katamba-2010]
* [jardine-2016a]
* [jardine-2019]
-/

@[expose] public section

namespace Tone

open Autosegmental Subregular Set

variable {α : Type*} {a b : α} {w : List α} {i : ℕ}

/-! ### The plateauing map -/

/-- The positions of `w` that hold the letter `a`. -/
def positions (a : α) (w : List α) : Set ℕ := {i | w[i]? = some a}

@[simp] theorem mem_positions : i ∈ positions a w ↔ w[i]? = some a := Iff.rfl

/-- A position is in the hull of the positions of `a` when an `a` lies at or before it and an `a`
at or after it. -/
theorem mem_ordConnectedHull_positions_iff :
    i ∈ ordConnectedHull (positions a w) ↔ a ∈ w.take (i + 1) ∧ a ∈ w.drop i := by
  simp only [mem_ordConnectedHull, List.mem_take_iff_getElem?, List.mem_drop_iff_getElem?,
    Nat.lt_succ_iff, mem_positions]
  exact ⟨fun ⟨x, hx, y, hy, hxi, hiy⟩ ↦ ⟨⟨x, hxi, hx⟩, y, hiy, hy⟩,
    fun ⟨⟨x, hxi, hx⟩, y, hiy, hy⟩ ↦ ⟨x, hx, y, hy, hxi, hiy⟩⟩

variable [DecidableEq α]

instance : Decidable (i ∈ ordConnectedHull (positions a w)) :=
  decidable_of_iff' _ mem_ordConnectedHull_positions_iff

/-- Unbounded tonal plateauing writes `a` at every position between two `a`s and keeps the other
letters. -/
def plateau (a : α) (w : List α) : List α :=
  w.mapIdx fun i b ↦ if i ∈ ordConnectedHull (positions a w) then a else b

@[simp] theorem length_plateau : (plateau a w).length = w.length := by simp [plateau]

theorem getElem?_plateau : (plateau a w)[i]? =
    w[i]?.map fun b ↦ if i ∈ ordConnectedHull (positions a w) then a else b := by
  simp [plateau, List.getElem?_mapIdx]

theorem getElem?_plateau_of_notMem (h : i ∉ ordConnectedHull (positions a w)) :
    (plateau a w)[i]? = w[i]? := by
  simp [getElem?_plateau, h]

theorem getElem?_plateau_eq_some_iff :
    (plateau a w)[i]? = some a ↔ i ∈ ordConnectedHull (positions a w) := by
  refine ⟨fun h ↦ by_contra fun hi ↦ hi ?_, fun h ↦ ?_⟩
  · exact subset_ordConnectedHull _ ((getElem?_plateau_of_notMem hi).symm.trans h)
  · have hi := List.lt_length_of_mem_drop (mem_ordConnectedHull_positions_iff.1 h).2
    simp [getElem?_plateau, h, List.getElem?_eq_getElem hi]

/-- The positions of `a` in the output are the order-connected hull of its positions in the
input. -/
theorem positions_plateau (a : α) (w : List α) :
    positions a (plateau a w) = ordConnectedHull (positions a w) :=
  Set.ext fun _ ↦ getElem?_plateau_eq_some_iff

theorem mem_plateau_iff : a ∈ plateau a w ↔ a ∈ w := by
  simp only [List.mem_iff_getElem?, getElem?_plateau_eq_some_iff, mem_ordConnectedHull,
    mem_positions]
  exact ⟨fun ⟨_, x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, x, hx, x, hx, le_rfl, le_rfl⟩⟩

/-! ### The outputs of plateauing -/

/-- Plateauing fixes the words in which `a` occupies an order-connected set of positions. -/
theorem plateau_eq_self_iff : plateau a w = w ↔ (positions a w).OrdConnected := by
  rw [← ordConnectedHull_eq_self_iff, ← positions_plateau]
  refine ⟨fun h ↦ by rw [h], fun h ↦ List.ext_getElem? fun i ↦ ?_⟩
  by_cases hi : i ∈ ordConnectedHull (positions a w)
  · have := getElem?_plateau_eq_some_iff.2 hi
    exact this.trans (h.subset this).symm
  · exact getElem?_plateau_of_notMem hi

@[simp] theorem plateau_plateau (a : α) (w : List α) : plateau a (plateau a w) = plateau a w :=
  plateau_eq_self_iff.2 (positions_plateau a w ▸ ordConnected_ordConnectedHull _)

theorem plateau_of_notMem (h : a ∉ w) : plateau a w = w :=
  plateau_eq_self_iff.2 ⟨fun _ hx ↦ absurd (List.mem_of_getElem? hx) h⟩

theorem mem_range_plateau_iff : w ∈ range (plateau a) ↔ plateau a w = w :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ plateau_plateau _ _, fun h ↦ ⟨w, h⟩⟩

/-- Plateauing fixes the words with no other letter between two `a`s. -/
theorem plateau_eq_self_iff_forall_not_sublist :
    plateau a w = w ↔ ∀ b, b ≠ a → ¬ [a, b, a].Sublist w := by
  rw [plateau_eq_self_iff]
  refine ⟨fun h b hb hs ↦ ?_, fun h ↦ ⟨fun x hx y hy i hi ↦ by_contra fun hne ↦ ?_⟩⟩
  · obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.1 hs
    have h₁ : w[f 1]? = some a := h.out (hf 0).symm (hf 2).symm
      ⟨f.monotone zero_le_one, f.monotone one_le_two⟩
    exact hb (Option.some.inj ((hf 1).trans h₁))
  · have hxi : x < i := lt_of_le_of_ne hi.1 fun e ↦ hne (e ▸ hx)
    have hiy : i < y := lt_of_le_of_ne hi.2 fun e ↦ hne (e ▸ hy)
    have hiw := hiy.trans (List.getElem?_eq_some_iff.1 hy).1
    refine h w[i] (fun e ↦ hne (List.getElem?_eq_some_iff.2 ⟨hiw, e⟩)) ?_
    have hs := (List.singleton_sublist.2 (List.mem_take_iff_getElem?.2 ⟨x, hxi, hx⟩)).append
      ((List.singleton_sublist.2 (List.mem_drop_iff_getElem?.2 ⟨y, hiy, hy⟩)).cons_cons w[i])
    rwa [← List.drop_eq_getElem_cons hiw, List.take_append_drop] at hs

/-- The outputs of plateauing form a strictly 3-piecewise language. -/
theorem isStrictlyPiecewise_range_plateau (a : α) :
    Language.IsStrictlyPiecewise (range (plateau a)) 3 := by
  have h : range (plateau a) = ⨅ (b : α) (_ : b ≠ a), (Language.shuffleIdeal [a, b, a])ᶜ := by
    refine Language.ext fun w ↦ ?_
    simp only [Language.mem_iInf]
    exact mem_range_plateau_iff.trans plateau_eq_self_iff_forall_not_sublist
  rw [h]
  exact .iInf fun b ↦ .iInf fun _ ↦ Language.isStrictlyPiecewise_compl_shuffleIdeal le_rfl

/-! ### Dependence on both sides -/

/-- Plateauing is unbounded circumambient: a unit between two flanking `a`s surfaces `a` at every
distance, and deleting either flank leaves it as it was. -/
theorem isUnboundedCircumambient_plateau (hb : b ≠ a) : IsUnboundedCircumambient (plateau a) :=
  .of_flanks (fill := b) (xOn := a) (yOn := a) (xOff := b) (yOff := b)
    (n := fun d ↦ 2 * d + 2) (t := fun d ↦ d + 1) (fun d ↦ by omega) (fun d ↦ by omega)
    (fun d ↦ by
      rw [getElem?_plateau_eq_some_iff.2 (mem_ordConnectedHull_positions_iff.2
        ⟨(mem_take_flankWord_iff hb (by omega)).2 rfl,
          (mem_drop_flankWord_iff hb (by omega)).2 rfl⟩)]
      exact fun e ↦ hb (Option.some.inj e).symm)
    (fun d ↦ by
      rw [getElem?_plateau_of_notMem fun h ↦ hb ((mem_take_flankWord_iff hb (by omega)).1
        (mem_ordConnectedHull_positions_iff.1 h).1)]
      exact getElem?_flankWord_mid (by omega) (by omega))
    (fun d ↦ by
      rw [getElem?_plateau_of_notMem fun h ↦ hb ((mem_drop_flankWord_iff hb (by omega)).1
        (mem_ordConnectedHull_positions_iff.1 h).2)]
      exact getElem?_flankWord_mid (by omega) (by omega))

/-- Over an alphabet with a second letter, plateauing is subsequential in neither direction. -/
theorem not_isSubsequential_plateau (hb : b ≠ a) (d : Edge) : ¬ IsSubsequential d (plateau a) :=
  (isUnboundedCircumambient_plateau hb).not_isSubsequential (fun _ ↦ length_plateau) d

/-! ### Words over H and Ø -/

variable {w : List AssociationState}

/-- A word over H and Ø is determined by its length and the positions of its Hs. -/
theorem eq_of_positions_eq {w' : List AssociationState} (hl : w.length = w'.length)
    (h : positions .H w = positions .H w') : w = w' := by
  refine List.ext_getElem hl fun i h₁ h₂ ↦ ?_
  have hi : w[i]? = some .H ↔ w'[i]? = some .H := Set.ext_iff.mp h i
  rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂] at hi
  cases hw : w[i] <;> cases hw' : w'[i] <;> simp_all

/-- A toneless word is unchanged. -/
theorem plateau_replicate_O (n : ℕ) :
    plateau AssociationState.H (List.replicate n .O) = List.replicate n .O :=
  plateau_of_notMem (by simp)

/-- A word with a single H is unchanged. -/
theorem plateau_single (m n : ℕ) :
    plateau AssociationState.H (List.replicate m .O ++ .H :: List.replicate n .O)
      = List.replicate m .O ++ .H :: List.replicate n .O := by
  have hH : positions AssociationState.H (List.replicate m .O ++ .H :: List.replicate n .O) =
      {m} := by
    ext j
    simp only [mem_positions, List.getElem?_append, List.getElem?_cons, List.getElem?_replicate,
      List.length_replicate, Set.mem_singleton_iff]
    split_ifs <;> simp_all <;> omega
  exact plateau_eq_self_iff.2 (hH ▸ Set.ordConnected_singleton)

/-- Everything between the outermost Hs surfaces H, whatever the material `w` between them. -/
theorem plateau_replicate_append_cons_append (m p : ℕ) (w : List AssociationState) :
    plateau AssociationState.H (List.replicate m .O ++ .H :: (w ++ .H :: List.replicate p .O))
      = List.replicate m .O ++ (List.replicate (w.length + 2) .H ++ List.replicate p .O) := by
  refine eq_of_positions_eq (by simp; omega) ?_
  rw [positions_plateau, Set.ordConnectedHull_eq_Icc (a := m) (b := m + 1 + w.length)
    ⟨by simp [mem_positions], fun j hj ↦ ?_⟩ ⟨?_, fun j hj ↦ ?_⟩]
  · ext j
    simp only [Set.mem_Icc, mem_positions, List.getElem?_append, List.getElem?_replicate,
      List.length_replicate]
    split_ifs <;> simp_all <;> omega
  all_goals
    simp only [mem_positions, List.getElem?_append, List.getElem?_cons, List.getElem?_replicate,
      List.length_replicate] at *
    split_ifs at * <;> first | omega | simp_all

example : plateau AssociationState.H [.O, .O, .H, .O] = [.O, .O, .H, .O] := by decide
example : plateau AssociationState.H [.H, .O, .O, .H] = [.H, .H, .H, .H] := by decide

/-- Plateauing is fusion followed by the hull: the fused representation of the plateaued word is
the hull of the fused representation of the word. -/
theorem hull_collapse_prod_map_toAR (w : List AssociationState) :
    ((w.map AssociationState.toAR).prod.collapse {.upper}).hull .upper =
      ((plateau .H w).map AssociationState.toAR).prod.collapse {.upper} := by
  refine AR.ext_of_upper_lower ?_ (by simp) fun k j ↦ ?_
  · simp only [AR.word_hull, AssociationState.word_collapse_prod_map_toAR_upper, mem_plateau_iff]
  · simp only [AR.link_hull_left, AssociationState.link_collapse_prod_map_toAR,
      getElem?_plateau_eq_some_iff, mem_ordConnectedHull, mem_positions]
    exact ⟨fun ⟨x, y, ⟨hk, hx⟩, ⟨_, hy⟩, h⟩ ↦ ⟨hk, x, hx, y, hy, h⟩,
      fun ⟨hk, x, hx, y, hy, h⟩ ↦ ⟨x, y, ⟨hk, hx⟩, ⟨hk, hy⟩, h⟩⟩

private theorem count_take_lt_of_getElem? {q₁ q₂ : ℕ} (h : w[q₁]? = some .H) (hlt : q₁ < q₂) :
    (w.take q₁).count .H < (w.take q₂).count .H := by
  have h₁ : (w.take (q₁ + 1)).count .H = (w.take q₁).count .H + 1 := by
    rw [List.take_add_one, h]
    simp
  have h₂ := (List.take_sublist_take_left (l := w) (show q₁ + 1 ≤ q₂ from hlt)).count_le .H
  omega

/-- Without fusion the hull changes nothing, since each H is associated with one unit. -/
theorem hull_prod_map_toAR (w : List AssociationState) :
    (w.map AssociationState.toAR).prod.hull .upper = (w.map AssociationState.toAR).prod := by
  refine (AR.hull_eq_self_iff _ _).2 fun j p ↦ (Set.Subsingleton.isAntichain ?_ _).ordConnected
  cases j
  · exact fun q hq ↦ absurd rfl (AR.Link.ne hq)
  · intro q₁ h₁ q₂ h₂
    simp only [AssociationState.link_prod_map_toAR] at h₁ h₂
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (count_take_lt_of_getElem? h₁.2 hlt).ne (h₁.1.symm.trans h₂.1)
    · exact (count_take_lt_of_getElem? h₂.2 hlt).ne (h₂.1.symm.trans h₁.1)

end Tone
