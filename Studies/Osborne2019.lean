module

public import Linglib.Syntax.DependencyGrammar.TreeCatena
public import Linglib.Core.Order.ParentMap
public import Linglib.Syntax.WordOrder.Projectivity
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fin.VecNotation

/-!
# Osborne (2019): A Dependency Grammar of English

[osborne-2019] describes the words of a sentence by two orders, precedence and dominance. This file
formalizes the units of structure that the two orders define and the conditions that the book's
account of ellipsis states in terms of them.

A *string* is a set of words continuous with respect to precedence, and a *catena* one continuous
with respect to dominance. A *component* is both, and a *constituent* is a word together with all
the words it dominates. The book sets the number of units of each kind in a sentence against the
$2^n - 1$ combinations of its $n$ words. There are as many constituents as words. The number of
catenae is a sum over the words, in which the catenae with root $v$ number $∏ (f(w) + 1)$ over the
dependents $w$ of $v$, where $f(w)$ is the number with root $w$.

In an instance of ellipsis some words of a full structure are elided. A *remnant* is overt material
dominated by elided material. The book states two conditions: the elided words form a catena, and
every remnant is a constituent. The remnants of a catena are the yields of the words outside it
whose heads are inside it, so the first condition implies the second. The second holds exactly when
the elided words contain every word that lies between two of them in the order of dominance. The
conditions therefore coincide for elided words that have a root among them, and differ for others:
with *Insurance* and *possible* elided from *Insurance for everyone is possible*, the one remnant is
the constituent *for everyone*, and the elided words are not a catena.

## Implementation notes

The trees are unlabelled, with function words as heads, as the book draws them. Elided words are
nodes of the tree, as the book assumes.

Remnants are counted one by one in the book, *who* and *for what* being two. A remnant is here a
largest catena among the overt words that elided words dominate.

The components of *Counting the number of catenae can be tedious* are counted as the definition
gives them, *the number* included.

## TODO

* The acceptability of the book's ellipses, as example data paired with the two conditions.
* Risen and rising catenae, and the book's valency frames.

## References

* [osborne-2019]
-/

@[expose] public section

namespace Osborne2019

open DependencyGrammar Finset WordOrder

/-! ### Units of structure -/

section Units

variable {n : ℕ} {α : Type*} [PartialOrder α] {σ : Arrangement α n}

/-- A string is a nonempty set of words continuous with respect to precedence. -/
def IsString (σ : Arrangement α n) (s : Set α) : Prop := s.Nonempty ∧ (σ '' s).OrdConnected

instance [Fintype α] [DecidableEq α] (σ : Arrangement α n) (s : Finset α) :
    Decidable (IsString σ (s : Set α)) :=
  decidable_of_iff (s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ c, σ a ≤ σ c → σ c ≤ σ b → c ∈ s) <| by
    simp [IsString, Set.ordConnected_def, Set.subset_def, σ.surjective.forall]

/-- A component is a catena that is a string. -/
def IsComponent (σ : Arrangement α n) (s : Set α) : Prop := IsCatena s ∧ IsString σ s

instance [Fintype α] [DecidableEq α] [DecidableLE α] [PredOrder α] (σ : Arrangement α n)
    (s : Finset α) : Decidable (IsComponent σ (s : Set α)) :=
  inferInstanceAs (Decidable (_ ∧ _))

omit [PartialOrder α] in
-- strings and catenae are the connected sets of the two orders
theorem isString_iff_connected {s : Set α} :
    IsString σ s ↔ ((SimpleGraph.hasse (Fin n)).induce (σ '' s)).Connected := by
  rw [SimpleGraph.induce_hasse_connected_iff_of_linearOrder, Set.image_nonempty, IsString]

-- in a projective tree every constituent is a component
theorem isComponent_of_isConstituent [Finite α] [PredOrder α] (hP : σ.IsProjective) {s : Set α}
    (h : IsConstituent s) : IsComponent σ s := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨isCatena_Ici v, Set.nonempty_Ici, hP v⟩

end Units

/-! ### Counting units, section 4.4 -/

/-- (6): *Catenae are everywhere*. -/
abbrev everywhere : ParentMap (Fin 3) := ⟨![1, 1, 1], 1, by decide⟩

/-- (7): *Insurance for everyone is possible*. -/
abbrev insurance : ParentMap (Fin 5) := ⟨![3, 0, 1, 3, 3], 3, by decide⟩

/-- (8): *Counting the number of catenae can be tedious*. -/
abbrev counting : ParentMap (Fin 8) := ⟨![5, 2, 0, 2, 3, 5, 5, 6], 5, by decide⟩

theorem card_isCatena_everywhere : #{s : Finset everywhere | IsCatena (s : Set everywhere)} = 6 :=
  (card_isCatena (f := ![1, 4, 1] ∘ everywhere.equiv) (by decide)).trans (by decide)

theorem card_isCatena_insurance : #{s : Finset insurance | IsCatena (s : Set insurance)} = 15 :=
  (card_isCatena (f := ![3, 2, 1, 8, 1] ∘ insurance.equiv) (by decide)).trans (by decide)

/-- The eight words of *Counting the number of catenae can be tedious* form 44 catenae. -/
theorem card_isCatena_counting : #{s : Finset counting | IsCatena (s : Set counting)} = 44 :=
  (card_isCatena (f := ![7, 1, 6, 2, 1, 24, 2, 1] ∘ counting.equiv) (by decide)).trans (by decide)

theorem card_isComponent_insurance :
    #{s : Finset insurance | IsComponent insurance.equiv (s : Set insurance)} = 11 := by
  decide

theorem card_isComponent_counting :
    #{s : Finset counting | IsComponent counting.equiv (s : Set counting)} = 23 := by
  decide +kernel

/-! ### Ellipsis, section 12.3 -/

section Ellipsis

variable {α : Type*} [PartialOrder α] {s t : Set α}

/-- The overt words dominated by a word of the elided set `s`. -/
def overtBelow (s : Set α) : Set α := {v | v ∉ s ∧ ∃ u ∈ s, u ≤ v}

/-- A remnant of the ellipsis of `s` is a largest catena among the overt words that the elided words
dominate. -/
def IsRemnant (s t : Set α) : Prop := Maximal (fun t ↦ IsCatena t ∧ t ⊆ overtBelow s) t

/-- The Remnant Condition: a remnant of ellipsis is a constituent. The Catena Condition on `s` is
`IsCatena s`. -/
def RemnantCondition (s : Set α) : Prop := ∀ t, IsRemnant s t → IsConstituent t

theorem Ici_subset_overtBelow (hs : s.OrdConnected) {v : α} (hv : v ∈ overtBelow s) :
    Set.Ici v ⊆ overtBelow s := fun _ hw ↦
  let ⟨hvs, u, hu, huv⟩ := hv
  ⟨fun hws ↦ hvs (hs.out hu hws ⟨huv, hw⟩), u, hu, huv.trans hw⟩

variable [Finite α] [PredOrder α]

/-- When the elided words are convex in the order of dominance, the remnants are the yields of the
overt words with an elided head. -/
theorem isRemnant_iff (hs : s.OrdConnected) :
    IsRemnant s t ↔ ∃ u ∈ s, ∃ w ∉ s, u ⋖ w ∧ Set.Ici w = t := by
  constructor
  · rintro ⟨⟨hc, hts⟩, hmax⟩
    obtain ⟨-, r, hr, hrt⟩ := isCatena_iff.1 hc
    have grow {v : α} (hv : v ∈ overtBelow s) (hvr : v ≤ r) : Set.Ici v ⊆ t :=
      hmax ⟨isCatena_Ici v, Ici_subset_overtBelow hs hv⟩ fun _ hx ↦ hvr.trans (hrt hx)
    obtain ⟨hrs, u, hu, hur⟩ := hts hr
    have hur : u < r := hur.lt_of_ne fun e ↦ hrs (e ▸ hu)
    have hp := Order.pred_covBy_of_not_isMin hur.not_isMin
    have hup := Order.le_pred_of_lt hur
    refine ⟨_, by_contra fun h ↦ ?_, r, hrs, hp, (grow (hts hr) le_rfl).antisymm hrt⟩
    exact hp.lt.not_ge (hrt (grow ⟨h, u, hu, hup⟩ hp.le le_rfl))
  · rintro ⟨u, hu, w, hw, huw, rfl⟩
    refine ⟨⟨isCatena_Ici w, Ici_subset_overtBelow hs ⟨hw, u, hu, huw.le⟩⟩,
      fun t ⟨hc, hts⟩ hwt x hx ↦ ?_⟩
    obtain ⟨ht, r, hr, hrt⟩ := isCatena_iff.1 hc
    have hrw := hrt (hwt (Set.mem_Ici.2 le_rfl))
    obtain rfl | hrw := hrw.eq_or_lt
    · exact hrt hx
    · exact absurd hu (hts (ht.out hr (hwt (Set.mem_Ici.2 le_rfl))
        ⟨huw.pred_eq ▸ Order.le_pred_of_lt hrw, huw.le⟩)).1

/-- Every remnant is a constituent exactly when the elided words contain every word that lies
between two of them in the order of dominance. -/
theorem remnantCondition_iff : RemnantCondition s ↔ s.OrdConnected := by
  refine ⟨fun h ↦ ⟨fun u hu w hw v hv ↦ by_contra fun hvs ↦ ?_⟩, fun hs t ht ↦ ?_⟩
  · have hv' : IsCatena {v} ∧ {v} ⊆ overtBelow s :=
      ⟨.of_subsingleton, Set.singleton_subset_iff.2 ⟨hvs, u, hu, hv.1⟩⟩
    obtain ⟨t, hvt, ht⟩ :=
      (Set.toFinite {t | IsCatena t ∧ t ⊆ overtBelow s}).exists_le_maximal hv'
    obtain ⟨x, rfl⟩ := h t ht
    exact (ht.prop.2 (le_trans (hvt rfl : x ≤ v) hv.2)).1 hw
  · obtain ⟨-, -, w, -, -, h⟩ := (isRemnant_iff hs).1 ht
    exact ⟨w, h⟩

/-- The elided words form a catena exactly when every remnant is a constituent and one of the elided
words dominates the others. -/
theorem isCatena_iff_remnantCondition :
    IsCatena s ↔ RemnantCondition s ∧ ∃ r, IsLeast s r := by
  rw [remnantCondition_iff, isCatena_iff]

end Ellipsis

/-! ### The book's ellipses -/

/-- (8) of chapter 12: *Who is waiting for what?*, with *is waiting* elided. -/
abbrev sluice : ParentMap (Fin 5) := ⟨![1, 1, 1, 2, 3], 1, by decide⟩

/-- (9) of chapter 12: *someone you know is waiting for me, too*, with *waiting for me* elided. -/
abbrev vpEllipsis : ParentMap (Fin 8) := ⟨![3, 2, 0, 3, 3, 4, 5, 3], 3, by decide⟩

/-- (4) of chapter 13: *They should study it*. -/
abbrev fragment : ParentMap (Fin 4) := ⟨![1, 1, 1, 2], 1, by decide⟩

private theorem remnantCondition_coe_iff {α : Type*} [PartialOrder α] [Fintype α] [PredOrder α]
    {s : Finset α} : RemnantCondition (s : Set α) ↔
      ∀ a ∈ s, ∀ b ∈ s, ∀ c, a ≤ c → c ≤ b → c ∈ s := by
  simp [remnantCondition_iff, Set.ordConnected_def, Set.subset_def]

-- *is waiting* is a catena, and its remnants are *who* and *for what*
theorem isCatena_sluice : IsCatena (({1, 2} : Finset sluice) : Set sluice) := by decide

theorem isRemnant_sluice {t : Set sluice} : IsRemnant (({1, 2} : Finset sluice) : Set sluice) t ↔
    t = ({0} : Finset sluice) ∨ t = ({3, 4} : Finset sluice) := by
  have h₀ : Set.Ici (0 : sluice) = ({0} : Finset sluice) := Set.ext (by decide)
  have h₃ : Set.Ici (3 : sluice) = ({3, 4} : Finset sluice) := Set.ext (by decide)
  have h : ∀ w : sluice, (∃ u ∈ ({1, 2} : Finset sluice),
      w ∉ ({1, 2} : Finset sluice) ∧ u ⋖ w) ↔ w = 0 ∨ w = 3 := by decide
  rw [isRemnant_iff (isCatena_iff.1 isCatena_sluice).1, ← h₀, ← h₃]
  constructor
  · rintro ⟨u, hu, w, hw, huw, rfl⟩
    exact ((h w).1 ⟨u, hu, hw, huw⟩).imp (by rintro rfl; rfl) (by rintro rfl; rfl)
  · rintro (rfl | rfl)
    · obtain ⟨u, hu, hw, huw⟩ := (h 0).2 (.inl rfl)
      exact ⟨u, hu, 0, hw, huw, rfl⟩
    · obtain ⟨u, hu, hw, huw⟩ := (h 3).2 (.inr rfl)
      exact ⟨u, hu, 3, hw, huw, rfl⟩

-- the overt *someone you know is* and *too* are not dominated by *waiting for me*: no remnants
theorem overtBelow_vpEllipsis :
    overtBelow (({4, 5, 6} : Finset vpEllipsis) : Set vpEllipsis) = ∅ :=
  Set.eq_empty_of_forall_notMem fun v ⟨hv, u, hu, huv⟩ ↦
    (by decide : ∀ v ∉ ({4, 5, 6} : Finset vpEllipsis),
      ∀ u ∈ ({4, 5, 6} : Finset vpEllipsis), ¬ u ≤ v) v hv u hu huv

-- the answer fragment *study*, with *they should … it* elided, violates both conditions
theorem fragment_study : ¬ IsCatena (({0, 1, 3} : Finset fragment) : Set fragment) ∧
    ¬ RemnantCondition (({0, 1, 3} : Finset fragment) : Set fragment) :=
  ⟨by decide, remnantCondition_coe_iff.not.2 (by decide)⟩

theorem fragment_study_it : IsCatena (({0, 1} : Finset fragment) : Set fragment) := by decide

/-- With *Insurance* and *possible* elided from *Insurance for everyone is possible*, every remnant
is a constituent and the elided words are not a catena. -/
theorem remnantCondition_insurance :
    RemnantCondition (({0, 4} : Finset insurance) : Set insurance) ∧
      ¬ IsCatena (({0, 4} : Finset insurance) : Set insurance) :=
  ⟨remnantCondition_coe_iff.2 (by decide), by decide⟩

end Osborne2019
