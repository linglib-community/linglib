/-
Copyright (c) 2027 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.Head
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Position
public import Linglib.Syntax.Projection.HeadFunction

/-!
# The head function of a projection relation

A projection relation `P` says which of two merged objects projects. On the positions of a planar
object it gives a head function: the head of a position is the leaf above it that is reached through
daughters that project over their sisters, where there is one. Head daughters, projections, and
maximal projections are then those of this head function.

## Main definitions

* `Minimalist.PlanarSyntacticObject.headAt`: the position of the head of a position.

## Main results

* `Minimalist.PlanarSyntacticObject.isHeadFunction_headAt`: a projection relation gives a head
  function.
* `Minimalist.PlanarSyntacticObject.map_termAt_headAt`: the item at the head of a position is the
  head of the term there.

## References

* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Minimalist.PlanarSyntacticObject

open RoseTree SyntacticObject PhraseStructure

variable {α : Type*} {t : PlanarSyntacticObject α} {p l m d e : t.toTree.Positions}
  (P : SyntacticObject α → SyntacticObject α → Prop)

open Classical in
variable (t) in
/-- The head of a position under a projection relation, the leaf above it such that every daughter
on the way projects over its sister. -/
noncomputable def headAt (p : t.toTree.Positions) : Option t.toTree.Positions :=
  if h : ∃ l, IsMax l ∧ p ≤ l ∧ ∀ ⦃m d e⦄, p ≤ m → d ≤ l → m ⋖ d → m ⋖ e → e ≠ d →
    P (t.termAt d) (t.termAt e) then some h.choose else none

variable {P} [Std.Asymm P]

private theorem head_unique {l l' : t.toTree.Positions}
    (h : IsMax l ∧ p ≤ l ∧ ∀ ⦃m d e⦄, p ≤ m → d ≤ l → m ⋖ d → m ⋖ e → e ≠ d →
      P (t.termAt d) (t.termAt e))
    (h' : IsMax l' ∧ p ≤ l' ∧ ∀ ⦃m d e⦄, p ≤ m → d ≤ l' → m ⋖ d → m ⋖ e → e ≠ d →
      P (t.termAt d) (t.termAt e)) : l = l' := by
  induction p using WellFoundedGT.induction with | ind p ih
  by_cases hp : IsMax p
  · exact (hp.eq_of_le h.2.1).symm.trans (hp.eq_of_le h'.2.1)
  obtain ⟨d, hd, hdl⟩ := exists_covBy_le_of_lt (h.2.1.lt_of_ne fun e ↦ hp (e ▸ h.1))
  obtain ⟨d', hd', hdl'⟩ := exists_covBy_le_of_lt (h'.2.1.lt_of_ne fun e ↦ hp (e ▸ h'.1))
  obtain rfl | hne := eq_or_ne d d'
  · exact ih d hd.lt ⟨h.1, hdl, fun _ _ _ hm ↦ h.2.2 (hd.le.trans hm)⟩
      ⟨h'.1, hdl', fun _ _ _ hm ↦ h'.2.2 (hd.le.trans hm)⟩
  · exact absurd (h.2.2 le_rfl hdl hd hd' hne.symm)
      (Std.Asymm.asymm _ _ (h'.2.2 le_rfl hdl' hd' hd hne))

theorem mem_headAt : l ∈ t.headAt P p ↔ IsMax l ∧ p ≤ l ∧
    ∀ ⦃m d e⦄, p ≤ m → d ≤ l → m ⋖ d → m ⋖ e → e ≠ d → P (t.termAt d) (t.termAt e) := by
  unfold headAt
  split_ifs with h
  · exact Option.mem_some_iff.trans
      ⟨fun hl ↦ hl ▸ h.choose_spec, fun hl ↦ head_unique h.choose_spec hl⟩
  · exact iff_of_false (Option.not_mem_none _) fun hl ↦ h ⟨l, hl⟩

/-- A projection relation gives a head function on the positions of a planar object. -/
theorem isHeadFunction_headAt : IsHeadFunction (t.headAt P) where
  eq_some_of_isMax hv := mem_headAt.2 ⟨hv, le_rfl, fun _ _ _ hm _ hd ↦
    absurd (hm.trans_lt hd.lt) hv.not_lt⟩
  isMax hl := (mem_headAt.1 hl).1
  le hl := (mem_headAt.1 hl).2.1
  mem_of_le_of_le hl hwv hvl :=
    mem_headAt.2 ⟨(mem_headAt.1 hl).1, hvl, fun _ _ _ hm ↦ (mem_headAt.1 hl).2.2 (hwv.trans hm)⟩

/-- A position has the head of the daughter that projects. -/
theorem headAt_eq_of_covBy (hd : m ⋖ d) (he : m ⋖ e) (hne : e ≠ d)
    (hP : P (t.termAt d) (t.termAt e)) : t.headAt P m = t.headAt P d := by
  ext l
  refine ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩
  · have h := mem_headAt.1 hl
    obtain ⟨x, hx, hxl⟩ := exists_covBy_le_of_lt (h.2.1.lt_of_ne fun e ↦
      (e ▸ h.1 : IsMax m).not_lt hd.lt)
    obtain rfl | hxd := eq_or_ne x d
    · exact isHeadFunction_headAt.mem_of_le_of_le hl hd.le hxl
    · obtain ⟨a, b, -, -, -, hall, -⟩ := exists_daughters (not_isMax_of_lt hd.lt)
      obtain rfl : x = e := by grind
      exact absurd hP (Std.Asymm.asymm _ _ (h.2.2 le_rfl hxl hx hd hxd.symm))
  · have h := mem_headAt.1 hl
    refine mem_headAt.2 ⟨h.1, hd.le.trans h.2.1, fun m' d' e' hm hdl hd' he' hne' ↦ ?_⟩
    obtain rfl | hlt := hm.eq_or_lt
    · obtain rfl := IsForestOrder.eq_of_covBy_of_le hd' hd hdl h.2.1
      obtain ⟨a, b, -, -, -, hall, -⟩ := exists_daughters (not_isMax_of_lt hd.lt)
      obtain rfl : e' = e := by grind
      exact hP
    · refine h.2.2 ?_ hdl hd' he' hne'
      exact (IsForestOrder.le_total_of_le_of_le h.2.1 (hd'.le.trans hdl)).elim id fun hle ↦
        (hle.eq_of_not_lt fun hlt' ↦ hd.2 hlt hlt').ge

/-- The item at the head of a position is the head of the term there. -/
theorem map_termAt_headAt [DecidableRel P] (p : t.toTree.Positions) :
    (t.headAt P p).map t.termAt = (headLeaf P (t.termAt p)).map SyntacticObject.leaf := by
  induction p using WellFoundedGT.induction with | ind p ih
  by_cases hp : IsMax p
  · obtain ⟨a, ha⟩ := exists_termAt_eq_leaf hp
    rw [isHeadFunction_headAt.eq_some_of_isMax hp, Option.map_some, ha]
    rfl
  obtain ⟨d, e, hd, he, hde, hall, hmul⟩ := exists_daughters hp
  rw [hmul, headLeaf_mul]
  split_ifs with h h'
  · rw [headAt_eq_of_covBy hd he hde.symm h, ih d hd.lt]
  · rw [headAt_eq_of_covBy he hd hde h', ih e he.lt]
  · rw [Option.map_none, Option.map_eq_none_iff, Option.eq_none_iff_forall_not_mem]
    intro l hl
    have hl := mem_headAt.1 hl
    obtain ⟨x, hx, hxl⟩ := exists_covBy_le_of_lt (hl.2.1.lt_of_ne fun e ↦ hp (e ▸ hl.1))
    obtain rfl | rfl := hall x hx
    exacts [h (hl.2.2 le_rfl hxl hx he hde.symm), h' (hl.2.2 le_rfl hxl hx hd hde)]

end Minimalist.PlanarSyntacticObject
