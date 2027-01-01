/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Position

/-!
# Copies in planar syntactic objects

A term at several positions of a planar syntactic object has copies there, and those positions are
its chain. Nothing marks a copy, so a moved term is the same object at each place. Under a relation
`R` on positions, such as c-command, a copy is a lower copy when another copy is `R`-related to it
and not conversely. What lies in a lower copy is silent, and the other leaves are pronounced.

## Main definitions

* `Minimalist.PlanarSyntacticObject.chain`: the positions holding one term, its copies.
* `Minimalist.PlanarSyntacticObject.IsLowerCopy`: a copy another copy is asymmetrically related to.
* `Minimalist.PlanarSyntacticObject.IsSilent`, `Minimalist.PlanarSyntacticObject.pronounced`: the
  positions in a lower copy, and the leaves outside all of them.

## Main results

* `Minimalist.PlanarSyntacticObject.isLowerCopy_commands_of_chain`: under command bounded by a set
  of positions, a copy whose mother is no boundary commands the copies inside its mother's sister.
* `Minimalist.PlanarSyntacticObject.exists_orderIso_isLowerCopy`: the planar forms of a syntactic
  object have the same lower copies under c-command.

## Implementation notes

* The relation that orders the copies of a term is a parameter. Under c-command a head adjoined to
  a head does not command the position it left; it does under command bounded by categories,
  where the upper segment of the host is no boundary. A copy inside a moved remnant, which no
  copy of its term commands, is no lower copy under either.
* Two sisters that are the same term c-command each other, so neither is a lower copy.

## References

* [collins-stabler-2016]
-/

@[expose] public section

namespace Minimalist

open RoseTree SyntacticObject PhraseStructure

variable {α : Type*}

namespace PlanarSyntacticObject

variable {t : PlanarSyntacticObject α} {a b c : t.toTree.Positions}

variable (t) in
/-- The chains of a planar object: two positions are in one chain when the same term is at both,
so the positions of a chain are the copies of that term. -/
def chain : Setoid t.toTree.Positions := Setoid.ker t.termAt

theorem chain_iff : t.chain a b ↔ t.termAt a = t.termAt b := Iff.rfl

instance [DecidableEq α] : DecidableRel t.chain := fun a b ↦
  inferInstanceAs (Decidable (t.termAt a = t.termAt b))

/-! ### Lower copies -/

variable {d p q : t.toTree.Positions}
  {R : t.toTree.Positions → t.toTree.Positions → Prop}

variable (t) in
/-- A position holds a lower copy under a relation `R` on positions, c-command or another command
relation, when another position of its chain is `R`-related to it and not conversely. -/
def IsLowerCopy (R : t.toTree.Positions → t.toTree.Positions → Prop)
    (p : t.toTree.Positions) : Prop :=
  ∃ q, t.chain q p ∧ R q p ∧ ¬ R p q

instance [DecidableEq α] [DecidableRel R] : DecidablePred (t.IsLowerCopy R) := fun _ ↦
  inferInstanceAs (Decidable (∃ _, _))

/-- A term at one position only has no lower copy. -/
theorem not_isLowerCopy_of_forall_chain (h : ∀ q, t.chain q p → q = p) :
    ¬ t.IsLowerCopy R p := by
  rintro ⟨q, hq, hqp, hpq⟩
  obtain rfl := h q hq
  exact hpq hqp

/-- Where command is bounded by a set `S` of positions, a copy whose mother is no boundary commands
the copies properly inside its mother's sister, a boundary, so those are lower copies. A head
adjoined to a head commands its lower copy in this way when command is bounded by categories, the
upper segment of the head it adjoins to being no boundary. -/
theorem isLowerCopy_commands_of_chain {S : Set t.toTree.Positions}
    {g m : t.toTree.Positions} (hm : g ⋖ m) (hd : g ⋖ d) (hmd : m ≠ d) (hc : m ⋖ c)
    (hmS : m ∉ S) (hdS : d ∈ S) (h : t.chain c p) (hdp : d < p) :
    t.IsLowerCopy (Commands S) p := by
  have hdc : ¬ d ≤ c := fun hle ↦
    (IsForestOrder.le_total_of_le_of_le hle hc.le).elim (CovBy.not_le_of_ne hd hm hmd.symm)
      (CovBy.not_le_of_ne hm hd hmd)
  have hcp : ¬ c ≤ p := fun hle ↦
    (IsForestOrder.le_total_of_le_of_le hle hdp.le).elim
      (fun hcd ↦ CovBy.not_le_of_ne hm hd hmd (hc.le.trans hcd)) hdc
  refine ⟨c, h, ⟨fun x hx hxc ↦ ?_, hcp, fun hpc ↦ hdc (hdp.le.trans hpc)⟩,
    fun h' ↦ hdc (h'.command hdS hdp)⟩
  have hxm : x ≤ m := IsForestOrder.le_of_lt_of_covBy hc hxc
  have hxg : x ≤ g :=
    IsForestOrder.le_of_lt_of_covBy hm (lt_of_le_of_ne hxm fun e ↦ hmS (e ▸ hx))
  exact hxg.trans (hd.le.trans hdp.le)

section OrderIso

variable {s : PlanarSyntacticObject α} (e : s.toTree.Positions ≃o t.toTree.Positions)
  (he : ∀ x, t.termAt (e x) = s.termAt x)
include he

/-- An isomorphism of positions that keeps the terms and c-command keeps the lower copies. -/
theorem isLowerCopy_cCommands_apply_iff {x : s.toTree.Positions} :
    t.IsLowerCopy PhraseStructure.CCommands (e x) ↔
      s.IsLowerCopy PhraseStructure.CCommands x := by
  refine e.surjective.exists.trans ?_
  simp only [chain_iff, he, cCommands_apply_iff]
  rfl

end OrderIso

/-- Which copies are lower copies under c-command does not depend on the order of daughters. -/
theorem exists_orderIso_isLowerCopy {s : PlanarSyntacticObject α}
    (h : s.toSyntacticObject = t.toSyntacticObject) :
    ∃ e : s.toTree.Positions ≃o t.toTree.Positions, (∀ x, t.termAt (e x) = s.termAt x) ∧
      ∀ x, t.IsLowerCopy PhraseStructure.CCommands (e x) ↔
        s.IsLowerCopy PhraseStructure.CCommands x :=
  let ⟨e, he⟩ := exists_orderIso h
  ⟨e, he, fun _ ↦ isLowerCopy_cCommands_apply_iff e he⟩

/-! ### Silence -/

variable (t) in
/-- A position is silent under `R` when it is a lower copy or inside one. -/
def IsSilent (R : t.toTree.Positions → t.toTree.Positions → Prop)
    (p : t.toTree.Positions) : Prop :=
  ∃ q ≤ p, t.IsLowerCopy R q

instance [DecidableEq α] [DecidableRel R] : DecidablePred (t.IsSilent R) := fun _ ↦
  inferInstanceAs (Decidable (∃ _, _))

theorem IsLowerCopy.isSilent (h : t.IsLowerCopy R p) : t.IsSilent R p := ⟨p, le_rfl, h⟩

/-- What is inside a silent position is silent. -/
theorem IsSilent.mono (h : t.IsSilent R p) (hpq : p ≤ q) : t.IsSilent R q :=
  let ⟨r, hr, hl⟩ := h; ⟨r, hr.trans hpq, hl⟩

variable (t) in
/-- The pronounced positions of a planar object under `R`: its leaves outside every lower copy. -/
def pronounced (R : t.toTree.Positions → t.toTree.Positions → Prop) :
    Set t.toTree.Positions :=
  {p | IsMax p ∧ ¬ t.IsSilent R p}

instance [DecidableEq α] [DecidableRel R] : DecidablePred (· ∈ t.pronounced R) := fun p ↦
  decidable_of_iff (p.subtree.children.length = 0 ∧ ¬ t.IsSilent R p)
    (and_congr (List.length_eq_zero_iff.trans Positions.isMax_iff.symm) Iff.rfl)

/-- With no term at two positions every leaf is pronounced. -/
theorem pronounced_eq_of_injective (h : Function.Injective t.termAt) :
    t.pronounced R = {p | IsMax p} :=
  Set.ext fun _ ↦ and_iff_left fun ⟨_, _, hl⟩ ↦
    not_isLowerCopy_of_forall_chain (fun _ hq ↦ h hq) hl

end PlanarSyntacticObject

end Minimalist
