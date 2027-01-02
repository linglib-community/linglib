/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.Workspace.Merge
public import Linglib.Syntax.Minimalist.PlanarSyntacticObject.Position

/-!
# Copies in planar syntactic objects

A term at several positions of a planar syntactic object has copies there, and those positions are
its chain. Nothing marks a copy, so a moved term is the same object at each place. The leaves are
therefore to be distinct tokens, so that a lexical item used twice is two leaves, a repetition.
Under a relation `R` on positions, such as c-command, a copy is a lower copy when another copy is
`R`-related to it and not conversely. What lies in a lower copy is silent, and the other leaves are
pronounced.

Silence and deletion are two ways to leave lower copies unpronounced. They agree for objects formed
from distinct tokens by External and Internal Merge when `R` is the relation of Collins and Stabler,
under which an occurrence is silent if its term has merged again in an object that properly contains
the earlier one.

## Main definitions

* `Minimalist.PlanarSyntacticObject.chain`: the positions holding one term, its copies.
* `Minimalist.PlanarSyntacticObject.IsLowerCopy`: a copy another copy is asymmetrically related to.
* `Minimalist.PlanarSyntacticObject.IsSilent`, `Minimalist.PlanarSyntacticObject.pronounced`: the
  positions in a lower copy, and the leaves outside all of them.
* `Minimalist.SyntacticObject.nonfinalCut`: the cut that marks the occurrences that are not final.

## Main results

* `Minimalist.PlanarSyntacticObject.chain_eq_bot_iff`: no two positions are in one chain exactly
  when the leaves are distinct.
* `Minimalist.PlanarSyntacticObject.isLowerCopy_commands_of_chain`: under command bounded by a set
  of positions, a copy whose mother is no boundary commands the copies inside its mother's sister.
* `Minimalist.PlanarSyntacticObject.exists_orderIso_isLowerCopy`: the planar forms of a syntactic
  object have the same lower copies under c-command.
* `Minimalist.Workspace.exists_deletion_of_copy`: a derivation with copies from distinct items,
  with only final occurrences pronounced, is a derivation with deletion.
* `Minimalist.PlanarSyntacticObject.sum_pronounced_eq`: the leaves pronounced under the relation of
  Collins and Stabler are those of what the cut leaves under deletion.

## Implementation notes

* The relation that orders the copies of a term is a parameter. Under c-command a head adjoined to
  a head does not command the position it left; it does under command bounded by categories,
  where the upper segment of the host is no boundary. A copy inside a moved remnant, which no
  copy of its term commands, is no lower copy under either, so what has moved out of a remnant may be
  pronounced twice.
* A phrase can move after everything in it has moved out. With copies this is a step, but it changes
  nothing that is pronounced, so the derivation with deletion has no step for it.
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

/-- No two positions are in one chain exactly when the leaves are distinct. -/
theorem chain_eq_bot_iff : t.chain = ⊥ ↔ t.toSyntacticObject.leaves.Nodup :=
  Setoid.ker_eq_bot_iff.trans injective_termAt_iff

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

/-! ### Silence and deletion -/

section Deletion

open Relation
open scoped Classical

variable {x y z T R l r A B C M : SyntacticObject α}

namespace SyntacticObject

/-- The cut of an object that marks each daughter `A` of a term `M` with `σ A M`. -/
private noncomputable def markWhere (σ : SyntacticObject α → SyntacticObject α → Prop) :
    SyntacticObject α → Cut α :=
  FreeCommMagma.elim (fun a ↦ leaf (.inl a))
    (fun l r u v ↦ (if σ l (l * r) then .mark l else u) * (if σ r (l * r) then .mark r else v))
    fun l r u v ↦ by rw [mul_comm l r, mul_comm]

private noncomputable def prune (σ : SyntacticObject α → SyntacticObject α → Prop)
    (T : SyntacticObject α) : WithOne (SyntacticObject α) :=
  Cut.remainder .deletion (markWhere σ T)

variable {σ τ : SyntacticObject α → SyntacticObject α → Prop}

private theorem markWhere_mul (l r : SyntacticObject α) : markWhere σ (l * r) =
    (if σ l (l * r) then .mark l else markWhere σ l) *
      (if σ r (l * r) then .mark r else markWhere σ r) :=
  FreeCommMagma.elim_mul _ _ _ l r

private theorem whole_markWhere (T : SyntacticObject α) : Cut.whole (markWhere σ T) = T := by
  induction T using FreeCommMagma.inductionOn with
  | of a => rfl
  | mul l r hl hr =>
    rw [markWhere_mul, map_mul]
    congr 1
    · split_ifs
      exacts [rfl, hl]
    · split_ifs
      exacts [rfl, hr]

@[simp] private theorem prune_of (a : α) :
    prune σ (FreeCommMagma.of a) = (leaf a : SyntacticObject α) := rfl

private theorem prune_mul (l r : SyntacticObject α) : prune σ (l * r) =
    (if σ l (l * r) then 1 else prune σ l) * (if σ r (l * r) then 1 else prune σ r) := by
  rw [prune, markWhere_mul, map_mul]
  congr 1 <;> split_ifs <;> rfl

/-- What a daughter `d` of `M` contributes. -/
private noncomputable def part (σ : SyntacticObject α → SyntacticObject α → Prop)
    (d M : SyntacticObject α) : WithOne (SyntacticObject α) := if σ d M then 1 else prune σ d

private theorem prune_mul_eq_part (l r : SyntacticObject α) :
    prune σ (l * r) = part σ l (l * r) * part σ r (l * r) := prune_mul l r

private theorem part_of (h : σ A M) : part σ A M = 1 := ite_eq_left h
private theorem part_not (h : ¬ σ A M) : part σ A M = prune σ A := ite_eq_right h

private theorem prune_congr (h : ∀ A B, A * B ≤ T → (σ A (A * B) ↔ τ A (A * B))) :
    prune σ T = prune τ T := by
  induction T using FreeCommMagma.inductionOn with
  | of a => rfl
  | mul l r hl hr =>
    rw [prune_mul, prune_mul, hl fun A B hA ↦ h A B (hA.trans (left_lt_mul l r).le),
      hr fun A B hA ↦ h A B (hA.trans (right_lt_mul l r).le)]
    have h₂ := h r l (mul_comm r l).le
    rw [mul_comm r l] at h₂
    simp only [h l r le_rfl, h₂]

/-- `A`, as a daughter of `M`, has merged again in `T`, in a term that properly contains `M`. -/
private def Nonfinal (T A M : SyntacticObject α) : Prop := ∃ B, A * B ≤ T ∧ M < A * B

/-- The cut of `T` that marks the occurrences that are not final ([collins-stabler-2016],
Definition 40), those of a daughter `A` of a term `M` where some term `A * B` of `T` properly
contains `M`. What it leaves under deletion is the part of `T` that is pronounced. -/
@[no_expose] noncomputable def nonfinalCut (T : SyntacticObject α) : Cut α :=
  markWhere (Nonfinal T) T

@[simp] theorem whole_nonfinalCut (T : SyntacticObject α) : Cut.whole (nonfinalCut T) = T :=
  whole_markWhere T

private noncomputable def spell (T : SyntacticObject α) : WithOne (SyntacticObject α) :=
  Cut.remainder .deletion (nonfinalCut T)

/-- The Merges of each term of `T` are a chain, and no term is merged with itself. -/
private structure Linear (T : SyntacticObject α) : Prop where
  chain : ∀ A B C, A * B ≤ T → A * C ≤ T → A * B ≤ A * C ∨ A * C ≤ A * B
  ne : ∀ A, ¬ A * A ≤ T

private theorem Linear.of (a : α) : Linear (leaf a) :=
  ⟨fun _ _ _ h ↦ absurd (le_of_iff.1 h).symm (FreeCommMagma.of_ne_mul _ _ _),
    fun _ h ↦ absurd (le_of_iff.1 h).symm (FreeCommMagma.of_ne_mul _ _ _)⟩

private theorem Linear.external (hl : Linear l) (hr : Linear r) (h : Disjoint l.leaves r.leaves) :
    Linear (l * r) := by
  refine ⟨fun A B C hB hC ↦ ?_, fun A hA ↦ ?_⟩
  · rcases le_mul_iff.1 hB with e | hB' | hB'
    · exact .inr (e ▸ hC)
    · rcases le_mul_iff.1 hC with e' | hC' | hC'
      · exact .inl (e' ▸ hB)
      · exact hl.chain A B C hB' hC'
      · exact absurd h (not_disjoint_leaves ((left_lt_mul A B).le.trans hB')
          ((left_lt_mul A C).le.trans hC'))
    · rcases le_mul_iff.1 hC with e' | hC' | hC'
      · exact .inl (e' ▸ hB)
      · exact absurd h (not_disjoint_leaves ((left_lt_mul A C).le.trans hC')
          ((left_lt_mul A B).le.trans hB'))
      · exact hr.chain A B C hB' hC'
  · rcases le_mul_iff.1 hA with e | h' | h'
    · rcases FreeCommMagma.mul_eq_mul_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact not_disjoint_leaves le_rfl le_rfl h
    · exact hl.ne A h'
    · exact hr.ne A h'

private theorem Linear.internal (hT : Linear T) (h : x < T) : Linear (x * T) := by
  have key {y} (hy : y ≤ x * T) : y = x * T ∨ y ≤ T :=
    (le_mul_iff.1 hy).imp_right (Or.rec (·.trans h.le) id)
  refine ⟨fun A B C hB hC ↦ ?_, fun A hA ↦ ?_⟩
  · rcases key hB with e | hB'
    · exact .inr (e ▸ hC)
    rcases key hC with e | hC'
    · exact .inl (e ▸ hB)
    · exact hT.chain A B C hB' hC'
  · rcases key hA with e | h'
    · rcases FreeCommMagma.mul_eq_mul_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.false
    · exact hT.ne A h'

/-- The pronounced part of the Merge of two objects with no common leaf is the Merge of theirs. -/
private theorem spell_mul_of_disjoint (h : Disjoint l.leaves r.leaves) :
    spell (l * r) = spell l * spell r := by
  have root {A : SyntacticObject α} : ¬ Nonfinal (l * r) A (l * r) := fun ⟨B, hB, h'⟩ ↦
    (h'.trans_le hB).false
  have side {l r : SyntacticObject α} (h : Disjoint l.leaves r.leaves) (A B) (hA : A * B ≤ l) :
      Nonfinal (l * r) A (A * B) ↔ Nonfinal l A (A * B) := by
    have hAl := (left_lt_mul A B).trans_le hA
    refine ⟨fun ⟨C, hC, h'⟩ ↦ ⟨C, ?_, h'⟩, fun ⟨C, hC, h'⟩ ↦ ⟨C, hC.trans (left_lt_mul l r).le, h'⟩⟩
    rcases le_mul_iff.1 hC with e | hC | hC
    · rcases FreeCommMagma.mul_eq_mul_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hAl (lt_irrefl _)
      · exact absurd h (not_disjoint_leaves hAl.le le_rfl)
    · exact hC
    · exact absurd h (not_disjoint_leaves hAl.le ((left_lt_mul A C).le.trans hC))
  rw [show spell (l * r) = prune (Nonfinal (l * r)) (l * r) from rfl, prune_mul,
    ite_eq_right root, ite_eq_right root, prune_congr (side h)]
  congr 1
  rw [mul_comm l r]
  exact prune_congr (side h.symm)

/-- After Internal Merge with copies the earlier occurrences of the moved term are no longer final,
and nothing else changes. -/
private theorem nonfinal_internal (h : x < T) (hM : M ≤ T) (hA : A < M) :
    Nonfinal (x * T) A M ↔ A = x ∨ Nonfinal T A M := by
  constructor
  · rintro ⟨B, hB, h'⟩
    rcases le_mul_iff.1 hB with e | hB | hB
    · rcases FreeCommMagma.mul_eq_mul_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl rfl
      · exact absurd (hA.trans_le hM) (lt_irrefl _)
    · exact .inr ⟨B, hB.trans h.le, h'⟩
    · exact .inr ⟨B, hB, h'⟩
  · rintro (rfl | ⟨B, hB, h'⟩)
    · exact ⟨T, le_rfl, hM.trans_lt (right_lt_mul _ _)⟩
    · exact ⟨B, hB.trans (right_lt_mul _ _).le, h'⟩

/-! The occurrence of each term that stays. -/

/-- `A` is a daughter of `M`, and finally so in `T`. -/
private def Up (T A M : SyntacticObject α) : Prop := (∃ B, M = A * B) ∧ M ≤ T ∧ ¬ Nonfinal T A M

private theorem Up.lt (h : Up T A M) : A < M := by
  obtain ⟨⟨B, rfl⟩, _⟩ := h; exact left_lt_mul A B

private theorem Up.le_of_reflTransGen (h : ReflTransGen (Up T) A M) : A ≤ M := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.lt.le

private theorem Linear.rightUnique (hT : Linear T) : Relator.RightUnique (Up T) := by
  rintro A _ _ ⟨⟨B, rfl⟩, hB, nB⟩ ⟨⟨C, rfl⟩, hC, nC⟩
  rcases hT.chain A B C hB hC with h | h
  · exact h.eq_or_lt.resolve_right fun h ↦ nB ⟨C, hC, h⟩
  · exact (h.eq_or_lt.resolve_right fun h ↦ nC ⟨B, hB, h⟩).symm

private theorem exists_daughter (h : A < T) : ∃ B, A * B ≤ T := by
  induction T using FreeCommMagma.inductionOn with
  | of a => exact absurd h not_lt_of
  | mul l r hl hr =>
    rcases lt_mul.1 h with h | h
    · rcases h.eq_or_lt with rfl | h
      · exact ⟨r, le_rfl⟩
      · exact (hl h).imp fun _ h ↦ h.trans (left_lt_mul l r).le
    · rcases h.eq_or_lt with rfl | h
      · exact ⟨l, (mul_comm _ _).le⟩
      · exact (hr h).imp fun _ h ↦ h.trans (right_lt_mul l r).le

private theorem exists_up (h : A < T) : ∃ M, Up T A M := by
  obtain ⟨B₀, h₀⟩ := exists_daughter h
  obtain ⟨n, hn⟩ : ∃ n, n = T.leaves.card - (A * B₀).leaves.card := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing B₀ with
  | _ n ih =>
    by_cases hf : Nonfinal T A (A * B₀)
    · obtain ⟨B, hB, hlt⟩ := hf
      have h₁ := card_leaves_strictMono hlt
      have h₂ := Multiset.card_le_card (leaves_mono hB)
      exact ih _ (by dsimp only at h₁; omega) B hB rfl
    · exact ⟨_, ⟨B₀, rfl⟩, h₀, hf⟩

private theorem transGen_up (h : A < T) : TransGen (Up T) A T := by
  obtain ⟨n, hn⟩ : ∃ n, n = T.leaves.card - A.leaves.card := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    obtain ⟨M, hM⟩ := exists_up h
    rcases hM.2.1.eq_or_lt with rfl | hlt
    · exact .single hM
    · have h₁ := card_leaves_strictMono hM.lt
      have h₂ := card_leaves_strictMono hlt
      exact .head hM (ih _ (by dsimp only at h₁ h₂; omega) hlt rfl)

private theorem transGen_up_mul_iff : TransGen (Up T) x (l * r) ↔
    (Up T l (l * r) ∧ ReflTransGen (Up T) x l) ∨ (Up T r (l * r) ∧ ReflTransGen (Up T) x r) := by
  rw [TransGen.tail'_iff]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨⟨B, e⟩, -⟩ := id h
    rcases FreeCommMagma.mul_eq_mul_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨h, hc⟩, .inr ⟨h, hc⟩]
  · rintro (⟨h, hc⟩ | ⟨h, hc⟩) <;> exact ⟨_, hc, h⟩

private theorem Linear.not_both (hT : Linear T) (ht : l * r ≤ T)
    (hl : Up T l (l * r)) (hl' : ReflTransGen (Up T) x l)
    (hr : Up T r (l * r)) (hr' : ReflTransGen (Up T) x r) : False := by
  have key {l r : SyntacticObject α} (ht : l * r ≤ T) (hl : Up T l (l * r))
      (h : ReflTransGen (Up T) l r) : False := by
    rcases ReflTransGen.cases_head h with rfl | ⟨M, hM, h⟩
    · exact hT.ne _ ht
    · obtain rfl := hT.rightUnique hl hM
      exact (right_lt_mul l r).not_ge (Up.le_of_reflTransGen h)
  rcases ReflTransGen.total_of_right_unique hT.rightUnique hl' hr' with h | h
  · exact key ht hl h
  · rw [mul_comm] at ht hr; exact key ht hr h

/-- `p'` is what is left of `p` when one occurrence of `X` is deleted. -/
private def CutOne (X : SyntacticObject α) (p p' : WithOne (SyntacticObject α)) : Prop :=
  ∃ u : Cut α, p = Cut.whole u ∧ u.removed = {X} ∧ u.remainder .deletion = p'

private theorem CutOne.mul {X : SyntacticObject α} {p p' : WithOne (SyntacticObject α)}
    (h : CutOne X p p') (q : WithOne (SyntacticObject α)) : CutOne X (p * q) (p' * q) := by
  obtain ⟨u, rfl, hX, rfl⟩ := h
  cases q using WithOne.cases_on with
  | one => exact ⟨u, by simp, hX, by simp⟩
  | coe b => exact ⟨u * Cut.none b, by simp, by simp [hX], by simp⟩

private theorem prune_moved (hT : Linear T) {t : SyntacticObject α} (ht : t ≤ T) :
    (¬ TransGen (Up T) x t → prune (fun A M ↦ A = x ∨ Nonfinal T A M) t = prune (Nonfinal T) t) ∧
    (TransGen (Up T) x t → ∀ X : SyntacticObject α, prune (Nonfinal T) x = X →
      CutOne X (prune (Nonfinal T) t) (prune (fun A M ↦ A = x ∨ Nonfinal T A M) t)) := by
  induction t using FreeCommMagma.inductionOn with
  | of a =>
    refine ⟨fun _ ↦ rfl, fun h ↦ ?_⟩
    obtain ⟨c, _, h⟩ := TransGen.tail'_iff.1 h
    exact absurd h.lt not_lt_of
  | mul l r hl hr =>
    obtain ⟨hl₁, hl₂⟩ := hl ((left_lt_mul l r).le.trans ht)
    obtain ⟨hr₁, hr₂⟩ := hr ((right_lt_mul l r).le.trans ht)
    have up_l : ¬ Nonfinal T l (l * r) → Up T l (l * r) := fun h ↦ ⟨⟨r, rfl⟩, ht, h⟩
    have up_r : ¬ Nonfinal T r (l * r) → Up T r (l * r) := fun h ↦ ⟨⟨l, mul_comm ..⟩, ht, h⟩
    -- a daughter that the moved term is not under is unchanged
    have same {d : SyntacticObject α} (up : ¬ Nonfinal T d (l * r) → Up T d (l * r))
        (h₁ : ¬ TransGen (Up T) x d →
          prune (fun A M ↦ A = x ∨ Nonfinal T A M) d = prune (Nonfinal T) d)
        (h : ¬ (Up T d (l * r) ∧ ReflTransGen (Up T) x d)) :
        part (fun A M ↦ A = x ∨ Nonfinal T A M) d (l * r) = part (Nonfinal T) d (l * r) := by
      by_cases hn : Nonfinal T d (l * r)
      · rw [part_of (.inr hn), part_of hn]
      · have hx : ¬ ReflTransGen (Up T) x d := fun h' ↦ h ⟨up hn, h'⟩
        rw [part_not hn, part_not (not_or.2 ⟨fun e ↦ hx (by subst e; exact .refl), hn⟩),
          h₁ fun h' ↦ hx h'.to_reflTransGen]
    have moved {d : SyntacticObject α} (h₂ : TransGen (Up T) x d → ∀ X : SyntacticObject α,
          prune (Nonfinal T) x = X →
          CutOne X (prune (Nonfinal T) d) (prune (fun A M ↦ A = x ∨ Nonfinal T A M) d))
        (h : Up T d (l * r)) (h' : ReflTransGen (Up T) x d) (X : SyntacticObject α)
        (hX : prune (Nonfinal T) x = X) :
        CutOne X (part (Nonfinal T) d (l * r))
          (part (fun A M ↦ A = x ∨ Nonfinal T A M) d (l * r)) := by
      rw [part_not h.2.2]
      by_cases e : d = x
      · subst e
        rw [part_of (.inl rfl), hX]
        exact ⟨.mark X, by simp, by simp, by simp⟩
      · rw [part_not (not_or.2 ⟨e, h.2.2⟩)]
        exact h₂ ((reflTransGen_iff_eq_or_transGen.1 h').resolve_left e) X hX
    rw [transGen_up_mul_iff, prune_mul_eq_part, prune_mul_eq_part]
    refine ⟨fun h ↦ ?_, fun h X hX ↦ ?_⟩
    · rw [same up_l hl₁ fun h' ↦ h (.inl h'), same up_r hr₁ fun h' ↦ h (.inr h')]
    · rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [same up_r hr₁ fun h'' ↦ hT.not_both ht h h' h''.1 h''.2]
        exact (moved hl₂ h h' X hX).mul _
      · rw [same up_l hl₁ fun h'' ↦ hT.not_both ht h''.1 h''.2 h h', mul_comm,
          mul_comm (part _ l _)]
        exact (moved hr₂ h h' X hX).mul _

private theorem prune_moved_of_eq_one (hx : prune (Nonfinal T) x = 1) (t : SyntacticObject α) :
    prune (fun A M ↦ A = x ∨ Nonfinal T A M) t = prune (Nonfinal T) t := by
  induction t using FreeCommMagma.inductionOn with
  | of a => rfl
  | mul l r hl hr =>
    rw [prune_mul, prune_mul, hl, hr]
    congr 1
    · by_cases e : l = x
      · subst e; simp [hx]
      · simp [e]
    · by_cases e : r = x
      · subst e; simp [hx]
      · simp [e]

private theorem spell_internal (h : x < T) : spell (x * T) =
    prune (Nonfinal T) x * prune (fun A M ↦ A = x ∨ Nonfinal T A M) T := by
  have root {A : SyntacticObject α} : ¬ Nonfinal (x * T) A (x * T) := fun ⟨B, hB, h'⟩ ↦
    (h'.trans_le hB).false
  rw [show spell (x * T) = prune (Nonfinal (x * T)) (x * T) from rfl, prune_mul,
    ite_eq_right root, ite_eq_right root]
  congr 1
  · refine prune_congr fun A B hA ↦ (nonfinal_internal h (hA.trans h.le) (left_lt_mul A B)).trans ?_
    exact or_iff_right fun e ↦ ((left_lt_mul A B).trans_le hA).ne e
  · exact prune_congr fun A B hA ↦ nonfinal_internal h hA (left_lt_mul A B)

private theorem remainder_deletion_eq_one {u : Cut α} (h : u.remainder .deletion = 1) :
    u.removed ≠ 0 ∧ (u.removed.card = 1 → ∃ y, u = .mark y) := by
  induction u using FreeCommMagma.inductionOn with
  | of a => cases a with
    | inl a => exact absurd h WithOne.coe_ne_one
    | inr y => exact ⟨by simp, fun _ ↦ ⟨y, rfl⟩⟩
  | mul u v hu hv =>
    have : Cut.remainder .deletion u = 1 ∧ Cut.remainder .deletion v = 1 := by
      rw [map_mul] at h
      cases hu : Cut.remainder .deletion u using WithOne.cases_on <;>
        cases hv : Cut.remainder .deletion v using WithOne.cases_on <;> simp_all [← WithOne.coe_mul]
    have h₁ := Multiset.card_pos.2 (hu this.1).1
    have h₂ := Multiset.card_pos.2 (hv this.2).1
    rw [Cut.removed_mul]
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · rw [← Multiset.card_eq_zero, Multiset.card_add] at e; omega
    · rw [Multiset.card_add] at e; omega

/-- Internal Merge with copies, pronounced, is Internal Merge with deletion, or changes
nothing where the moved term or the rest has nothing left to pronounce. -/
private theorem Linear.spell_internal_eq (hT : Linear T) (h : x < T) : spell (x * T) = spell T ∨
    ∃ X S R : SyntacticObject α, spell T = S ∧ IsCut .deletion {X} S R ∧
      spell (x * T) = (X * R : SyntacticObject α) := by
  rw [spell_internal h]
  cases hX : prune (Nonfinal T) x using WithOne.cases_on with
  | one => exact .inl (by rw [prune_moved_of_eq_one hX, one_mul]; rfl)
  | coe X =>
    obtain ⟨u, hu, hr, hR⟩ := (prune_moved hT le_rfl).2 (transGen_up h) X hX
    rw [← hR]
    cases hR' : u.remainder .deletion using WithOne.cases_on with
    | one =>
      obtain ⟨y, rfl⟩ := (remainder_deletion_eq_one hR').2 (by simp [hr])
      obtain rfl : y = X := by simpa using hr
      exact .inl (by rw [mul_one]; exact hu.symm)
    | coe R =>
      refine .inr ⟨X, u.whole, R, hu, ⟨u, fun y e ↦ ?_, hr, rfl, hR'⟩, rfl⟩
      subst e; exact absurd hR' WithOne.one_ne_coe

end SyntacticObject

namespace Workspace

/-- The leaves of the members of a workspace, each counted once in a member. -/
private noncomputable def tokens (W : Workspace α) : Multiset α := W.bind fun x ↦ x.leaves.dedup

private theorem linear_and_exists_deletion {s : Multiset α} (hs : s.Nodup) {W : Workspace α}
    (h : ReflTransGen (fun V W ↦ ExternalMerge V W ∨ InternalMerge .copy V W) (s.map leaf) W) :
    (∀ x ∈ W, Linear x) ∧ tokens W = s ∧ ∃ W' : Workspace α, W.map spell = W'.map (↑) ∧
      ReflTransGen (fun V W ↦ ExternalMerge V W ∨ InternalMerge .deletion V W) (s.map leaf) W' := by
  induction h with
  | refl =>
    refine ⟨?_, ?_, s.map leaf, ?_, .refl⟩
    · simp only [Multiset.mem_map]; rintro _ ⟨a, _, rfl⟩; exact .of a
    · rw [tokens, Multiset.bind_map]; exact (Multiset.bind_singleton ..).trans (Multiset.map_id' s)
    · simp only [Multiset.map_map]; rfl
  | tail _ h ih =>
    obtain ⟨hl, ht, W', hW', hd⟩ := ih
    rcases h with h | h
    · obtain ⟨W, x, y⟩ := h
      have hx := hl x (by simp)
      have hy := hl y (by simp)
      have hn : (x.leaves.dedup + (y.leaves.dedup + tokens W)).Nodup := by
        have h := hs
        rw [← ht] at h
        simpa [tokens] using h
      have hxy : Disjoint x.leaves y.leaves := by
        have := (Multiset.nodup_add.1 hn).2.2
        rw [Multiset.disjoint_left] at this ⊢
        exact fun ha hb ↦ this (Multiset.mem_dedup.2 ha)
          (Multiset.mem_add.2 (.inl (Multiset.mem_dedup.2 hb)))
      rw [Multiset.map_cons, Multiset.map_cons] at hW'
      obtain ⟨x', hx', hW₁⟩ := Multiset.mem_map.1 (hW' ▸ Multiset.mem_cons_self _ _)
      obtain ⟨W₁, rfl⟩ := Multiset.exists_cons_of_mem hx'
      rw [Multiset.map_cons, hW₁, Multiset.cons_inj_right] at hW'
      obtain ⟨y', hy', hW₂⟩ := Multiset.mem_map.1 (hW' ▸ Multiset.mem_cons_self _ _)
      obtain ⟨W₂, rfl⟩ := Multiset.exists_cons_of_mem hy'
      rw [Multiset.map_cons, hW₂, Multiset.cons_inj_right] at hW'
      refine ⟨?_, ?_, (x' * y') ::ₘ W₂, ?_, hd.tail (.inl (.merge W₂ x' y'))⟩
      · intro z hz
        rcases Multiset.mem_cons.1 hz with rfl | hz
        · exact hx.external hy hxy
        · exact hl z (by simp [hz])
      · rw [← ht]
        simp only [tokens, Multiset.cons_bind, leaves_mul, ← add_assoc]
        congr 1
        refine ((Multiset.dedup_eq_self.2 ?_).symm.trans ?_).symm
        · exact Multiset.nodup_of_le (Multiset.le_add_right _ _) (by rw [add_assoc]; exact hn)
        · exact Multiset.dedup_ext.2 fun a ↦ by simp
      · rw [Multiset.map_cons, Multiset.map_cons, hW', spell_mul_of_disjoint hxy, ← hW₁, ← hW₂,
          WithOne.coe_mul]
    · obtain @⟨W, x, T, R, h⟩ := h
      obtain ⟨hx, rfl⟩ := isCut_copy_singleton_iff.1 h
      have hT := hl R (by simp)
      rw [Multiset.map_cons] at hW'
      obtain ⟨S, hS, hW₁⟩ := Multiset.mem_map.1 (hW' ▸ Multiset.mem_cons_self _ _)
      obtain ⟨W₁, rfl⟩ := Multiset.exists_cons_of_mem hS
      rw [Multiset.map_cons, hW₁, Multiset.cons_inj_right] at hW'
      have h₁ : ∀ z ∈ (x * R) ::ₘ W, Linear z := by
        intro z hz
        rcases Multiset.mem_cons.1 hz with rfl | hz
        · exact hT.internal hx
        · exact hl z (by simp [hz])
      have h₂ : tokens ((x * R) ::ₘ W) = s := by
        rw [← ht]
        simp only [tokens, Multiset.cons_bind, leaves_mul]
        congr 1
        exact Multiset.dedup_ext.2 fun a ↦ by
          simpa using Multiset.mem_of_le (leaves_mono hx.le)
      rcases hT.spell_internal_eq hx with e | ⟨X, S', Y, e, hc, e'⟩
      · exact ⟨h₁, h₂, S ::ₘ W₁, by rw [Multiset.map_cons, Multiset.map_cons, hW', e, hW₁], hd⟩
      · obtain rfl := WithOne.coe_inj.1 (hW₁.trans e)
        exact ⟨h₁, h₂, (X * Y) ::ₘ W₁, by rw [Multiset.map_cons, Multiset.map_cons, hW', e'],
          hd.tail (.inr (.merge W₁ hc))⟩

/-- Workspaces formed from distinct items by External Merge and Internal Merge with copies, when
only final occurrences are pronounced, are formed by the same operations with deletion. -/
theorem exists_deletion_of_copy {s : Multiset α} (hs : s.Nodup) {W : Workspace α}
    (h : ReflTransGen (fun V W ↦ ExternalMerge V W ∨ InternalMerge .copy V W) (s.map leaf) W) :
    ∃ W' : Workspace α,
      W.map (fun T ↦ Cut.remainder .deletion (nonfinalCut T)) = W'.map (↑) ∧
        ReflTransGen (fun V W ↦ ExternalMerge V W ∨ InternalMerge .deletion V W)
          (s.map leaf) W' :=
  (linear_and_exists_deletion hs h).2.2

end Workspace

namespace PlanarSyntacticObject

variable {t : PlanarSyntacticObject α} {p q m n : t.toTree.Positions}

/-- The mother of `p` is, as a term, properly inside the mother of `q`. -/
private def Later (q p : t.toTree.Positions) : Prop :=
  ∃ m n, m ⋖ q ∧ n ⋖ p ∧ t.termAt n < t.termAt m

private theorem mother_unique (hm : m ⋖ p) (hn : n ⋖ p) : m = n :=
  le_antisymm (IsForestOrder.le_of_lt_of_covBy hn hm.lt) (IsForestOrder.le_of_lt_of_covBy hm hn.lt)

/-- Lower copies under `Later` are the occurrences that are not final. -/
private theorem isLowerCopy_later_iff (hn : n ⋖ p) : t.IsLowerCopy Later p ↔
    SyntacticObject.Nonfinal t.toSyntacticObject (t.termAt p) (t.termAt n) := by
  constructor
  · rintro ⟨q, hq, ⟨m, n', hm, hn', h⟩, -⟩
    obtain rfl := mother_unique hn hn'
    obtain ⟨d, e, -, -, -, hde, he⟩ := exists_daughters hm.lt.not_isMax
    have hmt : t.termAt m ≤ t.toSyntacticObject := exists_termAt_eq_iff.1 ⟨m, rfl⟩
    rw [he] at h hmt
    rcases hde q hm with rfl | rfl
    · rw [chain_iff.1 hq] at h hmt; exact ⟨_, hmt, h⟩
    · rw [mul_comm, chain_iff.1 hq] at h hmt; exact ⟨_, hmt, h⟩
  · rintro ⟨B, hB, h⟩
    obtain ⟨m, hm⟩ := exists_termAt_eq_iff.2 hB
    have hmax : ¬ IsMax m := fun hx ↦ by
      obtain ⟨a, ha⟩ := exists_termAt_eq_leaf hx
      exact FreeCommMagma.of_ne_mul _ _ _ (ha.symm.trans hm)
    obtain ⟨d, e, hd, he, -, -, hde⟩ := exists_daughters hmax
    obtain ⟨q, hq, hqp⟩ : ∃ q, m ⋖ q ∧ t.termAt q = t.termAt p := by
      rcases FreeCommMagma.mul_eq_mul_iff.1 (hde.symm.trans hm) with ⟨h, -⟩ | ⟨-, h⟩
      exacts [⟨d, hd, h⟩, ⟨e, he, h⟩]
    refine ⟨q, hqp, ⟨m, n, hq, hn, hm ▸ h⟩, ?_⟩
    rintro ⟨n', m', hn', hm', h'⟩
    obtain rfl := mother_unique hn hn'
    obtain rfl := mother_unique hq hm'
    exact (hm ▸ h).not_gt h'

/-- Inside a daughter `d` of `M` with `σ d M`. -/
private def Cutoff (σ : SyntacticObject α → SyntacticObject α → Prop) (t : PlanarSyntacticObject α)
    (p : t.toTree.Positions) : Prop :=
  ∃ q ≤ p, ∃ n, n ⋖ q ∧ σ (t.termAt q) (t.termAt n)

private theorem isSilent_later_iff : t.IsSilent Later p ↔
    Cutoff (SyntacticObject.Nonfinal t.toSyntacticObject) t p := by
  refine exists_congr fun q ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨n, hn, h⟩ ↦
    (isLowerCopy_later_iff hn).2 h⟩
  obtain ⟨n, hn⟩ : ∃ n, n ⋖ q := let ⟨_, _, ⟨_, n, _, hn, _⟩, _⟩ := h; ⟨n, hn⟩
  exact ⟨n, hn, (isLowerCopy_later_iff hn).1 h⟩

private def wl (x : WithOne (SyntacticObject α)) : Multiset α := (WithOne.lift leavesHom x).toAdd

private theorem wl_mul (x y : WithOne (SyntacticObject α)) : wl (x * y) = wl x + wl y := by
  rw [wl, map_mul, toAdd_mul]; rfl

private theorem termAt_bot (t : PlanarSyntacticObject α) : t.termAt ⊥ = t.toSyntacticObject := by
  induction t using FreeMagma.recOnMul with
  | ih1 a => exact le_of_iff.1 (exists_termAt_eq_iff.1 ⟨_, rfl⟩)
  | ih2 l r _ _ =>
    rw [← map_bot (positionsMulIso (l := l) (r := r)), termAt_positionsMulIso_bot]
    rfl

section Daughter

/-! The positions of a daughter `d` of `s` embed by `i` in those of `s`, above the root. -/

variable {d s : PlanarSyntacticObject α} {σ : SyntacticObject α → SyntacticObject α → Prop}
  {i : d.toTree.Positions ↪o s.toTree.Positions} (ht : ∀ p, s.termAt (i p) = d.termAt p)
  (hle : ∀ p q, q ≤ i p → q = ⊥ ∨ ∃ r, i r = q)
include ht hle

private theorem cutoff_apply_iff (hb : ⊥ ⋖ i ⊥) (p : d.toTree.Positions) :
    Cutoff σ s (i p) ↔ σ d.toSyntacticObject s.toSyntacticObject ∨ Cutoff σ d p := by
  constructor
  · rintro ⟨q, hq, n, hn, h⟩
    obtain rfl | ⟨q, rfl⟩ := hle p q hq
    · exact absurd hn.lt not_lt_bot
    obtain rfl | ⟨n, rfl⟩ := hle p n (hn.le.trans hq)
    · obtain rfl : q = ⊥ := by
        by_contra hq'
        exact hn.2 hb.lt (i.lt_iff_lt.2 (bot_lt_iff_ne_bot.2 hq'))
      rw [ht, termAt_bot, termAt_bot] at h
      exact .inl h
    · rw [ht, ht] at h
      exact .inr ⟨q, i.le_iff_le.1 hq, n, ⟨i.lt_iff_lt.1 hn.lt, fun c h₁ h₂ ↦
        hn.2 (i.lt_iff_lt.2 h₁) (i.lt_iff_lt.2 h₂)⟩, h⟩
  · rintro (h | ⟨q, hq, n, hn, h⟩)
    · exact ⟨i ⊥, i.le_iff_le.2 bot_le, ⊥, hb, by rwa [ht, termAt_bot, termAt_bot]⟩
    · refine ⟨i q, i.le_iff_le.2 hq, i n, ⟨i.lt_iff_lt.2 hn.lt, fun c h₁ h₂ ↦ ?_⟩, by rwa [ht, ht]⟩
      obtain rfl | ⟨c, rfl⟩ := hle q c h₂.le
      · exact not_lt_bot h₁
      · exact hn.2 (i.lt_iff_lt.1 h₁) (i.lt_iff_lt.1 h₂)

private theorem sum_cutoff_daughter (hb : ⊥ ⋖ i ⊥) (hge : ∀ p q, i p ≤ q → ∃ r, i r = q)
    (hd : (∑ p : d.toTree.Positions,
      if IsMax p ∧ ¬ Cutoff σ d p then ({d.termAt p} : Multiset _) else 0) =
        (wl (prune σ d.toSyntacticObject)).map SyntacticObject.leaf) :
    (∑ p : d.toTree.Positions,
      if IsMax (i p) ∧ ¬ Cutoff σ s (i p) then ({s.termAt (i p)} : Multiset _) else 0) =
        (wl (if σ d.toSyntacticObject s.toSyntacticObject then 1
          else prune σ d.toSyntacticObject)).map SyntacticObject.leaf := by
  have hm (p : d.toTree.Positions) : IsMax (i p) ↔ IsMax p := by
    refine ⟨fun h q hq ↦ i.le_iff_le.1 (h (i.le_iff_le.2 hq)), fun h q hq ↦ ?_⟩
    obtain ⟨q, rfl⟩ := hge p q hq
    exact i.le_iff_le.2 (h (i.le_iff_le.1 hq))
  simp only [hm, cutoff_apply_iff ht hle hb, ht]
  by_cases h : σ d.toSyntacticObject s.toSyntacticObject
  · simp [h, wl]
  · simpa [h] using hd

end Daughter

private local instance {β : Type*} [Fintype β] : Fintype (WithBot β) :=
  inferInstanceAs (Fintype (Option β))

private theorem sum_cutoff {σ : SyntacticObject α → SyntacticObject α → Prop}
    (t : PlanarSyntacticObject α) :
    (∑ p : t.toTree.Positions,
      if IsMax p ∧ ¬ Cutoff σ t p then ({t.termAt p} : Multiset _) else 0) =
      (wl (prune σ t.toSyntacticObject)).map SyntacticObject.leaf := by
  induction t using FreeMagma.recOnMul with
  | ih1 a =>
    have hb : IsMax (⊥ : (toTree (FreeMagma.of a : PlanarSyntacticObject α)).Positions) :=
      Positions.isMax_iff.2 rfl
    have e (p : (toTree (FreeMagma.of a : PlanarSyntacticObject α)).Positions) : p = ⊥ :=
      (hb bot_le).antisymm bot_le
    rw [Fintype.sum_eq_single ⊥ fun p hp ↦ absurd (e p) hp, ite_eq_left]
    · rfl
    · exact ⟨hb, fun ⟨q, _, n, hn, _⟩ ↦ hn.lt.not_isMax (e n ▸ hb)⟩
  | ih2 l r hl hr =>
    let il : (toTree l).Positions ↪o (toTree (l * r)).Positions :=
      .ofMapLEIff (fun p ↦ positionsMulIso (WithBot.some (.inl p))) fun _ _ ↦
        positionsMulIso.le_iff_le.trans (WithBot.coe_le_coe.trans Sum.inl_le_inl_iff)
    let ir : (toTree r).Positions ↪o (toTree (l * r)).Positions :=
      .ofMapLEIff (fun p ↦ positionsMulIso (WithBot.some (.inr p))) fun _ _ ↦
        positionsMulIso.le_iff_le.trans (WithBot.coe_le_coe.trans Sum.inr_le_inr_iff)
    have h₀ : ¬ IsMax (positionsMulIso (l := l) (r := r) ⊥) := fun h ↦
      (positionsMulIso.lt_iff_lt.2 (WithBot.bot_lt_coe (.inl ⊥))).not_isMax h
    have hbot : positionsMulIso (l := l) (r := r) ⊥ = ⊥ := map_bot _
    rw [toSyntacticObject_mul, prune_mul, wl_mul, Multiset.map_add,
      ← Equiv.sum_comp (positionsMulIso (l := l) (r := r)).toEquiv]
    refine (Fintype.sum_option _).trans ?_
    rw [Fintype.sum_sum_type]
    refine (congrArg₂ (· + ·) (ite_eq_right fun h ↦ h₀ h.1) rfl).trans ((zero_add _).trans ?_)
    refine congrArg₂ (· + ·)
      (sum_cutoff_daughter (i := il) (s := l * r) termAt_positionsMulIso_inl ?_ ?_ ?_ hl)
      (sum_cutoff_daughter (i := ir) (s := l * r) termAt_positionsMulIso_inr ?_ ?_ ?_ hr)
    all_goals try intro p q hq; obtain ⟨q, rfl⟩ := positionsMulIso.surjective q
    · obtain _ | q | q := q
      · exact .inl hbot
      · exact .inr ⟨q, rfl⟩
      · exact absurd (WithBot.coe_le_coe.1 (positionsMulIso.le_iff_le.1 hq)) Sum.not_inr_le_inl
    · rw [← hbot]
      refine (apply_covBy_apply_iff positionsMulIso).2 ⟨WithBot.bot_lt_coe _, fun c h₁ h₂ ↦ ?_⟩
      obtain _ | c | c := c
      · exact h₁.false
      · exact not_lt_bot (Sum.inl_lt_inl_iff.1 (WithBot.coe_lt_coe.1 h₂))
      · exact Sum.not_inr_lt_inl (WithBot.coe_lt_coe.1 h₂)
    · obtain _ | q | q := q
      · exact absurd (positionsMulIso.le_iff_le.1 hq) (WithBot.bot_lt_coe _).not_ge
      · exact ⟨q, rfl⟩
      · exact absurd (WithBot.coe_le_coe.1 (positionsMulIso.le_iff_le.1 hq)) Sum.not_inl_le_inr
    · obtain _ | q | q := q
      · exact .inl hbot
      · exact absurd (WithBot.coe_le_coe.1 (positionsMulIso.le_iff_le.1 hq)) Sum.not_inl_le_inr
      · exact .inr ⟨q, rfl⟩
    · rw [← hbot]
      refine (apply_covBy_apply_iff positionsMulIso).2 ⟨WithBot.bot_lt_coe _, fun c h₁ h₂ ↦ ?_⟩
      obtain _ | c | c := c
      · exact h₁.false
      · exact Sum.not_inl_lt_inr (WithBot.coe_lt_coe.1 h₂)
      · exact not_lt_bot (Sum.inr_lt_inr_iff.1 (WithBot.coe_lt_coe.1 h₂))
    · obtain _ | q | q := q
      · exact absurd (positionsMulIso.le_iff_le.1 hq) (WithBot.bot_lt_coe _).not_ge
      · exact absurd (WithBot.coe_le_coe.1 (positionsMulIso.le_iff_le.1 hq)) Sum.not_inr_le_inl
      · exact ⟨q, rfl⟩

/-- When a copy is lower than another if the mother of the second properly contains the mother of
the first, as terms, the leaves that are pronounced are those of the pronounced part. -/
theorem sum_pronounced_eq (t : PlanarSyntacticObject α) :
    (∑ p : t.toTree.Positions, if p ∈ t.pronounced (fun q p ↦ ∃ m n, m ⋖ q ∧ n ⋖ p ∧
        t.termAt n < t.termAt m) then ({t.termAt p} : Multiset _) else 0) =
      ((WithOne.lift leavesHom
        (Cut.remainder .deletion (nonfinalCut t.toSyntacticObject))).toAdd).map
          SyntacticObject.leaf := by
  change _ = (wl (prune (SyntacticObject.Nonfinal _) _)).map _
  rw [← sum_cutoff]
  exact Finset.sum_congr rfl fun p _ ↦ ite_congr
    (propext (and_congr_right fun _ ↦ not_congr isSilent_later_iff)) (fun _ ↦ rfl) fun _ ↦ rfl

end PlanarSyntacticObject

end Deletion

end Minimalist
