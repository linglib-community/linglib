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
# Head functions on planar objects

A projection relation `P` says which of two merged objects projects. On the positions of a planar
object it gives a head function: the head of a position is the leaf above it that is reached through
daughters that project over their sisters, where there is one. Head daughters, projections, and
maximal projections are then those of this head function.

The order of a planar object gives a head function too, the one whose head daughters are the left
ones. Every head function that gives each position a head arises in this way from some planar form
of the same syntactic object. So a syntactic object in which one daughter projects at every Merge
is a planar object, whose order says which daughter projects and nothing about precedence.

## Main definitions

* `Minimalist.PlanarSyntacticObject.headAt`: the position of the head of a position, under a
  projection relation.
* `Minimalist.PlanarSyntacticObject.initialHead`: the head function whose head daughters are the
  left daughters.

## Main results

* `Minimalist.PlanarSyntacticObject.isHeadFunction_headAt`: a projection relation gives a head
  function.
* `Minimalist.PlanarSyntacticObject.map_termAt_headAt`: the item at the head of a position is the
  head of the term there.
* `Minimalist.PlanarSyntacticObject.exists_headDaughter_initialHead_iff`: a head function that gives
  every position a head is that of some planar form.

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

/-! ### The head function of an order -/

private theorem existsUnique_initialHead (t : PlanarSyntacticObject α) :
    ∃! h : t.toTree.Positions → Option t.toTree.Positions,
      IsHeadFunction h ∧ HeadDaughter h = fun m d ↦ d.val = m.val * .of 0 := by
  refine existsUnique_isHeadFunction (fun m d h ↦ Positions.covBy_iff.2
    (GornAddress.covBy_iff.2 ⟨0, h⟩)) (fun m d e hd he ↦ Subtype.ext (hd.trans he.symm))
    fun m hm ↦ ?_
  exact ⟨⟨m.val * .of 0, mul_of_mem_validPaths.2
    ⟨_, m.getElem?_eq, by rw [length_children_subtree hm]; decide⟩⟩, rfl⟩

variable (t) in
/-- The head function of a planar object whose left daughters project. -/
@[no_expose] noncomputable def initialHead : t.toTree.Positions → Option t.toTree.Positions :=
  (existsUnique_initialHead t).choose

theorem isHeadFunction_initialHead : IsHeadFunction t.initialHead :=
  (existsUnique_initialHead t).choose_spec.1.1

/-- The head daughters of the head-initial head function are the left daughters. -/
theorem headDaughter_initialHead_iff :
    HeadDaughter t.initialHead m d ↔ d.val = m.val * .of 0 :=
  iff_of_eq (congrFun₂ (existsUnique_initialHead t).choose_spec.1.2 m d)

instance : DecidableRel (HeadDaughter t.initialHead) := fun _ _ ↦
  decidable_of_iff' _ headDaughter_initialHead_iff

section Reorder

variable {s r : PlanarSyntacticObject α}

private noncomputable abbrev inLeft (r : PlanarSyntacticObject α) (p : s.toTree.Positions) :
    (s * r).toTree.Positions := positionsMulIso (WithBot.some (.inl p))

private noncomputable abbrev inRight (r : PlanarSyntacticObject α) (p : s.toTree.Positions) :
    (r * s).toTree.Positions := positionsMulIso (WithBot.some (.inr p))

private theorem val_bot : (⊥ : s.toTree.Positions).val = 1 := rfl

private theorem termAt_bot (s : PlanarSyntacticObject α) :
    s.termAt ⊥ = s.toSyntacticObject := by
  induction s using FreeMagma.recOnMul <;> rfl

private theorem covBy_mul_cases {m d : (s * r).toTree.Positions} (h : m ⋖ d) :
    (m = ⊥ ∧ (d = inLeft r ⊥ ∨ d = inRight s ⊥)) ∨
      (∃ p q, p ⋖ q ∧ m = inLeft r p ∧ d = inLeft r q) ∨
      ∃ p q, p ⋖ q ∧ m = inRight s p ∧ d = inRight s q := by
  obtain ⟨x, rfl⟩ := positionsMulIso.surjective m
  obtain ⟨y, rfl⟩ := positionsMulIso.surjective d
  obtain ⟨i, hi⟩ := GornAddress.covBy_iff.1 (Positions.covBy_iff.1 h)
  have hcov {a b : GornAddress} {t : PlanarSyntacticObject α} {p q : t.toTree.Positions}
      (hab : b = a * .of i) (ha : a = p.val) (hb : b = q.val) : p ⋖ q :=
    Positions.covBy_iff.2 (GornAddress.covBy_iff.2 ⟨i, hb ▸ ha ▸ hab⟩)
  match x, y with
  | _, ⊥ => exact absurd (h.lt.trans_eq (map_bot _)) not_lt_bot
  | ⊥, some (.inl q) =>
    refine .inl ⟨map_bot _, .inl (congrArg (inLeft r) (Subtype.ext ?_))⟩
    have := (val_positionsMulIso_inl q).symm.trans (hi.trans (by rw [map_bot, val_bot, one_mul]))
    exact (GornAddress.of_mul_inj.1 (this.trans (mul_one _).symm)).2
  | ⊥, some (.inr q) =>
    refine .inl ⟨map_bot _, .inr (congrArg (inRight s) (Subtype.ext ?_))⟩
    have := (val_positionsMulIso_inr q).symm.trans (hi.trans (by rw [map_bot, val_bot, one_mul]))
    exact (GornAddress.of_mul_inj.1 (this.trans (mul_one _).symm)).2
  | some (.inl p), some (.inl q) =>
    have := (val_positionsMulIso_inl q).symm.trans
      (hi.trans ((congrArg (· * .of i) (val_positionsMulIso_inl p)).trans (mul_assoc ..)))
    exact .inr (.inl ⟨p, q, hcov (GornAddress.of_mul_inj.1 this).2 rfl rfl, rfl, rfl⟩)
  | some (.inr p), some (.inr q) =>
    have := (val_positionsMulIso_inr q).symm.trans
      (hi.trans ((congrArg (· * .of i) (val_positionsMulIso_inr p)).trans (mul_assoc ..)))
    exact .inr (.inr ⟨p, q, hcov (GornAddress.of_mul_inj.1 this).2 rfl rfl, rfl, rfl⟩)
  | some (.inl p), some (.inr q) =>
    have := (val_positionsMulIso_inr q).symm.trans
      (hi.trans ((congrArg (· * .of i) (val_positionsMulIso_inl p)).trans (mul_assoc ..)))
    exact absurd (GornAddress.of_mul_inj.1 this).1 (by decide)
  | some (.inr p), some (.inl q) =>
    have := (val_positionsMulIso_inl q).symm.trans
      (hi.trans ((congrArg (· * .of i) (val_positionsMulIso_inr p)).trans (mul_assoc ..)))
    exact absurd (GornAddress.of_mul_inj.1 this).1 (by decide)

private theorem val_inLeft (p : s.toTree.Positions) : (inLeft r p).val = .of 0 * p.val :=
  val_positionsMulIso_inl p

private theorem val_inRight (p : s.toTree.Positions) : (inRight r p).val = .of 1 * p.val :=
  val_positionsMulIso_inr p

private theorem termAt_inLeft (p : s.toTree.Positions) :
    (s * r).termAt (inLeft r p) = s.termAt p := termAt_positionsMulIso_inl p

private theorem termAt_inRight (p : s.toTree.Positions) :
    (r * s).termAt (inRight r p) = s.termAt p := termAt_positionsMulIso_inr p

private theorem forall_mul {C : (s * r).toTree.Positions → Prop} (hb : C ⊥)
    (hl : ∀ p, C (inLeft r p)) (hr : ∀ p, C (inRight s p)) (p) : C p := by
  obtain ⟨x, rfl⟩ := positionsMulIso.surjective p
  match x with
  | ⊥ => exact (map_bot positionsMulIso).symm ▸ hb
  | some (.inl p) => exact hl p
  | some (.inr p) => exact hr p

private theorem exists_reorder (s : PlanarSyntacticObject α) (S : Set GornAddress) :
    ∃ (t : PlanarSyntacticObject α) (e : s.toTree.Positions ≃o t.toTree.Positions),
      (∀ p, t.termAt (e p) = s.termAt p) ∧ ∀ m d, m ⋖ d →
        ((e d).val = (e m).val * .of 0 ↔ (d.val = m.val * .of 1 ↔ m.val ∈ S)) := by
  have h01 : GornAddress.of 0 ≠ .of 1 := by decide
  have hb {s t : PlanarSyntacticObject α} (e : s.toTree.Positions ≃o t.toTree.Positions) :
      (e ⊥).val = 1 := congrArg Subtype.val (map_bot e)
  induction s using FreeMagma.recOnMul generalizing S with
  | ih1 a =>
    refine ⟨.of a, .refl _, fun _ ↦ rfl, fun m d h ↦ ?_⟩
    obtain ⟨x, y, _, _, _, _, hm⟩ := exists_daughters (not_isMax_of_lt h.lt)
    have hle := exists_termAt_eq_iff.1 ⟨m, hm⟩
    exact absurd hle (by simpa using fun h ↦ (FreeCommMagma.of_ne_mul _ _ _ h.symm).elim)
  | ih2 l r hl hr =>
    change PlanarSyntacticObject α at l r
    obtain ⟨t₁, e₁, ht₁, he₁⟩ := hl {p | .of 0 * p ∈ S}
    obtain ⟨t₂, e₂, ht₂, he₂⟩ := hr {p | .of 1 * p ∈ S}
    have h₁ : t₁.toSyntacticObject = l.toSyntacticObject := by
      rw [← termAt_bot, ← termAt_bot, ← ht₁, map_bot]
    have h₂ : t₂.toSyntacticObject = r.toSyntacticObject := by
      rw [← termAt_bot, ← termAt_bot, ← ht₂, map_bot]
    by_cases hS : 1 ∈ S
    · let e := positionsMulIso.symm.trans (((e₁.sumCongr e₂).trans
        (OrderIso.sumComm _ _)).withBotCongr.trans positionsMulIso)
      have hl' (p) : e (inLeft r p) = inRight t₂ (e₁ p) := by
        simp only [e, OrderIso.trans_apply, OrderIso.symm_apply_apply]; rfl
      have hr' (p) : e (inRight l p) = inLeft t₁ (e₂ p) := by
        simp only [e, OrderIso.trans_apply, OrderIso.symm_apply_apply]; rfl
      refine ⟨t₂ * t₁, e, forall_mul ?_ (fun p ↦ ?_) fun p ↦ ?_, fun m d h ↦ ?_⟩
      · rw [map_bot]; exact (congrArg₂ (· * ·) h₂ h₁).trans (mul_comm _ _)
      · rw [hl', termAt_inRight, ht₁, termAt_inLeft]
      · rw [hr', termAt_inLeft, ht₂, termAt_inRight]
      · obtain ⟨rfl, rfl | rfl⟩ | ⟨p, q, hpq, rfl, rfl⟩ | ⟨p, q, hpq, rfl, rfl⟩ := covBy_mul_cases h
        · rw [hl', val_inRight, val_inLeft, hb, hb, val_bot, val_bot]
          simp [hS, h01, h01.symm]
        · rw [hr', val_inLeft, val_inRight, hb, hb, val_bot, val_bot]
          simp [hS]
        · rw [hl', hl', val_inRight, val_inRight, val_inLeft, val_inLeft, mul_assoc, mul_assoc]
          simpa using he₁ p q hpq
        · rw [hr', hr', val_inLeft, val_inLeft, val_inRight, val_inRight, mul_assoc, mul_assoc]
          simpa using he₂ p q hpq
    · let e := positionsMulIso.symm.trans ((e₁.sumCongr e₂).withBotCongr.trans positionsMulIso)
      have hl' (p) : e (inLeft r p) = inLeft t₂ (e₁ p) := by
        simp only [e, OrderIso.trans_apply, OrderIso.symm_apply_apply]; rfl
      have hr' (p) : e (inRight l p) = inRight t₁ (e₂ p) := by
        simp only [e, OrderIso.trans_apply, OrderIso.symm_apply_apply]; rfl
      refine ⟨t₁ * t₂, e, forall_mul ?_ (fun p ↦ ?_) fun p ↦ ?_, fun m d h ↦ ?_⟩
      · rw [map_bot]; exact congrArg₂ (· * ·) h₁ h₂
      · rw [hl', termAt_inLeft, ht₁, termAt_inLeft]
      · rw [hr', termAt_inRight, ht₂, termAt_inRight]
      · obtain ⟨rfl, rfl | rfl⟩ | ⟨p, q, hpq, rfl, rfl⟩ | ⟨p, q, hpq, rfl, rfl⟩ := covBy_mul_cases h
        · rw [hl', val_inLeft, val_inLeft, hb, hb, val_bot, val_bot]
          simp [hS, h01]
        · rw [hr', val_inRight, val_inRight, hb, hb, val_bot, val_bot]
          simp [hS, h01.symm]
        · rw [hl', hl', val_inLeft, val_inLeft, val_inLeft, val_inLeft, mul_assoc, mul_assoc]
          simpa using he₁ p q hpq
        · rw [hr', hr', val_inRight, val_inRight, val_inRight, val_inRight, mul_assoc, mul_assoc]
          simpa using he₂ p q hpq

end Reorder

/-- Lemma 1.13.5: a head function that gives every position a head is that of some planar form, in
which the head daughters are the left ones. -/
theorem exists_headDaughter_initialHead_iff {s : PlanarSyntacticObject α}
    {h : s.toTree.Positions → Option s.toTree.Positions} (hh : IsHeadFunction h)
    (hs : ∀ p, (h p).isSome) :
    ∃ (t : PlanarSyntacticObject α) (e : s.toTree.Positions ≃o t.toTree.Positions),
      (∀ p, t.termAt (e p) = s.termAt p) ∧
        ∀ m d, HeadDaughter t.initialHead (e m) (e d) ↔ HeadDaughter h m d := by
  obtain ⟨t, e, ht, he⟩ := exists_reorder s
    {a | ∃ m d, HeadDaughter h m d ∧ a = m.val ∧ d.val = a * .of 1}
  refine ⟨t, e, ht, fun m d ↦ ?_⟩
  by_cases hmd : m ⋖ d
  swap
  · exact iff_of_false (fun H ↦ hmd ((apply_covBy_apply_iff e).1 H.covBy)) fun H ↦ hmd H.covBy
  have key : m.val ∈ {a | ∃ m d, HeadDaughter h m d ∧ a = m.val ∧ d.val = a * .of 1} ↔
      ∃ d, HeadDaughter h m d ∧ d.val = m.val * .of 1 :=
    ⟨fun ⟨_, d, hd, hm, h⟩ ↦ ⟨d, Subtype.ext hm ▸ hd, h⟩, fun ⟨d, hd, h⟩ ↦ ⟨m, d, hd, rfl, h⟩⟩
  rw [headDaughter_initialHead_iff, he m d hmd, key]
  by_cases hd : d.val = m.val * .of 1
  · refine (iff_true_left hd).trans ⟨fun ⟨x, hx, hx'⟩ ↦ ?_, fun H ↦ ⟨d, H, hd⟩⟩
    exact Subtype.ext (hx'.trans hd.symm) ▸ hx
  · refine (iff_false_left hd).trans ⟨fun H ↦ ?_, fun H ⟨x, hx, hx'⟩ ↦ ?_⟩
    · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hs m)
      obtain ⟨x, hx, hxl⟩ := exists_covBy_le_of_lt ((hh.le hl).lt_of_ne fun e ↦
        (e ▸ hh.isMax hl : IsMax m).not_lt hmd.lt)
      have hxh : HeadDaughter h m x := ⟨hx, l, hl, hxl⟩
      obtain ⟨i, hi, hix⟩ := Positions.covBy_iff_exists_lt.1 hx
      obtain ⟨j, hj, hjd⟩ := Positions.covBy_iff_exists_lt.1 hmd
      rw [length_children_subtree (not_isMax_of_lt hmd.lt)] at hi hj
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
        · exact Subtype.ext (hix.trans hjd.symm) ▸ hxh
        · exact absurd hjd hd
      · exact absurd ⟨x, hxh, hix⟩ H
    · obtain rfl := headDaughter_rightUnique H hx
      exact hd hx'

end Minimalist.PlanarSyntacticObject
