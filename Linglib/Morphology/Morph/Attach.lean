/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Order.OrdConnected
public import Linglib.Morphology.Morph.Basic
public import Mathlib.Data.Set.Card

/-!
# Attachment of affixes

A word built by affixation is built from the inside outward: affixes are attached to a root one
at a time, each before or after the form built so far, as in `[[[[derive] ation] al] ly]`. We
define `Morph.attachAll side? root as`, the sequence obtained by attaching the items `as` to
`root` in order, each on the side that `side?` gives. The items may be morphs, whose kinds give
their sides, or the heads of a complex head, whose sides a language chooses.

The form has the items attached before the root outermost first, then the root, then the items
attached after it innermost first. It keeps the order of attachment on each side and loses the
order between the two sides: a prefix and a suffix attached in either order give one form.

In the other direction, a structure allows some orders of its items and not others. An item
attached later is never between the root and an item attached earlier, which is the condition of
No Tangling on the linearization of complex heads. We show that the orders that attachment gives
are exactly those in which each constituent is an uninterrupted stretch, and that `n` affixes have
`2 ^ n` of them.

## Main definitions

* `Morphology.Morph.attach`: attachment of an item to a form, on its side.
* `Morphology.Morph.attachAll`: attachment of a list of items to a root, innermost first.

## Main results

* `Morphology.Morph.attachAll_eq`: the form of an attachment.
* `Morphology.Morph.attach_attach_comm`: attachment before and attachment after commute.
* `Morphology.Morph.attachAll_eq_attachAll_iff`: two lists of items attached to a root give one
  form exactly when they have the same items on each side, in the same order.
* `Morphology.Morph.attachAll_injOn`: the form determines the order of attachment of items that
  are all on one side.
* `Morphology.Morph.exists_attachAll_eq_iff`: a sequence is the form of an attachment for some
  choice of sides exactly when each constituent is an uninterrupted stretch of it.
* `Morphology.Morph.ncard_range_attachAll`: `n` distinct affixes have `2 ^ n` forms.
* `Morphology.Morph.wordsAt_attachAll`: the form is one word.

## Implementation notes

The order of attachment is a list, and no type of bracketed structures is defined: a bracketing
in which every step attaches one affix is its root with the list of its affixes, and its
constituents are the nonempty initial segments of the root followed by the affixes. The side of an
item is optional, since a morph bound on no side, an infix or a free form, is not attached.

The characterization of the forms is a case of a theorem on linear orders. Ordered with the root
greatest and later affixes lower, the items have the constituents as their sets `Set.Ici a`, and an
order in which these are uninterrupted is determined by the items that follow the root.

## References

* [baker-1985]
* [embick-2015]
-/

@[expose] public section

namespace Morphology.Morph

open List

variable {α : Type*}

/-- Attach an item to a form, on the side `side?` gives. -/
def attach (side? : α → Option Side) (w : List α) (a : α) : List α :=
  match side? a with
  | some .before => a :: w
  | some .after => w ++ [a]
  | none => w

/-- Attach items to a root in order, innermost first. -/
def attachAll (side? : α → Option Side) (root : α) (as : List α) : List α :=
  as.foldl (attach side?) [root]

variable {side? : α → Option Side} {w as as₁ as₂ : List α} {root a b : α}

theorem attach_of_before (h : side? a = some .before) : attach side? w a = a :: w := by
  simp [attach, h]

theorem attach_of_after (h : side? a = some .after) : attach side? w a = w ++ [a] := by
  simp [attach, h]

/-- Attachment before and attachment after commute. -/
theorem attach_attach_comm (ha : side? a = some .before) (hb : side? b = some .after) :
    attach side? (attach side? w a) b = attach side? (attach side? w b) a := by
  simp [attach, ha, hb]

@[simp] theorem attachAll_nil : attachAll side? root [] = [root] := rfl

theorem attachAll_concat :
    attachAll side? root (as ++ [a]) = attach side? (attachAll side? root as) a := by
  simp [attachAll]

theorem attachAll_congr {s t : α → Option Side} (h : ∀ a ∈ as, s a = t a) :
    attachAll s root as = attachAll t root as :=
  List.foldl_ext _ _ _ fun w a ha ↦ by simp [attach, h a ha]

private theorem foldl_attach (w : List α) : ∀ as : List α,
    as.foldl (attach side?) w = (as.filter (side? · = some .before)).reverse ++ w ++
      as.filter (side? · = some .after)
  | [] => by simp
  | a :: as => by
    rw [List.foldl_cons, foldl_attach (attach side? w a) as]
    cases h : side? a with
    | none => simp [attach, h]
    | some s => cases s <;> simp [attach, h]

/-- The items attached before the root are outermost first, and those attached after it innermost
first. -/
theorem attachAll_eq (side? : α → Option Side) (root : α) (as : List α) :
    attachAll side? root as = (as.filter (side? · = some .before)).reverse ++
      root :: as.filter (side? · = some .after) := by
  rw [attachAll, foldl_attach]; simp

theorem attachAll_of_forall_after (root : α) (h : ∀ a ∈ as, side? a = some .after) :
    attachAll side? root as = root :: as := by
  rw [attachAll_eq, List.filter_eq_nil_iff.2 fun a ha ↦ by simp [h a ha],
    List.filter_eq_self.2 fun a ha ↦ by simp [h a ha]]
  rfl

/-- Two lists of items attached to a root give one form exactly when they have the same items
attached before the root, in the same order, and the same items attached after it. -/
theorem attachAll_eq_attachAll_iff (root : α) :
    attachAll side? root as₁ = attachAll side? root as₂ ↔
      as₁.filter (side? · = some .before) = as₂.filter (side? · = some .before) ∧
        as₁.filter (side? · = some .after) = as₂.filter (side? · = some .after) := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, ha⟩ ↦ by rw [attachAll_eq, attachAll_eq, hb, ha]⟩
  rw [attachAll_eq, attachAll_eq] at h
  have key : ∀ {P P' S S' : List α}, (∀ m ∈ P', side? m = some .before) →
      (∀ m ∈ S, side? m = some .after) → ∀ x a, P' = P ++ x :: a →
      root :: S = x :: a ++ root :: S' → False := by
    rintro P P' S S' hP' hS x a rfl h
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
    exact absurd ((hP' root (by simp)).symm.trans (hS root (by simp))) (by simp)
  have hP (as : List α) : ∀ m ∈ (as.filter (side? · = some .before)).reverse,
      side? m = some .before := by simp
  have hS (as : List α) : ∀ m ∈ as.filter (side? · = some .after),
      side? m = some .after := by simp
  obtain ⟨a, h₁, h₂⟩ | ⟨a, h₁, h₂⟩ := List.append_eq_append_iff.1 h
  · cases a with
    | nil => simpa using And.intro h₁.symm h₂
    | cons x a => exact (key (hP as₂) (hS as₁) x a h₁ h₂).elim
  · cases a with
    | nil => simpa using And.intro h₁ h₂.symm
    | cons x a => exact (key (hP as₁) (hS as₂) x a h₁ h₂).elim

/-- The form determines the order of attachment of items that are all attached on one side
of the root. -/
theorem attachAll_injOn (root : α) (s : Side) :
    Set.InjOn (attachAll side? root) {as | ∀ m ∈ as, side? m = some s} := by
  intro as₁ h₁ as₂ h₂ h
  have key : ∀ as : List α, (∀ m ∈ as, side? m = some s) →
      as.filter (side? · = some s) = as := fun as has ↦
    List.filter_eq_self.2 fun m hm ↦ by simpa using has m hm
  obtain ⟨hb, ha⟩ := (attachAll_eq_attachAll_iff root).1 h
  cases s
  · rwa [key as₁ h₁, key as₂ h₂] at hb
  · rwa [key as₁ h₁, key as₂ h₂] at ha

/-! ### The forms a structure allows -/

/-- With every affix after the root, the form has the affixes in the order of attachment. -/
theorem attachAll_some_comp_eq_cons_iff {side : α → Side} (h : root ∉ as) :
    attachAll (some ∘ side) root as = root :: w ↔ w = as ∧ ∀ a ∈ as, side a = .after := by
  refine ⟨fun e ↦ ?_, fun ⟨hw, ha⟩ ↦ by rw [attachAll_of_forall_after root (by simpa), hw]⟩
  rw [attachAll_eq, ← nil_append (root :: w),
    append_cons_inj_of_notMem (by simp [h]) (by simp [h])] at e
  have ha : ∀ a ∈ as, side a = .after := fun a ha ↦ by
    have := List.filter_eq_nil_iff.1 (reverse_eq_nil_iff.1 e.1) a ha
    cases hs : side a <;> simp_all
  exact ⟨by rw [← e.2.2, List.filter_eq_self.2 (by simpa using ha)], ha⟩

/-- The form determines the side of each affix. -/
theorem attachAll_some_comp_inj {s t : α → Side} (h : root ∉ as) :
    attachAll (some ∘ s) root as = attachAll (some ∘ t) root as ↔ ∀ a ∈ as, s a = t a := by
  refine ⟨fun e a ha ↦ ?_, fun e ↦ attachAll_congr fun a ha ↦ by simp [e a ha]⟩
  rw [attachAll_eq, attachAll_eq, append_cons_inj_of_notMem (by simp [h]) (by simp [h])] at e
  have : a ∈ as.filter ((some ∘ s) · = some .before) ↔
      a ∈ as.filter ((some ∘ t) · = some .before) := by rw [reverse_injective e.1]
  cases hs : s a <;> cases ht : t a <;> simp [ha, hs, ht] at this ⊢

theorem attachAll_some_comp_perm (side : α → Side) (root : α) (as : List α) :
    attachAll (some ∘ side) root as ~ root :: as := by
  induction as using List.reverseRecOn with
  | nil => exact .refl _
  | append_singleton as a ih =>
    rw [attachAll_concat]
    cases h : side a
    · rw [attach_of_before (by simp [h])]
      exact (ih.cons a).trans (perm_append_singleton a (root :: as)).symm
    · rw [attach_of_after (by simp [h])]
      exact ih.append_right [a]

theorem isInfix_attachAll_append (side? : α → Option Side) (root : α) (as bs : List α) :
    attachAll side? root as <:+: attachAll side? root (as ++ bs) := by
  induction bs using List.reverseRecOn with
  | nil => simp
  | append_singleton bs b ih =>
    rw [← append_assoc, attachAll_concat]
    refine ih.trans ?_
    rw [attach]
    split
    exacts [(suffix_cons _ _).isInfix, (prefix_append _ _).isInfix, infix_rfl]

section Linearization

variable [DecidableEq α]

/-- Two arrangements of the same distinct items that order them alike are equal. -/
private theorem eq_of_idxOf_lt {v : List α} (hv : v.Nodup) (hw : w.Nodup) (hp : v ~ w)
    (h : ∀ x ∈ v, ∀ y ∈ v, v.idxOf x < v.idxOf y → w.idxOf x < w.idxOf y) : v = w := by
  refine hp.eq_of_pairwise (le := fun x y ↦ w.idxOf x < w.idxOf y)
    (fun _ _ _ _ h₁ h₂ ↦ (h₁.asymm h₂).elim) ?_ ?_ <;>
    refine pairwise_iff_getElem.2 fun i j hi hj hij ↦ ?_
  · exact h _ (getElem_mem hi) _ (getElem_mem hj) (by rwa [hv.idxOf_getElem, hv.idxOf_getElem])
  · rwa [hw.idxOf_getElem, hw.idxOf_getElem]

/-- With the root as the greatest item, the constituents are the sets `Set.Ici i`, and a sequence
in which they are uninterrupted stretches is one along which these sets are order-connected. -/
private theorem ordConnectedAlong_idxOf {l : List α} (hw : w.Nodup) (hp : w ~ l)
    (h : ∀ u, u <+: l → ∃ v, v ~ u ∧ v <:+: w) (i : (Fin l.length)ᵒᵈ) :
    (Set.Ici i).OrdConnectedAlong fun j : (Fin l.length)ᵒᵈ ↦ w.idxOf l[j.ofDual] := by
  obtain ⟨v, hv, s, t, rfl⟩ := h _ (take_prefix (i.ofDual + 1) l)
  have hl := hp.nodup_iff.1 hw
  have hmem (j : (Fin l.length)ᵒᵈ) : l[j.ofDual] ∈ v ↔ i ≤ j := by
    rw [hv.mem_iff, ← OrderDual.ofDual_le_ofDual, mem_take_iff_getElem]
    constructor
    · rintro ⟨k, hk, e⟩
      have := (hl.getElem_inj_iff (hi := by omega)).1 e
      exact Fin.le_def.2 (by omega)
    · exact fun hj ↦ ⟨j.ofDual, by have := Fin.le_def.1 hj; omega, rfl⟩
  have hpos (x : α) (hx : x ∈ s ++ v ++ t) : x ∈ v ↔
      s.length ≤ (s ++ v ++ t).idxOf x ∧ (s ++ v ++ t).idxOf x < s.length + v.length := by
    have hd := nodup_append.1 hw
    have hd' := nodup_append.1 hd.1
    rw [idxOf_append, idxOf_append]
    have h₁ : x ∈ s → idxOf x s < s.length := idxOf_lt_length_of_mem
    have h₂ : x ∈ v → idxOf x v < v.length := idxOf_lt_length_of_mem
    have h₃ : x ∈ s → x ∉ v := fun hs hv ↦ hd'.2.2 x hs x hv rfl
    grind
  refine Set.ordConnectedAlong_iff.2 fun a ha b hb c hac hcb ↦ ?_
  have hm (j : (Fin l.length)ᵒᵈ) : l[j.ofDual] ∈ s ++ v ++ t := hp.mem_iff.2 (getElem_mem _)
  have ha' := (hpos _ (hm a)).1 ((hmem a).2 ha)
  have hb' := (hpos _ (hm b)).1 ((hmem b).2 hb)
  exact (hmem c).1 ((hpos _ (hm c)).2 ⟨ha'.1.trans hac, hcb.trans_lt hb'.2⟩)

private theorem idxOf_root_lt_iff {side : α → Side} (h : (root :: as).Nodup) (ha : a ∈ as) :
    (attachAll (some ∘ side) root as).idxOf root < (attachAll (some ∘ side) root as).idxOf a ↔
      side a = .after := by
  have hr : root ∉ as := (nodup_cons.1 h).1
  have hne : root ≠ a := fun e ↦ hr (e ▸ ha)
  rw [attachAll_eq, idxOf_append_of_notMem (by simp [hr]), idxOf_cons_self, idxOf_append,
    idxOf_cons_ne _ hne]
  cases hs : side a
  · have := idxOf_lt_length_of_mem (l := (as.filter ((some ∘ side) · = some .before)).reverse)
      (a := a) (by simp [ha, hs])
    simp [ha, hs] at this ⊢
    omega
  · simp [hs]

end Linearization

/-- A constituent of a structure is an uninterrupted stretch of its form. -/
theorem exists_perm_isInfix_attachAll (side : α → Side) {u : List α} (hu : u <+: root :: as) :
    ∃ v, v ~ u ∧ v <:+: attachAll (some ∘ side) root as := by
  obtain rfl | ⟨u, rfl, bs, rfl⟩ := prefix_cons_iff.1 hu
  · exact ⟨[], .refl _, nil_infix⟩
  · exact ⟨_, attachAll_some_comp_perm side root u, isInfix_attachAll_append ..⟩

/-- A sequence is the form of an attachment for some choice of sides exactly when it has as many
items as the structure and each constituent, an initial segment of the root followed by the affixes,
is an uninterrupted stretch of it. -/
theorem exists_attachAll_eq_iff (h : (root :: as).Nodup) :
    (∃ side : α → Side, attachAll (some ∘ side) root as = w) ↔
      w.length = as.length + 1 ∧ ∀ u, u <+: root :: as → ∃ v, v ~ u ∧ v <:+: w := by
  classical
  constructor
  · rintro ⟨side, rfl⟩
    exact ⟨by simpa using (attachAll_some_comp_perm side root as).length_eq,
      fun u hu ↦ exists_perm_isInfix_attachAll side hu⟩
  · rintro ⟨hl, hw⟩
    obtain ⟨v, hv, hi⟩ := hw _ prefix_rfl
    obtain rfl := hi.eq_of_length (hv.length_eq.trans (by simpa using hl.symm))
    -- the form with the sides of `v` and `v` itself put the same affixes after the root
    let side (a : α) : Side := if v.idxOf root < v.idxOf a then .after else .before
    have hp := attachAll_some_comp_perm side root as
    have hn := hp.nodup_iff.2 h
    refine ⟨side, (eq_of_idxOf_lt (hv.nodup_iff.2 h) hn (hv.trans hp.symm)
      fun x hx y hy hxy ↦ ?_).symm⟩
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem (hv.mem_iff.1 hx)
    obtain ⟨j, hj, rfl⟩ := getElem_of_mem (hv.mem_iff.1 hy)
    have hinj {w : List α} (hw : w ~ root :: as) : Function.Injective
        fun k : (Fin (root :: as).length)ᵒᵈ ↦ w.idxOf (root :: as)[k.ofDual] := fun k k' e ↦
      OrderDual.ofDual.injective <| Fin.ext <| (h.getElem_inj_iff).1 <|
        (idxOf_inj (hw.mem_iff.2 (getElem_mem _))).1 e
    refine Set.lt_of_forall_ordConnectedAlong_Ici (hinj hv) (hinj hp)
      (ordConnectedAlong_idxOf (hv.nodup_iff.2 h) hv hw)
      (ordConnectedAlong_idxOf hn hp fun u ↦ exists_perm_isInfix_attachAll side) (fun k ↦ ?_)
      (x := .toDual ⟨i, hi⟩) (y := .toDual ⟨j, hj⟩) hxy
    change v.idxOf root < _ ↔ (attachAll (some ∘ side) root as).idxOf root < _
    obtain ⟨_ | k, hk⟩ := k
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · refine .trans ?_ (idxOf_root_lt_iff h (getElem_mem (Nat.lt_of_succ_lt_succ hk))).symm
      simp only [side, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
      rfl

/-- Distinct affixes have one form for each choice of sides, so `n` of them have `2 ^ n`. -/
theorem ncard_range_attachAll (h : (root :: as).Nodup) :
    (Set.range fun side : α → Side ↦ attachAll (some ∘ side) root as).ncard = 2 ^ as.length := by
  classical
  obtain ⟨hr, has⟩ := nodup_cons.1 h
  let g (s : {a // a ∈ as.toFinset} → Side) : List α :=
    attachAll (some ∘ fun a ↦ if ha : a ∈ as.toFinset then s ⟨a, ha⟩ else .after) root as
  have hg : Function.Injective g := fun s t e ↦ funext fun ⟨a, ha⟩ ↦ by
    simpa [mem_toFinset.1 ha] using (attachAll_some_comp_inj hr).1 e a (mem_toFinset.1 ha)
  have hrange : (Set.range fun side : α → Side ↦ attachAll (some ∘ side) root as) = Set.range g :=
    Set.Subset.antisymm
      (Set.range_subset_iff.2 fun side ↦ ⟨fun a ↦ side a, attachAll_congr fun a ha ↦ by simp [ha]⟩)
      (Set.range_subset_iff.2 fun s ↦ ⟨_, rfl⟩)
  rw [hrange, Set.ncard_range_of_injective hg, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_coe, toFinset_card_of_nodup has]
  rfl

/-! ### Attachment of morphs -/

/-- A root with the morphs attached to it, none more loosely than `l`, is one word at `l`. -/
theorem wordsAt_attachAll {l : Attachment} {ms : List Morph} (root : Morph)
    (h : ∀ m ∈ ms, ∀ a ∈ m.kind.attachment?, a ≤ l) :
    wordsAt l (attachAll (·.kind.side?) root ms) = [attachAll (·.kind.side?) root ms] := by
  rw [attachAll_eq]
  refine wordsAt_append_cons root (fun p hp ↦ ?_) fun q hq ↦ ?_
  · obtain ⟨hp, hs⟩ := List.mem_filter.1 (List.mem_reverse.1 hp)
    obtain ⟨a, ha⟩ := Kind.side?_eq_some_iff.1 (of_decide_eq_true hs)
    exact ⟨a, h p hp a (by simp [ha]), ha⟩
  · obtain ⟨hq, hs⟩ := List.mem_filter.1 hq
    obtain ⟨a, ha⟩ := Kind.side?_eq_some_iff.1 (of_decide_eq_true hs)
    exact ⟨.after, by decide, a, h q hq a (by simp [ha]), ha⟩

end Morphology.Morph
