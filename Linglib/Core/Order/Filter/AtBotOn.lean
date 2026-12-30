/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Ker
public import Mathlib.Order.Minimal
public import Mathlib.Util.DelabNonCanonical

/-!
# The bottom of a ranking within a set

For a ranking `f : W → β` into a preorder and a set `s`, a set `t` holds toward the bottom of `f`
within `s` if every point of `s` has a point of `s` ranked at or below it, all of whose points of
`s` ranked at or below are in `t`. The sets that hold toward the bottom of `f` within `s` form a
filter.

## Main definitions

* `Filter.atBotOn f s`: the filter of sets that hold toward the bottom of `f` within `s`.
* `atBotOn[p] s`: the same for the identity ranking and a preorder `p` given as a term.

## Main statements

* `Filter.atBotOn_neBot_iff`: the filter is nontrivial if and only if `s` is nonempty.
* `Filter.atBotOn_id_univ`: on a nonempty codirected order, `atBotOn id univ = atBot`.
* `Filter.mem_atBotOn_iff_lt`: the filter depends only on the strict part of the ranking.
* `Filter.atBotOn_eq_principal_iff`: the filter is the principal filter of the minimal points of
  `s` exactly when every point of `s` lies above a minimal point of `s`.
* `Filter.ker_atBotOn`: the kernel of the filter is the set of minimal points of `s`.
* `Filter.forall_mem_atBotOn_of_sInter_subset_iff`: the filter is closed under arbitrary
  intersections exactly when every point of `s` lies above a minimal point of `s`.
* `Filter.forall_mem_or_compl_mem_atBotOn_iff`: the filter contains every set or its complement
  exactly when `s` is empty or the filter is the principal filter of a point.

## Implementation notes

The definition takes the preorder as an instance and the lemmas take it as an implicit argument, as
mathlib does for measurable sets, so that the lemmas apply to a preorder that is not the instance
of its type. Mathlib has no predicate for a minimal or a least point along a map, so the hypotheses
of the lemmas on minimal and least points are written out.

## References

* [lewis-1981]
* [burgess-1981]
-/

@[expose] public section

open Set

namespace Filter

variable {W β : Type*}

/-- The sets that hold toward the bottom of the ranking `f` within `s`: every point of `s` has a
point of `s` ranked at or below it, all of whose points of `s` ranked at or below are in the set. -/
def atBotOn [Preorder β] (f : W → β) (s : Set W) : Filter W where
  sets := {t | ∀ u ∈ s, ∃ v ∈ s, f v ≤ f u ∧ ∀ w ∈ s, f w ≤ f v → w ∈ t}
  univ_sets u hu := ⟨u, hu, le_rfl, fun _ _ _ ↦ trivial⟩
  sets_of_superset h htt' u hu :=
    let ⟨v, hv, hvu, hvt⟩ := h u hu
    ⟨v, hv, hvu, fun w hw hwv ↦ htt' (hvt w hw hwv)⟩
  inter_sets h h' u hu :=
    let ⟨v, hv, hvu, hvt⟩ := h u hu
    let ⟨v', hv', hv'v, hv't'⟩ := h' v hv
    ⟨v', hv', hv'v.trans hvu, fun w hw hwv' ↦ ⟨hvt w hw (hwv'.trans hv'v), hv't' w hw hwv'⟩⟩

/-- Notation for `atBotOn` of the identity ranking with respect to a preorder given as a term. -/
scoped notation (name := atBotOn_of) "atBotOn[" p "]" => @atBotOn _ _ p id

open Lean.PrettyPrinter.Delaborator Delab.Noncanonical in
/-- Delaborator for `atBotOn[_]`. -/
@[scoped app_delab atBotOn] meta def delabAtBotOn : Delab := do
  let e ← SubExpr.getExpr
  guard <| e.getAppNumArgs ≥ 4 && (e.getArg! 3).isAppOfArity ``id 1
  delabUnary 4 2 fun x ↦ `(atBotOn[$x])

variable {_ : Preorder β} {f : W → β} {s s' t : Set W} {v : W}

theorem mem_atBotOn :
    t ∈ atBotOn f s ↔ ∀ u ∈ s, ∃ v ∈ s, f v ≤ f u ∧ ∀ w ∈ s, f w ≤ f v → w ∈ t :=
  Iff.rfl

theorem self_mem_atBotOn : s ∈ atBotOn f s :=
  fun u hu ↦ ⟨u, hu, le_rfl, fun _ hw _ ↦ hw⟩

theorem atBotOn_neBot_iff : (atBotOn f s).NeBot ↔ s.Nonempty := by
  rw [← forall_mem_nonempty_iff_neBot]
  refine ⟨fun h ↦ h s self_mem_atBotOn, fun ⟨u, hu⟩ t ht ↦ ?_⟩
  obtain ⟨v, hv, -, hvt⟩ := ht u hu
  exact ⟨v, hvt v hv le_rfl⟩

/-- On a codirected order, over the whole type and ranked by the identity, the filter is
`atBot`. -/
theorem atBotOn_id_univ [IsCodirectedOrder β] [Nonempty β] : atBotOn (id : β → β) univ = atBot := by
  ext t
  rw [mem_atBot_sets, mem_atBotOn]
  refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ u _ ↦ ?_⟩
  · obtain ⟨v, -, -, hv⟩ := h (Classical.arbitrary β) trivial
    exact ⟨v, fun b hb ↦ hv b trivial hb⟩
  · obtain ⟨c, hcu, hca⟩ := exists_le_le u a
    exact ⟨c, trivial, hcu, fun w _ hwc ↦ ha w (hwc.trans hca)⟩

/-- The filter depends only on the strict part of the ranking: a set holds toward the bottom of `s`
exactly when every point of `s` not itself such a point has one strictly below it, a point of the
set all of whose points of `s` strictly below are in the set. -/
theorem mem_atBotOn_iff_lt :
    t ∈ atBotOn f s ↔
      ∀ u ∈ s, ∃ v ∈ s, (v = u ∨ f v < f u) ∧ v ∈ t ∧ ∀ w ∈ s, f w < f v → w ∈ t := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨v, hv, hvu, hvt⟩ := h u hu
    by_cases huv : f u ≤ f v
    · exact ⟨u, hu, .inl rfl, hvt u hu huv, fun w hw hwu ↦ hvt w hw (hwu.le.trans huv)⟩
    · exact ⟨v, hv, .inr (lt_of_le_not_ge hvu huv), hvt v hv le_rfl, fun w hw hwv ↦ hvt w hw hwv.le⟩
  · obtain ⟨v, hv, hvu, hvt, hlt⟩ := h u hu
    have hvu' : f v ≤ f u := hvu.elim (fun h ↦ h ▸ le_rfl) le_of_lt
    by_cases hx : ∃ w ∈ s, f w ≤ f v ∧ w ∉ t
    · obtain ⟨w, hw, hwv, hwt⟩ := hx
      obtain ⟨y, hy, hyw, hyt, hylt⟩ := h w hw
      have hyv : f y < f v :=
        (hyw.resolve_left fun h ↦ hwt (h ▸ hyt)).trans_le hwv
      exact ⟨y, hy, hyv.le.trans hvu', fun z hz hzy ↦ hlt z hz (hzy.trans_lt hyv)⟩
    · exact ⟨v, hv, hvu', fun w hw hwv ↦ by_contra fun hwt ↦ hx ⟨w, hw, hwv, hwt⟩⟩

/-- The order pulled back along a ranking is that ranking. -/
@[simp] theorem atBotOn_lift (g : W → β) (s : Set W) :
    atBotOn[Preorder.lift g] s = atBotOn g s :=
  rfl

/-- On a pair of points of `s` the singleton of one holds toward the bottom iff that point is
strictly lower. -/
theorem singleton_mem_atBotOn_inter_pair_iff {a b : W} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
    {a} ∈ atBotOn f (s ∩ {a, b}) ↔ f a < f b := by
  constructor
  · intro h
    obtain ⟨v, ⟨-, hv⟩, hvb, hall⟩ := h b ⟨hb, .inr rfl⟩
    obtain rfl : v = a := hall v ⟨by rcases hv with rfl | rfl <;> assumption, hv⟩ le_rfl
    exact lt_of_le_not_ge hvb fun h' ↦ hne (hall b ⟨hb, .inr rfl⟩ h').symm
  · rintro h u ⟨-, hu⟩
    refine ⟨a, ⟨ha, .inl rfl⟩, ?_, ?_⟩
    · rcases hu with rfl | rfl
      exacts [le_rfl, h.le]
    · rintro w ⟨-, rfl | rfl⟩ hw
      exacts [rfl, absurd hw h.not_ge]

/-- The filters of a ranking within the subsets of `s` determine `s` and the strict ranking on
`s`, and nothing more. -/
theorem forall_atBotOn_inter_eq_iff {β' : Type*} [Preorder β'] {g : W → β'} {s' : Set W} :
    (∀ t, atBotOn f (s ∩ t) = atBotOn g (s' ∩ t)) ↔
      s = s' ∧ ∀ a ∈ s, ∀ b ∈ s, f a < f b ↔ g a < g b := by
  constructor
  · intro h
    obtain rfl : s = s' := by
      ext a
      have := (atBotOn_neBot_iff (f := f)).symm.trans (h {a} ▸ atBotOn_neBot_iff (f := g))
      simpa [inter_singleton_nonempty] using this
    refine ⟨rfl, fun a ha b hb ↦ ?_⟩
    rcases eq_or_ne a b with rfl | hne
    · simp
    · rw [← singleton_mem_atBotOn_inter_pair_iff ha hb hne, h,
        singleton_mem_atBotOn_inter_pair_iff ha hb hne]
  · rintro ⟨rfl, h⟩ t
    ext q
    simp only [mem_atBotOn_iff_lt]
    refine forall₂_congr fun u hu ↦ exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
    exact and_congr (or_congr_right (h v hv.1 u hu.1)) <| and_congr_right fun _ ↦
      forall₂_congr fun w hw ↦ imp_congr_left (h w hw.1 v hv.1)

/-! ### A single point below which the set holds -/

theorem exists_of_mem_atBotOn (h : t ∈ atBotOn f s) (hs : s.Nonempty) :
    ∃ v ∈ s, ∀ w ∈ s, f w ≤ f v → w ∈ t :=
  let ⟨_, hu⟩ := hs
  let ⟨v, hv, _, hvt⟩ := h _ hu
  ⟨v, hv, hvt⟩

/-- On a total order a set holds toward the bottom of a nonempty domain exactly when it holds at
every point of the domain ranked at or below a single one. -/
theorem mem_atBotOn_iff_exists [Std.Total (α := β) (· ≤ ·)] (hs : s.Nonempty) :
    t ∈ atBotOn f s ↔ ∃ v ∈ s, ∀ w ∈ s, f w ≤ f v → w ∈ t := by
  refine ⟨fun h ↦ exists_of_mem_atBotOn h hs, fun ⟨v, hv, hvt⟩ u hu ↦ ?_⟩
  rcases total_of (· ≤ ·) (f v) (f u) with hvu | huv
  · exact ⟨v, hv, hvu, hvt⟩
  · exact ⟨u, hu, le_rfl, fun w hw hwu ↦ hvt w hw (hwu.trans huv)⟩

/-! ### Minimal points -/

theorem setOf_minimalFor_subset_of_mem_atBotOn (h : t ∈ atBotOn f s) :
    {x | MinimalFor (· ∈ s) f x} ⊆ t := fun m hm ↦
  let ⟨_, hv, hvm, hvt⟩ := h m hm.1
  hvt m hm.1 (hm.2 hv hvm)

theorem mem_atBotOn_of_setOf_minimalFor_subset
    (hlim : ∀ u ∈ s, ∃ v, MinimalFor (· ∈ s) f v ∧ f v ≤ f u)
    (h : {x | MinimalFor (· ∈ s) f x} ⊆ t) : t ∈ atBotOn f s := fun u hu ↦
  let ⟨v, hv, hvu⟩ := hlim u hu
  ⟨v, hv.1, hvu, fun _ hw hwv ↦
    h ⟨hw, fun ⦃_⦄ hx hxw ↦ hwv.trans (hv.2 hx (hxw.trans hwv))⟩⟩

/-- When every point of `s` lies above a minimal one, the filter is the principal filter of the
minimal points. -/
theorem atBotOn_eq_principal (hlim : ∀ u ∈ s, ∃ v, MinimalFor (· ∈ s) f v ∧ f v ≤ f u) :
    atBotOn f s = 𝓟 {x | MinimalFor (· ∈ s) f x} :=
  Filter.ext fun _ ↦ ⟨setOf_minimalFor_subset_of_mem_atBotOn,
    mem_atBotOn_of_setOf_minimalFor_subset hlim⟩

/-- The filter is the principal filter of the minimal points exactly when every point of `s` lies
above a minimal point of `s`. -/
theorem atBotOn_eq_principal_iff :
    atBotOn f s = 𝓟 {x | MinimalFor (· ∈ s) f x} ↔
      ∀ u ∈ s, ∃ v, MinimalFor (· ∈ s) f v ∧ f v ≤ f u := by
  refine ⟨fun h u hu ↦ ?_, atBotOn_eq_principal⟩
  have hM : {x | MinimalFor (· ∈ s) f x} ∈ atBotOn f s := h ▸ mem_principal_self _
  obtain ⟨v, hv, hvu, hall⟩ := mem_atBotOn.1 hM u hu
  exact ⟨v, hall v hv le_rfl, hvu⟩

theorem compl_singleton_mem_atBotOn_iff : {v}ᶜ ∈ atBotOn f s ↔ ¬ MinimalFor (· ∈ s) f v := by
  refine ⟨fun h hv ↦ setOf_minimalFor_subset_of_mem_atBotOn h hv rfl, fun h u hu ↦ ?_⟩
  by_cases hvu : v ∈ s ∧ f v ≤ f u
  · simp only [MinimalFor, hvu.1, true_and, not_forall] at h
    obtain ⟨x, hx, hxv, hvx⟩ := h
    exact ⟨x, hx, hxv.trans hvu.2, fun y _ hyx hyv ↦ hvx (hyv ▸ hyx)⟩
  · exact ⟨u, hu, le_rfl, fun y hy hyu hyv ↦ hvu ⟨hyv ▸ hy, hyv ▸ hyu⟩⟩

/-- The kernel of the filter is the set of minimal points. -/
@[simp] theorem ker_atBotOn : (atBotOn f s).ker = {x | MinimalFor (· ∈ s) f x} :=
  Set.Subset.antisymm
    (fun _ hx ↦ by_contra fun h ↦ mem_ker.1 hx _ (compl_singleton_mem_atBotOn_iff.2 h) rfl)
    (subset_ker.2 fun _ ↦ setOf_minimalFor_subset_of_mem_atBotOn)

/-- The filter is closed under arbitrary intersections exactly when every point of `s` lies above a
minimal point of `s`. -/
theorem forall_mem_atBotOn_of_sInter_subset_iff :
    (∀ (T : Set (Set W)) (t : Set W), ⋂₀ T ⊆ t → (∀ a ∈ T, a ∈ atBotOn f s) → t ∈ atBotOn f s) ↔
      ∀ u ∈ s, ∃ v, MinimalFor (· ∈ s) f v ∧ f v ≤ f u := by
  refine ⟨fun h u hu ↦ ?_, fun h T t hT hmem ↦ ?_⟩
  · obtain ⟨v, hv, hvu, hall⟩ := h _ _ (ker_atBotOn (f := f) (s := s)).subset (fun _ ↦ id) u hu
    exact ⟨v, hall v hv le_rfl, hvu⟩
  · rw [atBotOn_eq_principal h] at hmem ⊢
    exact (Set.subset_sInter hmem).trans hT

theorem atBotOn_eq_principal_of_wellFoundedLT [WellFoundedLT β] :
    atBotOn f s = 𝓟 {x | MinimalFor (· ∈ s) f x} :=
  atBotOn_eq_principal fun u hu ↦
    let ⟨v, hv⟩ := exists_minimalFor_of_wellFoundedLT (fun x ↦ x ∈ s ∧ f x ≤ f u) f ⟨u, hu, le_rfl⟩
    ⟨v, ⟨hv.1.1, fun _ hx hxv ↦ hv.2 ⟨hx, hxv.trans hv.1.2⟩ hxv⟩, hv.1.2⟩

theorem atBotOn_eq_pure (hv : v ∈ s) (hle : ∀ u ∈ s, f v ≤ f u)
    (hlt : ∀ u ∈ s, f u ≤ f v → u = v) : atBotOn f s = pure v := by
  have hmin : {x | MinimalFor (· ∈ s) f x} = {v} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨hv, fun u hu _ ↦ hle u hu⟩,
      fun u hu ↦ hlt u hu.1 (hu.2 hv (hle u hu.1))⟩
  rw [atBotOn_eq_principal fun u hu ↦ ⟨v, (Set.ext_iff.1 hmin v).2 rfl, hle u hu⟩, hmin,
    principal_singleton]

/-! ### Filters that decide every set -/

/-- A map none of whose orbits repeats has a set that each step of the map enters or leaves. -/
private theorem exists_set_apply_mem_iff_notMem {X : Type*} (g : X → X)
    (hg : ∀ x, (fun n ↦ g^[n] x).Injective) : ∃ c : Set X, ∀ x, g x ∈ c ↔ x ∉ c := by
  -- `x` is in the set when it meets the orbit of a chosen point of its component evenly
  let r : Setoid X :=
    { r := fun x y ↦ ∃ m n, g^[m] x = g^[n] y
      iseqv := ⟨fun _ ↦ ⟨0, 0, rfl⟩, fun ⟨m, n, e⟩ ↦ ⟨n, m, e.symm⟩, fun ⟨m, n, e⟩ ⟨k, l, e'⟩ ↦
        ⟨k + m, n + l, by
          rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.add_comm k n,
            Function.iterate_add_apply, e', ← Function.iterate_add_apply]⟩⟩ }
  let ρ (x : X) : X := (Quotient.mk r x).out
  have hρ (x) : ρ (g x) = ρ x := congrArg Quotient.out (Quotient.sound (s := r) ⟨0, 1, rfl⟩)
  have uniq {x m n m' n'} (e : g^[m] x = g^[n] (ρ x)) (e' : g^[m'] x = g^[n'] (ρ x)) :
      m + n' = m' + n := hg x <| by
    change g^[m + n'] x = g^[m' + n] x
    rw [Nat.add_comm m, Nat.add_comm m', Function.iterate_add_apply, e,
      Function.iterate_add_apply, e', ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.add_comm]
  refine ⟨{x | ∃ m n, g^[m] x = g^[n] (ρ x) ∧ Even (m + n)}, fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · rintro ⟨m, n, e, he⟩ ⟨m', n', e', he'⟩
    have := uniq (m := m + 1) (hρ x ▸ e) e'
    grind
  · obtain ⟨m, n, e⟩ := r.symm (Quotient.mk_out (s := r) x)
    have hne : ¬ Even (m + n) := fun he ↦ hx ⟨m, n, e, he⟩
    refine ⟨m, n + 1, ?_, by grind⟩
    rw [hρ, ← Function.iterate_succ_apply, Function.iterate_succ_apply', e,
      ← Function.iterate_succ_apply' g n]

theorem exists_minimalFor_le_of_forall_mem_or_compl_mem
    (h : ∀ t, t ∈ atBotOn f s ∨ tᶜ ∈ atBotOn f s) :
    ∀ u ∈ s, ∃ v, MinimalFor (· ∈ s) f v ∧ f v ≤ f u := by
  by_contra! ⟨u, hu, hno⟩
  -- below `u` every point has one strictly below it, and the descent splits every lower part
  have step (x : {x // x ∈ s ∧ f x ≤ f u}) : ∃ y : {x // x ∈ s ∧ f x ≤ f u}, f y < f x := by
    by_contra! hx
    exact hno x ⟨x.2.1, fun y hy hyx ↦ by_contra fun hxy ↦
      hx ⟨y, hy, hyx.trans x.2.2⟩ (lt_of_le_not_ge hyx hxy)⟩ x.2.2
  choose g hg using step
  have anti (x) : StrictAnti fun n ↦ f (g^[n] x) := strictAnti_nat_of_succ_lt fun n ↦ by
    simpa only [Function.iterate_succ_apply'] using hg (g^[n] x)
  obtain ⟨c, hc⟩ := exists_set_apply_mem_iff_notMem g fun x _ _ e ↦
    (anti x).injective (congrArg (f ∘ Subtype.val) e)
  rcases h (Subtype.val '' c) with h | h <;>
  · obtain ⟨v, hv, hvu, hall⟩ := h u hu
    have h₁ := hall v hv le_rfl
    have h₂ := hall _ (g ⟨v, hv, hvu⟩).2.1 (hg ⟨v, hv, hvu⟩).le
    grind

/-- The filter contains every set or its complement exactly when `s` is empty or the filter is the
principal filter of a point. -/
theorem forall_mem_or_compl_mem_atBotOn_iff :
    (∀ t, t ∈ atBotOn f s ∨ tᶜ ∈ atBotOn f s) ↔ s = ∅ ∨ ∃ v, atBotOn f s = pure v := by
  constructor
  · intro h
    refine s.eq_empty_or_nonempty.imp id fun ⟨u, hu⟩ ↦ ?_
    have hlim := exists_minimalFor_le_of_forall_mem_or_compl_mem h
    obtain ⟨v, hv, -⟩ := hlim u hu
    refine ⟨v, ?_⟩
    simp only [atBotOn_eq_principal hlim, mem_principal] at h ⊢
    rw [← principal_singleton, principal_eq_iff_eq]
    exact ((h {v}).resolve_right fun h ↦ h hv rfl).antisymm (Set.singleton_subset_iff.2 hv)
  · rintro (rfl | ⟨v, hv⟩) t
    · exact .inl fun _ hu ↦ hu.elim
    · exact hv ▸ em (v ∈ t)

/-! ### A least point -/

section Least

variable {b : W} (hb : b ∈ s) (hleast : ∀ v ∈ s, f b ≤ f v)
include hb hleast

theorem mem_atBotOn_iff_of_least : t ∈ atBotOn f s ↔ ∀ w ∈ s, f w ≤ f b → w ∈ t :=
  ⟨fun h w hw hwb ↦
      let ⟨v, hv, _, hvt⟩ := h b hb
      hvt w hw (hwb.trans (hleast v hv)),
    fun h u hu ↦ ⟨b, hb, hleast u hu, h⟩⟩

theorem setOf_minimalFor_subset_iff_of_least :
    {x | MinimalFor (· ∈ s) f x} ⊆ t ↔ ∀ w ∈ s, f w ≤ f b → w ∈ t :=
  ⟨fun h _ hw hwb ↦ h ⟨hw, fun ⦃_⦄ hx _ ↦ hwb.trans (hleast _ hx)⟩,
    fun h m hm ↦ h m hm.1 (hm.2 hb (hleast m hm.1))⟩

end Least

/-! ### Changing the domain

The filters of one ranking over different domains obey the rules of preferential consequence,
with no assumption of minimal points ([burgess-1981]). -/

/-- What holds toward the bottom of two domains holds toward the bottom of their union. -/
theorem atBotOn_union_le : atBotOn f (s ∪ s') ≤ atBotOn f s ⊔ atBotOn f s' := by
  have key {s s' t : Set W} (h : t ∈ atBotOn f s) (h' : t ∈ atBotOn f s') (u : W) (hu : u ∈ s) :
      ∃ v ∈ s ∪ s', f v ≤ f u ∧ ∀ w ∈ s ∪ s', f w ≤ f v → w ∈ t := by
    obtain ⟨v, hv, hvu, hvt⟩ := h u hu
    by_cases hx : ∃ x ∈ s', f x ≤ f v
    · obtain ⟨x, hx, hxv⟩ := hx
      obtain ⟨y, hy, hyx, hyt⟩ := h' x hx
      have hyv := hyx.trans hxv
      exact ⟨y, .inr hy, hyv.trans hvu, fun w hw hwy ↦
        hw.elim (fun hw ↦ hvt w hw (hwy.trans hyv)) (fun hw ↦ hyt w hw hwy)⟩
    · exact ⟨v, .inl hv, hvu, fun w hw hwv ↦
        hw.elim (fun hw ↦ hvt w hw hwv) (fun hw ↦ absurd ⟨w, hw, hwv⟩ hx)⟩
  intro t ht u hu
  obtain ⟨h, h'⟩ := mem_sup.1 ht
  exact hu.elim (key h h' u) fun hu ↦ Set.union_comm s' s ▸ key h' h u hu

/-- What holds toward the bottom of a domain restricted to `t` holds toward the bottom of the
domain wherever `t` holds. -/
theorem atBotOn_inf_principal_le : atBotOn f s ⊓ 𝓟 t ≤ atBotOn f (s ∩ t) := fun a ha ↦
  mem_inf_principal.2 fun u hu ↦ by
    by_cases hx : ∃ x ∈ s ∩ t, f x ≤ f u
    · obtain ⟨x, hx, hxu⟩ := hx
      obtain ⟨v, hv, hvx, hva⟩ := ha x hx
      exact ⟨v, hv.1, hvx.trans hxu, fun w hw hwv hwt ↦ hva w ⟨hw, hwt⟩ hwv⟩
    · exact ⟨u, hu, le_rfl, fun w hw hwu hwt ↦ absurd ⟨w, ⟨hw, hwt⟩, hwu⟩ hx⟩

/-- Restricting a domain to one of its sets leaves the filter unchanged: cautious monotonicity
and cut. -/
theorem atBotOn_inter_of_mem (ht : t ∈ atBotOn f s) : atBotOn f (s ∩ t) = atBotOn f s := by
  refine le_antisymm (fun a ha u hu ↦ ?_) fun a ha ↦ ?_
  · obtain ⟨v, hv, hvu, hvta⟩ := inter_mem ht ha u hu.1
    exact ⟨v, ⟨hv, (hvta v hv le_rfl).1⟩, hvu, fun w hw hwv ↦ (hvta w hw.1 hwv).2⟩
  · exact mem_of_superset (inter_mem ht (mem_inf_principal.1 (atBotOn_inf_principal_le ha)))
      fun _ hx ↦ hx.2 hx.1

/-- On a total order, restricting a domain to a set that frequently holds toward its bottom
restricts the filter to that set: rational monotonicity. -/
theorem atBotOn_inter_of_frequently [Std.Total (α := β) (· ≤ ·)] (ht : ∃ᶠ x in atBotOn f s, x ∈ t) :
    atBotOn f (s ∩ t) = atBotOn f s ⊓ 𝓟 t := by
  refine le_antisymm (fun a ha ↦ ?_) atBotOn_inf_principal_le
  have hb : {x | x ∈ t → x ∈ a} ∈ atBotOn f s := mem_inf_principal.1 ha
  suffices hb' : {x | x ∈ t → x ∈ a} ∈ atBotOn f (s ∩ t) from
    mem_of_superset (inter_mem hb' (mem_of_superset self_mem_atBotOn Set.inter_subset_right))
      fun _ hx ↦ hx.1 hx.2
  obtain ⟨x₀, hx₀, h₀⟩ : ∃ x₀ ∈ s, ∀ v ∈ s, f v ≤ f x₀ → ∃ z ∈ s, f z ≤ f v ∧ z ∈ t := by
    by_contra! hcon
    exact ht hcon
  intro u hu
  obtain ⟨y, hy, hyu, hyx₀, hyb⟩ : ∃ y ∈ s, f y ≤ f u ∧ f y ≤ f x₀ ∧
      ∀ w ∈ s, f w ≤ f y → w ∈ {x | x ∈ t → x ∈ a} := by
    obtain ⟨y₁, hy₁, hy₁u, hy₁b⟩ := hb u hu.1
    rcases total_of (· ≤ ·) (f y₁) (f x₀) with h | h
    · exact ⟨y₁, hy₁, hy₁u, h, hy₁b⟩
    · obtain ⟨y₂, hy₂, hy₂x₀, hy₂b⟩ := hb x₀ hx₀
      exact ⟨y₂, hy₂, hy₂x₀.trans (h.trans hy₁u), hy₂x₀, hy₂b⟩
  obtain ⟨z, hz, hzy, hzt⟩ := h₀ y hy hyx₀
  exact ⟨z, ⟨hz, hzt⟩, hzy.trans hyu, fun w hw hwz ↦ hyb w hw.1 (hwz.trans hzy)⟩

end Filter
