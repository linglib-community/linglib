module

public import Linglib.Semantics.Conditionals.Basic
public import Linglib.Core.Order.WellFoundedSet
public import Linglib.Core.Order.Filter.AtBotOn
public import Linglib.Logic.Nonmonotonic.Selection.Rational
public import Linglib.Logic.Nonmonotonic.Model

/-!
# The variably strict conditional

Lewis's variably strict conditional selects no worlds: *if p, q* is true when `q` holds at every
accessible `p`-world from some point on as the `p`-worlds come closer, that is, when `q` is in
the filter `Filter.atBotOn` of the accessible `p`-worlds. It entails truth at the best
accessible antecedent-worlds and is that conditional exactly where the Limit Assumption holds.

## Main definitions

* `variablyStrictImp`: Lewis's variably strict conditional over an accessibility assignment and a
  family of preorders.
* `StalnakerAssumption`: that each possible antecedent has exactly one closest world.

## Main results

* `variablyStrictImp_subset_orderingImp`, `mem_variablyStrictImp_iff_mem_orderingImp`: the
  variably strict conditional entails truth at the best accessible antecedent-worlds, and is it
  under the Limit Assumption.
* `forall_mem_variablyStrictImp_iff_mem_orderingImp`: the antecedents at which the two agree are
  those satisfying the Limit Assumption.
* `stalnakerAssumption_iff`: Stalnaker's Assumption says that the preorder well-orders the
  accessible worlds.
* `stalnakerAssumption_iff_forall_mem_or_compl`: on every preorder, Stalnaker's Assumption is
  conditional excluded middle for all antecedents and consequents.
* `mem_variablyStrictImp_iff_exists`: on a total preorder it is Lewis's clause over
  comparative similarity.
* `variablyStrictImp_subset_materialImp_iff`: the pairs of an accessibility assignment and a
  family of preorders that modus ponens defines.
* `inter_subset_variablyStrictImp`: conjunctive sufficiency on a centered family.
* `isPreferential_variablyStrictImp`, `isRational_variablyStrictImp`: at a world the conditional
  satisfies system P on every preorder, and rational monotonicity on every total one.
* `isPreferential_closestImp`, `isRational_closestImp`: the same for the conditional of the closest
  worlds, on a well-founded preorder.
* `exists_not_isRational_closestImp`: rational monotonicity fails for it on some preorder that is
  not total.
* `not_exists_select_subset_iff_variablyStrictImp`, `not_forall_consequence_iff_variablyStrictImp`:
  on the integers it is the consequence relation of no selection, and so of no preferential model.
* `forall_mem_variablyStrictImp_of_sInter_subset_iff`: an antecedent satisfies the Limit Assumption
  exactly when what follows from any set of its consequents is one of its consequents.
* `mem_variablyStrictImp_compl_singleton`: *if p, it would not be v* holds exactly when `v` is not
  among the closest antecedent-worlds.

## References

* [lewis-1973b]
* [lewis-1975]
* [stalnaker-1968]
* [stalnaker-1981]
* [kratzer-1981]
* [kratzer-1986]
* [burgess-1981]
* [kraus-lehmann-magidor-1990]
* [lehmann-magidor-1992]
-/

@[expose] public section

namespace Conditional

open Nonmonotonic
open scoped Filter

variable {I W : Type*} {access : I → Set W} {p p' q q' : Set W} {i : I} {w : W}

/-! ### Variably strict conditionals

[lewis-1973b] interprets the counterfactual over an assignment to each world of a set of accessible
worlds and a total preorder of comparative similarity (§2.3), and a modal base and an ordering
source ([kratzer-1981]) give each evaluation point the same two items. *If p, q* is true at `i` when
`q` holds toward the bottom of `ord i` on the accessible `p`-worlds: every accessible `p`-world has
one at least as close all of whose accessible `p`-worlds at least as close are `q`-worlds. The
clause needs neither the Limit Assumption nor a total preorder, and on a total preorder it is
§2.3's. Under the Limit Assumption it is truth at the best accessible antecedent-worlds, the
restrictor analysis of [lewis-1975] and [kratzer-1986]. The strict conditional is the case of the
preorder relating every two worlds, and the conditional of the closest worlds the case in which
every world is accessible. -/

section Ordering

variable {ord : I → Preorder W}

/-- The variably strict conditional, true at `i` when the consequent holds toward the bottom of
the preorder `ord i` on the accessible antecedent-worlds. -/
def variablyStrictImp (access : I → Set W) (ord : I → Preorder W) (p q : Set W) : Set I :=
  {i | q ∈ atBotOn[ord i] (access i ∩ p)}

@[simp]
theorem mem_variablyStrictImp :
    i ∈ variablyStrictImp access ord p q ↔ q ∈ atBotOn[ord i] (access i ∩ p) :=
  Iff.rfl

/-- On a total preorder the variably strict conditional holds when no antecedent-world is
accessible, or some accessible antecedent-world has only consequent-worlds among the accessible
antecedent-worlds at least as close ([lewis-1973b] §2.3). -/
theorem mem_variablyStrictImp_iff_exists [Std.Total (ord i).le] :
    i ∈ variablyStrictImp access ord p q ↔ access i ∩ p = ∅ ∨
      ∃ v ∈ access i ∩ p, ∀ w ∈ access i ∩ p, (ord i).le w v → w ∈ q := by
  let := ord i
  rw [mem_variablyStrictImp]
  rcases (access i ∩ p).eq_empty_or_nonempty with h | h
  · exact iff_of_true (fun u hu ↦ absurd (h ▸ hu) (Set.notMem_empty u)) (.inl h)
  · rw [or_iff_right h.ne_empty]
    exact Filter.mem_atBotOn_iff_exists h

theorem variablyStrictImp_subset_orderingImp :
    variablyStrictImp access ord p q ⊆ orderingImp access ord p q :=
  fun _ hi ↦ Filter.setOf_minimalFor_subset_of_mem_atBotOn hi

/-! ### The Limit Assumption and Stalnaker's Assumption

[lewis-1973b]'s Limit Assumption for an antecedent says that every accessible antecedent-world has a
closest one at least as close; for every antecedent it says that the strict order is well founded
on the accessible worlds. Stalnaker's Assumption adds that the closest one is unique. -/

/-- The variably strict conditional with antecedent `p` is truth at the best accessible
antecedent-worlds exactly when every accessible `p`-world has a closest accessible `p`-world at
least as close, the Limit Assumption for `p` ([lewis-1973b] §1.4). -/
theorem forall_mem_variablyStrictImp_iff_mem_orderingImp :
    (∀ q, i ∈ variablyStrictImp access ord p q ↔ i ∈ orderingImp access ord p q) ↔
      @IsCoinitialFor W (ord i).toLE (access i ∩ p) ((ord i).minimals (access i ∩ p)) := by
  let := ord i
  refine Iff.trans ?_ (Filter.atBotOn_eq_principal_iff (f := id) (s := access i ∩ p))
  exact ⟨fun h ↦ Filter.ext fun q ↦ h q, fun h q ↦ by rw [mem_variablyStrictImp, h]; rfl⟩

/-- An antecedent satisfies the Limit Assumption exactly when any proposition that follows from a
set, possibly infinite, of its consequents is one of its consequents: the consequence principle
that [stalnaker-1981] pairs with the assumption. -/
theorem forall_mem_variablyStrictImp_of_sInter_subset_iff :
    (∀ (Γ : Set (Set W)) (q : Set W), ⋂₀ Γ ⊆ q →
        (∀ r ∈ Γ, i ∈ variablyStrictImp access ord p r) → i ∈ variablyStrictImp access ord p q) ↔
      @IsCoinitialFor W (ord i).toLE (access i ∩ p) ((ord i).minimals (access i ∩ p)) :=
  Filter.forall_mem_atBotOn_of_sInter_subset_iff

/-- *If p, it would not be v* is true exactly when `v` is not among the closest accessible
antecedent-worlds. For an antecedent with no closest worlds, as for [lewis-1973b]'s line more than
an inch long, it is true for every world `v`. -/
theorem mem_variablyStrictImp_compl_singleton {v : W} :
    i ∈ variablyStrictImp access ord p {v}ᶜ ↔ v ∉ (ord i).minimals (access i ∩ p) :=
  Filter.compl_singleton_mem_atBotOn_iff

theorem mem_variablyStrictImp_iff_mem_orderingImp
    (hlim : @IsCoinitialFor W (ord i).toLE (access i ∩ p) ((ord i).minimals (access i ∩ p))) :
    i ∈ variablyStrictImp access ord p q ↔ i ∈ orderingImp access ord p q :=
  forall_mem_variablyStrictImp_iff_mem_orderingImp.2 hlim q

/-- Where each preorder is well founded on the accessible worlds, the variably strict conditional
is the conditional over the best accessible antecedent-worlds. -/
theorem orderingImp_eq_variablyStrictImp (hlim : ∀ i, (access i).WellFoundedOn (ord i).lt) :
    orderingImp access ord p q = variablyStrictImp access ord p q :=
  Set.ext fun i ↦ (mem_variablyStrictImp_iff_mem_orderingImp fun _ hu ↦
    Preorder.exists_le_mem_minimals_of_wellFoundedOn (hlim i) Set.inter_subset_left hu).symm

theorem orderingImp_eq_variablyStrictImp_of_finite (hfin : ∀ i, (access i).Finite) :
    orderingImp access ord p q = variablyStrictImp access ord p q :=
  orderingImp_eq_variablyStrictImp fun i ↦ (hfin i).wellFoundedOn

/-- Stalnaker's Assumption at `i`: an antecedent true at some accessible world has exactly one
closest accessible antecedent-world ([lewis-1973b] §3.4). -/
def StalnakerAssumption (access : I → Set W) (ord : I → Preorder W) (i : I) : Prop :=
  ∀ p : Set W, (access i ∩ p).Nonempty → ∃ v, (ord i).minimals (access i ∩ p) = {v}

/-- Stalnaker's Assumption implies the Limit Assumption for every antecedent. -/
theorem StalnakerAssumption.wellFoundedOn (h : StalnakerAssumption access ord i) :
    (access i).WellFoundedOn (ord i).lt :=
  Preorder.wellFoundedOn_lt_iff.2 fun t ht hne ↦ by
    obtain ⟨v, hv⟩ := h t (by rwa [Set.inter_eq_right.2 ht])
    exact ⟨v, by rw [Set.inter_eq_right.2 ht] at hv; exact hv ▸ rfl⟩

/-- Stalnaker's Assumption holds exactly when the preorder well-orders the accessible worlds: it is
antisymmetric on them, and every nonempty set of them has a closest member
([lewis-1973b] §3.4). -/
theorem stalnakerAssumption_iff [Std.Total (ord i).le] :
    StalnakerAssumption access ord i ↔
      (∀ j ∈ access i, ∀ k ∈ access i, (ord i).le j k → (ord i).le k j → j = k) ∧
        ∀ B ⊆ access i, B.Nonempty → ∃ b ∈ B, ∀ x ∈ B, (ord i).le b x := by
  have hmin (s : Set W) (a : W) : a ∈ (ord i).minimals s ↔ a ∈ s ∧ ∀ b ∈ s, (ord i).le a b :=
    Preorder.mem_minimals_iff_forall_le
  refine ⟨fun h ↦ ⟨fun j hj k hk hjk hkj ↦ ?_, fun B hB hne ↦ ?_⟩, fun ⟨hanti, hleast⟩ p hp ↦ ?_⟩
  · -- two tied accessible worlds are both closest among themselves
    obtain ⟨v, hv⟩ := h {j, k} ⟨j, hj, .inl rfl⟩
    have hjv : j ∈ (ord i).minimals (access i ∩ {j, k}) := (hmin _ _).2 ⟨⟨hj, .inl rfl⟩,
      fun y hy ↦ by rcases hy.2 with rfl | rfl; exacts [(ord i).le_refl _, hjk]⟩
    have hkv : k ∈ (ord i).minimals (access i ∩ {j, k}) := (hmin _ _).2 ⟨⟨hk, .inr rfl⟩,
      fun y hy ↦ by rcases hy.2 with rfl | rfl; exacts [hkj, (ord i).le_refl _]⟩
    rw [hv] at hjv hkv
    exact (Set.mem_singleton_iff.1 hjv).trans (Set.mem_singleton_iff.1 hkv).symm
  · rw [← Set.inter_eq_right.2 hB] at hne ⊢
    obtain ⟨v, hv⟩ := h B hne
    exact ⟨v, (hmin _ _).1 (hv ▸ Set.mem_singleton v)⟩
  · obtain ⟨b, hb, hbl⟩ := hleast _ Set.inter_subset_left hp
    refine ⟨b, Set.eq_singleton_iff_unique_mem.2 ⟨(hmin _ _).2 ⟨hb, hbl⟩, fun m hm ↦ ?_⟩⟩
    have hm' := (hmin _ _).1 hm
    exact hanti m hm'.1.1 b hb.1 (hm'.2 b hb) (hbl m hm'.1)

/-- Stalnaker's Assumption holds exactly when conditional excluded middle holds for every antecedent
and consequent. The ordering need not be total, and the Limit Assumption follows. -/
theorem stalnakerAssumption_iff_forall_mem_or_compl :
    StalnakerAssumption access ord i ↔
      ∀ p q, i ∈ variablyStrictImp access ord p q ∨ i ∈ variablyStrictImp access ord p qᶜ := by
  let := ord i
  refine ⟨fun h p q ↦ ?_, fun h p hp ↦ ?_⟩
  · rcases (access i ∩ p).eq_empty_or_nonempty with he | hne
    · exact .inl fun u hu ↦ absurd (he ▸ hu) (Set.notMem_empty u)
    · obtain ⟨v, hv⟩ := h p hne
      have hlim : @IsCoinitialFor W (ord i).toLE (access i ∩ p) ((ord i).minimals (access i ∩ p)) :=
        fun _ hu ↦ Preorder.exists_le_mem_minimals_of_wellFoundedOn h.wellFoundedOn
          Set.inter_subset_left hu
      simp only [mem_variablyStrictImp_iff_mem_orderingImp hlim]
      change (ord i).minimals (access i ∩ p) ⊆ q ∨ (ord i).minimals (access i ∩ p) ⊆ qᶜ
      rw [hv, Set.singleton_subset_iff, Set.singleton_subset_iff]
      exact em (v ∈ q)
  · obtain ⟨v, hv⟩ := (Filter.forall_mem_or_compl_mem_atBotOn_iff.1 (h p)).resolve_left hp.ne_empty
    rw [Filter.atBotOn_eq_principal (Filter.exists_minimalFor_le_of_forall_mem_or_compl_mem (h p)),
      ← Filter.principal_singleton, Filter.principal_eq_iff_eq] at hv
    exact ⟨v, hv⟩

section Centering

variable {ord : W → Preorder W} {access : W → Set W}

/-- Modus ponens holds for the variably strict conditional when every world is accessible from
itself and the family is weakly centered, [lewis-1973b]'s condition (W). -/
theorem variablyStrictImp_subset_materialImp [IsWeaklyCentered ord] (hr : ∀ w, w ∈ access w) :
    variablyStrictImp access ord p q ⊆ materialImp p q := fun w h hp ↦
  let ⟨v, _, _, hvq⟩ := h w ⟨hr w, hp⟩
  hvq w ⟨hr w, hp⟩ (IsWeaklyCentered.le ord w v)

/-- Modus ponens for the variably strict conditional defines the pairs in which every world is
accessible from itself and no accessible world is strictly closer to it than itself. -/
theorem variablyStrictImp_subset_materialImp_iff :
    (∀ p q, variablyStrictImp access ord p q ⊆ materialImp p q) ↔
      ∀ w, w ∈ access w ∧ ∀ v ∈ access w, (ord w).le v w → (ord w).le w v := by
  refine ⟨fun h w ↦ ?_, fun h p q w hw hp ↦ ?_⟩
  · have hw : w ∈ access w := by_contra fun hw ↦
      h {w} ∅ (fun u hu ↦ absurd (by obtain ⟨hu, rfl⟩ := hu; exact hu) hw) rfl
    refine ⟨hw, fun v hv hvw ↦ by_contra fun hwv ↦ ?_⟩
    have key : w ∈ variablyStrictImp access ord {w, v} {v} := by
      rintro u hu
      refine ⟨v, ⟨hv, .inr rfl⟩, ?_, ?_⟩
      · rcases hu.2 with rfl | rfl
        exacts [hvw, (ord w).le_refl _]
      · rintro x ⟨-, rfl | rfl⟩ hx
        exacts [absurd hx hwv, rfl]
    exact hwv (h {w, v} {v} key (Set.mem_insert w _) ▸ (ord w).le_refl w)
  · obtain ⟨v, hv, hvw, hvq⟩ := hw w ⟨(h w).1, hp⟩
    exact hvq w ⟨(h w).1, hp⟩ ((h w).2 v hv.1 hvw)

/-- Conjunctive sufficiency: on a centered family a conditional with true antecedent and true
consequent holds, [lewis-1973b]'s condition (C). -/
theorem inter_subset_variablyStrictImp [IsCentered ord] (hr : ∀ w, w ∈ access w) :
    p ∩ q ⊆ variablyStrictImp access ord p q := fun w ⟨hp, hq⟩ ↦
  have hw : w ∈ access w ∩ p := ⟨hr w, hp⟩
  (Filter.mem_atBotOn_iff_of_least hw fun v _ ↦ IsWeaklyCentered.le ord w v).2 fun x _ hxw ↦
    by_contra fun hxq ↦ IsCentered.not_le ord (w := w) (v := x) (fun e ↦ hxq (e ▸ hq)) hxw

end Centering

end Ordering

/-! ### Every world accessible -/

section Universal

variable {ord : W → Preorder W}

theorem variablyStrictImp_subset_closestImp :
    variablyStrictImp (fun _ ↦ Set.univ) ord p q ⊆ closestImp ord p q := fun _ hw ↦ by
  rw [closestImp_eq_orderingImp]
  exact variablyStrictImp_subset_orderingImp hw

/-- On a total ordering satisfying the Limit Assumption for `p`, the two conditionals coincide
([lewis-1973b] §1.4). -/
theorem closestImp_eq_variablyStrictImp [∀ w, Std.Total (ord w).le]
    (hlim : ∀ w, p.Nonempty → ((ord w).minimals p).Nonempty) :
    closestImp ord p q = variablyStrictImp (fun _ ↦ Set.univ) ord p q := by
  refine subset_antisymm (fun w hw ↦ ?_) variablyStrictImp_subset_closestImp
  rw [mem_variablyStrictImp, Set.univ_inter]
  let := ord w
  refine Filter.mem_atBotOn_of_setOf_minimalFor_subset (fun u hu ↦ ?_) hw
  obtain ⟨v, hv⟩ := hlim w ⟨u, hu⟩
  exact ⟨v, hv, (Preorder.mem_minimals_iff_forall_le.1 hv).2 u hu⟩

theorem closestImp_eq_variablyStrictImp_of_finite [∀ w, Std.Total (ord w).le] (hp : p.Finite) :
    closestImp ord p q = variablyStrictImp (fun _ ↦ Set.univ) ord p q :=
  closestImp_eq_variablyStrictImp fun w ↦ (ord w).minimals_nonempty_of_finite hp

theorem notMem_might_variablyStrictImp_singleton {w : W} (h : (ord w).minimals p = ∅) (v : W) :
    w ∉ might (variablyStrictImp (fun _ ↦ Set.univ) ord) p {v} :=
  fun hm ↦ hm <| mem_variablyStrictImp_compl_singleton.2 <| by
    rw [Set.univ_inter, h]
    exact Set.notMem_empty v

end Universal

/-! ### The consequence relation at a world

At a world the variably strict conditional relates each antecedent to its consequents. The
relation satisfies the rules of system P on every preorder, with no Limit Assumption, and
rational monotonicity on every total one ([burgess-1981]). The conditional of the closest worlds
satisfies them when the preorder is also well-founded. -/

section Consequence

variable {ord : I → Preorder W}

theorem isPreferential_variablyStrictImp :
    Nonmonotonic.IsPreferential fun p q ↦ i ∈ variablyStrictImp access ord p q :=
  let := ord i
  (Nonmonotonic.isPreferential_atBotOn id).inter_left (access i)

theorem isRational_variablyStrictImp [Std.Total (ord i).le] :
    Nonmonotonic.IsRational fun p q ↦ i ∈ variablyStrictImp access ord p q :=
  let := ord i
  (Nonmonotonic.isRational_atBotOn id).inter_left (access i)

/-- On a well-founded preorder the conditional of the closest worlds is preferential. -/
theorem isPreferential_closestImp {ord : W → Preorder W} {w : W} (hwf : WellFounded (ord w).lt) :
    Nonmonotonic.IsPreferential fun p q ↦ w ∈ closestImp ord p q :=
  Nonmonotonic.isPreferential_minimals hwf

/-- On a well-founded total preorder the conditional of the closest worlds is rational. -/
theorem isRational_closestImp {ord : W → Preorder W} {w : W} (hwf : WellFounded (ord w).lt)
    [Std.Total (ord w).le] : Nonmonotonic.IsRational fun p q ↦ w ∈ closestImp ord p q :=
  Nonmonotonic.isRational_minimals hwf

theorem exists_not_isRational_closestImp :
    ∃ ord : Fin 3 → Preorder (Fin 3),
      ¬ Nonmonotonic.IsRational fun p q ↦ (0 : Fin 3) ∈ closestImp ord p q := by
  obtain ⟨p, hp⟩ := Nonmonotonic.exists_not_isRational_atBotOn
  refine ⟨fun _ ↦ p, ?_⟩
  let := p
  simp only [Filter.atBotOn_eq_principal_of_wellFoundedLT, Filter.mem_principal,
    minimalFor_id] at hp
  exact hp

end Consequence

/-! ### No selection for the variably strict conditional -/

open Nonmonotonic Set in
private theorem notMem_variablyStrictImp_empty :
    () ∉ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ (inferInstance : Preorder ℤ)) univ ∅ :=
  fun h ↦ by
    rw [mem_variablyStrictImp, Filter.mem_atBotOn] at h
    obtain ⟨v, hv, -, hvt⟩ := h 0 ⟨trivial, trivial⟩
    exact hvt v hv le_rfl

open Set in
private theorem mem_variablyStrictImp_Iic (n : ℤ) :
    () ∈ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ (inferInstance : Preorder ℤ)) univ (Iic n) := by
  rw [mem_variablyStrictImp, Filter.mem_atBotOn]
  exact fun u _ ↦ ⟨min u n, ⟨trivial, trivial⟩, min_le_left u n,
    fun _ _ hw ↦ hw.trans (min_le_right u n)⟩

open Nonmonotonic Set in
/-- Without the Limit Assumption the variably strict conditional is the consequence relation of no
selection: on the integers it holds of every down-ray under the trivial restrictor and not of the
empty matrix, so the selected cases would lie in every down-ray and be none. -/
theorem not_exists_select_subset_iff_variablyStrictImp :
    ¬ ∃ N : Selection ℤ, ∀ R S,
      N.select R ⊆ S ↔ () ∈ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ inferInstance) R S := by
  rintro ⟨N, hN⟩
  refine notMem_variablyStrictImp_empty ((hN _ _).1 fun x hx ↦ ?_)
  exact absurd (mem_Iic.1 ((hN _ _).2 (mem_variablyStrictImp_Iic (x - 1)) hx)) (by omega)

open Nonmonotonic Set in
/-- Without the Limit Assumption the variably strict conditional, a rational relation, is the
consequence relation of no preferential model. -/
theorem not_forall_consequence_iff_variablyStrictImp {S : Type*} (M : PreferentialModel S ℤ) :
    ¬ ∀ R T, M.consequence R T ↔
      () ∈ variablyStrictImp (fun _ ↦ univ) (fun _ ↦ inferInstance) R T :=
  fun h ↦ not_exists_select_subset_iff_variablyStrictImp
    ⟨M.selection, fun R T ↦ M.consequence_iff_select_selection_subset.symm.trans (h R T)⟩

end Conditional
