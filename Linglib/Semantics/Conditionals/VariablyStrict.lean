module

public import Linglib.Semantics.Conditionals.Basic
public import Linglib.Core.Order.WellFoundedSet
public import Linglib.Core.Order.Filter.AtBotOn

/-!
# The variably strict conditional

A set of accessible worlds and a preorder at each point of evaluation interpret *if p, q* as true
when `q` holds toward the bottom of the preorder on the accessible `p`-worlds: every accessible
`p`-world has one at least as close all of whose accessible `p`-worlds at least as close are
`q`-worlds. The consequents of `p` are the filter `Filter.atBotOn` of the accessible `p`-worlds.
The clause assumes neither that there are closest `p`-worlds nor that any two worlds are
comparable.

Truth at the best accessible antecedent-worlds is the special case in which there are enough of
them, which is the Limit Assumption, and truth at the closest ones is that case with every world
accessible.

## Main definitions

* `variablyStrictImp`: Lewis's variably strict conditional over an accessibility assignment and a
  family of preorders.
* `orderingImp`: the conditional over the best accessible antecedent-worlds.
* `closestImp`: the conditional of the closest antecedent-worlds.

## Main results

* `mem_variablyStrictImp_iff_exists`: on a total preorder the variably strict conditional is
  Lewis's clause over comparative similarity.
* `variablyStrictImp_subset_orderingImp`, `mem_variablyStrictImp_iff_mem_orderingImp`: it entails
  truth at the best accessible antecedent-worlds, and is it under the Limit Assumption.
* `forall_mem_variablyStrictImp_iff_mem_orderingImp`: the antecedents at which the two agree are
  those satisfying the Limit Assumption.
* `mem_variablyStrictImp_compl_singleton`: *if p, it would not be v* holds exactly when `v` is not
  among the closest antecedent-worlds.

## References

* [lewis-1973b]
* [lewis-1975]
* [lewis-1981]
* [kratzer-1981]
* [kratzer-1986]
-/

@[expose] public section

namespace Conditional

open Nonmonotonic
open scoped Filter

variable {I W : Type*} {access : I → Set W} {p q : Set W} {i : I}

/-! ### Variably strict conditionals

[lewis-1973b] interprets the counterfactual over an assignment to each world of a set of accessible
worlds and a total preorder of comparative similarity (§2.3), and a modal base and an ordering
source ([kratzer-1981]) give each evaluation point the same two items. The clause here is the one
that [lewis-1981] proposes as neutral on the Limit Assumption and on comparability, and on a total
preorder it is that of §2.3. -/

section Ordering

variable {ord : I → Preorder W}

/-- The variably strict conditional, true at `i` when the consequent holds toward the bottom of
the preorder `ord i` on the accessible antecedent-worlds. -/
def variablyStrictImp (access : I → Set W) (ord : I → Preorder W) (p q : Set W) : Set I :=
  filterImp (fun i p ↦ atBotOn[ord i] (access i ∩ p)) p q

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

/-- The conditional from the negation of a proposition to the proposition is its necessity over the
accessible worlds, the outer necessity of [lewis-1973b] §1.5. -/
theorem variablyStrictImp_compl_self :
    variablyStrictImp access ord pᶜ p = strictImp access Set.univ p := by
  ext i
  let := ord i
  refine ⟨fun h v hv ↦ by_contra fun hp ↦ ?_, fun h u hu ↦ absurd (h ⟨hu.1, trivial⟩) hu.2⟩
  obtain ⟨u, hu, -, hall⟩ := h v ⟨hv.1, hp⟩
  exact hu.2 (hall u hu le_rfl)

/-! ### Best accessible worlds

Under the Limit Assumption the variably strict conditional is truth at the best accessible
antecedent-worlds, the restrictor analysis of [lewis-1975] and [kratzer-1986]. The strict
conditional is the case of the preorder relating every two worlds. -/

/-- The **conditional over the best accessible antecedent-worlds** is true at `i` if the consequent
holds at every minimal world of `access i ∩ p` under the preorder `ord i`. -/
def orderingImp (access : I → Set W) (ord : I → Preorder W) (p q : Set W) : Set I :=
  selectionImp (fun i ↦ (Selection.minimals (ord i)).comp (.restrict (access i))) p q

@[simp]
theorem mem_orderingImp :
    i ∈ orderingImp access ord p q ↔ (ord i).minimals (access i ∩ p) ⊆ q := Iff.rfl

theorem strictImp_eq_orderingImp : strictImp access p q = orderingImp access (fun _ ↦ ⊤) p q := by
  ext; simp [strictImp]

theorem variablyStrictImp_subset_orderingImp :
    variablyStrictImp access ord p q ⊆ orderingImp access ord p q :=
  fun _ hi ↦ Filter.setOf_minimalFor_subset_of_mem_atBotOn hi

/-- The variably strict conditional with antecedent `p` is truth at the best accessible
antecedent-worlds exactly when every accessible `p`-world has a closest accessible `p`-world at
least as close, the Limit Assumption for `p` ([lewis-1973b] §1.4). -/
theorem forall_mem_variablyStrictImp_iff_mem_orderingImp :
    (∀ q, i ∈ variablyStrictImp access ord p q ↔ i ∈ orderingImp access ord p q) ↔
      @IsCoinitialFor W (ord i).toLE (access i ∩ p) ((ord i).minimals (access i ∩ p)) := by
  let := ord i
  refine Iff.trans ?_ (Filter.atBotOn_eq_principal_iff (f := id) (s := access i ∩ p))
  exact ⟨fun h ↦ Filter.ext fun q ↦ h q, fun h q ↦ by rw [mem_variablyStrictImp, h]; rfl⟩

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

end Ordering

/-! ### Closest worlds -/

section Closest

variable {ord : W → Preorder W} {r : Set W} {w : W}

/-- The **conditional of the closest antecedent-worlds** is true if the consequent holds at every
closest antecedent-world. It is Lewis's variably strict conditional under the Limit Assumption
([lewis-1973b] §1.4). -/
def closestImp (ord : W → Preorder W) (p q : Set W) : Set W :=
  selectionImp (fun w ↦ .minimals (ord w)) p q

@[simp]
theorem mem_closestImp : w ∈ closestImp ord p q ↔ (ord w).minimals p ⊆ q := Iff.rfl

theorem mem_closestImp_iff_forall_filter [Fintype W] [DecidablePred (· ∈ p)] :
    w ∈ closestImp ord p q ↔ ∀ v ∈ Finset.univ.filter (· ∈ p),
      (∀ u ∈ Finset.univ.filter (· ∈ p), (ord w).le u v → (ord w).le v u) → v ∈ q := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h v hv hmin ↦ h ⟨hv, fun u hu ↦ hmin u hu⟩, fun h v hv ↦ h v hv.1 fun u hu ↦ hv.2 hu⟩

instance [Fintype W] [DecidableRel (ord w).le] [DecidablePred (· ∈ p)] [DecidablePred (· ∈ q)] :
    Decidable (w ∈ closestImp ord p q) :=
  decidable_of_iff _ mem_closestImp_iff_forall_filter.symm

theorem mem_closestImp_of_closest_eq_empty (h : (ord w).minimals p = ∅) :
    w ∈ closestImp ord p q :=
  (mem_closestImp.2 (h ▸ Set.empty_subset q))

theorem closestImp_eq_orderingImp :
    closestImp ord p q = orderingImp (fun _ ↦ Set.univ) ord p q := by
  ext; simp

theorem closestImp_eq_univ_of_subset (h : p ⊆ q) : closestImp ord p q = Set.univ :=
  selectionImp_eq_univ_of_subset h

theorem mem_closestImp_union (hp : w ∈ closestImp ord p r) (hq : w ∈ closestImp ord q r) :
    w ∈ closestImp ord (p ∪ q) r :=
  fun _ hu ↦ (Preorder.minimals_union_subset hu).elim (hp ·) (hq ·)

theorem mem_closestImp_or_of_mem_union [Std.Total (ord w).le]
    (h : w ∈ closestImp ord (p ∪ q) r) :
    w ∈ closestImp ord p r ∨ w ∈ closestImp ord q r := by
  by_contra hn
  simp only [not_or, mem_closestImp, Set.not_subset] at hn
  obtain ⟨⟨x, hx, hxr⟩, ⟨y, hy, hyr⟩⟩ := hn
  rw [Preorder.mem_minimals_iff_forall_le] at hx hy
  rcases total_of (ord w).le x y with hxy | hyx
  · refine hxr (h (Preorder.mem_minimals_iff_forall_le.2 ⟨.inl hx.1, ?_⟩))
    exact fun u hu ↦ hu.elim (hx.2 u) fun hu ↦ (ord w).le_trans x y u hxy (hy.2 u hu)
  · refine hyr (h (Preorder.mem_minimals_iff_forall_le.2 ⟨.inr hy.1, ?_⟩))
    exact fun u hu ↦ hu.elim (fun hu ↦ (ord w).le_trans y x u hyx (hx.2 u hu)) (hy.2 u)

theorem mem_might_closestImp_iff_of_closest_eq_singleton {v : W} (h : (ord w).minimals p = {v}) :
    w ∈ might (closestImp ord) p q ↔ w ∈ closestImp ord p q := by
  simp [h]

theorem mem_might_closestImp_iff_of_cem (h_nonempty : ((ord w).minimals p).Nonempty)
    (h_cem : w ∈ closestImp ord p q ∨ w ∈ closestImp ord p qᶜ) :
    w ∈ might (closestImp ord) p q ↔ w ∈ closestImp ord p q := by
  obtain ⟨v, hv⟩ := h_nonempty
  rcases h_cem with h | h
  · exact ⟨fun _ ↦ h, fun _ hn ↦ hn hv (h hv)⟩
  · exact ⟨fun hm ↦ absurd h hm, fun hq ↦ absurd (hq hv) (h hv)⟩

end Closest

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

end Conditional
