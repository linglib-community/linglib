/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Syntax.Minimalist.Probe.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# The Agree operation

In Deal's interaction and satisfaction theory, a *probe* inspects the goals in its domain one at a
time. A goal that *interacts* with the probe has its interacting features copied to the probe. A
goal that *satisfies* the probe ends the search. Under *dynamic interaction* the probe changes with
the goals it has met, and it is then a function of a state.

A theory of Agree supplies a probe, which fixes what the search finds, and a copying operation,
which fixes what Agree does to the state. For a fixed probe, a search that meets no interacting goal
leaves the state unchanged, so Agree fails without penalty, as Preminger argues. Agree with a single
goal is the case in which every interacting goal satisfies the probe, and *Multiple Agree* is the
case of an insatiable probe.

## Main definitions

* `Minimalist.Probe.Result`: the state Agree leaves, the goals flagged as interacting, and the
  satisfier.
* `Minimalist.Probe.Dynamic`, `Minimalist.Probe.Dynamic.agree`: a probe depending on a state, and
  its Agree operation.
* `Minimalist.Probe.agree`: Agree for a fixed probe and a copying operation.
* `Minimalist.Probe.agreeList`: Agree over the entries of a list that is itself the state.
* `Minimalist.Probe.TimeBomb`, `Minimalist.Probe.HaveAgr`: the final states that the derivational
  time-bombs model and the violable-constraints model admit.

## Main results

* `Minimalist.Probe.Dynamic.agree_satisfier`: when satisfaction ignores the state, the satisfier is
  the first goal that satisfies the probe.
* `Minimalist.Probe.agree_interacted`, `Minimalist.Probe.agree_state`: a fixed probe flags the
  interacting inspected goals and copies from them in order.
* `Minimalist.Probe.agree_inspectedList_state`: Agree confined to the goals up to the first of a
  class is Agree by a probe that the class satisfies.
* `Minimalist.Probe.haveAgr_iff`, `Minimalist.Probe.timeBomb_iff`: the unranked constraint admits
  the state the obligatory operation leaves, and the time-bombs model admits it exactly when Agree
  changed the state.
* `Minimalist.Probe.agree_interacted_eq_goal`, `Minimalist.Probe.insatiable_agree_interacted`:
  single-goal Agree and Multiple Agree as special cases.

## References

* [deal-2025a]
* [deal-2024]
* [hiraiwa-2001]
* [preminger-2014]
* [chomsky-2000]
-/

@[expose] public section

namespace Minimalist

variable {α σ : Type*}

/-- The result of Agree over a goal sequence, the state after copying from every interacting goal,
the goals flagged as interacting, in search order, and the goal flagged as the satisfier, if
any. -/
structure Probe.Result (α σ : Type*) where
  /-- The state after copying from every interacting goal. -/
  state : σ
  /-- The goals flagged as interacting, in search order. -/
  interacted : List α
  /-- The goal flagged as satisfying the probe, if the search was satisfied. -/
  satisfier : Option α

namespace Probe

/-- A probe that depends on a state, as a probe under dynamic interaction depends on what it has
met. -/
abbrev Dynamic (σ α : Type*) := σ → Probe α

namespace Dynamic

variable (P : Dynamic σ α) (copy update : α → σ → σ)

/-- Agree for a probe that depends on a state. Each goal in turn is flagged and copied from if it
interacts with the probe of the current state, ends the search if it satisfies it, and otherwise
moves the state by `update` before the next goal. -/
def agree : σ → List α → Result α σ
  | s, [] => ⟨s, [], none⟩
  | s, a :: as =>
    let s' := if (P s).int a then copy a s else s
    let flag := if (P s).int a then [a] else []
    if (P s).sat a then ⟨s', flag, some a⟩
    else
      let r := agree (update a s') as
      ⟨r.state, flag ++ r.interacted, r.satisfier⟩

variable {P copy update} {s : σ} {goals : List α}

@[simp] theorem agree_nil : P.agree copy update s [] = ⟨s, [], none⟩ := rfl

theorem agree_cons (a : α) (as : List α) :
    P.agree copy update s (a :: as) =
      if (P s).sat a then
        ⟨if (P s).int a then copy a s else s, if (P s).int a then [a] else [], some a⟩
      else
        let r := P.agree copy update (update a (if (P s).int a then copy a s else s)) as
        ⟨r.state, (if (P s).int a then [a] else []) ++ r.interacted, r.satisfier⟩ := rfl

/-- When satisfaction does not depend on the state, the satisfier is the first goal that
satisfies the probe. -/
theorem agree_satisfier {q : Probe α} (h : ∀ s, (P s).sat = q.sat) :
    (P.agree copy update s goals).satisfier = q.search goals := by
  induction goals generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [agree_cons]
    by_cases ha : q.sat a <;> simp [h, ha, ih, search]

end Dynamic

/-- Agree for a fixed probe over an ordered goal sequence, copying from every interacting goal up
to the first satisfier. -/
def agree (p : Probe α) (copy : α → σ → σ) : σ → List α → Result α σ :=
  Dynamic.agree (fun _ ↦ p) copy fun _ s ↦ s

variable {p : Probe α} {copy : α → σ → σ} {s : σ} {goals : List α}

@[simp] theorem agree_nil : p.agree copy s [] = ⟨s, [], none⟩ := rfl

theorem agree_cons (a : α) (as : List α) :
    p.agree copy s (a :: as) =
      if p.sat a then ⟨if p.int a then copy a s else s, if p.int a then [a] else [], some a⟩
      else
        let r := p.agree copy (if p.int a then copy a s else s) as
        ⟨r.state, (if p.int a then [a] else []) ++ r.interacted, r.satisfier⟩ := rfl

/-- The satisfier is the goal the search finds. -/
@[simp] theorem agree_satisfier : (p.agree copy s goals).satisfier = p.search goals :=
  Dynamic.agree_satisfier (q := p) fun _ ↦ rfl

/-- The goals flagged as interacting are the inspected goals that interact. -/
@[simp] theorem agree_interacted :
    (p.agree copy s goals).interacted = (p.inspectedList goals).filter (p.int ·) := by
  induction goals generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [agree_cons]
    by_cases hs : p.sat a <;> by_cases hi : p.int a <;>
      simp [inspectedList, search, hs, hi, ih]

/-- The state is the fold of `copy` over the goals flagged as interacting. -/
theorem agree_state :
    (p.agree copy s goals).state =
      (p.agree copy s goals).interacted.foldl (fun s a ↦ copy a s) s := by
  induction goals generalizing s with
  | nil => rfl
  | cons a as ih =>
    rw [agree_cons]
    by_cases hs : p.sat a <;> by_cases hi : p.int a <;> simp [hs, hi, ih]

/-- Agree only adds to the state when copying does. -/
theorem le_agree_state [Preorder σ] (h : ∀ a s, s ≤ copy a s) :
    s ≤ (p.agree copy s goals).state := by
  rw [agree_state]
  generalize (p.agree copy s goals).interacted = l
  induction l generalizing s with
  | nil => exact le_rfl
  | cons a l ih => exact (h a s).trans ih

theorem agree_state_eq_of_forall_not_int (h : ∀ a ∈ goals, ¬ p.int a) :
    (p.agree copy s goals).state = s := by
  rw [agree_state, agree_interacted, List.filter_eq_nil_iff.mpr]
  · rfl
  · exact fun a ha hi ↦ h a (mem_of_mem_inspectedList ha) (of_decide_eq_true hi)

/-! ### Inspection within a domain

A domain cut after the first goal of some class is what a probe satisfied by that class inspects.
Agree confined to such a domain is Agree over the whole domain by a probe that the class also
satisfies. -/

theorem agree_inspectedList_interacted (q : Probe α) :
    (p.agree copy s (q.inspectedList goals)).interacted =
      ((⟨p.int, (p ⊔ q).sat⟩ : Probe α).agree copy s goals).interacted := by
  rw [agree_interacted, agree_interacted, inspectedList_inspectedList]
  rfl

/-- Agree confined to the goals `q` inspects leaves the state that Agree over all the goals leaves
for the probe that the goals satisfying `q` satisfy as well, without interacting on that
account. -/
theorem agree_inspectedList_state (q : Probe α) :
    (p.agree copy s (q.inspectedList goals)).state =
      ((⟨p.int, (p ⊔ q).sat⟩ : Probe α).agree copy s goals).state := by
  rw [agree_state, agree_state, agree_inspectedList_interacted]

/-! ### Models of obligatoriness

On the obligatory-operations model a probe ends a derivation in the state Agree leaves, whether
or not a goal interacted with it. The two rival models of [preminger-2014] say which final states
`v` a derivation may end in. -/

/-- The derivational time-bombs model: Agree applies freely, so that a probe ends in its initial
state or in the state Agree leaves, and a probe that ends in its initial state crashes the
derivation, as an unvalued feature does for [chomsky-2000]. -/
def TimeBomb (p : Probe α) (copy : α → σ → σ) (s : σ) (goals : List α) (v : σ) : Prop :=
  (v = s ∨ v = (p.agree copy s goals).state) ∧ v ≠ s

/-- The violable-constraints model with the one constraint that a probe change state: of the two
candidates, the probe ends in one that violates the constraint least. -/
def HaveAgr (p : Probe α) (copy : α → σ → σ) (s : σ) (goals : List α) (v : σ) : Prop :=
  (v = s ∨ v = (p.agree copy s goals).state) ∧ (v = s → (p.agree copy s goals).state = s)

/-- The unranked constraint admits exactly the state the obligatory operation leaves. -/
theorem haveAgr_iff {v : σ} : p.HaveAgr copy s goals v ↔ v = (p.agree copy s goals).state := by
  constructor
  · rintro ⟨h | h, h'⟩
    exacts [h ▸ (h' h).symm, h]
  · rintro rfl
    exact ⟨.inr rfl, id⟩

/-- The time-bombs model admits the state the obligatory operation leaves exactly when Agree
changed the state. -/
theorem timeBomb_iff {v : σ} :
    p.TimeBomb copy s goals v ↔
      v = (p.agree copy s goals).state ∧ (p.agree copy s goals).state ≠ s := by
  constructor
  · rintro ⟨h | h, hv⟩
    exacts [absurd h hv, ⟨h, h ▸ hv⟩]
  · rintro ⟨rfl, hv⟩
    exact ⟨.inr rfl, hv⟩

/-- Where no goal interacts with the probe, the time-bombs model admits no final state, while the
obligatory operation leaves the initial one. -/
theorem not_timeBomb_of_forall_not_int {v : σ} (h : ∀ a ∈ goals, ¬ p.int a) :
    ¬ p.TimeBomb copy s goals v :=
  fun hv ↦ (timeBomb_iff.1 hv).2 (agree_state_eq_of_forall_not_int h)

theorem inspectedList_filter_int_eq_goal (h : ∀ a, p.int a → p.sat a) :
    (p.inspectedList goals).filter (p.int ·) = (p.goal goals).toList := by
  rw [inspectedList, List.filter_append, List.filter_eq_nil_iff.mpr, List.nil_append]
  · cases hs : p.search goals with
    | none => simp [goal, hs]
    | some a =>
      by_cases hi : p.int a <;> simp [goal, hs, hi, Option.filter_some]
  · intro a ha hi
    exact absurd (h a (of_decide_eq_true hi)) (by simpa using List.mem_takeWhile_imp ha)

/-- When every interacting goal satisfies the probe, the only goal flagged as interacting is the
goal of the probe. -/
theorem agree_interacted_eq_goal (h : ∀ a, p.int a → p.sat a) :
    (p.agree copy s goals).interacted = (p.goal goals).toList := by
  rw [agree_interacted, inspectedList_filter_int_eq_goal h]

/-- A probe that interacts with exactly the goals that satisfy it copies once, from the goal its
search finds. -/
theorem agree_state_eq_elim (h : ∀ a, p.int a ↔ p.sat a) :
    (p.agree copy s goals).state = (p.search goals).elim s fun a ↦ copy a s := by
  rw [agree_state, agree_interacted_eq_goal fun a ha ↦ (h a).1 ha,
    goal_eq_search_of_int fun a ha ↦ (h a).2 ha]
  cases p.search goals <;> rfl

theorem relativized_agree_interacted (f : α → Prop) [DecidablePred f] :
    ((relativized f).agree copy s goals).interacted = ((relativized f).search goals).toList := by
  rw [agree_interacted_eq_goal (fun _ h ↦ h), relativized_goal]

/-- An insatiable probe flags every interacting goal, Multiple Agree ([hiraiwa-2001]). -/
theorem insatiable_agree_interacted (f : α → Prop) [DecidablePred f] :
    ((insatiable f).agree copy s goals).interacted = goals.filter (f ·) := by
  rw [agree_interacted, inspectedList, List.takeWhile_eq_self_iff.mpr (by simp),
    search_eq_none_iff.mpr (by simp [insatiable])]
  simp [insatiable]

/-- When copying joins the state with what each goal contributes, Agree joins the initial state
with the contributions of the goals it flags. -/
theorem agree_sup_state [SemilatticeSup σ] [OrderBot σ] [DecidableEq α] (δ : α → σ) :
    (p.agree (fun a s ↦ s ⊔ δ a) s goals).state =
      s ⊔ ((p.inspectedList goals).filter (p.int ·)).toFinset.sup δ := by
  rw [agree_state, agree_interacted]
  generalize (p.inspectedList goals).filter (p.int ·) = l
  induction l generalizing s with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sup_insert, sup_assoc]

/-! ### Agree over a list of goals -/

/-- Agree when the state is the list of goals itself: each interacting entry is replaced with `f`
of it. -/
def agreeList (p : Probe α) (f : α → α) (l : List α) : List α :=
  ((p.comap Prod.fst).agree (fun e t ↦ t.set e.2 (f e.1)) l l.zipIdx).state

variable {f : α → α}

private theorem agree_set_zipIdx_succ (q : α) (t l : List α) (n : ℕ) :
    ((p.comap Prod.fst).agree (fun e t ↦ t.set e.2 (f e.1)) (q :: t) (l.zipIdx (n + 1))).state =
      q :: ((p.comap Prod.fst).agree (fun e t ↦ t.set e.2 (f e.1)) t (l.zipIdx n)).state := by
  induction l generalizing n t with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.zipIdx_cons, agree_cons, agree_cons]
    by_cases hs : p.sat a <;> by_cases hi : p.int a <;> simp [hs, hi, ih]

@[simp] theorem agreeList_nil : p.agreeList f [] = [] := rfl

theorem agreeList_cons (a : α) (l : List α) :
    p.agreeList f (a :: l) =
      (if p.int a then f a else a) :: if p.sat a then l else p.agreeList f l := by
  rw [agreeList, List.zipIdx_cons, agree_cons]
  by_cases hs : p.sat a <;> by_cases hi : p.int a <;>
    simp [hs, hi, agreeList, agree_set_zipIdx_succ]

end Probe

end Minimalist
