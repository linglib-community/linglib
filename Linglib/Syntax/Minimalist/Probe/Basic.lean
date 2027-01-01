/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Linglib.Core.Data.List.MinMax
public import Mathlib.Data.List.TakeWhile
public import Mathlib.Order.Concept
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.WellFoundedSet

/-!
# Probes

A *probe* is a pair of conditions on goals, as in Deal's interaction and satisfaction theory of
Agree. A goal *interacts* with the probe if it bears features the probe copies, and *satisfies* it
if it bears features that halt the search. A search over an ordered goal sequence stops at the first
satisfying goal, and the probe Agrees with that goal if it also interacts. A satisfying goal that
does not interact absorbs the probe. A search that finds no goal is failed Agree, tolerated under
Preminger's obligatory-operations model. Probes are ordered by their two conditions.

In a domain whose goals are compared for closeness, a probe *inspects* the goals that have no closer
goal satisfying it. Those of them that satisfy the probe are the closest goals, and a probe that no
goal satisfies inspects the whole domain.

## Main definitions

* `Minimalist.Probe`: an interaction predicate and a satisfaction predicate on goals.
* `Minimalist.Probe.relativized`, `Minimalist.Probe.ofInt`, `Minimalist.Probe.insatiable`,
  `Minimalist.Probe.indiscriminate`: the probes `[INT:F, SAT:F]`, `[INT:F, SAT:⊤]`,
  `[INT:F, SAT:⊥]`, and `[INT:⊤, SAT:⊤]`.
* `Minimalist.Probe.search`, `Minimalist.Probe.goal`: the first satisfying goal, and that goal when
  it interacts, the goal of Agree.
* `Minimalist.Probe.inspected`: the goals of a domain with no closer goal that satisfies the probe,
  where closeness is measured by a key.
* `Minimalist.Probe.inspectedList`: the goals of a list up to and including the first satisfier.
* `Minimalist.Probe.comap`: a probe read through a map into its goals, as a probe on the positions
  of a tree reads the features of the term at each.
* `Minimalist.Probe.comapLatticeHom`: `comap` as a lattice homomorphism.

## Main results

* `Minimalist.Probe.search_eq_some_iff_closest`: locality as list search.
* `Minimalist.Probe.search_isSome`: a search succeeds iff some goal satisfies the probe.
* `Minimalist.Probe.mem_inspected_and_sat_iff`: the inspected goals that satisfy a probe are the
  closest of those that do.
* `Minimalist.Probe.inspected_inspected`: what a probe inspects of the goals another inspects is
  what their join inspects.
* `Minimalist.Probe.inspected_eq_of_mem`, `Minimalist.Probe.subsingleton_inspected_sat`: in a linear
  order a probe inspects the goals up to the one it finds, and finds at most one.
* `Minimalist.Probe.mem_inspectedList_iff`, `Minimalist.Probe.search_eq_some_iff_minimalFor`: on a
  list sorted by closeness, the list operations compute the inspected and the closest goals.

## Implementation notes

* The inspected goals are a part of the domain cut out by a `lowerPolar`, for the relation of not
  being farther than. A probe that stops at the closest goal is the case in which the goals that
  interact also satisfy it, so the closest goal is not taken as primitive.
* Closeness is a key into a preorder, as in `MinimalFor`, since accounts differ in the order. Where
  two goals are not comparable, a probe may find both.
* The list operations are kept for domains that are given as lists, such as the heads of a word.

## References

* [deal-2025a], [deal-2024]
* [bejar-rezac-2003], [preminger-2014], [halpert-2012]
* [chomsky-2000]
-/

@[expose] public section

namespace Minimalist

variable {α : Type*}

/-- A probe over goals of type `α` is an interaction predicate, the goals it copies from, and a
satisfaction predicate, the goals that halt its search ([deal-2025a]). -/
structure Probe (α : Type*) where
  /-- The goal bears features the probe copies. -/
  int : α → Prop
  /-- The goal bears features that halt the probe's search. -/
  sat : α → Prop
  /-- Interaction is decidable, so that Agree runs. -/
  [decInt : DecidablePred int]
  /-- Satisfaction is decidable, so that the search runs. -/
  [decSat : DecidablePred sat]

attribute [instance] Probe.decInt Probe.decSat

namespace Probe

variable (f : α → Prop) [DecidablePred f]

/-- The probe relativized to `f`, which interacts with and is satisfied by the same goals, the
`[INT:F, SAT:F]` probe of [bejar-rezac-2003] and [preminger-2014]. -/
def relativized : Probe α := ⟨f, f⟩

/-- The probe satisfied by every goal and interacting with those that pass `f`: its search stops at
the first goal listed and Agrees with it iff `f` holds of it. With `f` activity, this is
[chomsky-2000]'s Agree with a goal "both local and active", an inactive goal blocking Agree with an
active one below it as in the defective intervention of (42), only over a list of goals that match
the probe, since a listed goal that does not match would stop the search too. -/
def ofInt : Probe α := ⟨f, fun _ ↦ True⟩

/-- The insatiable probe interacting with `f`, which no goal halts, so that it copies from every
`f`-goal in its domain, Multiple Agree ([deal-2025a]). -/
def insatiable : Probe α := ⟨f, fun _ ↦ False⟩

/-- The indiscriminate probe, which every goal satisfies and interacts with, so that bare
minimality delivers the closest goal ([halpert-2012]'s L⁰). -/
def indiscriminate : Probe α := relativized fun _ ↦ True

@[simp] theorem relativized_int : (relativized f).int = f := rfl
@[simp] theorem relativized_sat : (relativized f).sat = f := rfl
@[simp] theorem ofInt_int : (ofInt f).int = f := rfl
@[simp] theorem ofInt_sat (a : α) : (ofInt f).sat a := trivial
@[simp] theorem insatiable_int : (insatiable f).int = f := rfl
@[simp] theorem insatiable_sat (a : α) : ¬ (insatiable f).sat a := id
@[simp] theorem indiscriminate_int (a : α) : (indiscriminate : Probe α).int a := trivial
@[simp] theorem indiscriminate_sat (a : α) : (indiscriminate : Probe α).sat a := trivial

/-- The probe on `β` that reads each goal through `f`. -/
def comap {β : Type*} (f : β → α) (p : Probe α) : Probe β :=
  ⟨fun b ↦ p.int (f b), fun b ↦ p.sat (f b)⟩

@[simp] theorem comap_int {β : Type*} (f : β → α) (p : Probe α) (b : β) :
    (p.comap f).int b ↔ p.int (f b) := .rfl

@[simp] theorem comap_sat {β : Type*} (f : β → α) (p : Probe α) (b : β) :
    (p.comap f).sat b ↔ p.sat (f b) := .rfl

/-! ### The order on probes -/

@[ext]
theorem ext {p q : Probe α} (hi : ∀ a, p.int a ↔ q.int a) (hs : ∀ a, p.sat a ↔ q.sat a) :
    p = q := by
  rcases p with @⟨pi, ps, dpi, dps⟩
  rcases q with @⟨qi, qs, dqi, dqs⟩
  obtain rfl : pi = qi := funext fun a ↦ propext (hi a)
  obtain rfl : ps = qs := funext fun a ↦ propext (hs a)
  obtain rfl : dpi = dqi := Subsingleton.elim _ _
  obtain rfl : dps = dqs := Subsingleton.elim _ _
  rfl

/-- Probes are ordered by their conditions: a smaller probe interacts with fewer goals and is
satisfied by fewer. -/
instance : PartialOrder (Probe α) where
  le p q := (∀ a, p.int a → q.int a) ∧ ∀ a, p.sat a → q.sat a
  le_refl _ := ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun a h ↦ h₂.1 a (h₁.1 a h), fun a h ↦ h₂.2 a (h₁.2 a h)⟩
  le_antisymm _ _ h₁ h₂ := ext (fun a ↦ ⟨h₁.1 a, h₂.1 a⟩) fun a ↦ ⟨h₁.2 a, h₂.2 a⟩

theorem le_def {p q : Probe α} :
    p ≤ q ↔ (∀ a, p.int a → q.int a) ∧ ∀ a, p.sat a → q.sat a :=
  .rfl

/-- The join of two probes interacts with and is satisfied by the goals of either, and their meet
by the goals of both. -/
instance : Lattice (Probe α) where
  sup p q := ⟨fun a ↦ p.int a ∨ q.int a, fun a ↦ p.sat a ∨ q.sat a⟩
  le_sup_left _ _ := ⟨fun _ ↦ .inl, fun _ ↦ .inl⟩
  le_sup_right _ _ := ⟨fun _ ↦ .inr, fun _ ↦ .inr⟩
  sup_le _ _ _ h₁ h₂ := ⟨fun a h ↦ h.elim (h₁.1 a) (h₂.1 a), fun a h ↦ h.elim (h₁.2 a) (h₂.2 a)⟩
  inf p q := ⟨fun a ↦ p.int a ∧ q.int a, fun a ↦ p.sat a ∧ q.sat a⟩
  inf_le_left _ _ := ⟨fun _ ↦ And.left, fun _ ↦ And.left⟩
  inf_le_right _ _ := ⟨fun _ ↦ And.right, fun _ ↦ And.right⟩
  le_inf _ _ _ h₁ h₂ := ⟨fun a h ↦ ⟨h₁.1 a h, h₂.1 a h⟩, fun a h ↦ ⟨h₁.2 a h, h₂.2 a h⟩⟩

@[simp] theorem sup_int (p q : Probe α) (a : α) : (p ⊔ q).int a ↔ p.int a ∨ q.int a := .rfl
@[simp] theorem sup_sat (p q : Probe α) (a : α) : (p ⊔ q).sat a ↔ p.sat a ∨ q.sat a := .rfl
@[simp] theorem inf_int (p q : Probe α) (a : α) : (p ⊓ q).int a ↔ p.int a ∧ q.int a := .rfl
@[simp] theorem inf_sat (p q : Probe α) (a : α) : (p ⊓ q).sat a ↔ p.sat a ∧ q.sat a := .rfl

theorem relativized_le_relativized {f g : α → Prop} [DecidablePred f] [DecidablePred g] :
    relativized f ≤ relativized g ↔ ∀ a, f a → g a :=
  and_self_iff

@[simp] theorem comap_id (p : Probe α) : p.comap id = p := ext (fun _ ↦ .rfl) fun _ ↦ .rfl

theorem comap_comap {β γ : Type*} (f : γ → β) (g : β → α) (p : Probe α) :
    (p.comap g).comap f = p.comap (g ∘ f) :=
  ext (fun _ ↦ .rfl) fun _ ↦ .rfl

/-- Reading goals through a map, as a lattice homomorphism of probes. -/
def comapLatticeHom {β : Type*} (f : β → α) : LatticeHom (Probe α) (Probe β) where
  toFun := comap f
  map_sup' _ _ := ext (fun _ ↦ .rfl) fun _ ↦ .rfl
  map_inf' _ _ := ext (fun _ ↦ .rfl) fun _ ↦ .rfl

@[simp] theorem comapLatticeHom_apply {β : Type*} (f : β → α) (p : Probe α) :
    comapLatticeHom f p = p.comap f :=
  rfl

/-! ### Search -/

/-- The goal a probe finds in an ordered goal sequence, the first goal that satisfies it. -/
def search (p : Probe α) (goals : List α) : Option α :=
  goals.find? (p.sat ·)

/-- The goal of Agree, the found goal if it interacts with the probe. A satisfying goal that does
not interact absorbs the probe. -/
def goal (p : Probe α) (goals : List α) : Option α :=
  (p.search goals).filter (p.int ·)

variable {p : Probe α} {goals : List α}

@[simp]
theorem search_eq_none_iff : p.search goals = none ↔ ∀ a ∈ goals, ¬ p.sat a := by
  simp [search, List.find?_eq_none]

theorem mem_of_search_eq_some {a : α} (h : p.search goals = some a) : a ∈ goals :=
  List.mem_of_find?_eq_some h

theorem sat_of_search_eq_some {a : α} (h : p.search goals = some a) : p.sat a := by
  simpa using List.find?_some h

theorem search_pair_of_imp {a b : α} (h : p.sat b → p.sat a) :
    p.search [a, b] = if p.sat a then some a else none := by
  by_cases ha : p.sat a <;> by_cases hb : p.sat b <;> simp_all [search]

theorem goal_eq_some_iff {a : α} :
    p.goal goals = some a ↔ p.search goals = some a ∧ p.int a := by
  simp [goal, Option.filter_eq_some_iff]

@[simp] theorem ofInt_search : (ofInt f).search goals = goals.head? := by
  cases goals <;> rfl

theorem ofInt_goal_eq_some_iff {a : α} :
    (ofInt f).goal goals = some a ↔ goals.head? = some a ∧ f a := by
  rw [goal_eq_some_iff, ofInt_search]; rfl

theorem goal_eq_none_of_not_int {a : α} (h : p.search goals = some a) (ha : ¬ p.int a) :
    p.goal goals = none := by
  simp [goal, h, ha]

@[simp] theorem search_nil : p.search [] = none := rfl

/-- Search commutes with a map of goals that carries satisfaction to satisfaction. -/
theorem search_map {β : Type*} {q : Probe β} (g : α → β) (h : ∀ a ∈ goals, q.sat (g a) ↔ p.sat a) :
    q.search (goals.map g) = (p.search goals).map g := by
  induction goals with
  | nil => rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    simp only [search] at hl ⊢
    by_cases hs : p.sat a <;> simp [hs, ha, hl]

theorem goal_le_search {a : α} (h : p.goal goals = some a) : p.search goals = some a :=
  (goal_eq_some_iff.mp h).1

theorem goal_eq_search_of_int (h : ∀ a, p.sat a → p.int a) :
    p.goal goals = p.search goals := by
  rw [goal]
  cases hs : p.search goals with
  | none => rfl
  | some a => simp [h a (sat_of_search_eq_some hs)]

theorem relativized_goal :
    (relativized f).goal goals = (relativized f).search goals :=
  goal_eq_search_of_int fun _ h ↦ h

theorem goal_eq_none_iff : p.goal goals = none ↔ ¬ ∃ a, p.search goals = some a ∧ p.int a := by
  simp only [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists, goal_eq_some_iff]

/-- Locality as list search. The probe finds `a` iff `a` satisfies it and every earlier goal
does not, so that nothing intervenes. -/
theorem search_eq_some_iff_closest {a : α} :
    p.search goals = some a ↔
      p.sat a ∧ ∃ l₁ l₂, goals = l₁ ++ a :: l₂ ∧ ∀ b ∈ l₁, ¬ p.sat b := by
  simp [search, List.find?_eq_some_iff_append]

/-! ### Success -/

/-- A probe finds a goal iff some goal satisfies it. -/
@[simp]
theorem search_isSome : (p.search goals).isSome ↔ ∃ a ∈ goals, p.sat a := by
  simp [search, List.find?_isSome]

theorem search_isSome_mono {q : Probe α} (h : ∀ a ∈ goals, p.sat a → q.sat a)
    (hp : (p.search goals).isSome) : (q.search goals).isSome := by
  obtain ⟨a, ha, hva⟩ := search_isSome.1 hp
  exact search_isSome.2 ⟨a, ha, h a ha hva⟩

/-! ### The goals a probe inspects -/

section Inspected

variable {β : Type*} [Preorder β] {k : α → β} {D : Set α} {a b : α}

/-- The goals in a domain `D` that a probe inspects, when closeness is measured by the key `k`:
those with no goal strictly closer that satisfies the probe. -/
def inspected (p : Probe α) (k : α → β) (D : Set α) : Set α :=
  D ∩ lowerPolar (fun a b ↦ ¬ k b < k a) {b ∈ D | p.sat b}

theorem mem_inspected_iff :
    a ∈ p.inspected k D ↔ a ∈ D ∧ ∀ b ∈ D, p.sat b → ¬ k b < k a :=
  and_congr_right fun _ ↦ ⟨fun h _ hb hs ↦ h ⟨hb, hs⟩, fun h _ hb ↦ h _ hb.1 hb.2⟩

theorem inspected_subset : p.inspected k D ⊆ D := Set.inter_subset_left

/-- A goal at least as close as an inspected one is inspected. -/
theorem mem_inspected_of_le (ha : a ∈ p.inspected k D) (hb : b ∈ D) (h : k b ≤ k a) :
    b ∈ p.inspected k D :=
  mem_inspected_iff.2 ⟨hb, fun c hc hs hlt ↦ (mem_inspected_iff.1 ha).2 c hc hs (hlt.trans_le h)⟩

/-- The more goals satisfy a probe, the fewer it inspects. -/
theorem inspected_anti (k : α → β) (D : Set α) : Antitone fun p : Probe α ↦ p.inspected k D :=
  fun _ _ h ↦ Set.inter_subset_inter_right _ <|
    lowerPolar_anti _ fun _ hb ↦ ⟨hb.1, h.2 _ hb.2⟩

/-- The finer the order of closeness, the fewer goals a probe inspects. -/
theorem inspected_subset_inspected {γ : Type*} [Preorder γ] {l : α → γ}
    (h : ∀ a ∈ D, ∀ b ∈ D, k b < k a → l b < l a) : p.inspected l D ⊆ p.inspected k D := by
  intro a ha
  rw [mem_inspected_iff] at ha ⊢
  exact ⟨ha.1, fun b hb hs hlt ↦ ha.2 b hb hs (h a ha.1 b hb hlt)⟩

/-- In a part of the domain that contains every goal closer than one of its own, a probe inspects
what it inspects of the whole. -/
theorem inspected_eq_inter {E : Set α} (hE : E ⊆ D) (h : ∀ a ∈ E, ∀ b ∈ D, k b < k a → b ∈ E) :
    p.inspected k E = E ∩ p.inspected k D := by
  ext a
  simp only [Set.mem_inter_iff, mem_inspected_iff]
  exact ⟨fun ⟨ha, hs⟩ ↦ ⟨ha, hE ha, fun b hb hsb hlt ↦ hs b (h a ha b hb hlt) hsb hlt⟩,
    fun ⟨ha, _, hs⟩ ↦ ⟨ha, fun b hb ↦ hs b (hE hb)⟩⟩

/-- What one probe inspects of the goals that another inspects is what their join inspects. -/
theorem inspected_inspected (p q : Probe α) (k : α → β) (D : Set α) :
    p.inspected k (q.inspected k D) = (p ⊔ q).inspected k D := by
  ext a
  simp only [mem_inspected_iff, sup_sat]
  constructor
  · rintro ⟨⟨ha, hq⟩, hp⟩
    refine ⟨ha, fun b hb hs hlt ↦ hs.elim (fun h ↦ hp b ⟨hb, fun c hc hsc hcb ↦ ?_⟩ h hlt)
      fun h ↦ hq b hb h hlt⟩
    exact hq c hc hsc (hcb.trans hlt)
  · exact fun ⟨ha, h⟩ ↦ ⟨⟨ha, fun b hb hs ↦ h b hb (.inr hs)⟩, fun b hb hs ↦ h b hb.1 (.inl hs)⟩

/-- The inspected goals that satisfy a probe are the closest of those that satisfy it. -/
theorem mem_inspected_and_sat_iff :
    a ∈ p.inspected k D ∧ p.sat a ↔ MinimalFor (fun b ↦ b ∈ D ∧ p.sat b) k a := by
  rw [mem_inspected_iff, minimalFor_iff_forall_lt, and_right_comm]
  exact and_congr_right fun _ ↦
    ⟨fun h _ hlt hb ↦ h _ hb.1 hb.2 hlt, fun h _ hb hs hlt ↦ h hlt ⟨hb, hs⟩⟩

/-- A probe that no goal satisfies inspects its whole domain. -/
@[simp] theorem insatiable_inspected : (insatiable f).inspected k D = D := by
  ext; simp [mem_inspected_iff]

/-- A probe that every goal satisfies inspects the closest goals. -/
theorem mem_inspected_ofInt_iff :
    a ∈ (ofInt f).inspected k D ↔ MinimalFor (· ∈ D) k a := by
  simpa using mem_inspected_and_sat_iff (p := ofInt f) (k := k) (D := D) (a := a)

/-- Where the goals that satisfy a probe are well-quasi-ordered by closeness, as when there are
finitely many, it finds one if there is one. -/
theorem exists_mem_inspected_sat_iff (h : (k '' {b ∈ D | p.sat b}).IsPWO) :
    (∃ a ∈ p.inspected k D, p.sat a) ↔ ∃ a ∈ D, p.sat a :=
  ⟨fun ⟨a, ha, hs⟩ ↦ ⟨a, inspected_subset ha, hs⟩, fun ⟨a, ha⟩ ↦
    (h.exists_minimalFor k _ ⟨a, ha⟩).imp fun _ hb ↦ mem_inspected_and_sat_iff.2 hb⟩

end Inspected

section LinearOrder

variable {β : Type*} [LinearOrder β] {k : α → β} {D : Set α} {a : α}

/-- In a linear order, a probe that finds `a` inspects the goals at least as close as `a`. -/
theorem inspected_eq_of_mem (ha : a ∈ p.inspected k D) (hs : p.sat a) :
    p.inspected k D = {b ∈ D | k b ≤ k a} :=
  Set.Subset.antisymm
    (fun _ hb ↦ ⟨inspected_subset hb,
      not_lt.1 ((mem_inspected_iff.1 hb).2 a (inspected_subset ha) hs)⟩)
    fun _ hb ↦ mem_inspected_of_le ha hb.1 hb.2

/-- In a linear order, a probe finds at most one goal. -/
theorem subsingleton_inspected_sat (hk : Set.InjOn k D) :
    {a ∈ p.inspected k D | p.sat a}.Subsingleton := fun _ ha _ hb ↦
  hk (inspected_subset ha.1) (inspected_subset hb.1) <| le_antisymm
    (inspected_eq_of_mem hb.1 hb.2 ▸ ha.1).2 (inspected_eq_of_mem ha.1 ha.2 ▸ hb.1).2

end LinearOrder

/-! ### Inspection of a list -/

/-- The goals of a list that a probe inspects, those before the first satisfying goal together with
it. -/
def inspectedList (p : Probe α) (goals : List α) : List α :=
  goals.takeWhile (¬ p.sat ·) ++ (p.search goals).toList

theorem mem_of_mem_inspectedList {a : α} (ha : a ∈ p.inspectedList goals) : a ∈ goals := by
  rcases List.mem_append.mp ha with h | h
  · exact List.takeWhile_subset _ h
  · cases hs : p.search goals with
    | none => simp [hs] at h
    | some b =>
      simp only [hs, Option.toList_some, List.mem_singleton] at h
      exact h ▸ mem_of_search_eq_some hs

@[simp] theorem inspectedList_nil : p.inspectedList [] = [] := rfl

theorem inspectedList_cons (a : α) (l : List α) :
    p.inspectedList (a :: l) = if p.sat a then [a] else a :: p.inspectedList l := by
  by_cases h : p.sat a <;> simp [inspectedList, search, h]

/-- The goals a probe inspects are an initial stretch of its goals. -/
theorem inspectedList_prefix (p : Probe α) (l : List α) : p.inspectedList l <+: l := by
  induction l with
  | nil => exact List.prefix_rfl
  | cons a l ih =>
    rw [inspectedList_cons]
    split_ifs
    · exact List.prefix_cons_iff.2 (.inr ⟨[], rfl, List.nil_prefix⟩)
    · exact List.prefix_cons_iff.2 (.inr ⟨_, rfl, ih⟩)

/-- What one probe inspects of the goals another inspects is what their join inspects: the goals up
to the first that satisfies either. -/
theorem inspectedList_inspectedList (p q : Probe α) (l : List α) :
    p.inspectedList (q.inspectedList l) = (p ⊔ q).inspectedList l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hq : q.sat a <;> by_cases hp : p.sat a <;> simp [inspectedList_cons, hq, hp, ih]

/-- On a list sorted by closeness, the inspected goals are those inspected in the set of its
entries. -/
theorem mem_inspectedList_iff {β : Type*} [Preorder β] {k : α → β}
    (h : goals.Pairwise fun a b ↦ k a < k b) {a : α} :
    a ∈ p.inspectedList goals ↔ a ∈ p.inspected k {b | b ∈ goals} := by
  rw [mem_inspected_iff]
  change _ ↔ a ∈ goals ∧ ∀ b ∈ goals, p.sat b → ¬ k b < k a
  induction goals with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.1 h
    rw [inspectedList_cons]
    split_ifs with hs
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
      refine ⟨?_, fun ⟨ha, hlt, _⟩ ↦ ha.resolve_right fun ha ↦ hlt hs (hx a ha)⟩
      rintro rfl
      exact ⟨.inl rfl, fun _ ↦ lt_irrefl _, fun b hb _ ↦ (hx b hb).not_gt⟩
    · simp only [List.mem_cons, forall_eq_or_imp, ih hl]
      refine ⟨?_, fun ⟨ha, _, h⟩ ↦ ha.imp_right fun ha ↦ ⟨ha, h⟩⟩
      rintro (rfl | ⟨ha, h⟩)
      · exact ⟨.inl rfl, fun _ ↦ lt_irrefl _, fun b hb _ ↦ (hx b hb).not_gt⟩
      · exact ⟨.inr ha, fun h ↦ (hs h).elim, h⟩

/-- On a list sorted by closeness, the goal found is the closest of those that satisfy the
probe. -/
theorem search_eq_some_iff_minimalFor {β : Type*} [Preorder β] {k : α → β}
    (h : goals.Pairwise fun a b ↦ k a < k b) {a : α} :
    p.search goals = some a ↔ MinimalFor (fun b ↦ b ∈ goals ∧ p.sat b) k a :=
  List.find?_eq_some_iff_minimalFor h

end Probe

end Minimalist
