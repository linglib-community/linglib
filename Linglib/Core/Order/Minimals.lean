module

public import Linglib.Core.Order.OfLowerSets.Defs
public import Linglib.Core.Order.PreorderLattice
public import Mathlib.Order.Concept
public import Mathlib.Order.Minimal
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Preorder.Finite

/-!
# Minimal elements under a preorder given as a term

The *minimal elements* `Preorder.minimals p s` of a set `s` are taken under a preorder `p` that is
passed as a term and not found by instance resolution. Mathlib's `Minimal` reads the order from the
`LE` instance of the type, which does not fit a setting where many preorders on one type are in
play, as with the orderings of worlds in the semantics of modals and conditionals.

## Main definitions

* `Preorder.minimals`: the minimal elements of a set under a preorder.

## Main results

* `Preorder.exists_le_mem_minimals`: under a well-founded strict order every element of a set lies
  above a minimal one.
* `Preorder.minimals_eq_of_forall_le`: the minimal elements of a set with a least element are the
  elements below that one.
* `Preorder.minimals_ofLowerSets`: under the ordering a family of sets induces, the minimal elements
  of `s` are those in every member of the family, when there are any.
* `Preorder.mem_minimals_iff_forall_le`: under a total preorder the minimal elements are the least
  elements.
* `Preorder.eq_of_minimals_eq`: the minimal elements of the sets determine a total preorder.
* `Preorder.mem_minimals_lift`: under the pullback of a linear order along a map they are the
  elements of least value.

## Implementation notes

The definition unfolds to `Minimal` for the membership predicate, so its lemmas apply after
`letI := p`.

`Preorder.lift_le_iff` and `Preorder.lift_lt_iff` are not simp lemmas: a subtype is ordered by
`Preorder.lift Subtype.val`, so they would rewrite every subtype comparison to its coercion and loop
against `Subtype.coe_le_coe`. Mathlib has no decidability instance for `Minimal`; the one here
decides it on a finite type with decidable order and predicate.
-/

@[expose] public section

/-- When the value of `f` at `j` is least, the points of minimal value are those whose value lies
below it. -/
theorem minimalFor_iff_of_forall_le {ι α : Type*} [Preorder α] {P : ι → Prop} {f : ι → α} {i j : ι}
    (hj : P j) (h : ∀ k, P k → f j ≤ f k) : MinimalFor P f i ↔ P i ∧ f i ≤ f j :=
  ⟨fun hi ↦ ⟨hi.1, hi.2 hj (h i hi.1)⟩, fun ⟨hi, hij⟩ ↦ ⟨hi, fun k hk _ ↦ hij.trans (h k hk)⟩⟩

open scoped Preorder

namespace Preorder

variable {α : Type*} {p : Preorder α} {s t : Set α} {a : α}

/-- The minimal elements of `s` under the preorder `p`. -/
def minimals (p : Preorder α) (s : Set α) : Set α := {a | @Minimal α p.toLE (· ∈ s) a}

theorem mem_minimals_iff : a ∈ p.minimals s ↔ a ∈ s ∧ ∀ ⦃b⦄, b ∈ s → p.le b a → p.le a b :=
  Iff.rfl

theorem minimals_subset (p : Preorder α) (s : Set α) : p.minimals s ⊆ s := fun _ h ↦ h.1

@[simp] theorem minimals_empty (p : Preorder α) : p.minimals ∅ = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ h.1

/-- A minimal element of a union is a minimal element of one of its parts. -/
theorem minimals_union_subset : p.minimals (s ∪ t) ⊆ p.minimals s ∪ p.minimals t :=
  fun _ ha ↦ ha.1.imp (Minimal.mono ha fun _ ↦ .inl) (Minimal.mono ha fun _ ↦ .inr)

/-- An element minimal in a set is minimal in any subset that contains it. -/
theorem mem_minimals_of_subset (h : s ⊆ t) (ha : a ∈ p.minimals t) (has : a ∈ s) :
    a ∈ p.minimals s :=
  Minimal.mono ha (fun _ hb ↦ h hb) has

/-- Two preorders that agree on a set have the same minimal elements of it. -/
theorem minimals_congr {q : Preorder α} (h : ∀ a ∈ s, ∀ b ∈ s, p.le a b ↔ q.le a b) :
    p.minimals s = q.minimals s :=
  Set.ext fun a ↦
    ⟨fun ha ↦ ⟨ha.1, fun b hb hba ↦ (h a ha.1 b hb).1 (ha.2 hb ((h b hb a ha.1).2 hba))⟩,
      fun ha ↦ ⟨ha.1, fun b hb hba ↦ (h a ha.1 b hb).2 (ha.2 hb ((h b hb a ha.1).1 hba))⟩⟩

/-- The minimal elements of a set depend only on the strict order. -/
theorem minimals_eq_of_lt_iff {q : Preorder α} (h : ∀ a b, p.lt a b ↔ q.lt a b) :
    p.minimals s = q.minimals s :=
  Set.ext fun _ ↦ (@minimal_iff_forall_lt α _ _ p).trans <| by
    simp only [h]; exact (@minimal_iff_forall_lt α _ _ q).symm

/-- Under the preorder that relates every two elements, every element of a set is minimal. -/
@[simp] theorem minimals_top (s : Set α) : (⊤ : Preorder α).minimals s = s :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ _ ↦ trivial⟩⟩

/-- The minimal elements of a set with a least element are the elements below that one. -/
theorem minimals_eq_of_forall_le {b : α} (hb : b ∈ s) (h : ∀ a ∈ s, p.le b a) :
    p.minimals s = {a ∈ s | p.le a b} :=
  Set.ext fun _ ↦ minimalFor_iff_of_forall_le (f := id) hb h

/-- Under the ordering a family `A` of sets induces, the minimal elements of `s` are those in every
member of `A`, when there are any. -/
theorem minimals_ofLowerSets {A : Set (Set α)} (h : (s ∩ ⋂₀ A).Nonempty) :
    (≤[A]).minimals s = s ∩ ⋂₀ A :=
  let ⟨_, hb, hbA⟩ := h
  (minimals_eq_of_forall_le hb fun a _ ↦ ofLowerSets_le_of_mem_sInter hbA a).trans <|
    Set.ext fun _ ↦ and_congr_right' (mem_sInter_iff_ofLowerSets_le hbA).symm

/-- Under a well-founded strict order every element of a set lies above a minimal element of
the set. -/
theorem exists_le_mem_minimals (hp : WellFounded p.lt) (ha : a ∈ s) :
    ∃ b ∈ p.minimals s, p.le b a :=
  letI := p
  haveI : WellFoundedLT α := hp
  let ⟨b, hba, hb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ s) a ha
  ⟨b, hb, hba⟩

/-- Under a well-founded strict order a set has a minimal element exactly when it is
nonempty. -/
theorem minimals_nonempty_iff (hp : WellFounded p.lt) : (p.minimals s).Nonempty ↔ s.Nonempty :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.1⟩, fun ⟨_, ha⟩ ↦ (exists_le_mem_minimals hp ha).imp fun _ h ↦ h.1⟩

/-- Under a well-founded strict order the minimal elements of `s` lie in `t` exactly when every
element of `s` outside `t` lies strictly above an element of `s` in `t`. -/
theorem minimals_subset_iff_forall_exists_lt (hp : WellFounded p.lt) :
    p.minimals s ⊆ t ↔ ∀ a ∈ s, a ∉ t → ∃ b ∈ s, b ∈ t ∧ p.lt b a := by
  refine ⟨fun h a ha hat ↦ ?_, fun h a ha ↦ by_contra fun hat ↦ ?_⟩
  · obtain ⟨b, hb, hba⟩ := exists_le_mem_minimals hp ha
    refine ⟨b, hb.1, h hb, (p.lt_iff_le_not_ge _ _).2 ⟨hba, fun hab ↦ hat (h ⟨ha, fun c hc hca ↦
      p.le_trans _ _ _ hab (hb.2 hc (p.le_trans _ _ _ hca hab))⟩)⟩⟩
  · obtain ⟨b, hb, -, hlt⟩ := h a ha.1 hat
    have hlt' := (p.lt_iff_le_not_ge _ _).1 hlt
    exact hlt'.2 (ha.2 hb hlt'.1)

/-- Under a total preorder `a < b` exactly when `b ≤ a` fails. -/
theorem lt_iff_not_ge [Std.Total p.le] {b : α} : p.lt a b ↔ ¬ p.le b a :=
  (p.lt_iff_le_not_ge a b).trans (and_iff_right_of_imp fun h ↦ (total_of p.le a b).resolve_right h)

/-- Under a total preorder the minimal elements of a set are its least elements. -/
theorem mem_minimals_iff_forall_le [Std.Total p.le] :
    a ∈ p.minimals s ↔ a ∈ s ∧ ∀ b ∈ s, p.le a b :=
  letI := p
  haveI : Std.Total fun x y : α ↦ y ≤ x := ⟨fun a b ↦ total_of p.le b a⟩
  (Std.Total.directedOn s).minimal_iff_isLeast

/-- Under a total antisymmetric preorder a set has at most one minimal element. -/
theorem minimals_subsingleton [Std.Total p.le] [Std.Antisymm p.le] :
    (p.minimals s).Subsingleton := fun _ has _ hbs ↦
  letI : PartialOrder α := { p with le_antisymm := fun _ _ ↦ antisymm_of p.le }
  IsLeast.unique (mem_minimals_iff_forall_le.1 has) (mem_minimals_iff_forall_le.1 hbs)

/-- Under a total preorder, two sets that have minimal elements when nonempty and whose minimal
elements each lie in the other have the same minimal elements. -/
theorem minimals_eq_of_subset_of_subset [Std.Total p.le] (hs : s.Nonempty → (p.minimals s).Nonempty)
    (ht : t.Nonempty → (p.minimals t).Nonempty) (hst : p.minimals s ⊆ t) (hts : p.minimals t ⊆ s) :
    p.minimals s = p.minimals t := by
  have key {s t : Set α} (ht : t.Nonempty → (p.minimals t).Nonempty) (hst : p.minimals s ⊆ t)
      (hts : p.minimals t ⊆ s) : p.minimals s ⊆ p.minimals t := fun a ha ↦ by
    obtain ⟨b, hb⟩ := ht ⟨a, hst ha⟩
    have hab := (mem_minimals_iff_forall_le.1 ha).2 b (hts hb)
    exact mem_minimals_iff_forall_le.2 ⟨hst ha, fun c hc ↦
      p.le_trans _ _ _ hab ((mem_minimals_iff_forall_le.1 hb).2 c hc)⟩
  exact subset_antisymm (key ht hst hts) (key hs hts hst)

/-- Under a total preorder, when `s` has a minimal element, the minimal elements of `s` lie in `t`
exactly when some element of `s` in `t` lies strictly below every element of `s` outside `t`. -/
theorem minimals_subset_iff_exists_forall_lt [Std.Total p.le] (hs : (p.minimals s).Nonempty) :
    p.minimals s ⊆ t ↔ ∃ a ∈ s ∩ t, ∀ b ∈ s \ t, p.lt a b := by
  refine ⟨fun h ↦ ?_, fun ⟨a, ⟨has, _⟩, hlt⟩ b hb ↦ by_contra fun hbt ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hs
    rw [mem_minimals_iff_forall_le] at ha
    refine ⟨a, ⟨ha.1, h (mem_minimals_iff_forall_le.2 ha)⟩, fun b hb ↦
      lt_iff_not_ge.2 fun hba ↦ hb.2 (h ?_)⟩
    exact mem_minimals_iff_forall_le.2 ⟨hb.1, fun c hc' ↦ p.le_trans _ _ _ hba (ha.2 c hc')⟩
  · have hlt' := (p.lt_iff_le_not_ge _ _).1 (hlt b ⟨hb.1, hbt⟩)
    exact hlt'.2 (hb.2 has hlt'.1)

/-- Under a total preorder an element is minimal in a pair exactly when it is below the other
element. -/
theorem mem_minimals_pair [Std.Total p.le] {b : α} : a ∈ p.minimals {a, b} ↔ p.le a b := by
  rw [mem_minimals_iff_forall_le]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, true_and, forall_eq_or_imp,
    forall_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨p.le_refl a, h⟩⟩

/-- Under a total preorder, when the minimal elements of `s` meet `t`, the minimal elements of
`s ∩ t` are those of `s` in `t`. -/
theorem minimals_inter_eq [Std.Total p.le] (h : (p.minimals s ∩ t).Nonempty) :
    p.minimals (s ∩ t) = p.minimals s ∩ t := by
  obtain ⟨b, hb, hbt⟩ := h
  rw [mem_minimals_iff_forall_le] at hb
  ext a
  simp only [Set.mem_inter_iff, mem_minimals_iff_forall_le]
  exact ⟨fun ⟨⟨has, hat⟩, ha⟩ ↦ ⟨⟨has, fun c hc ↦ p.le_trans _ _ _ (ha b ⟨hb.1, hbt⟩) (hb.2 c hc)⟩,
      hat⟩, fun ⟨⟨has, ha⟩, hat⟩ ↦ ⟨⟨has, hat⟩, fun c hc ↦ ha c hc.1⟩⟩

/-- A total preorder is determined by its minimal elements. -/
theorem eq_of_minimals_eq {q : Preorder α} [Std.Total p.le] [Std.Total q.le]
    (h : p.minimals = q.minimals) : p = q :=
  Preorder.ext fun a b ↦ by rw [← mem_minimals_pair (p := p), ← mem_minimals_pair (p := q), h]

/-- On a finite type every nonempty set has a minimal element. -/
theorem minimals_nonempty [Finite α] (p : Preorder α) (hs : s.Nonempty) :
    (p.minimals s).Nonempty :=
  let ⟨_, ha⟩ := hs
  let ⟨b, hb, _⟩ := exists_le_mem_minimals (p := p) (letI := p; wellFounded_lt) ha
  ⟨b, hb⟩

/-- Every nonempty finite set has a minimal element. -/
theorem minimals_nonempty_of_finite (p : Preorder α) (hfin : s.Finite) (hs : s.Nonempty) :
    (p.minimals s).Nonempty :=
  letI := p
  hfin.exists_minimal hs

instance [Fintype α] (p : Preorder α) [DecidableRel p.le] (s : Set α) [DecidablePred (· ∈ s)]
    (a : α) : Decidable (a ∈ p.minimals s) :=
  decidable_of_iff (a ∈ s ∧ ∀ b, b ∈ s → p.le b a → p.le a b) Iff.rfl

instance {β : Type*} [Preorder β] [Fintype β] [DecidableLE β] {P : β → Prop}
    [DecidablePred P] (b : β) : Decidable (Minimal P b) :=
  decidable_of_iff (P b ∧ ∀ c, P c → c ≤ b → b ≤ c) Iff.rfl

/-! ### Preorders pulled back along a map -/

section lift

variable {β : Type*} (f : α → β)

-- Not `@[simp]`; see the implementation notes.
theorem lift_le_iff [Preorder β] {a b : α} : (Preorder.lift f).le a b ↔ f a ≤ f b :=
  Iff.rfl

theorem lift_lt_iff [Preorder β] {a b : α} : (Preorder.lift f).lt a b ↔ f a < f b :=
  Iff.rfl

instance [Preorder β] [DecidableLE β] : DecidableRel (Preorder.lift f).le :=
  fun a b ↦ inferInstanceAs (Decidable (f a ≤ f b))

instance [Preorder β] [DecidableLT β] : DecidableRel (Preorder.lift f).lt :=
  fun a b ↦ inferInstanceAs (Decidable (f a < f b))

/-- The pullback of a linear order is total. -/
instance total_lift [LinearOrder β] : Std.Total (Preorder.lift f).le :=
  ⟨fun a b ↦ le_total (f a) (f b)⟩

/-- The pullback of a well-founded order is well-founded. -/
theorem wellFounded_lt_lift [Preorder β] [WellFoundedLT β] : WellFounded (Preorder.lift f).lt :=
  InvImage.wf f wellFounded_lt

/-- The minimal elements under the pullback of a linear order are the elements of least
value. -/
theorem mem_minimals_lift [LinearOrder β] :
    a ∈ (Preorder.lift f).minimals s ↔ a ∈ s ∧ ∀ b ∈ s, f a ≤ f b :=
  mem_minimals_iff_forall_le

end lift

end Preorder
