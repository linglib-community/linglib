module

public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Mathlib.Order.Atoms
public import Mathlib.Order.SupClosed
public import Linglib.Core.Data.Fintype.Order
public import Linglib.Core.Order.SupClosed

/-!
# Algebraic mereology

Algebraic semantics models parthood as a partial order and mereological sum as join. The
reference properties of a region, a set of individuals, are then mathlib predicates: cumulativity
is `SupClosed`, divisiveness `IsLowerSet` and quantization `IsAntichain (· ≤ ·)`, and Link's
closure `*P` is `supClosure`, so a region is quantized and cumulative only if it has at most one
member (`Mereology.qua_and_cum_iff_subsingleton`).

Atoms and counting are stated here on a carrier with a least element `⊥`, as the sets of atoms
of a model are: an atom is `IsAtom`, two individuals overlap when they are not `Disjoint`
(`Mereology.not_disjoint_iff_exists`), and `⊥` is no individual. On a part structure without a
null element an atom is `IsMin` and overlap is `Mereology.Overlap`; `WithBot.bot_covBy_coe` and
`Mereology.overlap_iff_not_disjoint_coe` translate between the two.

## Implementation notes

`supClosure` closes under binary sums, which agrees with closure under sums of arbitrary
nonempty subsets only for finite sums.

## References

* [bylinina-nouwen-2018], [champollion-krifka-2016], [krifka-1989], [krifka-1998],
  [landman-2020], [link-1983]
-/

@[expose] public section

namespace Mereology

variable {α β : Type*}

/-! ### Reference properties

A region is a set of individuals. Cumulative, divisive, and quantized reference are the mathlib
predicates `SupClosed`, `IsLowerSet`, and `IsAntichain (· ≤ ·)` of a region, so hypotheses of
these forms are applied directly: `hC hx hy : x ⊔ y ∈ s`, `hD hle hx : y ∈ s`,
`hQ hx hy hne : ¬ x ≤ y`. -/

/-- A region has divisive reference if every part of a member is a member. -/
abbrev DIV [Preorder α] (s : Set α) : Prop := IsLowerSet s

section PartialOrder

variable [PartialOrder α] {s : Set α}

/-- A region has quantized reference ([krifka-1989]) if no proper part of a member is a
member. -/
abbrev QUA (s : Set α) : Prop := IsAntichain (· ≤ ·) s

theorem qua_of_forall (h : ∀ x y, x ∈ s → y < x → y ∉ s) : QUA s :=
  fun _ ha _ hb hne hle ↦ h _ _ hb (lt_of_le_of_ne hle hne) ha

theorem QUA.preimage [PartialOrder β] {d : α → β} (hd : StrictMono d) {t : Set β}
    (ht : QUA t) : QUA (d ⁻¹' t) :=
  fun _ ha _ hb hab hle ↦ ht ha hb (hd (hle.lt_of_ne hab)).ne (hd (hle.lt_of_ne hab)).le

/-- The `P`-atoms ([krifka-1989]) are the minimal `P`-elements. -/
def atomize (s : Set α) : Set α := {x | Minimal (· ∈ s) x}

@[simp] theorem mem_atomize {s : Set α} {x : α} : x ∈ atomize s ↔ Minimal (· ∈ s) x := Iff.rfl

theorem atomize_subset (s : Set α) : atomize s ⊆ s := fun _ h ↦ h.prop

@[simp] theorem atomize_Ici (a : α) : atomize (Set.Ici a) = {a} :=
  Set.ext fun _ ↦ minimal_ge_iff

/-- Let `d` be strictly monotone on a region `r`, and let every part of `d x` in `t` be the image
of a part of `x` in `r`. Then the minimal elements among those of `r` sent into `t` are those sent
to a minimal element of `t`. -/
theorem atomize_inter_preimage [PartialOrder β] {d : α → β} {r : Set α} {t : Set β}
    (hd : StrictMonoOn d r) (hf : ∀ x ∈ r, ∀ k ∈ t, k ≤ d x → ∃ y ∈ r, y ≤ x ∧ d y = k) :
    atomize (r ∩ d ⁻¹' t) = r ∩ d ⁻¹' atomize t := by
  refine Set.ext fun x ↦ ⟨fun h ↦ ⟨h.1.1, h.1.2, fun k hk hkx ↦ ?_⟩, fun h ↦
    MinimalFor.minimal_of_strictMonoOn (hd.mono Set.inter_subset_left)
      ⟨⟨h.1, h.2.1⟩, fun _ hy ↦ h.2.2 hy.2⟩⟩
  obtain ⟨y, hyr, hyx, rfl⟩ := hf x h.1.1 k hk hkx
  exact hd.monotoneOn h.1.1 hyr (h.2 ⟨hyr, hk⟩ hyx)

/-- Under a strictly monotone map along which parts lift, the minimal elements of the preimage of a
region are the elements sent to a minimal element of the region. -/
theorem atomize_preimage [PartialOrder β] {d : α → β} (hd : StrictMono d)
    (hf : Relation.Fibration (· ≤ ·) (· ≤ ·) d) (t : Set β) :
    atomize (d ⁻¹' t) = d ⁻¹' atomize t := by
  simpa using atomize_inter_preimage (r := .univ) (hd.strictMonoOn _) fun _ _ _ _ h ↦
    let ⟨y, hy, e⟩ := hf h; ⟨y, trivial, hy, e⟩

end PartialOrder

section SemilatticeSup

variable [SemilatticeSup α] {s : Set α}

/-- A region has cumulative reference ([link-1983], [krifka-1989]) if it is closed under sum.
[krifka-1998] also requires two distinct members, and [champollion-krifka-2016] give a form
closed under sums of arbitrary nonempty subsets. -/
abbrev CUM (s : Set α) : Prop := SupClosed s

instance [Fintype α] [DecidablePred (· ∈ s)] : Decidable (CUM s) :=
  decidable_of_iff (∀ x, x ∈ s → ∀ y, y ∈ s → x ⊔ y ∈ s) Iff.rfl

/-- A region is both quantized and cumulative iff it has at most one member: the two parts of a
sum in the region are the sum itself. So a quantized region with two members is not cumulative
([krifka-1989] (T 3)). -/
theorem qua_and_cum_iff_subsingleton : QUA s ∧ CUM s ↔ s.Subsingleton :=
  ⟨fun ⟨hQ, hC⟩ _ hx _ hy ↦
      (hQ.eq hx (hC hx hy) le_sup_left).trans (hQ.eq hy (hC hx hy) le_sup_right).symm,
    fun h ↦ ⟨h.isAntichain _, fun x hx y hy ↦ by rw [h hx hy, sup_idem]; exact hy⟩⟩

/-! ### Algebraic closure

Link's `*P` ([link-1983]), the least region containing `P` and closed under binary sum, is
mathlib's `supClosure`. -/

section OrderBot

variable [OrderBot α]

/-- The full algebraic closure `×P` adds the empty sum `⊥` to `*P`, closing `P` under the sums of
all finite families, the empty one included ([bylinina-nouwen-2018]'s (30)). -/
def fullSupClosure (s : Set α) : Set α := insert ⊥ (supClosure s)

theorem mem_fullSupClosure_iff_exists_sup (s : Set α) (x : α) :
    x ∈ fullSupClosure s ↔ ∃ t : Finset α, ↑t ⊆ s ∧ t.sup id = x := by
  rw [fullSupClosure, Set.mem_insert_iff]
  constructor
  · rintro (rfl | ⟨t, ht, hP, rfl⟩)
    · exact ⟨∅, by simp, Finset.sup_empty⟩
    · exact ⟨t, hP, (Finset.sup'_eq_sup ht id).symm⟩
  · rintro ⟨t, hP, rfl⟩
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact .inl Finset.sup_empty
    · exact .inr ⟨t, ht, hP, Finset.sup'_eq_sup ht id⟩

end OrderBot

end SemilatticeSup

/-! ### Atoms and overlap

The carrier has a null individual `⊥`, as a Boolean algebra does, and the individuals of the
sources are its elements other than `⊥`. An atom is then mathlib's `IsAtom`, and two individuals
overlap when they are not `Disjoint`. -/

section Atoms

variable [PartialOrder α] [OrderBot α] {x y : α}

/-- Two individuals are not disjoint iff they share a part that is not null. -/
theorem not_disjoint_iff_exists : ¬ Disjoint x y ↔ ∃ z, z ≠ ⊥ ∧ z ≤ x ∧ z ≤ y :=
  ⟨fun h ↦ by
      by_contra hz
      exact h fun z hx hy ↦ le_bot_iff.2 (by_contra fun h0 ↦ hz ⟨z, h0, hx, hy⟩),
    fun ⟨_, hz, hx, hy⟩ h ↦ hz (le_bot_iff.1 (h hx hy))⟩

instance (priority := low) [Fintype α] [DecidableEq α] [DecidableLT α] (x : α) :
    Decidable (IsAtom x) :=
  inferInstanceAs (Decidable (x ≠ ⊥ ∧ ∀ b < x, b = ⊥))

theorem not_disjoint_of_le (hx : x ≠ ⊥) (h : x ≤ y) : ¬ Disjoint x y :=
  fun hd ↦ hx (hd.eq_bot_of_le h)

theorem qua_of_isAtom {s : Set α} (h : ∀ ⦃x⦄, x ∈ s → IsAtom x) : QUA s :=
  fun _ ha _ hb hne hle ↦ hne (((h hb).le_iff_eq (h ha).1).1 hle)

/-- The atoms below `x`, its atomic parts. -/
def atomsBelow (x : α) : Set α := {a | IsAtom a ∧ a ≤ x}

@[simp] theorem mem_atomsBelow : y ∈ atomsBelow x ↔ IsAtom y ∧ y ≤ x := Iff.rfl

theorem atomsBelow_of_isAtom (h : IsAtom x) : atomsBelow x = {x} :=
  Set.ext fun _ ↦ ⟨fun hy ↦ (h.le_iff_eq hy.1.1).1 hy.2, by rintro rfl; exact ⟨h, le_rfl⟩⟩

/-- `count Z x` is the number of parts of `x` in `Z`, the cardinality of `x` relative to `Z`
([landman-2020]). -/
noncomputable def count (Z : Set α) (x : α) : ℕ := (Set.Iic x ∩ Z).ncard

variable (α) in
/-- `atomCount α x` is the number of atoms below `x` ([champollion-krifka-2016]). -/
noncomputable def atomCount (x : α) : ℕ := count {a | IsAtom a} x

theorem atomCount_eq_ncard (x : α) : atomCount α x = (atomsBelow x).ncard :=
  congrArg Set.ncard (Set.ext fun _ ↦ and_comm)

theorem atomize_ne_bot : atomize {x : α | x ≠ ⊥} = {x | IsAtom x} :=
  Set.ext fun _ ↦ isAtom_iff_le_of_ge.symm

end Atoms

theorem not_isAtom_sup_of_ne [SemilatticeSup α] [OrderBot α] {x y : α} (hx : IsAtom x)
    (hy : IsAtom y) (hne : x ≠ y) : ¬ IsAtom (x ⊔ y) :=
  fun h ↦ hne (((h.le_iff_eq hx.1).1 le_sup_left).trans ((h.le_iff_eq hy.1).1 le_sup_right).symm)

/-! ### Finite sets -/

instance {β : Type*} (s : Finset β) : Decidable (IsAtom s) :=
  decidable_of_iff (s.card = 1) (Finset.isAtom_iff.trans Finset.card_eq_one.symm).symm

theorem isAtom_finset_iff_card_eq_one {β : Type*} {s : Finset β} : IsAtom s ↔ s.card = 1 :=
  Finset.isAtom_iff.trans Finset.card_eq_one.symm

/-- The atomic parts of a finite set are its singletons. -/
theorem atomsBelow_finset {β : Type*} (s : Finset β) :
    atomsBelow s = (fun b ↦ ({b} : Finset β)) '' ↑s := by
  ext a
  simp only [mem_atomsBelow, Finset.isAtom_iff, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨⟨b, rfl⟩, h⟩
    exact ⟨b, Finset.singleton_subset_iff.1 h, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, rfl⟩, Finset.singleton_subset_iff.2 hb⟩

/-- A finite set has as many atomic parts as members. -/
theorem atomCount_finset {β : Type*} (s : Finset β) : atomCount (Finset β) s = s.card := by
  rw [atomCount_eq_ncard, atomsBelow_finset,
    Set.ncard_image_of_injective _ Finset.singleton_injective, Set.ncard_coe_finset]

end Mereology
