module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Disjointed
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.Preorder.Finite
public import Linglib.Core.Order.OfLowerSets.Defs

/-!
# Exhaustification

The *exhaustification* of a proposition `p` against a set `C` of alternatives is `p` together with
the denial of every alternative that `p` does not entail. Against the alternative that Ann ate all
of the cookies, the exhaustification of *Ann ate some of the cookies* says that Ann ate some but not
all.

The alternatives order the worlds, with `u ≤ₐ[C] v` if the alternatives true at `u` are among those
true at `v`. This is the reverse of the order `≤[C]` that a family of sets induces, which premise
semantics uses to rank worlds: there the lower world makes more of the family true, and here it
makes fewer. The exhaustification of `p` holds at the least worlds of `p`.

## Main definitions

* `Exhaustification.AltLE`, with notation `u ≤ₐ[C] v`: the order of the alternatives.
* `Exhaustification.excludes`: the worlds where every true alternative is entailed by the prejacent.
* `Exhaustification.exh`: the exhaustification of a prejacent.
* `Exhaustification.Irredundant`, `Exhaustification.IrredundantOn`: a family each of whose members
  can hold alone, and the same for the members indexed by a set.
* `Exhaustification.Dominated`: a member covered by the members strictly stronger than it.

## Main results

* `Exhaustification.mem_exh_iff_forall_le`: `exh` keeps the least worlds of the prejacent.
* `Exhaustification.mem_exh_iff_isLeast_of_mem`: a member of `C` is exhaustified where it is the
  least true member.
* `Exhaustification.exh_inter_Iio_eq_exh`: denying only the strictly stronger alternatives gives the
  same result if every alternative is comparable with the prejacent.
* `Exhaustification.disjointed_val_eq_exh`: denying only the strictly stronger alternatives of a
  family is mathlib's `disjointed`.
* `Exhaustification.exh_setOf_not_dominated`: among finitely many alternatives, the dominated ones
  change no exhaustification.

## References

* [horn-1969]
* [rooth-1992]
* [von-fintel-1999]
* [chierchia-2006]
* [fox-katzir-2011]
* [enguehard-2025]
-/

@[expose] public section

open scoped Preorder

namespace Exhaustification

variable {W : Type*}

/-! ### The order of the alternatives -/

/-- In the order of the alternatives, `u` lies below `v` if the alternatives true at `u` are
among those true at `v`. It is the reverse of the order `≤[ALT]` that the alternatives induce as a
family of sets. -/
abbrev AltLE (ALT : Set (Set W)) (u v : W) : Prop :=
  v ≤[ALT] u

@[inherit_doc] scoped notation:50 u " ≤ₐ[" ALT "] " v => AltLE ALT u v

theorem altLE_iff {ALT : Set (Set W)} {u v : W} :
    (u ≤ₐ[ALT] v) ↔ ∀ a ∈ ALT, u ∈ a → v ∈ a :=
  Preorder.ofLowerSets_le_iff ALT v u

theorem AltLE.refl (ALT : Set (Set W)) (u : W) : u ≤ₐ[ALT] u := (≤[ALT]).le_refl u

theorem AltLE.trans {ALT : Set (Set W)} {u v w : W} (h : u ≤ₐ[ALT] v) (h' : v ≤ₐ[ALT] w) :
    u ≤ₐ[ALT] w :=
  (≤[ALT]).le_trans _ _ _ h' h

/-- Two worlds that lie below each other make the same alternatives true. -/
theorem AltLE.antisymm {ALT : Set (Set W)} {u v : W} (h : u ≤ₐ[ALT] v) (h' : v ≤ₐ[ALT] u) :
    {a ∈ ALT | u ∈ a} = {a ∈ ALT | v ∈ a} :=
  Set.Subset.antisymm h h'

/-! ### Exclusion and exhaustification -/

section Exh

variable {C C' : Set (Set W)} {p q : Set W} {w : W}

/-- The exclusion of `p` holds at the worlds where every true alternative in `C` is entailed by
`p`. -/
def excludes (C : Set (Set W)) (p : Set W) : Set W := {w | ∀ q ∈ C, w ∈ q → p ⊆ q}

@[simp] theorem mem_excludes : w ∈ excludes C p ↔ ∀ q ∈ C, w ∈ q → p ⊆ q := Iff.rfl

/-- The exhaustification of the prejacent `p` is `p` with every alternative it does not entail
denied ([chierchia-2006]'s `O`). -/
def exh (C : Set (Set W)) (p : Set W) : Set W := p ∩ excludes C p

@[simp] theorem mem_exh : w ∈ exh C p ↔ w ∈ p ∧ ∀ q ∈ C, w ∈ q → p ⊆ q := Iff.rfl

theorem mem_excludes_iff_forall_le : w ∈ excludes C p ↔ ∀ v ∈ p, w ≤ₐ[C] v :=
  ⟨fun h _ hv ↦ altLE_iff.2 fun q hq hwq ↦ h q hq hwq hv,
    fun h q hq hwq _ hv ↦ altLE_iff.1 (h _ hv) q hq hwq⟩

/-- Exhaustification keeps the least worlds of the prejacent. -/
theorem mem_exh_iff_forall_le : w ∈ exh C p ↔ w ∈ p ∧ ∀ v ∈ p, w ≤ₐ[C] v :=
  and_congr_right fun _ ↦ mem_excludes_iff_forall_le

theorem exh_subset (C : Set (Set W)) (p : Set W) : exh C p ⊆ p := fun _ h ↦ h.1

theorem exh_subset_excludes (C : Set (Set W)) (p : Set W) : exh C p ⊆ excludes C p :=
  fun _ h ↦ h.2

theorem notMem_excludes (hq : q ∈ C) (hw : w ∈ q) (h : ¬ p ⊆ q) : w ∉ excludes C p :=
  fun he ↦ h (he q hq hw)

theorem notMem_exh (hq : q ∈ C) (hw : w ∈ q) (h : ¬ p ⊆ q) : w ∉ exh C p :=
  fun he ↦ notMem_excludes hq hw h he.2

theorem exh_subset_compl (hq : q ∈ C) (h : ¬ p ⊆ q) : exh C p ⊆ qᶜ :=
  fun _ hw hwq ↦ notMem_exh hq hwq h hw

/-- A member of `C` is exhaustified where it is the least true member under entailment. -/
theorem mem_exh_iff_isLeast_of_mem (hp : p ∈ C) : w ∈ exh C p ↔ IsLeast {a ∈ C | w ∈ a} p :=
  ⟨fun ⟨hw, h⟩ ↦ ⟨⟨hp, hw⟩, fun q ⟨hq, hwq⟩ ↦ h q hq hwq⟩,
    fun ⟨⟨_, hw⟩, h⟩ ↦ ⟨hw, fun _ hq hwq ↦ h ⟨hq, hwq⟩⟩⟩

theorem subset_iff_mem_of_mem_exh (hw : w ∈ exh C p) (hq : q ∈ C) : p ⊆ q ↔ w ∈ q :=
  ⟨fun h ↦ h hw.1, hw.2 q hq⟩

theorem mem_excludes_iff_lowerBounds :
    w ∈ excludes C p ↔ {a ∈ C | w ∈ a} ∈ lowerBounds ((fun w ↦ {a ∈ C | w ∈ a}) '' p) := by
  simp only [mem_excludes, mem_lowerBounds, Set.forall_mem_image]
  exact ⟨fun h v hv a ha ↦ ⟨ha.1, h a ha.1 ha.2 hv⟩, fun h a ha hw v hv ↦ (h hv ⟨ha, hw⟩).2⟩

theorem mem_exh_iff_isLeast_image :
    w ∈ exh C p ↔ w ∈ p ∧ IsLeast ((fun w ↦ {a ∈ C | w ∈ a}) '' p) {a ∈ C | w ∈ a} :=
  ⟨fun h ↦ ⟨h.1, Set.mem_image_of_mem _ h.1, mem_excludes_iff_lowerBounds.1 h.2⟩,
    fun h ↦ ⟨h.1, mem_excludes_iff_lowerBounds.2 h.2.2⟩⟩

theorem mem_exh_image_iff {ι : Type*} {f : ι → Set W} {A : Set ι} :
    w ∈ exh (f '' A) p ↔ w ∈ p ∧ ∀ i ∈ A, w ∈ f i → p ⊆ f i := by
  simp only [mem_exh, Set.forall_mem_image]

theorem mem_exh_range_iff {ι : Type*} {f : ι → Set W} :
    w ∈ exh (Set.range f) p ↔ w ∈ p ∧ ∀ i, w ∈ f i → p ⊆ f i := by
  simp only [mem_exh, Set.forall_mem_range]

/-- Over finite worlds and indices, exhaustifying against an indexed family is decidable. -/
instance [Fintype W] {ι : Type*} [Fintype ι] {f : ι → Set W} [∀ i, DecidablePred (· ∈ f i)]
    {A : Set ι} [DecidablePred (· ∈ A)] {p : Set W} [DecidablePred (· ∈ p)] :
    DecidablePred (· ∈ exh (f '' A) p) := fun w ↦
  decidable_of_iff (w ∈ p ∧ ∀ i, i ∈ A → w ∈ f i → ∀ x, x ∈ p → x ∈ f i) mem_exh_image_iff.symm

instance [Fintype W] {ι : Type*} [Fintype ι] {f : ι → Set W} [∀ i, DecidablePred (· ∈ f i)]
    {p : Set W} [DecidablePred (· ∈ p)] : DecidablePred (· ∈ exh (Set.range f) p) := fun w ↦
  decidable_of_iff (w ∈ p ∧ ∀ i, w ∈ f i → ∀ x, x ∈ p → x ∈ f i) mem_exh_range_iff.symm

theorem mem_excludes_of_forall_notMem (h : ∀ q ∈ C, ¬ p ⊆ q → w ∉ q) : w ∈ excludes C p :=
  fun q hq hwq ↦ not_not.mp fun hne ↦ h q hq hne hwq

theorem excludes_eq_compl_sUnion (C : Set (Set W)) (p : Set W) :
    excludes C p = (⋃₀ {q ∈ C | ¬ p ⊆ q})ᶜ := by
  ext w
  simp only [mem_excludes, Set.mem_compl_iff, Set.mem_sUnion, Set.mem_ofPred_eq, not_exists,
    not_and, and_imp]
  exact ⟨fun h q hq hpq hw ↦ hpq (h q hq hw), fun h q hq hw ↦ not_not.mp fun hpq ↦ h q hq hpq hw⟩

theorem exh_eq_sdiff (C : Set (Set W)) (p : Set W) : exh C p = p \ ⋃₀ {q ∈ C | ¬ p ⊆ q} := by
  rw [exh, excludes_eq_compl_sUnion, Set.sdiff_eq]

theorem exh_eq_self_iff : exh C p = p ↔ ∀ q ∈ C, (p ∩ q).Nonempty → p ⊆ q :=
  ⟨fun h q hq ⟨w, hw, hwq⟩ ↦ by rw [← h] at hw; exact hw.2 q hq hwq,
    fun h ↦ (exh_subset C p).antisymm fun w hw ↦ ⟨hw, fun q hq hwq ↦ h q hq ⟨w, hw, hwq⟩⟩⟩

theorem exh_eq_self (h : ∀ q ∈ C, p ⊆ q) : exh C p = p :=
  exh_eq_self_iff.2 fun q hq _ ↦ h q hq

@[simp] theorem exh_empty (p : Set W) : exh ∅ p = p := exh_eq_self fun _ h ↦ h.elim

/-- An alternative the prejacent entails is inert. -/
theorem exh_insert_of_subset (h : p ⊆ q) : exh (insert q C) p = exh C p :=
  Set.ext fun _ ↦ and_congr_right fun _ ↦ ⟨fun hw r hr ↦ hw r (.inr hr),
    fun hw r hr hwr ↦ hr.elim (fun e ↦ e ▸ h) (hw r · hwr)⟩

/-- An alternative the prejacent does not entail is denied. -/
theorem exh_insert_of_not_subset (h : ¬ p ⊆ q) : exh (insert q C) p = exh C p \ q :=
  Set.ext fun _ ↦ ⟨fun ⟨hp, hw⟩ ↦
      ⟨⟨hp, fun r hr ↦ hw r (.inr hr)⟩, fun hq ↦ h (hw q (.inl rfl) hq)⟩,
    fun ⟨⟨hp, hw⟩, hq⟩ ↦ ⟨hp, fun r hr hwr ↦
      hr.elim (fun e ↦ absurd (e ▸ hwr) hq) (hw r · hwr)⟩⟩

theorem exh_singleton_of_not_subset (h : ¬ p ⊆ q) : exh {q} p = p \ q := by
  rw [← insert_empty_eq, exh_insert_of_not_subset h, exh_empty]

theorem exh_eq_sdiff_of_forall (hq : q ∈ C) (h : ¬ p ⊆ q) (hC : ∀ r ∈ C, p ⊆ r ∨ r ⊆ q) :
    exh C p = p \ q :=
  Set.ext fun _ ↦ ⟨fun hw ↦ ⟨hw.1, fun hwq ↦ h (hw.2 q hq hwq)⟩, fun hw ↦ ⟨hw.1, fun r hr hwr ↦
    (hC r hr).resolve_right fun hrq ↦ hw.2 (hrq hwr)⟩⟩

theorem excludes_antitone (h : C ⊆ C') (p : Set W) : excludes C' p ⊆ excludes C p :=
  fun _ hw q hq ↦ hw q (h hq)

theorem exh_antitone (h : C ⊆ C') (p : Set W) : exh C' p ⊆ exh C p :=
  Set.inter_subset_inter_right _ (excludes_antitone h p)

theorem exh_subset_exh (hC : C' ⊆ C) (hqp : q ⊆ p) (h : ∀ r ∈ C', q ⊆ r → p ⊆ r) :
    exh C q ⊆ exh C' p :=
  fun _ hw ↦ ⟨hqp hw.1, fun r hr hwr ↦ h r hr (hw.2 r (hC hr) hwr)⟩

theorem exh_subset_exh_iff (hp : p ∈ C) (hC : C' ⊆ C) (hne : (exh C q).Nonempty) :
    exh C q ⊆ exh C' p ↔ q ⊆ p ∧ ∀ r ∈ C', q ⊆ r → p ⊆ r :=
  ⟨fun h ↦ let ⟨_, hw⟩ := hne
    ⟨hw.2 p hp (h hw).1, fun r hr hqr ↦ (h hw).2 r hr (hqr hw.1)⟩,
    fun h ↦ exh_subset_exh hC h.1 h.2⟩

theorem antitone_excludes (C : Set (Set W)) : Antitone (excludes C) :=
  fun _ _ hpq _ hw r hr hwr ↦ hpq.trans (hw r hr hwr)

theorem excludes_union (C : Set (Set W)) (p q : Set W) :
    excludes C (p ∪ q) = excludes C p ∩ excludes C q := by
  ext w
  simp only [mem_excludes, Set.union_subset_iff, Set.mem_inter_iff, imp_and, forall_and]

theorem mem_excludes_iff_forall_eq (h : ∀ q ∈ C, p ⊆ q → q = p) :
    w ∈ excludes C p ↔ ∀ q ∈ C, w ∈ q → q = p :=
  forall₂_congr fun q hq ↦ imp_congr_right fun _ ↦ ⟨h q hq, fun hqp ↦ hqp ▸ subset_rfl⟩

end Exh

/-! ### Alternatives along an order

Here the alternatives are the members of a family at the indices below the index of the
prejacent. -/

section Order

variable {ι : Type*} [Preorder ι] {f : ι → Set W} {a : ι} {w : W}

theorem exh_image_Iic_of_antitone (hf : Antitone f) (a : ι) : exh (f '' Set.Iic a) (f a) = f a :=
  exh_eq_self <| Set.forall_mem_image.2 fun _ hi ↦ hf hi

theorem exh_image_Iio_of_antitone (hf : Antitone f) (a : ι) : exh (f '' Set.Iio a) (f a) = f a :=
  exh_eq_self <| Set.forall_mem_image.2 fun _ hi ↦ hf (le_of_lt hi)

theorem mem_exh_image_Iic_iff (hf : ∀ i j, f i ⊆ f j ↔ i ≤ j) :
    w ∈ exh (f '' Set.Iic a) (f a) ↔ w ∈ f a ∧ ∀ i < a, w ∉ f i :=
  mem_exh_image_iff.trans <| and_congr_right fun _ ↦
    ⟨fun h i hlt hi ↦ hlt.not_ge ((hf a i).1 (h i hlt.le hi)),
      fun h i hle hi ↦ (hf a i).2 <| not_not.1 fun hai ↦ h i (lt_of_le_not_ge hle hai) hi⟩

theorem mem_exh_image_Iio_iff_minimal (hf : ∀ i < a, ¬ f a ⊆ f i) :
    w ∈ exh (f '' Set.Iio a) (f a) ↔ Minimal (fun i ↦ w ∈ f i) a := by
  rw [mem_exh_image_iff, minimal_iff_forall_lt]
  exact and_congr_right fun _ ↦
    ⟨fun h i hi hw ↦ hf i hi (h i hi hw), fun h i hi hw ↦ absurd hw (h hi)⟩

end Order

section PreimageIci

variable {α : Type*} [PartialOrder α] {π : W → α} {a : α} {C : Set (Set W)}

/-- For a map `π` into a partial order, exhaustifying "`π` is at least `a`" against statements of
the same form gives "`π` is exactly `a`". -/
theorem exh_preimage_Ici (ha : a ∈ Set.range π) (hC : C ⊆ Set.range fun b ↦ π ⁻¹' Set.Ici b)
    (h : ∀ w, a < π w → π ⁻¹' Set.Ici (π w) ∈ C) :
    exh C (π ⁻¹' Set.Ici a) = π ⁻¹' {a} := by
  obtain ⟨y, rfl⟩ := ha
  ext w
  refine ⟨fun ⟨hw, hall⟩ ↦ by_contra fun hne ↦ ?_, ?_⟩
  · have hlt : π y < π w := lt_of_le_of_ne hw (Ne.symm hne)
    exact hlt.not_ge (hall _ (h w hlt) le_rfl le_rfl)
  · rintro (hw : π w = π y)
    refine ⟨hw.ge, fun q hq hwq ↦ ?_⟩
    obtain ⟨b, rfl⟩ := hC hq
    exact fun x hx ↦ (hw ▸ hwq : b ≤ π y).trans hx

end PreimageIci

/-! ### Irredundant alternatives -/

section Irredundant

variable {ι : Type*} {f : ι → Set W}

/-- A family of alternatives is irredundant if each member can hold while every other member
fails. -/
def Irredundant (f : ι → Set W) : Prop :=
  ∀ i, ∃ w ∈ f i, ∀ j, j ≠ i → w ∉ f j

/-- A family is irredundant on a set of indices if its restriction to the set is irredundant. -/
def IrredundantOn (s : Set ι) (f : ι → Set W) : Prop := Irredundant fun i : s ↦ f i

theorem irredundantOn_iff {s : Set ι} :
    IrredundantOn s f ↔ ∀ i ∈ s, ∃ w, ∀ j ∈ s, w ∈ f j ↔ j = i := by
  simp only [IrredundantOn, Irredundant, Subtype.forall, ne_eq, Subtype.mk.injEq]
  exact forall₂_congr fun i hi ↦ exists_congr fun w ↦
    ⟨fun ⟨hw, h⟩ j hj ↦ ⟨fun hwj ↦ by_contra fun hne ↦ h j hj hne hwj, fun hj ↦ hj ▸ hw⟩,
      fun h ↦ ⟨(h i hi).2 rfl, fun j hj hne hwj ↦ hne ((h j hj).1 hwj)⟩⟩

theorem irredundant_of_pairwise_disjoint (hd : Pairwise fun i j ↦ Disjoint (f i) (f j))
    (hne : ∀ i, (f i).Nonempty) : Irredundant f := fun i ↦
  let ⟨w, hw⟩ := hne i
  ⟨w, hw, fun _ hj hwj ↦ Set.disjoint_left.mp (hd hj) hwj hw⟩

theorem Irredundant.not_subset (hf : Irredundant f) {i j : ι} (hij : i ≠ j) : ¬ f i ⊆ f j :=
  let ⟨_, hw, hother⟩ := hf i
  fun h ↦ hother j hij.symm (h hw)

theorem Irredundant.excludes_ne (hf : Irredundant f) {i₀ j : ι} {s₁ s₂ : Finset ι}
    (hj₂ : j ∈ s₂) (hj₁ : j ∉ s₁) (hji : j ≠ i₀) :
    excludes (f '' ↑s₁) (f i₀) ≠ excludes (f '' ↑s₂) (f i₀) := by
  obtain ⟨w, hwj, hother⟩ := hf j
  refine ne_of_mem_of_not_mem' (mem_excludes_of_forall_notMem ?_)
    (notMem_excludes ⟨j, hj₂, rfl⟩ hwj (hf.not_subset hji.symm))
  rintro q ⟨k, hk, rfl⟩ _
  exact hother k fun h ↦ hj₁ (h ▸ hk)

theorem Irredundant.excludes_injOn (hf : Irredundant f) (i₀ : ι) :
    Set.InjOn (fun s : Finset ι ↦ excludes (f '' ↑s) (f i₀)) {s | i₀ ∈ s} := by
  intro s₁ h₁ s₂ h₂ heq
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ s₁ ↔ j ∈ s₂) := by simpa [Finset.ext_iff] using hne
  by_cases hmem : j ∈ s₁
  · have h₂j : j ∉ s₂ := fun h ↦ hj ⟨fun _ ↦ h, fun _ ↦ hmem⟩
    exact hf.excludes_ne hmem h₂j (fun h ↦ h₂j (h ▸ h₂)) heq.symm
  · have h₂j : j ∈ s₂ := by
      by_contra h2
      exact hj ⟨fun h ↦ absurd h hmem, fun h ↦ absurd h h2⟩
    exact hf.excludes_ne h₂j hmem (fun h ↦ hmem (h ▸ h₁)) heq

/-- Over an irredundant family, a member is exhaustified where it is the only true member. -/
theorem Irredundant.mem_exh_range_iff (hf : Irredundant f) {i : ι} {w : W} :
    w ∈ exh (Set.range f) (f i) ↔ w ∈ f i ∧ ∀ j, w ∈ f j → j = i :=
  Exhaustification.mem_exh_range_iff.trans <| and_congr_right fun _ ↦ forall_congr' fun _ ↦
    imp_congr_right fun _ ↦
    ⟨fun h ↦ by_contra fun hne ↦ hf.not_subset (Ne.symm hne) h, fun h ↦ h ▸ subset_rfl⟩

theorem mem_exh_range_iff_isGreatest_of_forall [Preorder ι] {i : ι} {w : W}
    (hf : ∀ j, f i ⊆ f j ↔ j ≤ i) : w ∈ exh (Set.range f) (f i) ↔ IsGreatest {j | w ∈ f j} i :=
  mem_exh_range_iff.trans <| and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
    hf j

theorem mem_exh_range_iff_isLeast_of_forall [Preorder ι] {i : ι} {w : W}
    (hf : ∀ j, f i ⊆ f j ↔ i ≤ j) : w ∈ exh (Set.range f) (f i) ↔ IsLeast {j | w ∈ f j} i :=
  mem_exh_range_iff.trans <| and_congr_right fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
    hf j

section LinearOrder

variable [LinearOrder ι] {i : ι} {w : W}

theorem mem_exh_range_iff_isGreatest (hf : StrictAnti f) :
    w ∈ exh (Set.range f) (f i) ↔ IsGreatest {j | w ∈ f j} i :=
  mem_exh_range_iff_isGreatest_of_forall fun _ ↦ hf.le_iff_ge

theorem mem_exh_range_iff_isLeast (hf : StrictMono f) :
    w ∈ exh (Set.range f) (f i) ↔ IsLeast {j | w ∈ f j} i :=
  mem_exh_range_iff_isLeast_of_forall fun _ ↦ hf.le_iff_le

end LinearOrder

end Irredundant

/-! ### Domination -/

section Dominated

variable {C : Set (Set W)} {p q q₁ q₂ : Set W} {w : W}

/-- A member is dominated if the members strictly stronger than it cover it ([enguehard-2025]'s
(25)). -/
def Dominated (C : Set (Set W)) (p : Set W) : Prop := p ⊆ ⋃₀ (C ∩ Set.Iio p)

/-- A member is dominated if and only if it is the union of the members strictly stronger than
it. -/
theorem dominated_iff_eq_sUnion : Dominated C p ↔ p = ⋃₀ (C ∩ Set.Iio p) :=
  ⟨fun h ↦ h.antisymm (Set.sUnion_subset fun _ hq ↦ hq.2.le), fun h ↦ h.subset⟩

theorem dominated_image_preimage {V : Type*} {f : V → W} (hf : Function.Surjective f) :
    Dominated ((f ⁻¹' ·) '' C) (f ⁻¹' p) ↔ Dominated C p := by
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := hf w
    obtain ⟨_, ⟨⟨q, hq, rfl⟩, hlt⟩, hv⟩ := h hw
    exact ⟨q, ⟨hq, hf.preimage_subset_preimage_iff.1 hlt.1,
      fun h' ↦ hlt.2 (Set.preimage_mono h')⟩, hv⟩
  · intro h v hv
    obtain ⟨q, ⟨hq, hlt⟩, hw⟩ := h hv
    exact ⟨f ⁻¹' q, ⟨⟨q, hq, rfl⟩, Set.preimage_mono hlt.1,
      fun h' ↦ hlt.2 (hf.preimage_subset_preimage_iff.1 h')⟩, hw⟩

theorem mem_excludes_inter_Iio : w ∈ excludes (C ∩ Set.Iio p) p ↔ ∀ q ∈ C, q ⊂ p → w ∉ q :=
  ⟨fun h q hq hqp hw ↦ hqp.2 (h q ⟨hq, hqp⟩ hw), fun h q hq hw ↦ (h q hq.1 hq.2 hw).elim⟩

theorem mem_exh_inter_Iio : w ∈ exh (C ∩ Set.Iio p) p ↔ w ∈ p ∧ ∀ q ∈ C, q ⊂ p → w ∉ q :=
  and_congr_right fun _ ↦ mem_excludes_inter_Iio

/-- On a family of propositions ordered by entailment, taking from each the strictly stronger ones
is exhaustification against the strictly stronger alternatives. -/
theorem disjointed_val_eq_exh [LocallyFiniteOrderBot C] (p : C) :
    disjointed (Subtype.val : C → Set W) p = exh (C ∩ Set.Iio p.1) p.1 := by
  ext w
  rw [mem_exh_inter_Iio]
  simp [disjointed_apply, Finset.sup_set_eq_biUnion, ← Subtype.coe_lt_coe]
  grind

/-- Against the strictly stronger alternatives, a member of `C` is exhaustified where it is a
minimal true member. -/
theorem mem_exh_inter_Iio_iff_minimal (hp : p ∈ C) :
    w ∈ exh (C ∩ Set.Iio p) p ↔ Minimal (· ∈ {a ∈ C | w ∈ a}) p :=
  mem_exh_inter_Iio.trans <| Iff.trans
    ⟨fun ⟨hw, h⟩ ↦ ⟨⟨hp, hw⟩, fun _ hlt hy ↦ h _ hy.1 hlt hy.2⟩,
      fun ⟨hw, h⟩ ↦ ⟨hw.2, fun _ hq hlt hwq ↦ h hlt ⟨hq, hwq⟩⟩⟩
    minimal_iff_forall_lt.symm

theorem exh_subset_exh_inter_Iio (C : Set (Set W)) (p : Set W) :
    exh C p ⊆ exh (C ∩ Set.Iio p) p :=
  exh_antitone Set.inter_subset_left p

/-- If every alternative is comparable with the prejacent, denying the strictly stronger
alternatives is exhaustification. -/
theorem exh_inter_Iio_eq_exh (h : ∀ q ∈ C, q ⊆ p ∨ p ⊆ q) : exh (C ∩ Set.Iio p) p = exh C p :=
  (exh_subset_exh_inter_Iio C p).antisymm' fun _ hw ↦ ⟨hw.1, fun q hq hwq ↦
    (h q hq).elim (fun hqp ↦ not_not.1 fun hpq ↦ (mem_exh_inter_Iio.1 hw).2 q hq ⟨hqp, hpq⟩ hwq) id⟩

theorem exh_inter_Iio_eq_empty_iff : exh (C ∩ Set.Iio p) p = ∅ ↔ Dominated C p := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_exh_inter_Iio, Dominated, Set.subset_def,
    Set.mem_sUnion, Set.mem_inter_iff, Set.mem_Iio, not_and, not_forall, not_not]
  exact forall_congr' fun w ↦ forall_congr' fun _ ↦
    ⟨fun ⟨q, hq, hqp, hw⟩ ↦ ⟨q, ⟨hq, hqp⟩, hw⟩, fun ⟨q, ⟨hq, hqp⟩, hw⟩ ↦ ⟨q, hq, hqp, hw⟩⟩

theorem exh_eq_empty_of_dominated (h : Dominated C p) : exh C p = ∅ :=
  Set.subset_empty_iff.1 <|
    exh_inter_Iio_eq_empty_iff.2 h ▸ exh_antitone Set.inter_subset_left p

theorem dominated_union (h₁ : q₁ ∈ C) (h₂ : q₂ ∈ C) (h₁₂ : ¬ q₁ ⊆ q₂) (h₂₁ : ¬ q₂ ⊆ q₁) :
    Dominated C (q₁ ∪ q₂) := by
  rintro w (hw | hw)
  · exact ⟨q₁, ⟨h₁, Set.subset_union_left.ssubset_of_not_subset fun h ↦
      h₂₁ (Set.subset_union_right.trans h)⟩, hw⟩
  · exact ⟨q₂, ⟨h₂, Set.subset_union_right.ssubset_of_not_subset fun h ↦
      h₁₂ (Set.subset_union_left.trans h)⟩, hw⟩

theorem exists_mem_subset_not_dominated (hC : C.Finite) (hq : q ∈ C) (hw : w ∈ q) :
    ∃ m ∈ C, ¬ Dominated C m ∧ w ∈ m ∧ m ⊆ q := by
  obtain ⟨m, hmq, hm⟩ := (hC.subset (Set.sep_subset C (w ∈ ·))).exists_le_minimal
    (show q ∈ {a ∈ C | w ∈ a} from ⟨hq, hw⟩)
  refine ⟨m, hm.1.1, fun hd ↦ ?_, hm.1.2, hmq⟩
  obtain ⟨s, ⟨hs, hsm⟩, hws⟩ := hd hm.1.2
  exact hsm.2 (hm.2 ⟨hs, hws⟩ hsm.1)

/-- Among finitely many alternatives, the dominated ones change no exhaustification. -/
theorem exh_setOf_not_dominated (hC : C.Finite) (p : Set W) :
    exh {q ∈ C | ¬ Dominated C q} p = exh C p := by
  refine Set.Subset.antisymm (fun w hw ↦ ⟨hw.1, fun q hq hwq ↦ ?_⟩)
    (exh_antitone (Set.sep_subset _ _) p)
  obtain ⟨m, hm, hmd, hwm, hmq⟩ := exists_mem_subset_not_dominated hC hq hwq
  exact (hw.2 m ⟨hm, hmd⟩ hwm).trans hmq

end Dominated

end Exhaustification
