module

public import Linglib.Semantics.Mereology.Solid
public import Mathlib.Data.Finset.Grade
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Irreducible

/-!
# Atomic part structures

A part structure with a null individual `⊥` is *atomic*, mathlib's `IsAtomic`, if every other
individual has an atom as a part, and *atomistic*, mathlib's `IsAtomistic`, if every individual is
the least upper bound of its atoms. Classical mereology leaves both open: count domains are taken
to be atomic, while events, matter and time need not be.

An atomistic part structure is an atomic one with Strong Supplementation, so the two agree in
classical mereology. They differ on the natural numbers, where `1` is the only atom and is part of
every other number.

If moreover a join is a mereological sum, an atom is part of a join only by being part of one of
the two. Individuals with finitely many parts are then the finite sets of atoms, with inclusion as
parthood, which is what lets sums be treated as sets and counted by their atoms.

## Main definitions

* `Mereology.toFinsetOfIsAtom`: the order isomorphism between an atomistic part structure whose
  individuals have finitely many parts and the finite sets of its atoms.
* `Mereology.gradeMinOrder`: such a part structure is graded by the number of atoms.

## Main results

* `Mereology.isAtomistic_iff_isAtomic_and_stronglySupplemented`: atomistic is atomic and
  strongly supplemented.
* `IsAtom.supPrime`: where joins are sums, an atom is sup-prime.
* `Mereology.mem_supClosure_iff_of_forall_isAtom`: the sums of a region of atoms are the non-null
  individuals all of whose atoms are in it.
* `Mereology.isGreatest_atomCount_mem_iff`: the largest part of `c` whose number of atoms lies in
  a set of positive numbers is `c`, and there is one only where the number of atoms of `c` does.
* `Mereology.not_exists_isAtom_sup_iff`: whether a join is an atom is not a function of whether
  the two joined are.

## Implementation notes

Generalized Boolean algebras, distributive lattices and classical mereologies all satisfy the
hypotheses `StronglySupplemented` and `SupIsSum`, which are stated instead of any one of them. For
a complete atomic Boolean algebra the isomorphism with the sets of atoms, finite or not, is
mathlib's `CompleteAtomicBooleanAlgebra.toSetOfIsAtom`.

## References

* [champollion-krifka-2016]
-/

@[expose] public section

variable {α : Type*}

namespace Mereology

section PartialOrder

variable [PartialOrder α] [OrderBot α] {x y : α}

@[gcongr]
theorem atomsBelow_mono (h : x ≤ y) : atomsBelow x ⊆ atomsBelow y :=
  fun _ ha ↦ ⟨ha.1, ha.2.trans h⟩

@[simp] theorem atomsBelow_bot : atomsBelow (⊥ : α) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ha ↦ ha.1.1 (le_bot_iff.1 ha.2)

@[simp] theorem atomCount_bot : atomCount α ⊥ = 0 := by
  rw [atomCount_eq_ncard, atomsBelow_bot, Set.ncard_empty]

theorem finite_atomsBelow [LocallyFiniteOrderBot α] (x : α) : (atomsBelow x).Finite :=
  (Set.finite_Iic x).subset fun _ h ↦ h.2

/-- A proper part of an individual that is the sum of finitely many atoms has fewer atoms. -/
theorem atomCount_lt_atomCount (hy : IsLUB (atomsBelow y) y) (hfin : (atomsBelow y).Finite)
    (h : x < y) : atomCount α x < atomCount α y := by
  rw [atomCount_eq_ncard, atomCount_eq_ncard]
  exact Set.ncard_lt_ncard
    ⟨atomsBelow_mono h.le, fun hs ↦ h.not_ge (hy.2 fun _ ha ↦ (hs ha).2)⟩ hfin

/-- Every individual is the sum of its atoms iff every individual other than `⊥` has an atom as a
part and Strong Supplementation holds. -/
theorem isAtomistic_iff_isAtomic_and_stronglySupplemented :
    IsAtomistic α ↔ IsAtomic α ∧ StronglySupplemented α := by
  refine ⟨fun _ ↦ ⟨inferInstance, ⟨fun x y h ↦ ?_⟩⟩, fun ⟨_, _⟩ ↦
    ⟨fun x ↦ ⟨atomsBelow x, ⟨fun _ h ↦ h.2, fun y hy ↦ ?_⟩, fun _ h ↦ h.1⟩⟩⟩
  · obtain ⟨a, ha, hax, hay⟩ : ∃ a, IsAtom a ∧ a ≤ x ∧ ¬ a ≤ y := by
      simpa using mt le_iff_atom_le_imp.2 h
    exact ⟨a, hax, mt isBot_iff_eq_bot.1 ha.1, fun ⟨z, hz, hza, hzy⟩ ↦
      hay ((ha.le_iff_eq (mt isBot_iff_eq_bot.2 hz)).1 hza ▸ hzy)⟩
  · by_contra h
    obtain ⟨z, hzx, hz, hzy⟩ := StronglySupplemented.exists_not_overlap h
    obtain ⟨a, ha, haz⟩ := (eq_bot_or_exists_atom_le z).resolve_left (mt isBot_iff_eq_bot.2 hz)
    exact hzy ⟨a, mt isBot_iff_eq_bot.1 ha.1, haz, hy ⟨ha, haz.trans hzx⟩⟩

instance (priority := 50) [IsAtomic α] [StronglySupplemented α] : IsAtomistic α :=
  isAtomistic_iff_isAtomic_and_stronglySupplemented.2 ⟨inferInstance, inferInstance⟩

/-- An atom that is part of a sum is part of one of the individuals summed. -/
theorem IsSum.exists_le_of_isAtom {P : Set α} {t a : α} (h : IsSum P t) (ha : IsAtom a)
    (hle : a ≤ t) : ∃ x ∈ P, a ≤ x :=
  let ⟨x, hx, _, hz, hza, hzx⟩ := h.2 a hle (mt isBot_iff_eq_bot.1 ha.1)
  ⟨x, hx, (ha.le_iff_eq (mt isBot_iff_eq_bot.2 hz)).1 hza ▸ hzx⟩

end PartialOrder

section SemilatticeSup

variable [SemilatticeSup α] [OrderBot α]

/-- Whether a join is an atom is not a function of whether the two joined are: an atom joined with
itself is one, and joined with another is not. -/
theorem not_exists_isAtom_sup_iff {a b : α} (ha : IsAtom a) (hb : IsAtom b) (hab : a ≠ b) :
    ¬ ∃ g : Prop → Prop → Prop, ∀ x y : α, IsAtom (x ⊔ y) ↔ g (IsAtom x) (IsAtom y) :=
  fun ⟨_, hg⟩ ↦ not_isAtom_sup_of_ne ha hb hab <| (hg a b).2 <| by simpa [ha, hb] using hg a a

variable [SupIsSum α]

/-- Where joins are sums, an atom is part of a join only by being part of one of the two, as *Ann*
is part of the sum of some girls only by being one of them. -/
theorem _root_.IsAtom.supPrime {a : α} (ha : IsAtom a) : SupPrime a :=
  ⟨mt isMin_iff_eq_bot.1 ha.1, fun x y h ↦ by
    simpa using (isSum_sup x y).exists_le_of_isAtom ha h⟩

theorem atomsBelow_finset_sup {s : Finset α} (hs : ∀ a ∈ s, IsAtom a) :
    atomsBelow (s.sup id) = s :=
  Set.ext fun a ↦
    ⟨fun ⟨ha, h⟩ ↦
      let ⟨_, hb, hab⟩ := ha.supPrime.le_finset_sup.1 h
      ((hs _ hb).le_iff_eq ha.1).1 hab ▸ hb,
    fun h ↦ ⟨hs a h, Finset.le_sup (f := id) h⟩⟩

variable [IsAtomistic α] {c x : α}

/-- The sums of members of a region of atoms are the individuals other than `⊥` all of whose atoms
are in the region. -/
theorem mem_supClosure_iff_of_forall_isAtom {s : Set α} (hs : ∀ a ∈ s, IsAtom a)
    (hx : (atomsBelow x).Finite) : x ∈ supClosure s ↔ x ≠ ⊥ ∧ atomsBelow x ⊆ s := by
  constructor
  · rintro ⟨t, ⟨a, ha⟩, hts, rfl⟩
    rw [Finset.sup'_eq_sup, atomsBelow_finset_sup fun a ha ↦ hs a (hts ha)]
    exact ⟨fun h ↦ (hs a (hts ha)).1 (le_bot_iff.1 (h ▸ Finset.le_sup (f := id) ha)), hts⟩
  · rintro ⟨h0, h⟩
    refine ⟨hx.toFinset, hx.toFinset_nonempty.2 ((eq_bot_or_exists_atom_le x).resolve_left h0),
      by simpa using h, ?_⟩
    rw [Finset.sup'_eq_sup]
    exact IsLUB.unique (s := atomsBelow x) (by simpa using Finset.isLUB_sup_id (s := hx.toFinset)) 
      (isLUB_atoms_le x)

/-- Among the parts of `c` whose number of atoms lies in `S`, one that the others are parts of is
`c`: the largest sum of so many atoms of `c` exists only where `c` has so many. -/
theorem isGreatest_atomCount_mem_iff {S : Set ℕ} (h0 : 0 ∉ S) :
    IsGreatest {x | x ≤ c ∧ atomCount α x ∈ S} x ↔ x = c ∧ atomCount α c ∈ S := by
  classical
  refine ⟨fun ⟨⟨hxc, hx⟩, hub⟩ ↦ ?_, by rintro ⟨rfl, h⟩; exact ⟨⟨le_rfl, h⟩, fun _ h ↦ h.1⟩⟩
  suffices c ≤ x by obtain rfl := hxc.antisymm this; exact ⟨rfl, hx⟩
  refine le_iff_atom_le_imp.2 fun d hd hdc ↦ by_contra fun hdx ↦ hdx ?_
  rw [atomCount_eq_ncard] at hx
  have hn : (atomsBelow x).ncard ≠ 0 := fun h ↦ h0 (h ▸ hx)
  have hfin := Set.finite_of_ncard_ne_zero hn
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero hn
  -- exchange the atom `a` of `x` for `d`
  let t := insert d (hfin.toFinset.erase a)
  have ht : ∀ b ∈ t, IsAtom b ∧ b ≤ c := by
    simp only [t, Finset.mem_insert, Finset.mem_erase, Set.Finite.mem_toFinset]
    rintro b (rfl | ⟨-, hb⟩)
    exacts [⟨hd, hdc⟩, ⟨hb.1, hb.2.trans hxc⟩]
  have hcard : t.card = (atomsBelow x).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_insert_of_notMem (by simp [hdx]),
      Finset.card_erase_add_one (by simpa using ha)]
  refine (Finset.le_sup (f := id) (Finset.mem_insert_self d _)).trans
    (hub ⟨Finset.sup_le fun b hb ↦ (ht b hb).2, ?_⟩)
  rwa [atomCount_eq_ncard, atomsBelow_finset_sup fun b hb ↦ (ht b hb).1, Set.ncard_coe_finset,
    hcard]

section LocallyFinite

variable [LocallyFiniteOrderBot α]

variable (α) in
open Classical in
/-- An atomistic part structure in which joins are sums and individuals have finitely many parts is
isomorphic to the finite sets of its atoms. -/
noncomputable def toFinsetOfIsAtom : α ≃o Finset {a : α // IsAtom a} where
  toFun x := (Finset.Iic x).subtype IsAtom
  invFun s := (s.map (.subtype _)).sup id
  left_inv x := eq_iff_atom_le_iff.2 fun a ha ↦ by
    rw [ha.supPrime.le_finset_sup]
    simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_Iic, id]
    exact ⟨fun ⟨_, ⟨b, hb, e⟩, h⟩ ↦ h.trans (e ▸ hb), fun h ↦ ⟨a, ⟨⟨a, ha⟩, h, rfl⟩, le_rfl⟩⟩
  right_inv s := by
    ext ⟨a, ha⟩
    have h := atomsBelow_finset_sup (s := s.map (.subtype IsAtom)) (by simp +contextual)
    simpa [ha] using Set.ext_iff.1 h a
  map_rel_iff' {x y} := by
    simp [Finset.subset_iff, le_iff_atom_le_imp (a := x), Subtype.forall]

@[simp]
theorem mem_toFinsetOfIsAtom {a : {a : α // IsAtom a}} : a ∈ toFinsetOfIsAtom α x ↔ a.1 ≤ x := by
  simp [toFinsetOfIsAtom]

theorem card_toFinsetOfIsAtom (x : α) : (toFinsetOfIsAtom α x).card = atomCount α x := by
  have : atomsBelow x = ((toFinsetOfIsAtom α x).map (.subtype IsAtom) : Finset α) := by
    ext; simp [and_comm]
  rw [atomCount_eq_ncard, this, Set.ncard_coe_finset, Finset.card_map]

/-- An atomistic part structure in which joins are sums and individuals have finitely many parts is
graded by the number of atoms. -/
@[reducible] noncomputable def gradeMinOrder : GradeMinOrder ℕ α where
  grade := atomCount α
  grade_strictMono x y h := atomCount_lt_atomCount (isLUB_atoms_le y) (finite_atomsBelow y) h
  covBy_grade x y h := by
    simpa only [card_toFinsetOfIsAtom] using
      ((apply_covBy_apply_iff (toFinsetOfIsAtom α)).2 h).card_finset
  isMin_grade x hx := by
    rw [isMin_iff_eq_bot.1 hx, atomCount_bot]
    exact isMin_bot

end LocallyFinite

end SemilatticeSup

end Mereology
