module

public import Linglib.Semantics.Mereology.Classical
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Hovda (2009): What is Classical Mereology?

A classical mereology is a complete Boolean algebra without its least element. The paper gives
five sets of axioms for it and compares the notions of sum they use. A type-1 fusion of a set is
something that overlaps exactly what the members of the set overlap. A type-2 fusion has the
members as parts, and each of its parts overlaps a member. The third notion is the least upper
bound.

On a partial order classical mereology is given by Strong Supplementation with type-1 fusions, by
Weak Supplementation with type-2 fusions, and by unique type-2 fusions. It is also given by least
upper bounds, either with Weak Supplementation and Filtration, that a part of the least upper bound
of a set overlaps a member, or with strong complements. These equivalences are theorems of the
library about any partial order. This file adds that the order axioms are partly redundant. A
transitive relation with Weak Supplementation and type-2 fusions, with Weak Supplementation,
Filtration and least upper bounds, or with unique type-2 fusions, is reflexive and antisymmetric.

Finite models separate type-1 from type-2 fusions. Weak Supplementation does not suffice with type-1
fusions: in a model with two atoms and two wholes made of both, the wholes have no product and the
atoms no least upper bound. Unique type-1 fusions do not suffice either.

Least upper bounds and Weak Supplementation do not suffice with Distributivity, the condition that a
part of the sum of two individuals is part of one of them or a sum of a part of each. On a finite
domain they do. The counterexample on an infinite set `A` is the set of nonempty subsets of `A` that
are finite or all of `A`, ordered by inclusion, where `A` is the least upper bound of the singletons
other than `{a}`, and `{a}` overlaps none of them. The infinitary form of Distributivity, for the
sum of any set, is equivalent to Filtration given the other axioms.

A strong complement of `x` is disjoint from `x`, has as part everything disjoint from `x`, and is
such that everything disjoint from it is part of `x`. A join-semilattice with a least element in
which everything has one is a Boolean algebra.

## Implementation notes

The paper states its axioms as first-order schemes and allows sets in place of formulas. The
axioms here quantify over sets.

A finite model is a family of finite sets ordered by inclusion. The set for a point of the paper's
diagram includes the sets of the points below it, with a further element where it would otherwise
include a set that the diagram does not place below it. The models M. 2 and M. 3 are not included.

The fifth set of axioms has an axiom that there is no least element if there are two individuals.
The equivalence is stated with it, and holds without it. The neutral axiom sets, which overlap
relativized to parts other than the least element makes common to mereologies and Boolean
algebras, are not formalized. Overlap in that sense is the negation of `Disjoint`, with which the
theorem on Boolean algebras is stated.

## References

* [hovda-2009]
-/

@[expose] public section

namespace Hovda2009

open Mereology Set

section Axioms

variable {X : Type*}

section LE

variable [LE X]

/-- A transitive relation with Weak Supplementation and a fusion of every nonempty set is a partial
order. -/
theorem isPartialOrder_of_weak (ht : ∀ x y z : X, x ≤ y → y ≤ z → x ≤ z)
    (hW : ∀ x y : X, x ≤ y → x ≠ y → ∃ z ≤ y, ¬ Overlap x z)
    (hF : ∀ s : Set X, s.Nonempty → ∃ z, IsFusion s z) : IsPartialOrder X (· ≤ ·) := by
  have hr : ∀ x : X, x ≤ x := fun x ↦ by
    obtain ⟨z, hz, hz'⟩ := hF {x} (singleton_nonempty x)
    by_cases h : x = z
    · exact h ▸ hz x rfl
    · obtain ⟨w, hw, hno⟩ := hW x z (hz x rfl) h
      obtain ⟨_, rfl, ho⟩ := hz' w hw
      exact absurd ho.symm hno
  refine { refl := hr, trans := ht, antisymm := fun x y hxy hyx ↦ ?_ }
  by_contra h
  obtain ⟨w, hw, hno⟩ := hW x y hxy h
  exact hno ⟨w, ht _ _ _ hw hyx, hr w⟩

-- Section 3.1
theorem isPartialOrder_of_filtration (ht : ∀ x y z : X, x ≤ y → y ≤ z → x ≤ z)
    (hW : ∀ x y : X, x ≤ y → x ≠ y → ∃ z ≤ y, ¬ Overlap x z) (hF : Filtration X)
    (hL : ∀ s : Set X, s.Nonempty → ∃ z, IsLUB s z) : IsPartialOrder X (· ≤ ·) :=
  isPartialOrder_of_weak ht hW fun s hs ↦ let ⟨z, hz⟩ := hL s hs; ⟨z, hz.1, hF hs hz⟩

-- Section 3.2, note 22
theorem isPartialOrder_of_existsUnique (ht : ∀ x y z : X, x ≤ y → y ≤ z → x ≤ z)
    (hF : ∀ s : Set X, s.Nonempty → ∃! z, IsFusion s z) : IsPartialOrder X (· ≤ ·) := by
  have ho : ∀ x : X, Overlap x x := fun x ↦ by
    obtain ⟨z, ⟨hz, hz'⟩, -⟩ := hF {x} (singleton_nonempty x)
    obtain ⟨_, rfl, h⟩ := hz' x (hz x rfl)
    exact h
  have hp : ∀ x : X, IsFusion {y | y ≤ x} x := fun x ↦ ⟨fun _ h ↦ h, fun y hy ↦ ⟨y, hy, ho y⟩⟩
  have hne : ∀ x : X, {y | y ≤ x}.Nonempty := fun x ↦ let ⟨y, hy, _⟩ := ho x; ⟨y, hy⟩
  have hr : ∀ x : X, x ≤ x := fun x ↦ by
    obtain ⟨z, ⟨hz, hz'⟩, -⟩ := hF {x} (singleton_nonempty x)
    have : IsFusion {y | y ≤ x} z := ⟨fun y hy ↦ ht _ _ _ hy (hz x rfl), fun y hy ↦ by
      obtain ⟨_, rfl, v, hvy, hvx⟩ := hz' y hy
      obtain ⟨w, hw, -⟩ := ho v
      exact ⟨v, hvx, w, ht _ _ _ hw hvy, hw⟩⟩
    have e := (hF _ (hne x)).unique this (hp x)
    exact e ▸ hz x rfl
  refine { refl := hr, trans := ht, antisymm := fun x y hxy hyx ↦ ?_ }
  have : {z | z ≤ x} = {z | z ≤ y} :=
    ext fun z ↦ ⟨fun h ↦ ht _ _ _ h hxy, fun h ↦ ht _ _ _ h hyx⟩
  exact (hF _ (hne x)).unique (hp x) (this ▸ hp y)

-- Section 4.3
theorem le_refl_of_strongComplementation
    (hC : ∀ x : X, ¬ IsTop x → ∃ z, ¬ Overlap z x ∧
      ∀ y, (¬ Overlap y x → y ≤ z) ∧ (¬ Overlap y z → y ≤ x)) (x : X) : x ≤ x := by
  by_cases hx : IsTop x
  · exact hx x
  · obtain ⟨z, hz, h⟩ := hC x hx
    exact (h x).2 fun ho ↦ hz ho.symm

end LE

variable [PartialOrder X]

-- The fifth way
theorem isClassical_iff_strongComplementation_noZero : IsClassical X ↔
    (∀ s : Set X, s.Nonempty → ∃ x, IsLUB s x) ∧ StrongComplementation X ∧
      (Nontrivial X → ∀ x : X, ¬ IsBot x) := by
  refine ⟨fun h ↦ ?_, fun ⟨hL, hC, _⟩ ↦ isClassical_iff_strongComplementation.2 ⟨hL, hC⟩⟩
  obtain ⟨hL, hC⟩ := isClassical_iff_strongComplementation.1 h
  exact ⟨hL, hC, fun _ x hx ↦ by
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨z, hz, -⟩ := hC x fun hT ↦ hy ((hT y).antisymm (hx y))
    exact hz ⟨x, hx z, le_rfl⟩⟩

variable (X) in
/-- Distributivity: a part of the sum of `y` and `z` is part of `y`, part of `z`, or the sum of a
part of each. -/
def Distributivity : Prop := ∀ ⦃x y z s : X⦄, IsLUB {y, z} s → x ≤ s →
  x ≤ y ∨ x ≤ z ∨ ∃ y' ≤ y, ∃ z' ≤ z, IsLUB {y', z'} x

variable (X) in
/-- The infinitary form of Distributivity: a part of the sum of a nonempty set is the sum of a set
of parts of its members. -/
def InfinitaryDistributivity : Prop := ∀ ⦃s : Set X⦄ ⦃x z : X⦄, s.Nonempty → IsLUB s x → z ≤ x →
  ∃ t : Set X, (∀ y ∈ t, ∃ x ∈ s, y ≤ x) ∧ IsLUB t z

theorem InfinitaryDistributivity.filtration (h : InfinitaryDistributivity X) : Filtration X :=
  fun s x ⟨a, ha⟩ hx z hz ↦ by
    obtain ⟨t, ht, htz⟩ := h ⟨a, ha⟩ hx hz
    obtain rfl | ⟨y, hy⟩ := t.eq_empty_or_nonempty
    · exact ⟨a, ha, .of_le (htz.2 (by simp))⟩
    · obtain ⟨b, hb, hyb⟩ := ht y hy
      exact ⟨b, hb, y, htz.1 hy, hyb⟩

/-- With least upper bounds and Weak Supplementation, infinitary Distributivity axiomatizes
classical mereology. -/
theorem isClassical_iff_infinitaryDistributivity : IsClassical X ↔
    (∀ s : Set X, s.Nonempty → ∃ x, IsLUB s x) ∧ WeakSupplementation X ∧
      InfinitaryDistributivity X := by
  rw [isClassical_iff_filtration]
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun s x z hs hx hz ↦ ?_⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.filtration⟩⟩
  have hS := (isClassical_iff_filtration.2 h).remainder.strong
  refine ⟨{y | y ≤ z ∧ ∃ b ∈ s, y ≤ b}, fun _ hy ↦ hy.2, fun _ hy ↦ hy.1, fun u hu ↦
    hS.le_of_forall_overlap fun w hw ↦ ?_⟩
  obtain ⟨b, hb, v, hvw, hvb⟩ := h.2.2 hs hx w (hw.trans hz)
  exact ⟨v, hvw, hu ⟨hvw.trans hw, b, hb, hvb⟩⟩

theorem Distributivity.filtration [Finite X] (hL : ∀ s : Set X, s.Nonempty → ∃ x, IsLUB s x)
    (hD : Distributivity X) : Filtration X := by
  suffices H : ∀ s : Set X, s.Finite → s.Nonempty → ∀ x, IsLUB s x → ∀ y ≤ x, ∃ z ∈ s, Overlap y z
    from fun s x hs hx ↦ H s s.toFinite hs x hx
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => rintro ⟨_, ⟨⟩⟩
  | @insert a s _ _ ih =>
    intro _ x hx y hy
    obtain rfl | hne := s.eq_empty_or_nonempty
    · exact ⟨a, .inl rfl, .of_le (hy.trans (hx.2 (by simp [upperBounds])))⟩
    obtain ⟨u, hu⟩ := hL s hne
    have hau : IsLUB {a, u} x := ⟨by
      rintro _ (rfl | rfl)
      exacts [hx.1 (.inl rfl), hu.2 fun b hb ↦ hx.1 (.inr hb)], fun v hv ↦ hx.2 <| by
        rintro b (rfl | hb)
        exacts [hv (.inl rfl), (hu.1 hb).trans (hv (.inr rfl))]⟩
    have key : Overlap y a ∨ Overlap y u := by
      obtain h | h | ⟨a', ha, u', -, h'⟩ := hD hau hy
      exacts [.inl (.of_le h), .inr (.of_le h), .inl ⟨a', h'.1 (.inl rfl), ha⟩]
    obtain h | ⟨v, hvy, hvu⟩ := key
    · exact ⟨a, .inl rfl, h⟩
    · obtain ⟨b, hb, ho⟩ := ih hne u hu v hvu
      exact ⟨b, .inr hb, ho.mono hvy le_rfl⟩

-- Section 3.1
theorem Distributivity.isClassical [Finite X] (hL : ∀ s : Set X, s.Nonempty → ∃ x, IsLUB s x)
    (hW : WeakSupplementation X) (hD : Distributivity X) : IsClassical X :=
  isClassical_iff_filtration.2 ⟨hL, hW, hD.filtration hL⟩

end Axioms

section Models

variable {X : Type*} [PartialOrder X] [Finite X]

theorem exists_isFusion (h : ∀ x y : X, ∃ z, IsFusion {x, y} z) (s : Set X) (hs : s.Nonempty) :
    ∃ z, IsFusion s z := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a s _ _ ih =>
    have ha : IsFusion {a} a := ⟨by simp, fun z hz ↦ ⟨a, rfl, .of_le hz⟩⟩
    obtain rfl | hne := s.eq_empty_or_nonempty
    · exact ⟨a, by simpa using ha⟩
    · obtain ⟨x, hx⟩ := ih hne
      exact let ⟨z, hz⟩ := h a x; ⟨z, ha.union hx hz⟩

theorem exists_isGoodmanFusion (h : ∀ x y : X, ∃ z, IsGoodmanFusion {x, y} z) (s : Set X)
    (hs : s.Nonempty) : ∃ z, IsGoodmanFusion s z := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a s _ _ ih =>
    have ha : IsGoodmanFusion {a} a := fun z ↦ by simp
    obtain rfl | hne := s.eq_empty_or_nonempty
    · exact ⟨a, by simpa using ha⟩
    · obtain ⟨x, hx⟩ := ih hne
      exact let ⟨z, hz⟩ := h a x; ⟨z, ha.union hx hz⟩

/-- A family of finite sets ordered by inclusion. -/
abbrev Family (F : Finset (Finset ℕ)) : Type := {S // S ∈ F}

variable {F : Finset (Finset ℕ)}

instance : DecidableRel (Overlap (X := Family F)) := fun x y ↦
  inferInstanceAs (Decidable (∃ z, z ≤ x ∧ z ≤ y))

instance (x y z : Family F) : Decidable (IsFusion {x, y} z) :=
  decidable_of_iff ((x ≤ z ∧ y ≤ z) ∧ ∀ w ≤ z, Overlap w x ∨ Overlap w y) (by simp [IsFusion])

instance (x y z : Family F) : Decidable (IsGoodmanFusion {x, y} z) :=
  decidable_of_iff (∀ w, Overlap w z ↔ Overlap w x ∨ Overlap w y) (by simp [IsGoodmanFusion])

/-- The model M. 1: `a` is part of `b` and of `c`. -/
abbrev M1 := Family {{0}, {0, 1}, {0, 2}}

/-- The model M. 4: `a` and `b` are parts of `c` and of `d`. -/
abbrev M4 := Family {{0}, {1}, {0, 1, 2}, {0, 1, 3}}

/-- The model M. 5: M. 4 with an `e` of which everything is part. -/
abbrev M5 := Family {{0}, {1}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}}

/-- The model M. 6: each two of `a`, `b` and `c` are the proper parts of one of `i`, `j` and `k`,
and all three are the proper parts of `o`. -/
abbrev M6 := Family {{0}, {1}, {2}, {0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {0, 1, 2, 6}}

theorem M1.exists_isGoodmanFusion_not_isFusion :
    (∀ s : Set M1, s.Nonempty → ∃ z, IsGoodmanFusion s z) ∧
      ∃ x y : M1, ¬ ∃ z, IsFusion {x, y} z :=
  ⟨exists_isGoodmanFusion (by decide), by decide⟩

/-- Weak Supplementation and a Goodman fusion of every nonempty set give neither products nor
binary least upper bounds. -/
theorem M4.weakSupplementation_not_products : WeakSupplementation M4 ∧
    (∀ s : Set M4, s.Nonempty → ∃ z, IsGoodmanFusion s z) ∧
      ¬ Products M4 ∧ ∃ x y : M4, ¬ ∃ z, IsLUB {x, y} z := by
  refine ⟨by unfold WeakSupplementation; decide, exists_isGoodmanFusion (by decide), ?_, ?_⟩
  · simp only [Products, isGLB_iff_le_iff, mem_lowerBounds, mem_insert_iff, mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    decide
  · simp only [isLUB_iff_le_iff, mem_upperBounds, mem_insert_iff, mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    decide

theorem M5.exists_isFusion_not_products :
    (∀ s : Set M5, s.Nonempty → ∃ z, IsFusion s z) ∧ ¬ Products M5 := by
  refine ⟨exists_isFusion (by decide), ?_⟩
  simp only [Products, isGLB_iff_le_iff, mem_lowerBounds, mem_insert_iff, mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  decide

theorem M6.existsUnique_isGoodmanFusion_not_isClassical :
    (∀ s : Set M6, s.Nonempty → ∃! z, IsGoodmanFusion s z) ∧ ¬ IsClassical M6 := by
  refine ⟨fun s hs ↦ ?_, fun h ↦ absurd h.remainder.strong (by
    unfold StrongSupplementation; decide)⟩
  obtain ⟨z, hz⟩ := exists_isGoodmanFusion (X := M6) (by decide) s hs
  have hext : ∀ x y : M6, (∀ w, Overlap w x ↔ Overlap w y) → x = y := by decide
  exact ⟨z, hz, fun y hy ↦ hext y z fun w ↦ (hy w).trans (hz w).symm⟩

end Models

/-- The nonempty subsets of `A` that are finite or all of `A`. -/
abbrev FiniteOrUniv (A : Type*) : Type _ := {S : Set A // S.Nonempty ∧ (S.Finite ∨ S = univ)}

namespace FiniteOrUniv

variable {A : Type*} {x y z s : FiniteOrUniv A}

/-- The singleton of `a`. -/
def single (a : A) : FiniteOrUniv A := ⟨{a}, singleton_nonempty a, .inl (finite_singleton a)⟩

theorem overlap_iff : Overlap x y ↔ (x.1 ∩ y.1).Nonempty :=
  ⟨fun ⟨z, hzx, hzy⟩ ↦ z.2.1.mono (subset_inter hzx hzy), fun ⟨a, hax, hay⟩ ↦
    ⟨single a, singleton_subset_iff.2 hax, singleton_subset_iff.2 hay⟩⟩

theorem strongSupplementation : StrongSupplementation (FiniteOrUniv A) := fun x y hyx ↦
  let ⟨a, hay, hax⟩ := not_subset.1 hyx
  ⟨single a, singleton_subset_iff.2 hay, fun h ↦ hax (by simpa [single] using overlap_iff.1 h)⟩

variable [Infinite A]

theorem exists_isLUB (S : Set (FiniteOrUniv A)) (hS : S.Nonempty) : ∃ u, IsLUB S u := by
  obtain ⟨x₀, hx₀⟩ := hS
  by_cases hU : (⋃ x ∈ S, x.1).Finite
  · exact ⟨⟨⋃ x ∈ S, x.1, x₀.2.1.mono (subset_biUnion_of_mem (u := fun x ↦ x.1) hx₀), .inl hU⟩,
      fun x hx ↦ subset_biUnion_of_mem (u := fun x ↦ x.1) hx, fun u hu ↦ iUnion₂_subset hu⟩
  · refine ⟨⟨univ, univ_nonempty, .inr rfl⟩, fun x _ ↦ subset_univ _, fun u hu ↦ ?_⟩
    rcases u.2.2 with hfin | huniv
    · exact absurd (hfin.subset (iUnion₂_subset hu)) hU
    · exact huniv.ge

omit [Infinite A] in
theorem isLUB_pair_iff : IsLUB {y, z} s ↔ s.1 = y.1 ∪ z.1 := by
  have hmem : (y.1 ∪ z.1).Nonempty ∧ ((y.1 ∪ z.1).Finite ∨ y.1 ∪ z.1 = univ) :=
    ⟨y.2.1.inl, by
      rcases y.2.2 with hy | hy
      · rcases z.2.2 with hz | hz
        · exact .inl (hy.union hz)
        · exact .inr (by rw [hz, union_univ])
      · exact .inr (by rw [hy, univ_union])⟩
  have hlub : IsLUB {y, z} (⟨y.1 ∪ z.1, hmem⟩ : FiniteOrUniv A) :=
    ⟨by rintro _ (rfl | rfl); exacts [subset_union_left, subset_union_right],
      fun u hu ↦ union_subset (hu (.inl rfl)) (hu (.inr rfl))⟩
  exact ⟨fun h ↦ congrArg Subtype.val (h.unique hlub), fun h ↦ by
    rwa [show s = ⟨y.1 ∪ z.1, hmem⟩ from Subtype.ext h]⟩

theorem distributivity : Distributivity (FiniteOrUniv A) := fun x y z s hs hx ↦ by
  have hs' : s.1 = y.1 ∪ z.1 := isLUB_pair_iff.1 hs
  have hxs : x.1 ⊆ y.1 ∪ z.1 := hs' ▸ hx
  by_cases hxy : x ≤ y
  · exact .inl hxy
  by_cases hxz : x ≤ z
  · exact .inr (.inl hxz)
  obtain ⟨a, hax, hay⟩ := not_subset.1 hxy
  obtain ⟨b, hbx, hbz⟩ := not_subset.1 hxz
  have hfin : x.1.Finite := by
    refine x.2.2.resolve_right fun hx ↦ ?_
    have huniv : y.1 ∪ z.1 = univ := univ_subset_iff.1 (by rwa [hx] at hxs)
    rcases y.2.2 with hy | hy
    · rcases z.2.2 with hz | hz
      · exact infinite_univ (huniv ▸ hy.union hz)
      · exact hxz (show x.1 ⊆ z.1 by rw [hz]; exact subset_univ _)
    · exact hxy (show x.1 ⊆ y.1 by rw [hy]; exact subset_univ _)
  refine .inr (.inr ⟨⟨x.1 ∩ y.1, ⟨b, hbx, (hxs hbx).resolve_right hbz⟩,
      .inl (hfin.subset inter_subset_left)⟩, inter_subset_right,
    ⟨x.1 ∩ z.1, ⟨a, hax, (hxs hax).resolve_left hay⟩, .inl (hfin.subset inter_subset_left)⟩,
    inter_subset_right, isLUB_pair_iff.2 ?_⟩)
  rw [← inter_union_distrib_left, inter_eq_left.2 hxs]

-- The singletons other than `{a}` have least upper bound `A`, and `{a}` overlaps none of them.
theorem not_filtration : ¬ Filtration (FiniteOrUniv A) := fun h ↦ by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  obtain ⟨b, hb⟩ := exists_ne a
  have hlub : IsLUB (single '' {a}ᶜ) (⟨univ, univ_nonempty, .inr rfl⟩ : FiniteOrUniv A) := by
    refine ⟨fun x _ ↦ subset_univ _, fun u hu ↦ ?_⟩
    have hsub : {a}ᶜ ⊆ u.1 := fun b hb ↦ hu ⟨b, hb, rfl⟩ (mem_singleton b)
    rcases u.2.2 with hfin | huniv
    · exact absurd (hfin.subset hsub) (finite_singleton a).infinite_compl
    · exact huniv.ge
  obtain ⟨_, ⟨c, hc, rfl⟩, ho⟩ := h (nonempty_of_mem (mem_image_of_mem single hb)) hlub (single a)
    (show (single a).1 ⊆ univ from subset_univ _)
  exact hc (by simpa [single, eq_comm] using overlap_iff.1 ho)

/-- On an infinite `A` every nonempty set has a least upper bound, Weak Supplementation and
Distributivity hold, and the structure is not a classical mereology. -/
theorem not_isClassical : (∀ s : Set (FiniteOrUniv A), s.Nonempty → ∃ x, IsLUB s x) ∧
    WeakSupplementation (FiniteOrUniv A) ∧ Distributivity (FiniteOrUniv A) ∧
      ¬ IsClassical (FiniteOrUniv A) :=
  ⟨exists_isLUB, strongSupplementation.weak, distributivity,
    fun h ↦ not_filtration h.remainder.filtration⟩

end FiniteOrUniv

section BooleanAlgebra

/-- A join-semilattice with a least element in which everything has a strong complement is a
Boolean algebra. -/
noncomputable abbrev booleanAlgebra {B : Type*} [SemilatticeSup B] [OrderBot B]
    (h : ∀ x : B, ∃ z, Disjoint z x ∧ ∀ y, (Disjoint y x → y ≤ z) ∧ (Disjoint y z → y ≤ x)) :
    BooleanAlgebra B :=
  let c x := (h x).choose
  have hc x : Disjoint (c x) x := (h x).choose_spec.1
  have le_iff x y : y ≤ c x ↔ Disjoint y x :=
    ⟨fun hy ↦ (hc x).mono_left hy, ((h x).choose_spec.2 y).1⟩
  have cc x : c (c x) = x :=
    (((h x).choose_spec.2 _).2 (hc (c x))).antisymm ((le_iff _ _).2 (hc x).symm)
  have comm x y : y ≤ c x ↔ x ≤ c y := by rw [le_iff, le_iff, disjoint_comm]
  have anti {x y : B} (hxy : x ≤ y) : c y ≤ c x := (le_iff _ _).2 ((hc y).mono_right hxy)
  letI : Lattice B :=
    { ‹SemilatticeSup B› with
      inf x y := c (c x ⊔ c y)
      inf_le_left x y := (anti le_sup_left).trans (cc x).le
      inf_le_right x y := (anti le_sup_right).trans (cc y).le
      le_inf x y z hxy hxz := (comm _ _).1 (sup_le (anti hxy) (anti hxz)) }
  letI : DistribLattice B := .ofInfSupLe fun x y z ↦ by
    rw [← cc (x ⊓ y ⊔ x ⊓ z), le_iff]
    intro t ht ht'
    have key : ∀ v, x ⊓ v ≤ x ⊓ y ⊔ x ⊓ z → v ≤ c t := fun v hv ↦ (comm _ _).1 <|
      (le_iff _ _).2 fun w hwt hwv ↦
        (hc _) (hwt.trans ht') ((le_inf (hwt.trans (ht.trans inf_le_left)) hwv).trans hv)
    exact (hc t) ((ht.trans inf_le_right).trans
      (sup_le (key y le_sup_left) (key z le_sup_right))) le_rfl
  { ‹DistribLattice B›, ‹OrderBot B› with
    top := c ⊥
    le_top x := (le_iff _ _).2 disjoint_bot_right
    compl := c
    inf_compl_le_bot x := (hc x).symm.le_bot
    top_le_sup_compl x := by
      rw [← cc (x ⊔ c x), le_iff]
      refine fun t _ ht ↦ hc x ?_ ?_
      · exact ht.trans (anti le_sup_left)
      · exact ht.trans ((anti le_sup_right).trans (cc x).le) }

-- Section 4.6
theorem isStrongComplement_compl {B : Type*} [BooleanAlgebra B] (x : B) :
    Disjoint xᶜ x ∧ ∀ y, (Disjoint y x → y ≤ xᶜ) ∧ (Disjoint y xᶜ → y ≤ x) :=
  ⟨disjoint_compl_left, fun _ ↦ ⟨le_compl_iff_disjoint_right.2, disjoint_compl_right_iff.1⟩⟩

end BooleanAlgebra

end Hovda2009
