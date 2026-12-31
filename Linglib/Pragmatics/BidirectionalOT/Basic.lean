module

public import Linglib.Pragmatics.BidirectionalOT.Preferences
public import Mathlib.Order.FixedPoints

/-!
# Strong and weak bidirection

A set of form-meaning pairs blocks a pair when the speaker or the hearer prefers one of its
members to it. Strong bidirection keeps the pairs of a generator that the generator does not
block, so that neither the speaker nor the hearer prefers another pair of the generator. Weak
bidirection keeps a set `S` of pairs with `S = {p ∈ pairs | S does not block p}`, the pairs that
no surviving pair blocks.

A set kept by weak bidirection need not exist or be unique. When preference is well-founded on the
generator there is exactly one, the super-optimal pairs.

The rest of the theory is in the files beside this one: the mutual recursion of the speaker's and
the hearer's side in `Recursion`, the cumulative construction from a harmony in `Stages`, the
division of pragmatic labour in `DivisionOfLabour`, and the two sets as `Finset`s in `Computable`.

## Main definitions

* `BidirectionalOT.strongOptimalSet`: the pairs that the generator does not block.
* `BidirectionalOT.blockingSq`: the squared blocking step, as a monotone map.
* `BidirectionalOT.superoptimalSet`: the super-optimal pairs, the greatest fixed point of the
  squared blocking step.

## Main results

* `BidirectionalOT.mem_strongOptimalSet`: a pair is strongly optimal when neither the speaker nor
  the hearer prefers another pair of the generator.
* `BidirectionalOT.inter_upperPolar_eq_iff`: weak bidirection keeps a set iff no member blocks
  another and every other pair of the generator is blocked by a member.
* `BidirectionalOT.eq_superoptimalSet`: when preference is well-founded on the generator, the
  super-optimal pairs are the only set kept by weak bidirection.
* `BidirectionalOT.superoptimalSet_eq_strongOptimalSet`: when preference is transitive as well,
  weak bidirection keeps the strongly optimal pairs only.
* `BidirectionalOT.superoptimalSet_union`: generators between which there are no preferences are
  evaluated separately.

## Implementation notes

* The pairs of the generator that `S` does not block are written `pairs ∩ upperPolar P.anyᶜ S`,
  with mathlib's polar of a set under a relation, here the relation of not being preferred.
* The union of the two preferences is not transitive when each of them is, since a pair the
  speaker prefers to a pair the hearer prefers to a third need not compete with the third. This
  is where weak bidirection parts from strong.
* The super-optimal pairs are defined as a greatest fixed point of the squared step, which exists
  for every generator, and not as a fixed point of the step, which need not exist when preference
  is not well-founded.

## TODO

* The product of two generators, with a pair of forms preferred when each component is. Strong
  bidirection should keep the products of the strongly optimal pairs, and weak bidirection does
  not keep the products of the super-optimal ones.
* Merging two forms of one extension changes the super-optimal pairs, where the listener of
  `RSA.recurse` reads the two forms alike.

## References

* [blutner-2000]
* [jaeger-2002]
* [dekker-van-rooy-2000]
* [horn-1984]
* [atlas-levinson-1981]
-/

@[expose] public section

namespace BidirectionalOT

open Function OrderDual
open OrderHom hiding id

universe u v

variable {X : Type*} {F : Type u} {M : Type v} {α : Type*}

open Preferences

/-! ### The two versions -/

section Step

variable (pairs : Set (F × M)) (P : Preferences F M) {S : Set (F × M)} {p : F × M}

/-- The pairs that `S` does not block are those it blocks neither for the speaker nor for the
hearer. -/
theorem upperPolar_compl_any :
    upperPolar P.anyᶜ S = upperPolar P.speakerᶜ S ∩ upperPolar P.hearerᶜ S := by
  ext p
  simp only [Set.mem_inter_iff, mem_upperPolar_iff, Pi.compl_apply, compl_iff_not, any, not_or,
    ← forall_and]

/-- Strong bidirection keeps the pairs that no pair of `pairs` blocks. -/
def strongOptimalSet : Set (F × M) := pairs ∩ upperPolar P.anyᶜ pairs

variable {pairs P} in
/-- A pair is strongly optimal when neither the speaker nor the hearer prefers another pair of
the generator, the Nash equilibria of the game of the two. -/
theorem mem_strongOptimalSet : p ∈ strongOptimalSet pairs P ↔
    p ∈ pairs ∧ (∀ q ∈ pairs, ¬ P.speaker q p) ∧ ∀ q ∈ pairs, ¬ P.hearer q p := by
  rw [strongOptimalSet, upperPolar_compl_any]
  exact Iff.rfl

/-- The squared blocking step, which keeps the pairs blocked by no pair that `S` leaves. -/
def blockingSq : Set (F × M) →o Set (F × M) where
  toFun S := pairs ∩ upperPolar P.anyᶜ (pairs ∩ upperPolar P.anyᶜ S)
  monotone' _ _ h := Set.inter_subset_inter_right _
    (upperPolar_anti _ (Set.inter_subset_inter_right _ (upperPolar_anti _ h)))

@[simp] theorem blockingSq_apply (S : Set (F × M)) :
    blockingSq pairs P S = pairs ∩ upperPolar P.anyᶜ (pairs ∩ upperPolar P.anyᶜ S) := rfl

variable {pairs P} in
/-- Weak bidirection keeps a set iff no member blocks another and every other pair of the generator
is blocked by a member. -/
theorem inter_upperPolar_eq_iff : pairs ∩ upperPolar P.anyᶜ S = S ↔ S ⊆ pairs ∧
    (∀ p ∈ S, ∀ q ∈ S, ¬ P.any q p) ∧ ∀ p ∈ pairs, p ∉ S → ∃ q ∈ S, P.any q p := by
  refine ⟨fun h ↦ ⟨h ▸ Set.inter_subset_left, fun p hp ↦ ?_, fun p hp hpS ↦ ?_⟩,
    fun ⟨hS, hi, he⟩ ↦ Set.ext fun p ↦ ⟨fun hp ↦ not_not.1 fun hpS ↦ ?_,
      fun hp ↦ ⟨hS hp, hi p hp⟩⟩⟩
  · exact (h.symm ▸ hp : p ∈ pairs ∩ _).2
  · by_contra! hd
    exact hpS (h ▸ ⟨hp, hd⟩)
  · obtain ⟨q, hq, hqp⟩ := he p hp.1 hpS
    exact hp.2 hq hqp

/-- The super-optimal pairs, the greatest fixed point of the squared blocking step. When
preference is well-founded on the generator it is the unique fixed point of the step itself, the
x-optimal pairs of [jaeger-2002]. -/
noncomputable def superoptimalSet : Set (F × M) := (blockingSq pairs P).gfp

theorem superoptimalSet_subset : superoptimalSet pairs P ⊆ pairs := by
  rw [superoptimalSet, ← (blockingSq pairs P).map_gfp]
  exact Set.inter_subset_left

/-- Optimal pairs are super-optimal. -/
theorem strongOptimalSet_subset_superoptimalSet :
    strongOptimalSet pairs P ⊆ superoptimalSet pairs P :=
  le_gfp _ (Set.inter_subset_inter_right _ (upperPolar_anti _ Set.inter_subset_left))

/-- When preference is well-founded on the generator, weak bidirection keeps the super-optimal
pairs. -/
theorem inter_upperPolar_superoptimalSet (h : pairs.WellFoundedOn P.any) :
    pairs ∩ upperPolar P.anyᶜ (superoptimalSet pairs P) = superoptimalSet pairs P :=
  Set.WellFoundedOn.eq_of_inter_upperPolar_compl_eq (r := P.any) (r' := P.any)
    (by rwa [sup_idem])
    (congrArg (pairs ∩ upperPolar P.anyᶜ ·) (blockingSq pairs P).map_gfp)
    (blockingSq pairs P).map_gfp

/-- A pair is super-optimal iff it lies in the generator and no super-optimal pair blocks it. -/
theorem mem_superoptimalSet (h : pairs.WellFoundedOn P.any) :
    p ∈ superoptimalSet pairs P ↔ p ∈ pairs ∧ ∀ q ∈ superoptimalSet pairs P, ¬ P.any q p := by
  conv_lhs => rw [← inter_upperPolar_superoptimalSet pairs P h]
  exact Iff.rfl

/-- When preference is well-founded on the generator, the super-optimal pairs are the only set
kept by weak bidirection. -/
theorem eq_superoptimalSet (h : pairs.WellFoundedOn P.any)
    (hS : pairs ∩ upperPolar P.anyᶜ S = S) : S = superoptimalSet pairs P :=
  Set.WellFoundedOn.eq_of_inter_upperPolar_compl_eq (r := P.any) (r' := P.any)
    (by rwa [sup_idem]) (by rw [hS, hS]) (blockingSq pairs P).map_gfp

variable {pairs P}

/-- When preference is transitive and well-founded on the generator, weak bidirection keeps the
strongly optimal pairs only. -/
theorem superoptimalSet_eq_strongOptimalSet [IsTrans (F × M) P.any]
    (h : pairs.WellFoundedOn P.any) : superoptimalSet pairs P = strongOptimalSet pairs P := by
  refine (eq_superoptimalSet pairs P (S := strongOptimalSet pairs P) h (Set.ext fun p ↦
    and_congr_right fun _ ↦ ⟨fun hp q hq hqp ↦ ?_, fun hp q hq ↦ hp hq.1⟩)).symm
  obtain ⟨s, hs, hsp, hmin⟩ := h.exists_rel_forall_not subset_rfl ⟨q, hq, hqp⟩
  exact hp ⟨hs, hmin⟩ hsp

theorem mem_superoptimalSet_ofHarmony [LT α] {f : F × M → α} (h : (f '' pairs).IsWF) :
    p ∈ superoptimalSet pairs (ofHarmony f) ↔
      p ∈ pairs ∧ ¬ ∃ q ∈ superoptimalSet pairs (ofHarmony f), Competes q p ∧ f q < f p := by
  rw [mem_superoptimalSet pairs _ (wellFoundedOn_ofHarmony h)]
  simp only [any_ofHarmony_iff, not_exists, not_and]

/-! ### Locality -/

/-- Generators between which neither the speaker nor the hearer has a preference are evaluated
separately. -/
theorem superoptimalSet_union {A B : Set (F × M)} (hwf : (A ∪ B).WellFoundedOn P.any)
    (h : ∀ p ∈ A, ∀ q ∈ B, ¬ P.any p q ∧ ¬ P.any q p) :
    superoptimalSet (A ∪ B) P = superoptimalSet A P ∪ superoptimalSet B P := by
  have hA := hwf.subset Set.subset_union_left
  have hB := hwf.subset Set.subset_union_right
  have hAB : ∀ {p}, p ∈ A → ∀ q ∈ superoptimalSet B P, ¬ P.any q p :=
    fun hp q hq ↦ (h _ hp q (superoptimalSet_subset B P hq)).2
  have hBA : ∀ {p}, p ∈ B → ∀ q ∈ superoptimalSet A P, ¬ P.any q p :=
    fun hp q hq ↦ (h q (superoptimalSet_subset A P hq) _ hp).1
  refine (eq_superoptimalSet _ P hwf ?_).symm
  ext p
  rw [upperPolar_union, Set.mem_union, mem_superoptimalSet A P hA, mem_superoptimalSet B P hB]
  constructor
  · rintro ⟨hp | hp, hbA, hbB⟩
    · exact .inl ⟨hp, hbA⟩
    · exact .inr ⟨hp, hbB⟩
  · rintro (⟨hp, hb⟩ | ⟨hp, hb⟩)
    · exact ⟨.inl hp, hb, hAB hp⟩
    · exact ⟨.inr hp, hBA hp, hb⟩

/-- Relabelling forms and meanings injectively relabels the super-optimal pairs of a harmony. -/
theorem superoptimalSet_image [LT α] {f : F × M → α} {F' : Type*} {M' : Type*} {φ : F' → F}
    {ψ : M' → M} (hφ : Injective φ) (hψ : Injective ψ) (pairs : Set (F' × M'))
    (hf : (f '' (Prod.map φ ψ '' pairs)).IsWF) :
    superoptimalSet (Prod.map φ ψ '' pairs) (ofHarmony f) =
      Prod.map φ ψ '' superoptimalSet pairs (ofHarmony (f ∘ Prod.map φ ψ)) := by
  have hf' : ((f ∘ Prod.map φ ψ) '' pairs).IsWF := by rwa [Set.image_comp]
  refine (eq_superoptimalSet _ _ (wellFoundedOn_ofHarmony hf) ?_).symm
  ext p
  simp only [Set.mem_inter_iff, mem_upperPolar_iff, Pi.compl_apply, compl_iff_not,
    any_ofHarmony_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hb⟩
    exact ⟨p, (mem_superoptimalSet_ofHarmony hf').2 ⟨hp, fun ⟨q, hq, hc, hlt⟩ ↦
      hb ⟨q, hq, rfl⟩ ⟨hc.imp (congrArg φ) (congrArg ψ), hlt⟩⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hp, hb⟩ := (mem_superoptimalSet_ofHarmony hf').1 hp
    exact ⟨⟨p, hp, rfl⟩, by
      rintro _ ⟨q, hq, rfl⟩ ⟨hc, hlt⟩
      exact hb ⟨q, hq, hc.imp (@hφ _ _) (@hψ _ _), hlt⟩⟩

end Step

end BidirectionalOT
