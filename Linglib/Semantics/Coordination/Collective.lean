module

public import Linglib.Core.Data.Set.Sups
public import Linglib.Semantics.Quantifier.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Minimal

/-!
# Collective conjunction

*John and Mary met* says that the plurality of John and Mary met. On individuals the collective
*and* forms their sum `a ⊔ b`. On sets of pluralities, such as the denotations of noun phrases, it
forms the sums of a member of each, which is the set of pointwise sups `S ⊻ T`, and on singletons
it is the sum of two individuals again. The intersective *and* is the infimum `S ⊓ T` of
`Semantics/Coordination/Basic.lean`.

The literature is divided between accounts on which one or the other is the meaning of *and*. This
file compares the two operations. The intersective conjunction is contained in the collective one,
`Set.inter_subset_sups`, and two increasing quantifiers have the same conjunction on both,
`IsUpperSet.sups_eq_inter`. The collective conjunction entails its first conjunct, whatever the
second, exactly when the first is increasing, `Set.forall_sups_subset_iff`.

The two differ on other sets of pluralities, such as the minimal sets of a quantifier. Conjoining
two quantifiers intersectively and then taking minimal sets gives the collective conjunction of
their minimal sets when the two live on disjoint sets, and the minimal members of that conjunction
when they are increasing and the domain is finite.

## Main results

* `Quantifier.setOf_minimal_inf_of_disjoint`: the minimal sets of the intersective conjunction of
  two quantifiers living on disjoint sets are the collective conjunction of their minimal sets.
* `Quantifier.minimal_inf_iff`: the minimal sets of the intersective conjunction of two increasing
  quantifiers are the minimal members of the collective conjunction of their minimal sets.
* `Quantifier.Det.some_and_some_of_some_sups`: with a distributive predicate, a collective
  conjunction entails the conjunction of sentences.

## Implementation notes

The collective conjunction has no name of its own, since it is `⊻` and the lemmas on `⊻` apply to
it. Its entry for sets of pluralities is that of Heycock and Zamparelli. Champollion observes that
taking minimal sets of the intersective conjunction of two raised nouns gives the same result when
the nouns are disjoint; the statements here for arbitrary quantifiers are generalizations of that
observation and are not in the sources.

## References

* [link-1983]
* [heycock-zamparelli-2005]
* [champollion-2016b]
-/

public section

namespace Quantifier

open Set SetFamily

variable {E α : Type*} {Q Q' : Quantifier E} {A B P : Set E}

/-- The minimal sets of the intersective conjunction of two quantifiers that live on disjoint sets
are the collective conjunction of their minimal sets. -/
theorem setOf_minimal_inf_of_disjoint (hQ : Set.DependsOn Q A) (hQ' : Set.DependsOn Q' B)
    (h : Disjoint A B) :
    {P | Minimal (Q ⊓ Q') P} = {P | Minimal Q P} ⊻ {P | Minimal Q' P} := by
  have hl {M W : Set E} (hM : M ⊆ A) (hW : W ⊆ B) : A ∩ (M ∪ W) = M := by
    rw [inter_union_distrib_left, inter_eq_right.2 hM, (h.mono_right hW).inter_eq, union_empty]
  have hr {M W : Set E} (hM : M ⊆ A) (hW : W ⊆ B) : B ∩ (M ∪ W) = W := by
    rw [inter_union_distrib_left, inter_eq_right.2 hW, (h.symm.mono_right hM).inter_eq, empty_union]
  have key {M W : Set E} (hM : M ⊆ A) (hW : W ⊆ B) : (Q ⊓ Q') (M ∪ W) ↔ Q M ∧ Q' W := by
    change Q _ ∧ Q' _ ↔ _
    rw [← hQ.apply_inter (M ∪ W), ← hQ'.apply_inter (M ∪ W), hl hM hW, hr hM hW]
  have hsub {C M : Set E} {R : Quantifier E} (hR : Set.DependsOn R C) (hM : Minimal R M) : M ⊆ C :=
    (hM.le_of_le ((hR.apply_inter M).mpr hM.prop) inter_subset_right).trans inter_subset_left
  ext P
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hQP : Q (A ∩ P) := (hQ.apply_inter P).mpr hP.prop.1
    have hQP' : Q' (B ∩ P) := (hQ'.apply_inter P).mpr hP.prop.2
    have hle {M W : Set E} (hM : M ⊆ A ∩ P) (hW : W ⊆ B ∩ P) (hQM : Q M) (hQW : Q' W) :
        P ⊆ M ∪ W :=
      hP.le_of_le ((key (hM.trans inter_subset_left) (hW.trans inter_subset_left)).2 ⟨hQM, hQW⟩)
        (union_subset (hM.trans inter_subset_right) (hW.trans inter_subset_right))
    refine ⟨A ∩ P, ⟨hQP, fun M hM hMA ↦ ?_⟩, B ∩ P, ⟨hQP', fun W hW hWB ↦ ?_⟩,
      (union_subset inter_subset_right inter_subset_right).antisymm (hle le_rfl le_rfl hQP hQP')⟩
    · exact (inter_subset_inter_right A (hle hMA le_rfl hM hQP')).trans
        (hl (hMA.trans inter_subset_left) inter_subset_left).le
    · exact (inter_subset_inter_right B (hle le_rfl hWB hQP hW)).trans
        (hr inter_subset_left (hWB.trans inter_subset_left)).le
  · rintro ⟨M, hM, W, hW, rfl⟩
    refine ⟨(key (hsub hQ hM) (hsub hQ' hW)).2 ⟨hM.prop, hW.prop⟩,
      fun X hX hXP ↦ union_subset ?_ ?_⟩
    · exact (hM.le_of_le ((hQ.apply_inter X).mpr hX.1) ((inter_subset_inter_right A hXP).trans
        (hl (hsub hQ hM) (hsub hQ' hW)).le)).trans inter_subset_right
    · exact (hW.le_of_le ((hQ'.apply_inter X).mpr hX.2) ((inter_subset_inter_right B hXP).trans
        (hr (hsub hQ hM) (hsub hQ' hW)).le)).trans inter_subset_right

/-- On a finite domain, the minimal sets of the intersective conjunction of two increasing
quantifiers are the minimal members of the collective conjunction of their minimal sets. -/
theorem minimal_inf_iff [Finite E] (hQ : Monotone Q) (hQ' : Monotone Q') :
    Minimal (Q ⊓ Q') P ↔ Minimal (· ∈ {M | Minimal Q M} ⊻ {W | Minimal Q' W}) P :=
  IsUpperSet.minimal_mem_inter_iff (s := {P | Q P}) (t := {P | Q' P})
    (fun _ _ h ↦ hQ h) (fun _ _ h ↦ hQ' h)

/-- If a predicate that holds of the parts of what it holds of holds of some member of a collective
conjunction, it holds of some member of each conjunct. -/
theorem Det.some_and_some_of_some_sups [SemilatticeSup α] {S T V : Set α} (hV : IsLowerSet V)
    (h : Det.some (S ⊻ T) V) : Det.some S V ∧ Det.some T V :=
  let ⟨_, ⟨a, ha, b, hb, hab⟩, hx⟩ := h
  ⟨⟨a, ha, hV (hab ▸ le_sup_left) hx⟩, b, hb, hV (hab ▸ le_sup_right) hx⟩

end Quantifier
