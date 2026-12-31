module

public import Linglib.Core.Order.BooleanSubalgebra
public import Linglib.Semantics.Alternatives.Symmetric

/-!
# Domains of exhaustification

In Trinh and Haida's formulation a *domain of exhaustification* for a sentence is a set of its
formal alternatives that contains the sentence and every formal alternative in the Boolean
subalgebra the set generates. A domain that holds one of two symmetric alternatives holds the other
whenever it is a formal alternative.

## Main definitions

* `Exhaustification.IsDomain`: a set of formal alternatives that keeps the sentence and every
  formal alternative in its Boolean closure.

## Main results

* `Exhaustification.isDomain_iff_exists`: the domains are the traces, on the formal alternatives, of
  the Boolean subalgebras that contain the sentence.
* `Exhaustification.IsDomain.mem_of_isSymmetric`: a domain does not separate symmetric alternatives.

## References

* [trinh-haida-2015]
-/

@[expose] public section

namespace Exhaustification

open BooleanSubalgebra

variable {W : Type*} {F A : Set (Set W)} {S S₁ S₂ : Set W}

/-- `A` is a domain of exhaustification for the prejacent `S` with formal alternatives `F` when it
is a subset of `F` containing `S` and every member of `F` in its Boolean closure
([trinh-haida-2015]). -/
structure IsDomain (F : Set (Set W)) (S : Set W) (A : Set (Set W)) : Prop where
  /-- The domain is a set of formal alternatives. -/
  subset : A ⊆ F
  /-- The domain contains the prejacent. -/
  self_mem : S ∈ A
  /-- The domain contains every formal alternative in its Boolean closure. -/
  closed : ∀ S' ∈ F, S' ∈ closure A → S' ∈ A

theorem isDomain_self (hS : S ∈ F) : IsDomain F S F := ⟨subset_rfl, hS, fun _ h _ ↦ h⟩

theorem isDomain_inter (C : BooleanSubalgebra (Set W)) (hS : S ∈ F) (hC : S ∈ C) :
    IsDomain F S (F ∩ C) :=
  ⟨Set.inter_subset_left, ⟨hS, hC⟩, fun _ hS' hc ↦
    ⟨hS', closure_le.2 Set.inter_subset_right hc⟩⟩

theorem IsDomain.inter_closure (hA : IsDomain F S A) : F ∩ closure A = A :=
  Set.Subset.antisymm (fun S' h ↦ hA.closed S' h.1 h.2) fun _ h ↦ ⟨hA.subset h, subset_closure h⟩

/-- The domains are the sets of formal alternatives lying in a Boolean subalgebra that contains
the prejacent. -/
theorem isDomain_iff_exists (hS : S ∈ F) :
    IsDomain F S A ↔ ∃ C : BooleanSubalgebra (Set W), S ∈ C ∧ F ∩ C = A :=
  ⟨fun hA ↦ ⟨_, subset_closure hA.self_mem, hA.inter_closure⟩, by
    rintro ⟨C, hC, rfl⟩
    exact isDomain_inter C hS hC⟩

theorem IsDomain.compl_mem (hA : IsDomain F S A) (h₁ : S₁ ∈ A) (h₂ : S₁ᶜ ∈ F) : S₁ᶜ ∈ A :=
  hA.closed _ h₂ (BooleanSubalgebra.compl_mem (subset_closure h₁))

theorem IsDomain.mem_of_isSymmetric (hA : IsDomain F S A) (h : Alternatives.IsSymmetric S S₁ S₂)
    (h₁ : S₁ ∈ A) (h₂ : S₂ ∈ F) : S₂ ∈ A :=
  hA.closed S₂ h₂ (h.mem_of_mem (subset_closure hA.self_mem) (subset_closure h₁))

end Exhaustification
