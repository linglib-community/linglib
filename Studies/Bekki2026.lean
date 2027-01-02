/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Studies.MarcolliChomskyBerwick2025

/-!
# Bekki (2026): Does Merge Form a Hopf Algebra?

Bekki asks which of the coproducts proposed for Merge are coassociative, and what each of them
leaves in the position that a term has moved from.

The coproduct for deletion is not coassociative. In `{α, {β, γ}}` the term `β ⊗ γ ⊗ α` has
coefficient two in one iterated coproduct and one in the other, since `{β, γ}` and its two daughters
leave the same object when they are deleted. The algebra of workspaces is commutative, so the two
iterated coproducts are not conjugate either, as they would be in a quasi-bialgebra.

A coproduct for contraction needs a label for the trace of a term that already has traces in it. It
is coassociative exactly when the label of a term stays the same when something is removed from the
term. A single label for all traces satisfies this, and so does the label that puts back what was
removed. A rule that gives different labels to different terms does not.

With the number of edges and of leaves that are not traces as its degree, the coproduct for
contraction is graded. Only an isolated trace has degree zero, and no cut of an object that is not
a trace has an isolated trace on either side.

What moved can be recovered from a trace with its label, since putting back the labels gives the
object before movement. It cannot be recovered under deletion, where two different objects may leave
the same object when the same term is removed.

## Implementation notes

Traces are not removed, which is Bekki's convention. The criterion for coassociativity is
`Minimalist.SyntacticObject.coproduct_coassoc_iff`, and the label that puts back what was removed is
`Minimalist.Cut.whole`.

Bekki derives an antipode from the grading. It is not formalized here, and neither are the
condition on semantic interpretation called Identifiability and the coproducts of other authors
that the paper compares.

## References

* [bekki-2026]
* [marcolli-chomsky-berwick-2025]
-/

@[expose] public section

namespace Bekki2026

open Minimalist SyntacticObject Workspace TensorProduct MarcolliChomskyBerwick2025

variable {α ι : Type*}

/-! ### Deletion -/

section Deletion

variable (R : Type*) [CommSemiring R]

/-- The polynomials on the syntactic objects with three leaves to choose from. -/
local notation "𝓗₃" => MvPolynomial (SyntacticObject (Fin 3)) R

/-- The object `{α, {β, γ}}`. -/
def tree : SyntacticObject (Fin 3) := leaf 0 * (leaf 1 * leaf 2)

set_option maxRecDepth 100000 in
-- Proposition 4.1: the coefficient of `β ⊗ γ ⊗ α` when what was taken out is taken apart again
-- is two.
theorem coeff₃_left :
    coeff₃ R ({leaf 1}, {leaf 2}, {leaf 0}) (Algebra.TensorProduct.assoc R R R 𝓗₃ 𝓗₃ 𝓗₃
      (Algebra.TensorProduct.map (residueCoproduct R .deletion) (.id R 𝓗₃)
        (residueCoproduct R .deletion (toPoly R {tree})))) = 2 := by
  rw [map_coproduct_id, coeff₃_sum, show (iteratedLeft .deletion {tree}).count
    ({leaf 1}, {leaf 2}, {leaf 0}) = 2 by decide, Nat.cast_ofNat]

set_option maxRecDepth 100000 in
-- Proposition 4.1: the coefficient of `β ⊗ γ ⊗ α` when what was left is taken apart again is
-- one.
theorem coeff₃_right :
    coeff₃ R ({leaf 1}, {leaf 2}, {leaf 0})
      (Algebra.TensorProduct.map (.id R 𝓗₃) (residueCoproduct R .deletion)
        (residueCoproduct R .deletion (toPoly R {tree}))) = 1 := by
  rw [map_id_coproduct, coeff₃_sum, show (iteratedRight .deletion {tree}).count
    ({leaf 1}, {leaf 2}, {leaf 0}) = 1 by decide, Nat.cast_one]

private theorem conj_eq {A : Type*} [CommSemiring A] (Φ : Aˣ) (x : A) : ↑Φ * x * ↑Φ⁻¹ = x := by
  rw [mul_right_comm, Units.mul_inv, one_mul]

/-- Proposition 4.2: no invertible element conjugates the two iterated coproducts for deletion. -/
theorem not_conjugate_deletion [CharZero R] :
    ¬ ∃ Φ : (𝓗₃ ⊗[R] (𝓗₃ ⊗[R] 𝓗₃))ˣ, ∀ x : 𝓗₃,
      Algebra.TensorProduct.map (.id R 𝓗₃) (residueCoproduct R .deletion)
          (residueCoproduct R .deletion x) =
        Φ * Algebra.TensorProduct.assoc R R R 𝓗₃ 𝓗₃ 𝓗₃ (Algebra.TensorProduct.map
          (residueCoproduct R .deletion) (.id R 𝓗₃) (residueCoproduct R .deletion x)) * ↑Φ⁻¹ := by
  rintro ⟨Φ, h⟩
  have hΦ (x : 𝓗₃ ⊗[R] (𝓗₃ ⊗[R] 𝓗₃)) : ↑Φ * x * ↑Φ⁻¹ = x := conj_eq Φ x
  have h' := h (toPoly R {tree})
  rw [hΦ] at h'
  replace h' := congrArg (coeff₃ R ({leaf 1}, {leaf 2}, {leaf 0})) h'
  rw [coeff₃_left, coeff₃_right] at h'
  simp at h'

end Deletion

/-! ### The labels of traces -/

section Labels

variable (R : Type*) [CommSemiring R]

/-- Coassociativity of the coproduct whose traces have the labels given by `l`. -/
def IsCoassoc (l : SyntacticObject (α ⊕ ι) → ι) : Prop :=
  (Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
      ((Algebra.TensorProduct.map (coproduct R l) (.id R _)).comp (coproduct R l)) =
    (Algebra.TensorProduct.map (.id R _) (coproduct R l)).comp (coproduct R l)

-- Proposition 4.3, for a rule that forgets what was removed.
theorem isCoassoc_const (i : ι) : IsCoassoc R fun _ : SyntacticObject (α ⊕ ι) ↦ i :=
  coproduct_coassoc fun _ ↦ rfl

/-- Proposition 4.4: the coproduct is coassociative when a label has everything put back. -/
theorem isCoassoc_whole : IsCoassoc R (Cut.whole : Cut α → SyntacticObject α) :=
  coproduct_coassoc whole_of_mem_cuts

/-- The coproduct is not coassociative when different terms have different labels, since a term with
something removed is a different term. -/
theorem not_isCoassoc_of_injective [CharZero R] [Nonempty α] {l : SyntacticObject (α ⊕ ι) → ι}
    (hl : Function.Injective l) : ¬ IsCoassoc R l := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty α›
  let x : SyntacticObject (α ⊕ ι) := leaf (.inl a)
  have hx : ({x}, leaf (.inr (l x)) * x) ∈ cuts l (x * x) := by
    rw [cuts_mul, mem_mulCuts]
    exact ⟨{x}, _, 0, x, Multiset.mem_add.2 (.inl (Multiset.mem_singleton_self _)),
      Multiset.mem_add.2 (.inr (Multiset.mem_singleton_self _)), add_zero _, rfl⟩
  rcases FreeCommMagma.mul_eq_mul_iff.1 (hl (coproduct_coassoc_iff.1 h hx)) with h | h <;>
    exact Sum.inr_ne_inl (FreeCommMagma.of_injective h.1)

end Labels

/-! ### The grading -/

section Grading

variable {l : SyntacticObject (α ⊕ ι) → ι} {T S : SyntacticObject (α ⊕ ι)} {F : Workspace (α ⊕ ι)}

/-- The degree of Proposition 4.5: the number of edges and of leaves that are not traces. -/
def degree (T : SyntacticObject (α ⊕ ι)) : ℕ :=
  edges T + T.leaves.countP fun a ↦ a.isLeft

theorem degree_mul (x y : SyntacticObject (α ⊕ ι)) : degree (x * y) = degree x + degree y + 2 := by
  simp only [degree, edges_mul, leaves_mul, Multiset.countP_add]
  omega

/-- Proposition 4.5: the degrees of what is removed and of what is left add up to the degree of the
object. -/
theorem degree_add (h : (F, S) ∈ cuts l T) : (F.map degree).sum + degree S = degree T := by
  refine cuts_induction (C := fun T F S ↦ (F.map degree).sum + degree S = degree T) (by simp)
    (fun S _ ↦ ?_) (fun h h' ↦ ?_) h
  · rw [Multiset.map_singleton, Multiset.sum_singleton]
    rfl
  · simp only [Multiset.map_add, Multiset.sum_add, degree_mul]
    omega

-- Only an isolated trace has degree zero.
theorem degree_eq_zero_iff : degree T = 0 ↔ ∃ i, T = leaf (.inr i) := by
  induction T using FreeCommMagma.inductionOn with
  | of a =>
    cases a with
    | inl a =>
      refine iff_of_false Nat.one_ne_zero ?_
      rintro ⟨i, h⟩
      exact Sum.inl_ne_inr (FreeCommMagma.of_injective h)
    | inr i => exact iff_of_true rfl ⟨i, rfl⟩
  | mul x y =>
    refine iff_of_false (by rw [degree_mul]; omega) ?_
    rintro ⟨i, h⟩
    exact FreeCommMagma.of_ne_mul _ _ _ h.symm

-- Proposition 4.5: a cut of an object that is not a trace has no isolated trace on either side,
-- so the objects that are not traces generate a part that is closed under the coproduct.
theorem degree_pos_of_mem_cuts (hT : 0 < degree T) (h : (F, S) ∈ cuts l T) :
    (∀ x ∈ F, 0 < degree x) ∧ 0 < degree S := by
  have hpos {x : SyntacticObject (α ⊕ ι)} : 0 < degree x ↔ ∀ i, x ≠ leaf (.inr i) := by
    rw [Nat.pos_iff_ne_zero, ne_eq, degree_eq_zero_iff, not_exists]
  refine ⟨?_, hpos.2 (ne_inr_of_mem_cuts (hpos.1 hT) h)⟩
  refine cuts_induction (C := fun _ F _ ↦ ∀ x ∈ F, 0 < degree x) (by simp)
    (fun S hS x hx ↦ ?_) (fun h h' x hx ↦ (Multiset.mem_add.1 hx).elim (h x) (h' x)) h
  rw [Multiset.mem_singleton.1 hx]
  exact hpos.2 hS

end Grading

/-! ### What movement leaves -/

section Retention

-- §5: with labels that put back what was removed, what is left determines the object before
-- movement.
theorem eq_of_mem_cuts {T T' : SyntacticObject α} {u : Cut α}
    {F F' : Workspace (α ⊕ SyntacticObject α)} (h : (F, u) ∈ cuts Cut.whole (Cut.none T))
    (h' : (F', u) ∈ cuts Cut.whole (Cut.none T')) : T = T' := by
  simpa using (whole_of_mem_cuts h).symm.trans (whole_of_mem_cuts h')

/-- §5: under deletion, what was removed and what is left do not determine the object before
movement. The removal of `β` from `{α, {β, γ}}` and from `{{α, β}, γ}` leaves `{α, γ}`. -/
theorem exists_isCut_deletion_ne :
    ∃ T T' R : SyntacticObject (Fin 3), T ≠ T' ∧
      SyntacticObject.IsCut .deletion {leaf 1} T R ∧
        SyntacticObject.IsCut .deletion {leaf 1} T' R := by
  refine ⟨leaf 0 * (leaf 1 * leaf 2), leaf 0 * leaf 1 * leaf 2, leaf 0 * leaf 2, by decide, ?_,
    ?_⟩
  · rw [mul_comm (leaf 0), mul_comm (leaf 0)]
    exact (isCut_deletion_mul _ _).mul_right _
  · rw [mul_comm (leaf 0) (leaf 1)]
    exact (isCut_deletion_mul _ _).mul_right _

end Retention

end Bekki2026
