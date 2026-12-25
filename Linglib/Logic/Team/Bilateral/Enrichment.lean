module

public import Linglib.Logic.Team.Bilateral.Semantics

/-!
# Pragmatic enrichment in bilateral state-based modal logic

The pragmatic enrichment `[α]⁺` of a classical formula conjoins the non-emptiness atom `NE` to
each of its subformulas, so that a state supports an enriched formula only when every subformula
is witnessed by a non-empty state. Enrichment strengthens a classical formula in both
polarities. Its effect shows on disjunctions: a state supporting an enriched disjunction splits
into two non-empty parts, one supporting each enriched disjunct.

## Main definitions

* `Bilateral.Formula.enrich`: the enrichment function.

## Main results

* `Bilateral.den_enrich_kLE`: enrichment strengthens a classical formula in both polarities: the
  enriched meaning is below the meaning in the knowledge order of pairs.
* `Bilateral.nonempty_of_support_enrich`: only non-empty states support an enriched formula.
* `Bilateral.support_enrich_disj` and its companions: the clause of each connective on enriched
  formulas.

## Implementation notes

The source defines enrichment on classical formulas without `⊥`. Here it is total: `NE` is sent to
itself and `⊥` to `⊥ ∧ NE`, which no state supports.

## References

* [aloni-2022]
* [aloni-anttila-yang-2024]
-/

@[expose] public section

open scoped SetFamily Bilattice

namespace Bilateral

open Team

variable {W Atom : Type*}

/-- The pragmatic enrichment `[φ]⁺` conjoins `NE` to every subformula of `φ` ([aloni-2022]
Definition 6). -/
def Formula.enrich : Formula Atom → Formula Atom
  | .atom p => .conj (.atom p) .ne
  | .bot => .conj .bot .ne
  | .ne => .ne
  | .neg φ => .conj (.neg φ.enrich) .ne
  | .conj φ ψ => .conj (.conj φ.enrich ψ.enrich) .ne
  | .disj φ ψ => .conj (.disj φ.enrich ψ.enrich) .ne
  | .poss φ => .conj (.poss φ.enrich) .ne

variable [DecidableEq W] {M : Model W Atom} {φ ψ : Formula Atom} {s : Finset W}

theorem nonempty_of_support_enrich (h : support M φ.enrich s) : s.Nonempty := by
  cases φ with
  | ne => exact support_ne.1 h
  | _ => exact Finset.ne_empty_iff_nonempty.1 h.2

/-- Enrichment strengthens a classical formula in both polarities ([aloni-2022] Fact 1). -/
theorem den_enrich_kLE (h : φ.IsClassical) : φ.enrich.den M ≤ₖ φ.den M := by
  induction h with
  | atom _ | bot => exact ⟨fun _ h ↦ h.1, fun _ h ↦ antiSupport_conj_ne.1 h⟩
  | neg _ ih => exact ⟨fun _ hs ↦ ih.2 hs.1, fun _ hs ↦ ih.1 (antiSupport_conj_ne.1 hs)⟩
  | conj _ _ ih₁ ih₂ =>
    exact ⟨fun _ hs ↦ ⟨ih₁.1 hs.1.1, ih₂.1 hs.1.2⟩,
      fun _ hs ↦ Set.sups_subset ih₁.2 ih₂.2 (antiSupport_conj_ne.1 hs)⟩
  | disj _ _ ih₁ ih₂ =>
    exact ⟨fun _ hs ↦ Set.sups_subset ih₁.1 ih₂.1 hs.1,
      fun _ hs ↦ ⟨ih₁.2 (antiSupport_conj_ne.1 hs).1, ih₂.2 (antiSupport_conj_ne.1 hs).2⟩⟩
  | poss _ ih =>
    exact ⟨fun _ hs ↦ poss_mono ih.1 hs.1,
      fun _ hs w hw ↦ ih.2 (antiSupport_conj_ne.1 hs w hw)⟩

theorem support_of_support_enrich (h : φ.IsClassical) (hs : support M φ.enrich s) :
    support M φ s :=
  (den_enrich_kLE h).1 hs

theorem antiSupport_of_antiSupport_enrich (h : φ.IsClassical) (hs : antiSupport M φ.enrich s) :
    antiSupport M φ s :=
  (den_enrich_kLE h).2 hs

/-! ### The clauses of enriched formulas

The enrichment of a connective is read off the enrichments of its parts, for any formulas. -/

theorem support_enrich_neg :
    support M φ.neg.enrich s ↔ antiSupport M φ.enrich s ∧ s.Nonempty :=
  and_congr_right' Finset.ne_empty_iff_nonempty

theorem antiSupport_enrich_neg : antiSupport M φ.neg.enrich s ↔ support M φ.enrich s :=
  antiSupport_conj_ne

theorem support_enrich_conj :
    support M (φ.conj ψ).enrich s ↔ support M φ.enrich s ∧ support M ψ.enrich s :=
  ⟨And.left, fun h ↦ ⟨h, (nonempty_of_support_enrich h.1).ne_empty⟩⟩

theorem empty_notMem_den_enrich : ∅ ∉ (φ.enrich.den M).pro :=
  fun h ↦ Finset.not_nonempty_empty (nonempty_of_support_enrich h)

/-- A state supports an enriched disjunction exactly when it splits into parts supporting the
enriched disjuncts, which are then not empty. -/
theorem support_enrich_disj : support M (φ.disj ψ).enrich s ↔
    ∃ t, support M φ.enrich t ∧ ∃ u, support M ψ.enrich u ∧ t ∪ u = s :=
  ⟨fun h ↦ support_disj.1 h.1, fun h ↦ ⟨support_disj.2 h, by
    obtain ⟨t, ht, u, -, rfl⟩ := h
    exact ((nonempty_of_support_enrich ht).mono Finset.subset_union_left).ne_empty⟩⟩

theorem antiSupport_enrich_disj : antiSupport M (φ.disj ψ).enrich s ↔
    antiSupport M φ.enrich s ∧ antiSupport M ψ.enrich s :=
  antiSupport_conj_ne

theorem support_enrich_poss :
    support M φ.poss.enrich s ↔ support M φ.enrich.poss s ∧ s.Nonempty :=
  and_congr_right' Finset.ne_empty_iff_nonempty

theorem antiSupport_enrich_poss : antiSupport M φ.poss.enrich s ↔
    ∀ w ∈ s, antiSupport M φ.enrich (M.access w) :=
  antiSupport_conj_ne

theorem support_enrich_nec : support M φ.nec.enrich s ↔
    (∀ w ∈ s, support M φ.enrich (M.access w)) ∧ s.Nonempty := by
  simp only [Formula.nec, support_enrich_neg, antiSupport_enrich_poss, antiSupport_enrich_neg]

/-- Enrichment respects the elimination of a double negation. -/
theorem support_enrich_neg_neg : support M φ.neg.neg.enrich s ↔ support M φ.enrich s := by
  rw [support_enrich_neg, antiSupport_enrich_neg, and_iff_left_of_imp nonempty_of_support_enrich]

end Bilateral
