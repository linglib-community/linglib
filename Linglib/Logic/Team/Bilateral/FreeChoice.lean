module

public import Linglib.Logic.Team.Bilateral.Enrichment

/-!
# Free choice in bilateral state-based modal logic

On enriched formulas free choice is an equivalence, whatever the disjuncts: a state supports
`[◇(φ ∨ ψ)]⁺` exactly when it supports `[◇φ]⁺` and `[◇ψ]⁺`, and `[¬◇(φ ∨ ψ)]⁺` exactly when it
supports `[¬◇φ]⁺` and `[¬◇ψ]⁺`. Enrichment strengthens a classical formula, so for classical
disjuncts the enriched possibilities entail the plain ones, which gives narrow-scope free choice
and dual prohibition.

The other inferences go through the possibility of the disjunction. `[□φ]⁺` gives `[◇φ]⁺`, and so
does `[φ]⁺` at a state all of which is seen from each of its worlds, as on a state-based relation.
On an indisputable relation `[◇φ ∨ ◇ψ]⁺` is equivalent to `[◇(φ ∨ ψ)]⁺`. The first condition on the
relation is exact (`Bilateral.modalDisjunction_iff`), and so is indisputability where every world of
the state sees some world (`Bilateral.wideScopeFC_iff`).

## Main results

* `Bilateral.support_enrich_poss_disj`: free choice for enriched formulas.
* `Bilateral.support_enrich_neg_poss_disj`: dual prohibition for enriched formulas.
* `Bilateral.support_enrich_disj_poss`: wide-scope free choice for enriched formulas.
* `Bilateral.modalDisjunction`, `Bilateral.narrowScopeFC`, `Bilateral.wideScopeFC`,
  `Bilateral.dualProhibition`, `Bilateral.doubleNegationFC`: Facts 3, 4, 5, 11, and 12 of
  [aloni-2022].
* `Bilateral.boxFC`: free choice under necessity, Fact 7 of [aloni-vanormondt-2023].

## Implementation notes

In [aloni-2022] the premise of each fact is enriched and the conclusion is plain, so the facts are
one-way entailments. The equivalences between enriched formulas and the exact conditions are proved
here. The paper shows that wide-scope free choice can fail without an indisputable relation (Figure
5(b)). For modal disjunction it assumes a state-based relation, where it is enough that each world
of the state sees all of the state.

## References

* [aloni-2022]
* [aloni-vanormondt-2023]
-/

@[expose] public section

namespace Bilateral

open Team

variable {W Atom : Type*} [DecidableEq W] {M : Model W Atom} {φ ψ α β : Formula Atom}
  {s : Finset W}

/-! ### Enriched formulas -/

/-- Free choice: an enriched possibility of a disjunction is the enriched possibility of each
disjunct. -/
theorem support_enrich_poss_disj : support M (φ.disj ψ).poss.enrich s ↔
    support M φ.poss.enrich s ∧ support M ψ.poss.enrich s := by
  have h : poss M.access ((φ.disj ψ).enrich.den M).pro =
      poss M.access (φ.enrich.den M).pro ∩ poss M.access (ψ.enrich.den M).pro := by
    rw [← poss_sups _ empty_notMem_den_enrich empty_notMem_den_enrich]
    exact congrArg _ (Set.ext fun _ ↦ support_enrich_disj)
  simp only [support_enrich_poss, ← and_and_right]
  exact and_congr_left' (Set.ext_iff.1 h s)

/-- Dual prohibition: an enriched prohibition of a disjunction is the enriched prohibition of each
disjunct. -/
theorem support_enrich_neg_poss_disj : support M (φ.disj ψ).poss.neg.enrich s ↔
    support M φ.poss.neg.enrich s ∧ support M ψ.poss.neg.enrich s := by
  simp only [support_enrich_neg, antiSupport_enrich_poss, antiSupport_enrich_disj, forall₂_and]
  exact and_and_right

/-- An enriched necessity gives the enriched possibility. -/
theorem support_enrich_poss_of_nec (h : support M φ.nec.enrich s) :
    support M φ.poss.enrich s := by
  rw [support_enrich_nec] at h
  exact support_enrich_poss.2 ⟨support_poss.2 fun w hw ↦
    ⟨_, subset_rfl, nonempty_of_support_enrich (h.1 w hw), h.1 w hw⟩, h.2⟩

/-- A state all of which is seen from each of its worlds supports `[◇φ]⁺` if it supports `[φ]⁺`. -/
theorem support_enrich_poss_of_subset_access (hR : ∀ w ∈ s, s ⊆ M.access w)
    (h : support M φ.enrich s) : support M φ.poss.enrich s :=
  have hs := nonempty_of_support_enrich h
  support_enrich_poss.2 ⟨support_poss.2 fun w hw ↦ ⟨s, hR w hw, hs, h⟩, hs⟩

/-- Wide-scope free choice: on an indisputable relation an enriched disjunction of possibilities is
the enriched possibility of each disjunct, and so of the disjunction. -/
theorem support_enrich_disj_poss (hR : IsIndisputable M.access s) :
    support M (φ.poss.disj ψ.poss).enrich s ↔
      support M φ.poss.enrich s ∧ support M ψ.poss.enrich s := by
  refine support_enrich_disj.trans ⟨?_, fun ⟨h, h'⟩ ↦ ⟨s, h, s, h', Finset.union_self s⟩⟩
  rintro ⟨t, ht, u, hu, rfl⟩
  have hs := (nonempty_of_support_enrich ht).mono (Finset.subset_union_left (s₂ := u))
  exact ⟨support_enrich_poss.2
      ⟨hR.mem_poss Finset.subset_union_left (nonempty_of_support_enrich ht) ht.1, hs⟩,
    support_enrich_poss.2
      ⟨hR.mem_poss Finset.subset_union_right (nonempty_of_support_enrich hu) hu.1, hs⟩⟩

/-! ### The conditions on the relation -/

variable [Nonempty Atom] {R : W → Finset W}

/-- An enriched disjunction gives the enriched possibility of each disjunct, in every valuation,
exactly when each world of the state sees all of the state. -/
theorem modalDisjunction_iff :
    (∀ (V : Atom → W → Prop) (φ ψ : Formula Atom), support ⟨R, V⟩ (φ.disj ψ).enrich s →
      support ⟨R, V⟩ φ.poss.enrich s ∧ support ⟨R, V⟩ ψ.poss.enrich s) ↔ ∀ w ∈ s, s ⊆ R w := by
  refine ⟨fun h w hw v hv ↦ ?_, fun hR V φ ψ h ↦
    support_enrich_poss_disj.1 (support_enrich_poss_of_subset_access hR h)⟩
  obtain ⟨p⟩ := ‹Nonempty Atom›
  have := h (fun _ ↦ (· = v)) (.atom p) (.neg .bot) <| support_enrich_disj.2
    ⟨{v}, by simp [Formula.enrich], s, by
      simpa [support_enrich_neg, Formula.enrich, antiSupport_conj_ne] using ⟨w, hw⟩, by
      simpa using hv⟩
  obtain ⟨t, ht, ⟨x, hx⟩, h'⟩ := support_poss.1 this.1.1 w hw
  obtain rfl : x = v := h'.1 x hx
  exact ht hx

/-- Where every world of a state sees some world, an enriched disjunction of possibilities gives
each of them, in every valuation, exactly when the relation is indisputable on the state. -/
theorem wideScopeFC_iff (hs : ∀ w ∈ s, (R w).Nonempty) :
    (∀ (V : Atom → W → Prop) (φ ψ : Formula Atom),
      support ⟨R, V⟩ (φ.poss.disj ψ.poss).enrich s →
        support ⟨R, V⟩ φ.poss.enrich s ∧ support ⟨R, V⟩ ψ.poss.enrich s) ↔
      IsIndisputable R s := by
  refine ⟨fun h ↦ ?_, fun hR V φ ψ ↦ (support_enrich_disj_poss hR).1⟩
  suffices key : ∀ w ∈ s, ∀ v ∈ s, R w ⊆ R v from
    fun w hw v hv ↦ (key w hw v hv).antisymm (key v hv w hw)
  intro w hw v hv x hx
  obtain ⟨p⟩ := ‹Nonempty Atom›
  have := h (fun _ ↦ (· = x)) (.atom p) (.neg .bot) <| support_enrich_disj.2
    ⟨{w}, support_enrich_poss.2 ⟨support_poss.2 fun u hu ↦ ⟨{x}, ?_, by simp, by
        simp [Formula.enrich]⟩, by simp⟩, s,
      support_enrich_poss.2 ⟨support_poss.2 fun u hu ↦ ⟨R u, subset_rfl, hs u hu, by
        simpa [support_enrich_neg, Formula.enrich, antiSupport_conj_ne] using hs u hu⟩, w, hw⟩, by
      simpa using hw⟩
  · obtain ⟨t, ht, ⟨y, hy⟩, h'⟩ := support_poss.1 this.1.1 v hv
    obtain rfl : y = x := h'.1 y hy
    exact ht hy
  · obtain rfl := Finset.mem_singleton.1 hu
    simpa using hx

/-! ### Classical disjuncts -/

omit [Nonempty Atom]

/-- Narrow-scope free choice, `[◇(α ∨ β)]⁺ ⊨ ◇α ∧ ◇β` ([aloni-2022] Fact 4). -/
theorem narrowScopeFC (hα : α.IsClassical) (hβ : β.IsClassical)
    (h : support M (α.disj β).poss.enrich s) : support M α.poss s ∧ support M β.poss s :=
  (support_enrich_poss_disj.1 h).imp (support_of_support_enrich hα.poss)
    (support_of_support_enrich hβ.poss)

/-- Modal disjunction: on a state-based relation, `[α ∨ β]⁺ ⊨ ◇α ∧ ◇β` ([aloni-2022] Fact 3). -/
theorem modalDisjunction (hα : α.IsClassical) (hβ : β.IsClassical)
    (hR : IsStateBased M.access s) (h : support M (α.disj β).enrich s) :
    support M α.poss s ∧ support M β.poss s :=
  narrowScopeFC hα hβ <|
    support_enrich_poss_of_subset_access (fun w hw ↦ (hR w hw).ge) h

/-- Wide-scope free choice: on an indisputable relation, `[◇α ∨ ◇β]⁺ ⊨ ◇α ∧ ◇β` ([aloni-2022]
Fact 5). -/
theorem wideScopeFC (hα : α.IsClassical) (hβ : β.IsClassical)
    (hR : IsIndisputable M.access s) (h : support M (α.poss.disj β.poss).enrich s) :
    support M α.poss s ∧ support M β.poss s :=
  narrowScopeFC hα hβ <|
    support_enrich_poss_disj.2 ((support_enrich_disj_poss hR).1 h)

/-- Dual prohibition, `[¬◇(α ∨ β)]⁺ ⊨ ¬◇α ∧ ¬◇β` ([aloni-2022] Fact 11). -/
theorem dualProhibition (hα : α.IsClassical) (hβ : β.IsClassical)
    (h : support M (α.disj β).poss.neg.enrich s) :
    support M α.poss.neg s ∧ support M β.poss.neg s :=
  (support_enrich_neg_poss_disj.1 h).imp (support_of_support_enrich hα.poss.neg)
    (support_of_support_enrich hβ.poss.neg)

/-- Free choice under a double negation, `[¬¬◇(α ∨ β)]⁺ ⊨ ◇α ∧ ◇β` ([aloni-2022] Fact 12). -/
theorem doubleNegationFC (hα : α.IsClassical) (hβ : β.IsClassical)
    (h : support M (α.disj β).poss.neg.neg.enrich s) :
    support M α.poss s ∧ support M β.poss s :=
  narrowScopeFC hα hβ (support_enrich_neg_neg.1 h)

/-- Free choice under necessity, `[□(α ∨ β)]⁺ ⊨ ◇α ∧ ◇β` ([aloni-vanormondt-2023] Fact 7). -/
theorem boxFC (hα : α.IsClassical) (hβ : β.IsClassical)
    (h : support M (α.disj β).nec.enrich s) : support M α.poss s ∧ support M β.poss s :=
  narrowScopeFC hα hβ (support_enrich_poss_of_nec h)

end Bilateral
